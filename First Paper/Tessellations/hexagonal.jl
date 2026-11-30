using JuMP
using Gurobi
using DelimitedFiles
using ProgressMeter
import Luxor   # qualified (Luxor.xxx) to avoid name clashes with JuMP
               # install once with: using Pkg; Pkg.add("Luxor")

# ---------------------------------------------------------------------------
# Grid convention (1-based): cell (col, row); odd rows are unshifted, even rows
# are shifted half a cell to the right.  Neighbours of (col, row):
#   same row:            (col-1, row), (col+1, row)
#   even row (shifted):  (col, row±1), (col+1, row±1)
#   odd row:             (col, row±1), (col-1, row±1)
#
# Solution pool (Gurobi):
#   PoolSearchMode = 2     find the best PoolSolutions solutions in one single solve
#   PoolSolutions          max. number of solutions kept in the pool (default 10!)
#   PoolGapAbs             keep only solutions within this absolute gap of the best one
#   result_count(model) / value(...; result = i) / objective_value(model; result = i)
#                          read back the i-th solution of the pool
# ---------------------------------------------------------------------------

# ----------------------------- printing ------------------------------------

function prettyPrint(p::Matrix{Int64})
    for i in 1 : size(p, 1)
        if i % 2 == 1
            print("[")
        else
            print(" [")
        end

        for j in 1 : size(p, 2)
            if p[i, j] != 0
                print(Char(p[i, j] - 1 + 'A'))
            else
                print(" ")
            end
            print("][")
        end
        println("")
    end
end

# ------------------------- hex geometry helpers ----------------------------
# Pieces are generated from axial coordinates (q, r), so every orientation
# (6 rotations x 2 reflections) in both row parities is covered automatically.

rotate60(c) = [(-r, q + r) for (q, r) in c]
reflect(c)  = [(r, q) for (q, r) in c]

# matrix whose top row lies on an odd row  ->  axial cells
function toAxial(m::Matrix{Bool})
    cells = Tuple{Int, Int}[]
    for r in 1 : size(m, 1), c in 1 : size(m, 2)
        if m[r, c]
            r0 = r - 1
            push!(cells, (c - 1 - (r0 - r0 % 2) ÷ 2, r0))
        end
    end
    return cells
end

# translate so the topmost (then leftmost) cell is (0, 0); sorted -> comparable
function canon(cells)
    m = minimum((r, q) for (q, r) in cells)
    return sort([(q - m[2], r - m[1]) for (q, r) in cells])
end

# all distinct fixed orientations (up to translation)
function allOrientations(cells)
    seen = Set{Vector{Tuple{Int, Int}}}()
    out = Vector{Vector{Tuple{Int, Int}}}()
    c = cells
    for _ in 1 : 2
        for _ in 1 : 6
            k = canon(c)
            if !(k in seen)
                push!(seen, k)
                push!(out, k)
            end
            c = rotate60(c)
        end
        c = reflect(c)
    end
    return out
end

# matrix of a canonical shape whose top row lies on row parity `par`
# (par = 0: top row is an odd row, par = 1: top row is an even row)
function toMatrix(cells, par)
    pts = [(r, q + ((r + par) - mod(r + par, 2)) ÷ 2) for (q, r) in cells]  # (row offset, column)
    c0 = minimum(c for (_, c) in pts)
    M = fill(false, maximum(r for (r, _) in pts) + 1, maximum(c for (_, c) in pts) - c0 + 1)
    for (r, c) in pts
        M[r + 1, c - c0 + 1] = true
    end
    return M
end

# ----------------------- solution extraction -------------------------------

# board[row, col] = piece id (0 = empty); zv[w, h, p, d] are the z-values of one pool member
function placement(zv::Array{Float64, 4}, width, height, pieces)
    board = fill(0, height, width)

    for idx in findall(t -> t > 0.5, zv)
        w, h, p, d = Tuple(idx)
        piece = pieces[p][d]

        for j in 1 : size(piece, 1)
            for l in 1 : size(piece, 2)
                if piece[j, l]
                    board[h + j - 1, w + l - 1] = p
                end
            end
        end
    end

    return board
end

# interior[row, col] = true if the tile is enclosed; xv is indexed [col, row]
interior(xv::Matrix{Float64}) = permutedims(xv .> 0.5)

# order of the pieces around the ring (starts at piece 1)
function order(board::Matrix{Int64}, npieces::Int)
    height, width = size(board)

    neighList = [Set{Int}() for _ in 1 : npieces]  # touching pieces of every polyhex

    for r in 1 : height
        for c in 1 : width
            board[r, c] == 0 && continue

            # the 6 hex neighbours as (drow, dcol); depends on row parity
            dirs = iseven(r) ? ((0, -1), (0, 1), (-1, 0), (-1, 1), (1, 0), (1, 1)) :
                               ((0, -1), (0, 1), (-1, -1), (-1, 0), (1, -1), (1, 0))

            for (dr, dc) in dirs
                rr, cc = r + dr, c + dc
                if 1 <= rr <= height && 1 <= cc <= width
                    if board[rr, cc] > 0 && board[rr, cc] != board[r, c]
                        push!(neighList[board[r, c]], board[rr, cc])
                    end
                end
            end
        end
    end

    ord = Vector{Int}()  # bring neighbour list in order
    push!(ord, 1)
    discovered = Set{Int}()
    push!(discovered, 1)
    while !isempty(setdiff(neighList[ord[end]], discovered))
        nxt = maximum(setdiff(neighList[ord[end]], discovered))
        push!(discovered, nxt)
        push!(ord, nxt)
    end

    @assert length(ord) == 7 "piece order has length $(length(ord)) instead of 7: $(ord)"

    return ord
end

# order(), but returns `nothing` when the assertion fails (other errors are rethrown)
function tryOrder(board::Matrix{Int64}, npieces::Int)
    try
        return order(board, npieces)
    catch err
        err isa AssertionError || rethrow()
        return nothing
    end
end

# ------------------------------ PNG output ---------------------------------

const PIECE_COLORS = ["#e6194b", "#3cb44b", "#4363d8", "#f58231", "#911eb4", "#42d4f4", "#f032e6"]

function hexPath(cx, cy, R)  # pointy-top hexagon
    for k in 0 : 5
        θ = pi / 6 + k * pi / 3
        pt = Luxor.Point(cx + R * cos(θ), cy + R * sin(θ))
        k == 0 ? Luxor.move(pt) : Luxor.line(pt)
    end
    Luxor.closepath()
end

function drawSolution(filename::String, board::Matrix{Int64}, inner::AbstractMatrix{Bool}, ord::Vector{Int}, area::Int64;
                      R = 30.0, margin = 20.0, caption = 40.0)
    cells = findall(b -> b > 0, board)  # CartesianIndex(row, col)
    isempty(cells) && return

    r1 = minimum(c[1] for c in cells)
    r2 = maximum(c[1] for c in cells)
    c1 = minimum(c[2] for c in cells)
    c2 = maximum(c[2] for c in cells)

    s = sqrt(3) * R  # horizontal distance between cell centres
    ncols = c2 - c1 + 1
    nrows = r2 - r1 + 1
    W = ceil(Int, 2 * margin + s * ncols + s / 2)
    H = ceil(Int, 2 * margin + caption + 1.5 * R * (nrows - 1) + 2 * R)

    cellCenter(r, c) = (margin + s / 2 + s * (c - c1) + (iseven(r) ? s / 2 : 0.0),
                        margin + caption + R + 1.5 * R * (r - r1))

    Luxor.Drawing(W, H, filename)
    Luxor.background("white")
    Luxor.setline(1.5)

    for r in r1 : r2, c in c1 : c2
        cx, cy = cellCenter(r, c)

        Luxor.newpath()
        hexPath(cx, cy, R)
        if board[r, c] > 0
            Luxor.sethue(PIECE_COLORS[board[r, c]])
            Luxor.fillpreserve()
            Luxor.sethue("#333333")
        elseif inner[r, c]
            Luxor.sethue("#dbe9f6")
            Luxor.fillpreserve()
            Luxor.sethue("#999999")
        else
            Luxor.sethue("#dddddd")
        end
        Luxor.strokepath()

        if board[r, c] > 0
            Luxor.sethue("white")
            Luxor.fontsize(R)
            Luxor.text(string(Char('A' + board[r, c] - 1)), Luxor.Point(cx, cy), halign = :center, valign = :middle)
        end
    end

    Luxor.sethue("black")
    Luxor.fontsize(18)
    Luxor.text("Area $(area)   |   order: " * join(Char.('A' .+ ord .- 1)), Luxor.Point(margin, margin + 18))

    Luxor.finish()
end

# ------------------------------- the model ---------------------------------

# poolGapAbs: keep pool solutions with area >= best area - poolGapAbs (use 0.0 for optimal solutions only)
function solvePolyhex(area = Pair(15, 15); outdir = "solutions-hex", minAreaPng = 35, poolGapAbs = 2.01)
    """
    Setup
    """

    # bounding box to search in
    width = area[1]
    height = area[2]

    # one representative orientation of each tetrahex (https://en.wikipedia.org/wiki/Polyhex_(mathematics)),
    # drawn with its top row on an odd row; every other orientation is generated below
    base = Vector{Matrix{Bool}}()
    push!(base, [true;; true;; true;; true])                            # A: bar
    push!(base, [false; true;; true; false;; true; false;; true; false])  # B: worm
    push!(base, [true; true;; true; false;; true; false])               # C: pistol
    push!(base, [true; true; true;; false; true; false])                # D: propellor
    push!(base, [true; true;; false; true;; true; false])               # E: arch
    push!(base, [true; true;; true; true])                              # F: bee
    push!(base, [false; true; true;; false; true; false;; true; false; false])  # G: wave

    # pieces[p][d] = matrix of orientation/parity d, rowParity[p][d] = required parity of the anchor row
    # (0: anchor on an odd row, 1: anchor on an even row)
    pieces = [Matrix{Bool}[] for _ in 1 : length(base)]
    rowParity = [Int[] for _ in 1 : length(base)]
    for p in 1 : length(base)
        for shape in allOrientations(toAxial(base[p]))
            for par in (0, 1)
                push!(pieces[p], toMatrix(shape, par))
                push!(rowParity[p], par)
            end
        end
    end

    # sanity check: 3, 12, 12, 2, 6, 3, 6 fixed orientations, each in 2 row parities
    @assert length.(pieces) == 2 .* [3, 12, 12, 2, 6, 3, 6]

    nOri = maximum(length.(pieces))

    active = Dict{Pair{Int64, Int64}, Set{VariableRef}}()  #  Set of all z[w, h, p, d] that place a tile on (w, h)
    for i in 1 : width
        for j in 1 : height
            active[Pair(i, j)] = Set{VariableRef}()
        end
    end

    # Gurobi solver with solution pool settings
    model = Model(Gurobi.Optimizer)
    set_optimizer_attribute(model, "PoolSearchMode", 2)            # 2 = find the n best solutions
    set_optimizer_attribute(model, "PoolSolutions", 2_000_000_000) # max. solutions kept in the pool (default 10!)
    set_optimizer_attribute(model, "PoolGapAbs", poolGapAbs)       # absolute gap to the best solution

    @variable(model, x[1:width, 1:height], Bin)  # if tile is interior
    @variable(model, y[1:width, 1:height], Bin)  # if tile is boundary
    @variable(model, z[1:width, 1:height, 1:length(pieces), 1:nOri], Bin)  # z[w, h, p, d]: top left corner of the bounding box of piece p in orientation d is on (w, h), with (1, 1) being top left corner

    @objective(model, Max, sum(x))  # Maximize area enclosed

    """
    Constraints
    """

    # every polyomino is placed only once in one direction
    for i in 1 : length(pieces)
        @constraint(model, sum(z[:, :, i, :]) == 1)
    end

    # verify pieces dont go out of bounds, respect their row parity, and fill active set
    for w in 1 : width
        for h in 1 : height
            for p in 1 : length(pieces)
                for d in 1 : length(pieces[p])
                    piece = pieces[p][d]

                    if (w + size(piece, 2) - 1 > width)  # too far right
                        @constraint(model, z[w, h, p, d] == 0)
                    elseif (h + size(piece, 1) - 1 > height)  # too far down
                        @constraint(model, z[w, h, p, d] == 0)
                    elseif ((h - 1) % 2 != rowParity[p][d])  # matrix is only valid on rows of its own parity
                        @constraint(model, z[w, h, p, d] == 0)
                    else
                        for i in 1 : size(piece, 2)
                            for j in 1 : size(piece, 1)
                                if (piece[j, i])
                                    push!(active[Pair(w + i - 1, h + j - 1)], z[w, h, p, d])
                                end
                            end
                        end
                    end
                end
            end
        end
    end

    for w in 1 : width
        for h in 1 : height
            @constraint(model, sum(active[Pair(w, h)]) <= 1)  # no polyominoes overlap
            @constraint(model, sum(active[Pair(w, h)]) == y[w, h])  # border definition
        end
    end

    # edges of box are neither boundary nor interior
    for w in 1 : width
        for h in 1 : height
            if (w == 1 || w == width || h == 1 || h == height)
                @constraint(model, x[w, h] == 0)
                @constraint(model, y[w, h] == 0)
            end
        end
    end

    # no tile is boundary and interior
    for w in 1 : width
        for h in 1 : height
            @constraint(model, x[w, h] + y[w, h] <= 1)
        end
    end

    # if neighbour of interior is not boundary, than it is also interior: (not x[l]) or y[l'] or x[l']
    for w in 1 : width
        for h in 1 : height
            if (w != 1)
                @constraint(model, (1 - x[w, h]) + y[w - 1, h] + x[w - 1, h] >= 1)
            end
            if (h != 1)
                @constraint(model, (1 - x[w, h]) + y[w, h - 1] + x[w, h - 1] >= 1)
            end
            if (w != width)
                @constraint(model, (1 - x[w, h]) + y[w + 1, h] + x[w + 1, h] >= 1)
            end
            if (h != height)
                @constraint(model, (1 - x[w, h]) + y[w, h + 1] + x[w, h + 1] >= 1)
            end

            if h % 2 == 0
                if (w != width && h != height)
                    @constraint(model, (1 - x[w, h]) + y[w + 1, h + 1] + x[w + 1, h + 1] >= 1)
                end
                if (w != width && h != 1)
                    @constraint(model, (1 - x[w, h]) + y[w + 1, h - 1] + x[w + 1, h - 1] >= 1)
                end
            else
                if (h != height && w != 1)
                    @constraint(model, (1 - x[w, h]) + y[w - 1, h + 1] + x[w - 1, h + 1] >= 1)
                end
                if (w != 1 && h != 1)
                    @constraint(model, (1 - x[w, h]) + y[w - 1, h - 1] + x[w - 1, h - 1] >= 1)
                end
            end
        end
    end

    # unused orientation slots are disallowed
    for p in 1 : length(pieces)
        for d in length(pieces[p]) + 1 : nOri
            @constraint(model, sum(z[:, :, p, d]) == 0)
        end
    end

    # break translation symmetry: structure touches column 3 and row 3
    # (topmost row is 2 or 3 -> both row parities are still covered)
    @constraint(model, sum(y[3, :]) >= 1)
    @constraint(model, sum(y[:, 3]) >= 1)

    # one solve finds the optimum and fills the solution pool (PoolSearchMode = 2)
    optimize!(model)

    if termination_status(model) != JuMP.MOI.OPTIMAL
        println("No optimal solution found: " * string(termination_status(model)))
        return
    end

    nSol = result_count(model)
    println("Number of solutions: " * string(nSol))
    if nSol == 0
        return
    end

    # process best objective (= largest area) first
    objs = [objective_value(model; result = i) for i in 1 : nSol]
    poolOrder = sortperm(objs; rev = true)

    println()
    prettyPrint(placement(value.(z; result = poolOrder[1]), width, height, pieces))
    println()

    mkpath(outdir)

    uniq = Set{Vector{Int}}()
    rows = Vector{Vector{Int64}}()  # [area, order...]
    skipped = 0

    @showprogress "Saving solutions to disk." for sn in poolOrder
        board = placement(value.(z; result = sn), width, height, pieces)
        ord = tryOrder(board, length(pieces))

        if ord === nothing  # no proper chain of 7 touching pieces (assertion failed)
            skipped += 1
            continue
        end

        if !(ord in uniq)
            push!(uniq, ord)
            xv = value.(x; result = sn)
            area_i = Int64(count(t -> t > 0.5, xv))
            push!(rows, vcat(area_i, ord))

            if area_i >= minAreaPng
                idx = lpad(length(rows), 4, '0')
                name = "solution_" * idx * "_area" * string(area_i) * "_" * join(Char.('A' .+ ord .- 1)) * ".png"
                drawSolution(joinpath(outdir, name), board, interior(xv), ord, area_i)
            end
        end
    end

    if !isempty(rows)
        writedlm(joinpath(outdir, "solutions-hex.csv"), permutedims(reduce(hcat, rows)), ',')
    end

    println("Saving completed: $(length(rows)) distinct orders, " *
            "$(skipped) pool solutions skipped (piece order not a chain of 7).")
end

solvePolyhex(Pair(15, 15); outdir = "solutions-hex", minAreaPng = 35, poolGapAbs = 0.01)  # smaller test in a few hours

#solvePolyhex()  # real run
