using JuMP
using Gurobi
using DelimitedFiles
using ProgressMeter
import Luxor   # qualified (Luxor.xxx) to avoid name clashes with JuMP
               # install once with: using Pkg; Pkg.add("Luxor")

# ---------------------------------------------------------------------------
# Grid convention (1-based): cell (col, row) = (w, h); every row is a strip of triangles.
# A triangle points down (apex at the bottom) if (col + row) is even, up if it is odd.
# Edge neighbours of (col, row):
#   same row:            (col-1, row), (col+1, row)
#   down triangle:       (col, row-1)      (flat side on top)
#   up triangle:         (col, row+1)      (flat side on the bottom)
# Lattice translations must keep the parity of (col + row), so a piece matrix whose
# top-left cell is a down triangle (all matrices below) is only placed on (col + row) even.
#
# Solution pool (Gurobi):
#   PoolSearchMode = 2     find the best PoolSolutions solutions in one single solve
#   PoolSolutions          max. number of solutions kept in the pool (default 10!)
#   PoolGapAbs             keep only solutions within this absolute gap of the best one
#   result_count(model) / value(...; result = i) / objective_value(model; result = i)
#                          read back the i-th solution of the pool
# ---------------------------------------------------------------------------

# https://nornagon.medium.com/til-triangle-grids-133ed47cc807

# ----------------------------- printing ------------------------------------

function prettyPrint(p::Matrix{Int64})
    for i in 1 : size(p, 1)
        if i % 2 == 1
            print("\\")
        else
            print("/")
        end

        for j in 1 : size(p, 2)
            if p[i, j] != 0
                print(Char(p[i, j] - 1 + 'A'))
            else
                print(" ")
            end
            if (i + j) % 2 == 1
                print("\\")
            else
                print("/")
            end
        end
        println("")
    end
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

    neighList = [Set{Int}() for _ in 1 : npieces]  # touching pieces of every polyiamond

    # board is indexed [row, col]; offsets are (drow, dcol).
    # Contact = the 3 edge neighbours + the triangle diagonally opposite at each of the 3 corners.
    upDirs   = ((0, -1), (0, 1), (1, 0), (-1, 0), (1, 2), (1, -2))    # (row + col) odd:  apex up
    downDirs = ((0, -1), (0, 1), (-1, 0), (1, 0), (-1, 2), (-1, -2))  # (row + col) even: apex down

    for r in 1 : height
        for c in 1 : width
            board[r, c] == 0 && continue

            for (dr, dc) in (isodd(r + c) ? upDirs : downDirs)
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

    @assert length(ord) == npieces "piece order has length $(length(ord)) instead of $(npieces): $(ord)"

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

const PIECE_COLORS = ["#e6194b", "#3cb44b", "#4363d8", "#f58231", "#911eb4", "#42d4f4", "#f032e6",
                      "#9a6324", "#808000", "#008080", "#800000", "#000075"]

# corners of the triangle in cell (row r, col c), in lattice units (X, Y):
# X advances by half an edge per column, Y by one row height per row
function triCorners(r, c)
    if iseven(r + c)  # apex points down
        return ((c, r), (c - 1, r - 1), (c + 1, r - 1))
    else              # apex points up
        return ((c, r - 1), (c - 1, r), (c + 1, r))
    end
end

function drawSolution(filename::String, board::Matrix{Int64}, inner::AbstractMatrix{Bool}, ord::Vector{Int}, area::Int64;
                      L = 40.0, margin = 20.0, caption = 40.0)
    cells = findall(b -> b > 0, board)  # CartesianIndex(row, col)
    isempty(cells) && return

    r1 = minimum(c[1] for c in cells)
    r2 = maximum(c[1] for c in cells)
    c1 = minimum(c[2] for c in cells)
    c2 = maximum(c[2] for c in cells)

    dx = L / 2             # horizontal distance per lattice column step
    dy = sqrt(3) / 2 * L   # height of a row
    W = ceil(Int, 2 * margin + dx * (c2 - c1 + 2))
    H = ceil(Int, 2 * margin + caption + dy * (r2 - r1 + 1))

    px(X) = margin + dx * (X - (c1 - 1))
    py(Y) = margin + caption + dy * (Y - (r1 - 1))

    Luxor.Drawing(W, H, filename)
    Luxor.background("white")
    Luxor.setline(1.5)

    for r in r1 : r2, c in c1 : c2
        pts = [Luxor.Point(px(X), py(Y)) for (X, Y) in triCorners(r, c)]

        Luxor.newpath()
        Luxor.move(pts[1])
        Luxor.line(pts[2])
        Luxor.line(pts[3])
        Luxor.closepath()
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
            cx = sum(p.x for p in pts) / 3
            cy = sum(p.y for p in pts) / 3
            Luxor.sethue("white")
            Luxor.fontsize(L / 2)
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
function solvePolyiamond(area = Pair(24, 24); outdir = "solutions-tri", minAreaPng = 116, poolGapAbs = 0.01)
    """
    Setup
    """

    # bounding box to search in
    width = area[1]
    height = area[2]

    pieces = Vector{Vector{Matrix{Bool}}}()
    for i in 1 : 12
        push!(pieces, Vector{Matrix{Bool}}())
    end

    # hexiamond (https://mathworld.wolfram.com/Hexiamond.html)
    push!(pieces[1], [false;; true;; true;; true;; true;; true;; true])  # bar
    push!(pieces[1], [true;; true;; true;; true;; true;; true])
    push!(pieces[1], [false; false; false; false;; false; false; true; true;; false; true; true; false;; true; true; false; false])
    push!(pieces[1], [false; false; false;; false; false; true;; false; true; true;; true; true; false;; true; false; false])
    push!(pieces[1], [false; false; false; false;; true; true; false; false;; false; true; true; false;; false; false; true; true])
    push!(pieces[1], [true; false; false;; true; true; false;; false; true; true;; false; false; true])

    push!(pieces[2], [false; false;; true; true;; false; true;; false; true;; false; true;; false; true])  # crook
    push!(pieces[2], [false; false;; true; true;; true; false;; true; false;; true; false;; true; false])
    push!(pieces[2], [false; false;; false; true;; false; true;; false; true;; false; true;; true; true])
    push!(pieces[2], [false; false;; true; false;; true; false;; true; false;; true; false;; true; true])
    push!(pieces[2], [false; true; true;; true; true; false;; true; false; false;; true; false; false])
    push!(pieces[2], [false; true; true;; true; true; true;; true; false; false])
    push!(pieces[2], [false; false; true;; false; false; true;; false; true; true;; true; true; false])
    push!(pieces[2], [false; false; false; false;; false; false; true; false;; true; true; true; false;; true; true; false; false])
    push!(pieces[2], [false; false; false;; true; false; false;; true; false; false;; true; true; false;; false; true; true])
    push!(pieces[2], [true; false; false;; true; true; true;; false; true; true])
    push!(pieces[2], [false; false; false;; true; true; false;; true; true; true;; false; false; true])
    push!(pieces[2], [false; false; false;; true; true; false;; false; true; true;; false; false; true;; false; false; true])

    push!(pieces[3], [false; false;; false; true;; false; true;; true; true;; false; true;; false; true])  # crown
    push!(pieces[3], [false; false;; true; false;; true; false;; true; true;; true; false;; true; false])
    push!(pieces[3], [false; true; true; false;; true; true; false; false;; true; true; false; false])
    push!(pieces[3], [false; false; false;; false; true; true;; false; true; true;; true; true; false])
    push!(pieces[3], [false; false; false;; true; true; false;; false; true; true;; false; true; true])
    push!(pieces[3], [true; true; false;; true; true; false;; false; true; true])

    push!(pieces[4], [false; true;; true; true;; false; true;; false; true;; false; true])  # sphinx
    push!(pieces[4], [false; true;; false; true;; false; true;; true; true;; false; true])
    push!(pieces[4], [true; false;; true; false;; true; false;; true; true;; true; false])
    push!(pieces[4], [true; false;; true; true;; true; false;; true; false;; true; false])
    push!(pieces[4], [false; false; false; false;; false; true; false; false;; false; true; true; false;; true; true; false; false;; true; false; false; false])
    push!(pieces[4], [true; true; true;; true; true; false;; true; false; false])
    push!(pieces[4], [false; false; false;; false; false; true;; false; true; true;; true; true; true])
    push!(pieces[4], [false; false; false;; false; false; true;; false; true; true;; true; true; false;; false; true; false])
    push!(pieces[4], [false; true; false;; true; true; false;; false; true; true;; false; false; true])
    push!(pieces[4], [false; false; false;; true; true; true;; false; true; true;; false; false; true])
    push!(pieces[4], [true; false; false;; true; true; false;; true; true; true])
    push!(pieces[4], [true; false; false;; true; true; false;; false; true; true;; false; true; false])

    push!(pieces[5], [false; true; true; false;; false; true; false; false;; false; true; false; false;; true; true; false; false])  # snake
    push!(pieces[5], [false; false; false;; true; true; false;; false; true; false;; false; true; false;; false; true; true])
    push!(pieces[5], [true; true; true;; true; true; true])
    push!(pieces[5], [false; false;; false; true;; false; true;; true; true;; true; false;; true; false])
    push!(pieces[5], [false; false;; true; false;; true; false;; true; true;; false; true;; false; true])
    push!(pieces[5], [false; false; false;; true; true; true;; true; true; true])

    push!(pieces[6], [false; true;; true; true;; false; true;; true; true])  # yacht
    push!(pieces[6], [false; false;; true; true;; false; true;; true; true;; false; true])
    push!(pieces[6], [true; false;; true; true;; true; false;; true; true])
    push!(pieces[6], [false; false;; true; true;; true; false;; true; true;; true; false])
    push!(pieces[6], [false; false; false;; false; true; false;; true; true; true;; true; true; false])
    push!(pieces[6], [false; false;; false; true;; true; true;; true; true;; true; false])
    push!(pieces[6], [false; true;; true; true;; true; true;; true; false])
    push!(pieces[6], [false; true; true;; true; true; true;; false; true; false])
    push!(pieces[6], [false; true; false; false;; true; true; true; false;; false; true; true; false])
    push!(pieces[6], [false; false;; true; false;; true; true;; true; true;; false; true])
    push!(pieces[6], [true; false;; true; true;; true; true;; false; true])
    push!(pieces[6], [false; false; false;; true; true; false;; true; true; true;; false; true; false])

    push!(pieces[7], [false; true;; false; true;; false; true;; true; true;; true; false])  # chevron
    push!(pieces[7], [true; false;; true; true;; false; true;; false; true;; false; true])
    push!(pieces[7], [false; true; true; false;; true; true; true; true])
    push!(pieces[7], [false; false; false; false;; true; true; true; true;; false; true; true; false])
    push!(pieces[7], [true; false;; true; false;; true; false;; true; true;; false; true])
    push!(pieces[7], [false; true;; true; true;; true; false;; true; false;; true; false])

    push!(pieces[8], [false; true; true;; true; true; false;; false; true; false;; false; true; false])  # signpost
    push!(pieces[8], [false; false; false;; false; true; false;; false; true; false;; true; true; false;; false; true; true])
    push!(pieces[8], [true; true;; true; true;; true; false;; true; false])
    push!(pieces[8], [true; true; true;; true; true; false;; false; true; false])
    push!(pieces[8], [false; true; false;; true; true; false;; true; true; true])
    push!(pieces[8], [false; false;; true; false;; true; false;; true; true;; true; true])
    push!(pieces[8], [false; true; false;; false; true; false;; false; true; true;; true; true; false])
    push!(pieces[8], [false; false; false;; true; true; false;; false; true; true;; false; true; false;; false; true; false])
    push!(pieces[8], [false; false;; false; true;; false; true;; true; true;; true; true])
    push!(pieces[8], [false; false; false;; false; true; false;; false; true; true;; true; true; true])
    push!(pieces[8], [false; false; false;; true; true; true;; false; true; true;; false; true; false])
    push!(pieces[8], [true; true;; true; true;; false; true;; false; true])

    push!(pieces[9], [false; true; true;; true; true; false;; false; true; true])  # lobster
    push!(pieces[9], [false; false; false;; true; true; false;; false; true; true;; true; true; false])
    push!(pieces[9], [false; false;; false; true;; true; true;; true; true;; false; true])
    push!(pieces[9], [false; true;; true; true;; true; true;; false; true])
    push!(pieces[9], [false; false;; true; false;; true; true;; true; true;; true; false])
    push!(pieces[9], [true; false;; true; true;; true; true;; true; false])

    push!(pieces[10], [false; true;; true; true;; true; false;; true; true])  # hook
    push!(pieces[10], [false; false;; true; true;; true; false;; true; true;; false; true])
    push!(pieces[10], [true; false;; true; true;; false; true;; true; true])
    push!(pieces[10], [false; false;; true; true;; false; true;; true; true;; true; false])
    push!(pieces[10], [false; true;; false; true;; true; true;; true; true])
    push!(pieces[10], [false; false; true;; true; true; true;; false; true; true])
    push!(pieces[10], [false; false; false;; true; true; false;; true; true; true;; true; false; false])
    push!(pieces[10], [false; false;; true; true;; true; true;; true; false;; true; false])
    push!(pieces[10], [false; true; true;; true; true; true;; false; false; true])
    push!(pieces[10], [false; false;; true; true;; true; true;; false; true;; false; true])
    push!(pieces[10], [true; false;; true; false;; true; true;; true; true])
    push!(pieces[10], [false; false; false;; true; false; false;; true; true; true;; true; true; false])

    push!(pieces[11], [false; false;; true; true;; true; true;; true; true])  # hexagon

    push!(pieces[12], [true; true;; true; true;; true; true])  # butterfly
    push!(pieces[12], [false; false; false;; false; true; false;; false; true; true;; true; true; false;; false; true; false])
    push!(pieces[12], [false; true; false;; true; true; false;; false; true; true;; false; true; false])

    # sanity check: number of fixed orientations of the 12 hexiamonds (12 / order of the symmetry group)
    @assert length.(pieces) == [6, 12, 6, 12, 6, 12, 6, 12, 6, 12, 1, 3]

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
    set_optimizer_attribute(model, "PoolSolutions", 2_000_000_000)  # max. solutions kept in the pool (default 10!)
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

    # verify pieces dont go out of bounds and fill active set
    for w in 1 : width
        for h in 1 : height
            for p in 1 : length(pieces)
                for d in 1 : length(pieces[p])
                    piece = pieces[p][d]

                    if (w + size(piece, 2) - 1 > width)  # too far right
                        @constraint(model, z[w, h, p, d] == 0)
                    elseif (h + size(piece, 1) - 1 > height)  # too far down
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
            if (w + h) % 2 == 1
                if (h != 1)
                    @constraint(model, (1 - x[w, h]) + y[w, h - 1] + x[w, h - 1] >= 1)  # above
                end
                if (w != width)
                    @constraint(model, (1 - x[w, h]) + y[w + 1, h] + x[w + 1, h] >= 1)  # right
                end
                if (h != height && w != width && w != width - 1)
                    @constraint(model, (1 - x[w, h]) + y[w + 2, h + 1] + x[w + 2, h + 1] >= 1)  # right below
                end
                if (h != height)
                    @constraint(model, (1 - x[w, h]) + y[w, h + 1] + x[w, h + 1] >= 1)  # below
                end
                if (h != height && w != 1 && w != 2)
                    @constraint(model, (1 - x[w, h]) + y[w - 2, h + 1] + x[w - 2, h + 1] >= 1)  # left below
                end
                if (w != 1)
                    @constraint(model, (1 - x[w, h]) + y[w - 1, h] + x[w - 1, h] >= 1)  # left
                end
            else
                if (h != 1)
                    @constraint(model, (1 - x[w, h]) + y[w, h - 1] + x[w, h - 1] >= 1)  # above
                end
                if (h != 1 && w != width && w != width - 1)
                    @constraint(model, (1 - x[w, h]) + y[w + 2, h - 1] + x[w + 2, h - 1] >= 1)  # right above
                end
                if (w != width)
                    @constraint(model, (1 - x[w, h]) + y[w + 1, h] + x[w + 1, h] >= 1)  # right
                end
                if (h != height)
                    @constraint(model, (1 - x[w, h]) + y[w, h + 1] + x[w, h + 1] >= 1)  # below
                end
                if (w != 1)
                    @constraint(model, (1 - x[w, h]) + y[w - 1, h] + x[w - 1, h] >= 1)  # left
                end
                if (h != 1 && w != 1 && w != 2)
                    @constraint(model, (1 - x[w, h]) + y[w - 2, h - 1] + x[w - 2, h - 1] >= 1)  # left above
                end
            end

            # middle neighbours (connected 120 degrees)
            if (w != 1 && h != 1)
                @constraint(model, (1 - x[w, h]) + y[w - 1, h - 1] + x[w - 1, h - 1] >= 1)  # left above
            end
            if (h != 1 && w != width)
                @constraint(model, (1 - x[w, h]) + y[w + 1, h - 1] + x[w + 1, h - 1] >= 1)  # right above
            end
            if (h != height && w != 1)
                @constraint(model, (1 - x[w, h]) + y[w - 1, h + 1] + x[w - 1, h + 1] >= 1)  # left below
            end
            if (w != width && h != height)
                @constraint(model, (1 - x[w, h]) + y[w + 1, h + 1] + x[w + 1, h + 1] >= 1)  # right below
            end
            if (w != 1 && w != 2)
                @constraint(model, (1 - x[w, h]) + y[w - 2, h] + x[w - 2, h] >= 1)  # left above
            end
            if (w != width && w != width - 1)
                @constraint(model, (1 - x[w, h]) + y[w + 2, h] + x[w + 2, h] >= 1)  # right below
            end
        end
    end

    for p in 1 : length(pieces)  # unused orientation slots are disallowed
        for d in length(pieces[p]) + 1 : nOri
            @constraint(model, sum(z[:, :, p, d]) == 0)
        end
    end

    # only allowed placement on downwards pointing triangles
    for w in 1 : width
        for h in 1 : height
            if (w + h) % 2 == 1
                @constraint(model, sum(z[w, h, :, :]) == 0)
            end
        end
    end#

    # break translation symmetry. Lattice translations must keep (w + h) parity, so the topmost row and
    # leftmost column must each be allowed to be 2 or 3 (not both fixed to 2), otherwise every structure
    # whose (top row + left column) is odd is excluded.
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

        if ord === nothing  # no proper chain of 12 touching pieces (assertion failed)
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
        writedlm(joinpath(outdir, "solutions-tri.csv"), permutedims(reduce(hcat, rows)), ',')
    end

    println("Saving completed: $(length(rows)) distinct orders, " *
            "$(skipped) pool solutions skipped (piece order not a chain of $(length(pieces))).")
end

solvePolyiamond() # real run
