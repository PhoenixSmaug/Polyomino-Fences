import Fences.ComputeBig
import Std.Data.HashMap

/-!
# Programs for the lower bounds: the fence checker (no proofs in this file)

A fence is given as a list of pieces (lists of cells). `build` computes, without being trusted, the rows of fence cells and of
region cells and a spanning tree of the region; `lowerOK` checks everything.
-/

namespace Fences

/-- a horizontal segment of cells `s ≤ x ≤ e`; `r = true`: region, `false`: fence -/
structure Seg where
  s : Int
  e : Int
  r : Bool
deriving Repr, DecidableEq, Inhabited

/-- a segment of the region with its row -/
structure Run where
  y : Int
  s : Int
  e : Int
deriving Repr, DecidableEq, Inhabited

def adjL (a b : CC) : Bool :=
  (a.1 == b.1 && (a.2 == b.2 + 1 || b.2 == a.2 + 1)) || (a.2 == b.2 && (a.1 == b.1 + 1 || b.1 == a.1 + 1))

/-- every cell is adjacent to a later one -/
def connL : List CC → Bool
  | [] => false
  | [_] => true
  | c :: d :: l => (d :: l).any (adjL c) && connL (d :: l)

/-- translate the first cell to the origin -/
def shift0 (p : List CC) : List CC := let o := p.headD (0, 0); p.map fun c => (c.1 - o.1, c.2 - o.2)

def leC (a b : CC) : Bool := decide (a.2 < b.2) || (decide (a.2 = b.2) && decide (a.1 ≤ b.1))

def strictN : List Nat → Bool
  | a :: b :: l => decide (a < b) && strictN (b :: l)
  | _ => true

/-- every element of the list touches an earlier one (given by its index) -/
def treeOK {α : Type} [Inhabited α] (touch : α → α → Bool) (T : Array α) (par : Array Nat) : Bool :=
  decide (0 < T.size) && decide (par.size = T.size) &&
  (List.range T.size).all fun i => decide (i = 0) || (decide (par.getD i i < i) && touch (T.getD i default) (T.getD (par.getD i i) default))

def touchP (p q : List CC) : Bool := p.any fun a => q.any fun b => adjL a b

/-- every `x` with `a ≤ x ≤ b` lies in one of the segments -/
def coverS : List Seg → Int → Int → Bool
  | [], a, b => decide (b < a)
  | g :: l, a, b => if g.e < a then coverS l a b else if g.s ≤ a then (if b ≤ g.e then true else coverS l (g.e + 1) b) else false

/-- segments are nonempty, sorted and disjoint -/
def sortedS : List Seg → Bool
  | [] => true
  | [g] => decide (g.s ≤ g.e)
  | g :: h :: l => decide (g.s ≤ g.e) && decide (g.e < h.s) && sortedS (h :: l)

/-- the rows `y, y+1, ...`; every region segment is surrounded by fence and region -/
def rowsOK : List Seg → List (List Seg) → Bool
  | _, [] => true
  | prev, row :: rest =>
      let next := rest.headD []
      sortedS row &&
      (row.all fun g => !g.r || (coverS prev (g.s - 1) (g.e + 1) && coverS row (g.s - 1) (g.e + 1) && coverS next (g.s - 1) (g.e + 1))) &&
      rowsOK row rest

def segCells (y : Int) (g : Seg) : List CC := (List.range (g.e + 1 - g.s).toNat).map fun (i : Nat) => (g.s + (i : Int), y)

/-- the fence cells of the rows, by rows -/
def fenceCells : Int → List (List Seg) → List CC
  | _, [] => []
  | y, row :: rest => (row.filter fun g => !g.r).flatMap (segCells y) ++ fenceCells (y + 1) rest

def runsOf : Int → List (List Seg) → List Run
  | _, [] => []
  | y, row :: rest => ((row.filter (·.r)).map fun g => ⟨y, g.s, g.e⟩) ++ runsOf (y + 1) rest

def touch (a b : Run) : Bool := decide (a.y - b.y ≤ 1) && decide (b.y - a.y ≤ 1) && decide (a.s ≤ b.e + 1) && decide (b.s ≤ a.e + 1)

def leR (a b : Run) : Bool := decide (a.y < b.y) || (decide (a.y = b.y) && decide (a.s ≤ b.s))

structure Wit where
  y0 : Int
  rows : List (List Seg)
  tree : Array Run
  par : Array Nat

/-- the pieces form an `n`-omino fence -/
def piecesOK (n : Nat) (ps : List (List CC)) (ppar : Array Nat) : Bool :=
  (ps.all fun p => decide (p.length = n) && connL p && (shift0 p).all fun c => (shift0 p).all fun e => decide (c.1 - e.1 ≤ 31) && decide (c.2 - e.2 ≤ 31)) &&
  decide ((ps.map fun p => canon (shift0 p)).mergeSort = repsF n) && treeOK touchP ps.toArray ppar

/-- the witness describes a region with `A` cells -/
def regionOK (A : Nat) (ps : List (List CC)) (w : Wit) : Bool :=
  decide (ps.flatten.mergeSort leC = fenceCells w.y0 w.rows) && rowsOK [] w.rows &&
  treeOK touch w.tree w.par && decide (w.tree.toList.mergeSort leR = runsOf w.y0 w.rows) &&
  decide (((runsOf w.y0 w.rows).map fun r => r.e + 1 - r.s).sum = (A : Int))

def lowerOK (n A : Nat) (ps : List (List CC)) (ppar : Array Nat) (w : Wit) : Bool := piecesOK n ps ppar && regionOK A ps w

/-! ### Untrusted preparation -/

/-- order the cells of a piece such that each cell touches a later one -/
def orderP (p : List CC) : List CC := Id.run do
  let mut out : List CC := []
  let mut rest := p
  for _ in p do
    match rest.find? fun c => out.isEmpty || out.any (adjL c) with
    | some c => out := c :: out; rest := rest.erase c
    | none => pure ()
  return out

def build (ps : List (List CC)) : Wit := Id.run do
  let cells := (ps.flatten.mergeSort leC).toArray
  if cells.isEmpty then return ⟨0, [], #[], #[]⟩
  let y0 := cells[0]!.2
  let h := (cells.back!.2 - y0).toNat + 1
  -- fence segments
  let mut fr : Array (Array Seg) := Array.replicate h #[]
  for c in cells do
    let i := (c.2 - y0).toNat
    fr := fr.modify i fun row => match row.back? with
      | some g => if g.e + 1 = c.1 then row.pop.push { g with e := c.1 } else row.push ⟨c.1, c.1, false⟩
      | none => row.push ⟨c.1, c.1, false⟩
  -- gaps
  let gaps : Array (Array Seg) := fr.map fun row => Id.run do
    let mut out := #[]
    for i in [1:row.size] do out := out.push ⟨row[i-1]!.e + 1, row[i]!.s - 1, true⟩
    return out
  -- search from the longest gap
  let mut best : Nat × Nat := (0, 0)
  let mut len : Int := -1
  for i in [0:h] do
    for j in [0:gaps[i]!.size] do
      let g := gaps[i]![j]!
      if g.e - g.s > len then best := (i, j); len := g.e - g.s
  let mut seen : Array (Array Bool) := gaps.map fun row => Array.replicate row.size false
  let mut q : Array (Nat × Nat) := #[best]
  let mut par : Array Nat := #[0]
  seen := seen.modify best.1 fun r => r.setIfInBounds best.2 true
  let mut k := 0
  while k < q.size do
    let (i, j) := q[k]!
    let g := gaps[i]![j]!
    for i' in [i - 1, i + 1] do
      if i' < h then
        let row := gaps[i']!
        for j' in [0:row.size] do
          let g' := row[j']!
          if g'.s ≤ g.e + 1 && g.s ≤ g'.e + 1 && !(seen[i']![j']!) then
            seen := seen.modify i' fun r => r.setIfInBounds j' true
            q := q.push (i', j'); par := par.push k
    k := k + 1
  let mut rows : Array (List Seg) := #[]
  for i in [0:h] do
    let mut out : Array Seg := #[]
    let row := fr[i]!
    for j in [0:row.size] do
      if j > 0 && seen[i]![j-1]! then out := out.push gaps[i]![j-1]!
      out := out.push row[j]!
    rows := rows.push out.toList
  return ⟨y0, rows.toList, q.map fun (i, j) => let g := gaps[i]![j]!; ⟨y0 + i, g.s, g.e⟩, par⟩

/-- lines "piece x y"; the pieces are ordered such that each one touches an earlier one, whose index is in the second component -/
def parse (str : String) : List (List CC) × Array Nat := Id.run do
  let mut ps : Std.HashMap Nat (List CC) := {}
  let mut owner : Std.HashMap CC Nat := {}
  let mut first := 0
  for line in str.splitOn "\n" do
    match line.splitOn " " with
    | [p, x, y] =>
        let id := p.toNat!
        let c : CC := (x.toInt?.getD 0, y.toInt?.getD 0)
        first := id
        ps := ps.alter id fun o => some (c :: o.getD [])
        owner := owner.insert c id
    | _ => pure ()
  let mut q : Array Nat := #[first]
  let mut par : Array Nat := #[0]
  let mut seen : Std.HashMap Nat Unit := ({} : Std.HashMap Nat Unit).insert first ()
  let mut out : Array (List CC) := #[]
  let mut k := 0
  while k < q.size do
    let p := ps.getD q[k]! []
    out := out.push (orderP p)
    for c in p do
      for d in [(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)] do
        match owner[d]? with
        | some j => if !seen.contains j then seen := seen.insert j (); q := q.push j; par := par.push k
        | none => pure ()
    k := k + 1
  return (out.toList, par)

def checkFence (n A : Nat) (str : String) : Bool := let q := parse str; lowerOK n A q.1 q.2 (build q.1)

end Fences
