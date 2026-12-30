import Fences.ComputeFast

/-!
# Placements of the pieces for the lower bound (definitions only)

Frame of a piece: the incoming edge is the left side of the cell `(0,0)`, directed upwards; the region lies above. A straight piece (`D = 0`) ends at
the right side of the cell `(W-1, H)`, `H ≥ 0`; a corner piece (`D = 1`) at the upper side of the cell `(W, H-1)`.
`C` = cells of the piece, `E` = cells on the left of the facing edges.
-/

namespace Fences.Lay
open Fences.Fast

/-- profile of a rising piece: protrusions `s` (left of the incoming line, on the side of the region) and `s'` (right of the outgoing line, on the other
side), numbers `f`, `g` of free columns -/
structure Prof where
  s : Nat
  s' : Nat
  f : Nat
  g : Nat
deriving Inhabited, DecidableEq, Hashable, Repr

/-- conditions for a rising piece -/
def okC (W H : Int) (p : Prof) (e : Int) (c : CC) : Bool :=
  (decide (0 ≤ c.1) || (decide (-(p.s : Int) ≤ c.1) && decide (2 ≤ c.2))) &&
  (decide (c.1 < W) || (decide (c.1 < W + p.s') && decide (c.2 < H))) &&
  (decide (c.1 < W - 1 - p.f) || decide (W ≤ c.1) || decide (c.2 ≤ H)) &&
  (decide (c.1 < 0) || decide (p.g < c.1) || decide (0 ≤ c.2)) && decide (-e ≤ c.2) && decide (c.2 ≤ H + e)

def okE (W H : Int) (p : Prof) (e : Int) (c : CC) : Bool :=
  decide (-(p.s : Int) - 1 ≤ c.1) && decide (c.1 < W) && (decide (0 ≤ c.1) || decide (1 ≤ c.2)) &&
  (decide (c.1 < W - p.f) || decide (c.2 ≤ H + 1)) && (decide (c.1 < 0) || decide (p.g < c.1) || decide (0 ≤ c.2)) && decide (-e ≤ c.2) && decide (c.2 ≤ H + e)

/-- additional conditions for a flat piece: the mirror images hold with the profile `(0,0,0,0)` -/
def okC0 (W : Int) (c : CC) : Bool := decide (0 ≤ c.1) && decide (c.1 < W) && (decide (0 < c.1 && c.1 < W - 1) || decide (c.2 = 0))
def okE0 (W : Int) (c : CC) : Bool := decide (0 ≤ c.1) && decide (c.1 < W) && (decide (0 < c.1 && c.1 < W - 1) || decide (1 ≤ c.2))

/-- conditions for a corner piece in a box of side `e` -/
def okCc (W H e : Int) (c : CC) : Bool :=
  decide (0 ≤ c.1) && (decide (0 < c.1) || decide (0 ≤ c.2)) && decide (c.2 < H) && (decide (c.2 < H - 1) || decide (c.1 ≤ W)) && decide (c.1 ≤ e) && decide (H - e ≤ c.2)
def okEc (W H e : Int) (c : CC) : Bool :=
  decide (-1 ≤ c.1) && (decide (0 ≤ c.1) || decide (1 ≤ c.2)) && (decide (c.1 ≠ 0) || decide (0 ≤ c.2)) && decide (c.2 ≤ H) &&
  (decide (c.2 < H) || decide (c.1 < W)) && (decide (c.2 ≠ H - 1) || decide (c.1 ≤ W)) && decide (c.1 ≤ e) && decide (H - e ≤ c.2)

/-- rotation by 90 degrees, `r` times -/
def lin : Fin 4 → CC → CC
  | 0, c => c
  | 1, c => (-c.2, c.1)
  | 2, c => (-c.1, -c.2)
  | 3, c => (c.2, -c.1)

def rcL (d : DD) : CC := cquad d.1 (d.2 + 3)
def lcL (d : DD) : CC := cquad d.1 d.2

def capF (p : Int → Bool) : Nat → Int → Int → Nat → Nat
  | 0, _, _, k => k
  | f + 1, x, dx, k => if p x then capF p f (x + dx) dx (k + 1) else k

/-- untrusted: a profile for the cells `C` -/
def profOf (W H : Int) (C : List CC) : Option Prof :=
  let s := C.foldl (fun m c => if c.1 < 0 ∧ m < -c.1 then -c.1 else m) 0
  let s' := C.foldl (fun m c => if W ≤ c.1 ∧ m < c.1 - W + 1 then c.1 - W + 1 else m) 0
  let f := capF (fun x => C.all fun c => decide (c.1 ≠ x) || decide (c.2 ≤ H)) (Nat.min 10 W.toNat) (W - 1) (-1) 0
  let g := capF (fun x => C.all fun c => decide (c.1 ≠ x) || decide (0 ≤ c.2)) (Nat.min 10 W.toNat) 0 1 0
  if f = 0 ∨ g = 0 then none else some ⟨s.toNat, s'.toNat, f - 1, g - 1⟩

/-- bound for the rows above and below the attachment rows -/
def extE (n W H : Nat) : Int := (n : Int) - W - H + 2

/-- class of a placement: straight piece or corner -/
inductive Cl where
  | st (W H : Nat) (p : Prof)
  | co (W H : Nat)
deriving DecidableEq, Hashable, Repr, Inhabited

/-- the checked conditions for a class -/
def fits (n : Nat) : Cl → List CC → List CC → Bool
  | .st W H p, C, E => decide (2 ≤ W) && (C.all (okC W H p (extE n W H))) && (E.all (okE W H p (extE n W H))) &&
      (decide (H ≠ 0) || (decide (p.s = 0 ∧ p.s' = 0) && C.all (okC0 W) && E.all (okE0 W)))
  | .co W H, C, E => C.all (okCc W H (2 * n)) && E.all (okEc W H (2 * n))

/-- placement of the piece `L` with incoming dart `a`, outgoing dart `b` and the darts `fc` between them -/
def placeP (n : Nat) (L : List CC) (a b : DD) (fc : List DD) : Option Cl :=
  if fc.isEmpty || fc.contains a || b == a then none else
  let o := rcL a
  let r : Fin 4 := 1 - a.2
  let φ := fun c : CC => lin r (c.1 - o.1, c.2 - o.2)
  let q := φ (rcL b)
  if b.2 = a.2 + 2 then
    let W := q.1 + 1
    if W < 2 then none else
    let ψ := fun c : CC => if 0 ≤ q.2 then φ c else let z := φ c; (W - 1 - z.1, z.2 - q.2)
    let C := L.map ψ
    match profOf W q.2.natAbs C with
    | none => none
    | some p => let k := Cl.st W.toNat q.2.natAbs p
                if fits n k C (fc.map fun d => ψ (lcL d)) then some k else none
  else if b.2 = a.2 + 3 then
    if q.1 < 0 ∨ q.2 < 0 then none else
    let k := Cl.co q.1.toNat (q.2 + 1).toNat
    if fits n k (L.map φ) (fc.map fun d => φ (lcL d)) then some k else none
  else none

/-- untrusted: prefer small protrusions and many free columns (order of `profile.h`) -/
def Cl.better : Cl → Cl → Bool
  | .st _ _ p, .st _ _ q =>
      let kp := (p.s + p.s', 100 - Nat.min p.f p.g, 100 - (p.f + p.g), p.s, p.f)
      let kq := (q.s + q.s', 100 - Nat.min q.f q.g, 100 - (q.f + q.g), q.s, q.f)
      decide (kp.1 < kq.1) || (kp.1 == kq.1 && (decide (kp.2.1 < kq.2.1) || (kp.2.1 == kq.2.1 && (decide (kp.2.2.1 < kq.2.2.1) || (kp.2.2.1 == kq.2.2.1 &&
        (decide (kp.2.2.2.1 < kq.2.2.2.1) || (kp.2.2.2.1 == kq.2.2.2.1 && decide (kp.2.2.2.2 < kq.2.2.2.2))))))))
  | _, _ => false

/-- a possible use of a piece: class and `d` -/
abbrev Use := Cl × Int

def addUse (t : Tup) (k : Cl) : List (Tup × Option Cl) → List (Tup × Option Cl)
  | [] => []
  | (u, c) :: l => if u = t then (u, match c with | none => some k | some k' => if k.better k' then some k else some k') :: l else (u, c) :: addUse t k l

/-- all pairs of darts of the walk `o` whose weight is large enough -/
def usesV (n : Nat) (L : List CC) (w : Array Nat) (thr : Nat) (kt st : Int) (pre : List DD) (a : DD) (u : WD) : List DD → List DD → List WD → List (Tup × Option Cl) → List (Tup × Option Cl)
  | mid, b :: bs, v :: vs, acc =>
      let acc := if thr ≤ wAt w (v.x - u.x) (v.y - u.y) then
          let tt := pairT kt st u v
          let acc := if tt.1.D = 0 ∨ tt.1.D = 1 then match placeP n L a b mid.reverse with | none => acc | some k => addUse tt.1 k acc else acc
          if tt.2.D = 0 ∨ tt.2.D = 1 then match placeP n L b a (bs ++ pre) with | none => acc | some k => addUse tt.2 k acc else acc
        else acc
      usesV n L w thr kt st pre a u (b :: mid) bs vs acc
  | _, _, _, acc => acc

def usesU (n : Nat) (L : List CC) (w : Array Nat) (thr : Nat) (kt st : Int) : List DD → List DD → List WD → List (Tup × Option Cl) → List (Tup × Option Cl)
  | pre, a :: bs, u :: us, acc => usesU n L w thr kt st (pre ++ [a]) bs us (usesV n L w thr kt st pre a u [] bs us acc)
  | _, _, _, acc => acc

/-- uses on the closed walk `o` -/
def usesO (n : Nat) (w : Array Nat) (thr : Nat) (L : List CC) (acc : List (Tup × Option Cl)) (o : List DD) : List (Tup × Option Cl) :=
  let z := o.headD ((0, 0), 0)
  if memL L (rcL z) && !memL L (lcL z) then
    let r := walkD z o 0 0
    usesU n L w thr r.2.1 r.2.2 [] o r.1 acc
  else acc

/-- uses of the piece with the options `C` (from `candL`) -/
def usesP (n : Nat) (w : Array Nat) (δ : Nat) (L : List CC) (C : List Tup) : List (Tup × Option Cl) :=
  match orbsF L with
  | some os => os.foldl (usesO n w (C.foldl (fun m t => Nat.max m (wAt w t.a t.c)) 0 - δ) L) (C.map fun t => (t, none))
  | none => C.map fun t => (t, none)

/-! ### Counting the uses -/

abbrev Grp := List (Tup × Option Cl)

/-- number of pieces for each group (`d` relative to the first option), sum of the first `d` -/
structure LSt where
  m : Std.HashMap Grp Nat
  dd : Int
  ok : Bool

def shiftG (b : Int) (g : Grp) : Grp := g.map fun e => (e.1.shift b, e.2)

def LSt.add (s : LSt) (g : Grp) : LSt :=
  let b := (g.headD default).1.d
  let g' := shiftG b g
  ⟨s.m.insert g' (s.m.getD g' 0 + 1), s.dd + b, s.ok⟩

def passL (w : Array Nat) (A δ n k : Nat) (T : List GSt) : LSt :=
  T.foldl (fun a s => genF (fun a L => if accept n L then (match candL w A δ L with
    | none => ⟨a.m, a.dd, false⟩
    | some C => a.add (usesP n w δ L C)) else a) k s.un s.B s.cur a) ⟨{}, 0, true⟩

/-! ### The arrangement

Four runs `k = 0, 1, 2, 3`; run `k` is described in the frame rotated by `k * 90` degrees; it ends with a corner piece. -/

/-- a straight piece of a run: `t = 1` rising or flat (`H = 0`), `t = -1` falling (mirror image of the class) -/
structure Sl where
  up : Bool
  W : Nat
  H : Nat
  p : Prof
deriving DecidableEq, Repr, Inhabited

/-- `m` times the pieces `st` -/
structure Blk where
  st : List Sl
  m : Nat
deriving Repr, Inhabited

structure RunL where
  bl : List Blk
  cW : Nat
  cH : Nat
deriving Repr, Inhabited

def Sl.cl (s : Sl) : Cl := .st s.W s.H s.p
/-- vertical step -/
def Sl.dy (s : Sl) : Int := if s.up then s.H else -(s.H : Int)
/-- 0 falling, 1 flat, 2 rising -/
def Sl.ty (s : Sl) : Nat := if s.H = 0 then 1 else if s.up then 2 else 0

/-- consecutive pieces of a run -/
def compat (a b : Sl) : Bool :=
  match a.ty, b.ty with
  | 2, 2 => Nat.ble b.p.s a.p.f && Nat.ble a.p.s' b.p.g
  | 0, 0 => Nat.ble a.p.s b.p.f && Nat.ble b.p.s' a.p.g
  | 0, 1 => a.p.s == 0
  | 1, 1 => true
  | 1, 2 => b.p.s == 0
  | _, _ => false

def chainB (f : Sl → Sl → Bool) : List Sl → Bool
  | a :: b :: l => f a b && chainB f (b :: l)
  | _ => true

/-- all consecutive pairs within a repeated block -/
def Blk.ok (S : Nat) (b : Blk) : Bool :=
  decide (0 < b.m) && !b.st.isEmpty && chainB compat b.st && (decide (b.m = 1) || compat (b.st.getLastD default) (b.st.headD default)) &&
  ((b.st.all fun s => decide (0 ≤ s.dy)) || b.st.all fun s => decide (s.dy ≤ 0)) &&
  b.st.all fun s => Nat.ble (S + 2) s.W && Nat.ble s.p.s S && Nat.ble s.p.s' S && (decide (s.H ≠ 0) || (s.p.s == 0 && s.p.s' == 0))

def linkB : List Blk → Bool
  | a :: b :: l => compat (a.st.getLastD default) (b.st.headD default) && linkB (b :: l)
  | _ => true

def firstOK (s : Sl) : Bool := decide (s.ty = 1) || (decide (s.ty = 0) && s.p.s' == 0)
def lastOK (s : Sl) : Bool := decide (s.ty = 1) || (decide (s.ty = 2) && s.p.s' == 0)

def RunL.ok (S : Nat) (r : RunL) : Bool :=
  (r.bl.all (Blk.ok S)) && linkB r.bl && !r.bl.isEmpty && firstOK ((r.bl.headD default).st.headD default) && lastOK ((r.bl.getLastD default).st.getLastD default)

/-! ### Positions, boxes and area -/

structure Rect where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
deriving Repr, Inhabited

/-- image under the map of the cells `(x, y) ↦ (-y-1, x)` -/
def Rect.rot (r : Rect) : Rect := ⟨-r.y1 - 1, -r.y0 - 1, r.x0, r.x1⟩
def Rect.rotN (r : Rect) : Nat → Rect
  | 0 => r
  | k + 1 => (r.rotN k).rot

def Rect.sep (a b : Rect) : Bool := decide (a.x1 < b.x0) || decide (b.x1 < a.x0) || decide (a.y1 < b.y0) || decide (b.y1 < a.y0)

/-- rotation of a vertex -/
def rvc (v : CC) : CC := (-v.2, v.1)
def rvN (v : CC) : Nat → CC
  | 0 => v
  | k + 1 => rvc (rvN v k)

/-- one period of a block, from the vertex `v` of the frame: end vertex and largest extent -/
def perV (v : CC) (st : List Sl) : CC := st.foldl (fun v s => (v.1 + s.W, v.2 + s.dy)) v
def perE (n : Nat) (st : List Sl) : Int := st.foldl (fun e s => max e (extE n s.W s.H)) 0

/-- sum of `det (mid a_i) (mid a_{i+1})` over one period, `v` = vertex in the frame (the determinant does not change by rotation) -/
def perA (v : CC) : List Sl → Int
  | [] => 0
  | s :: st => let v' : CC := (v.1 + s.W, v.2 + s.dy); det2 (2 * v.1, 2 * v.2 + 1) (2 * v'.1, 2 * v'.2 + 1) + perA v' st

/-- result of the walk through the blocks of a run, in the frame: end vertex, area, boxes -/
def runW (n S : Nat) : List Blk → CC → Int → List Rect → CC × Int × List Rect
  | [], v, a, R => (v, a, R)
  | b :: bl, v, a, R =>
      let d := perV (0, 0) b.st
      let v' : CC := (v.1 + (b.m : Int) * d.1, v.2 + (b.m : Int) * d.2)
      let e := perE n b.st
      runW n S bl v' (a + (b.m : Int) * perA v b.st) (⟨v.1 - S - 1, v'.1 + S, min v.2 v'.2 - e, max v.2 v'.2 + e⟩ :: R)

/-- all runs: `k` = number of the run, `v` = vertex in the frame of the run; boxes of the runs and of the corners (global) -/
def allW (n S : Nat) : List RunL → Nat → CC → Int → List (List Rect × Rect) → CC × Int × List (List Rect × Rect)
  | [], _, v, a, R => (v, a, R)
  | r :: rs, k, v, a, R =>
      let q := runW n S r.bl v a []
      let u := q.1
      let c : Rect := ⟨u.1 - 1, u.1 + 2 * n, u.2 + r.cH - 2 * n, u.2 + r.cH⟩
      -- vertex of the next run in this frame and in its own frame
      let z : CC := (u.1 + r.cW + 1, u.2 + r.cH)
      let a' := q.2.1 + det2 (2 * u.1, 2 * u.2 + 1) (2 * z.1 - 1, 2 * z.2)
      allW n S rs (k + 1) (z.2, -z.1) a' ((q.2.2.map (·.rotN k), c.rotN k) :: R)

def sepAll (a b : List Rect) : Bool := a.all fun x => b.all fun y => x.sep y

/-- boxes of different runs do not meet (`R` = runs 3, 2, 1, 0); a corner piece and the next run are treated by the rules of the run -/
def farOK : List (List Rect × Rect) → Bool
  | [d, c, b, a] =>
      sepAll a.1 b.1 && sepAll a.1 c.1 && sepAll a.1 d.1 && sepAll b.1 c.1 && sepAll b.1 d.1 && sepAll c.1 d.1 &&
      sepAll [a.2] c.1 && sepAll [a.2] d.1 && sepAll [b.2] d.1 && sepAll [b.2] a.1 && sepAll [c.2] a.1 && sepAll [c.2] b.1 && sepAll [d.2] b.1 && sepAll [d.2] c.1 &&
      a.2.sep c.2 && b.2.sep d.2
  | _ => false

/-- the geometric conditions; `d8` = sum of all `d` -/
def layOK (n S A : Nat) (d8 : Int) (rs : List RunL) : Bool :=
  let q := allW n S rs 0 (0, 0) 0 []
  decide (rs.length = 4) && rs.all (RunL.ok S) && decide (rvN q.1 4 = (0, 0)) && decide (q.2.1 + d8 = 8 * A) && farOK q.2.2

/-! ### Supply and demand -/

/-- number of pieces of each class in the arrangement -/
def demand (rs : List RunL) : List (Cl × Nat) :=
  rs.flatMap fun r => (Cl.co r.cW r.cH, 1) :: r.bl.flatMap fun b => b.st.map fun s => (s.cl, b.m)

/-- a group with the number of pieces for each use -/
abbrev Alloc := Grp × List Nat

/-- pieces of each class, and the sum of `d` -/
def supply (al : List Alloc) : List (Cl × Nat) := al.flatMap fun g => (g.1.zip g.2).filterMap fun e => match e.1.2 with | some c => some (c, e.2) | none => none
def supplyD (al : List Alloc) : Int := (al.map fun g => ((g.1.zip g.2).map fun e => e.1.1.d * (e.2 : Int)).sum).sum

def allocOK (g : Alloc) (cnt : Nat) : Bool :=
  decide (g.2.length = g.1.length) && decide (g.2.sum = cnt) && (g.1.zip g.2).all fun e => e.1.2.isSome || decide (e.2 = 0)

def cntC (l : List (Cl × Nat)) : Std.HashMap Cl Nat := l.foldl (fun m e => m.insert e.1 (m.getD e.1 0 + e.2)) {}

def sameCounts (a b : List (Cl × Nat)) : Bool :=
  let x := cntC a; let y := cntC b
  (a.all fun e => decide (x.getD e.1 0 = y.getD e.1 0)) && b.all fun e => decide (x.getD e.1 0 = y.getD e.1 0)

/-! ### The complete check -/

/-- result of a part of the pass with placements -/
abbrev LRes := List (Grp × Nat) × Int

def sameL (s : LSt) (r : LRes) : Bool :=
  s.ok && decide (r.1.map (·.1)).Nodup && decide (s.dd = r.2) && decide (s.m.size = r.1.length) && r.1.all fun e => decide (s.m[e.1]? = some e.2)

/-- part of the pass: the states number `p, ..., q - 1` with `k0` cells; `Lr` = weights (any) -/
def partL (Lr : List Cls) (A δ n k0 p q : Nat) (r : LRes) : Bool :=
  sameL (passL (wTab Lr) A δ n (n - k0) (((genS k0 start).take q).drop p)) r

def mergeG (T : List (Grp × Nat)) : Std.HashMap Grp Nat := T.foldl (fun m e => m.insert e.1 (m.getD e.1 0 + e.2)) {}

/-- `al` distributes all pieces of the parts `res` to their uses; supply = demand; the arrangement is geometrically correct and has the area `A` -/
def finL (n S A : Nat) (res : List LRes) (al : List Alloc) (rs : List RunL) : Bool :=
  let m := mergeG (res.flatMap (·.1))
  decide (al.map (·.1)).Nodup && decide (m.size = al.length) &&
  (al.all fun g => (match m[g.1]? with | none => false | some c => allocOK g c)) &&
  sameCounts (supply al) (demand rs) && layOK n S A (supplyD al + (res.map (·.2)).sum) rs

/-! ### Reading the data files (nothing here has to be trusted) -/

structure PS2 where
  ls : List (List Int)
  cur : List Int
  v : Nat
  neg : Bool
  has : Bool

def PS2.tok (s : PS2) : List Int := if s.has then (if s.neg then -(s.v : Int) else s.v) :: s.cur else s.cur

/-- lines of integers -/
def readInts (t : String) : List (List Int) :=
  let r := t.foldl (fun (s : PS2) c =>
    if c.isDigit then ⟨s.ls, s.cur, s.v * 10 + (c.toNat - 48), s.neg, true⟩
    else if c = '-' then ⟨s.ls, s.cur, 0, true, false⟩
    else if c = '\n' then ⟨s.tok.reverse :: s.ls, [], 0, false, false⟩
    else ⟨s.ls, s.tok, 0, false, false⟩) ⟨[], [], 0, false, false⟩
  r.ls.reverse

def rdProf (k : Int) : Prof := let k := k.toNat; ⟨k / 1000, k / 100 % 10, k / 10 % 10, k % 10⟩

/-- `m` options: `a c D B d tag W H code` (tag 0: no placement, 1: straight, 2: corner) -/
def rdGrp : Nat → List Int → Grp × List Int
  | m + 1, a :: c :: D :: B :: d :: tag :: W :: H :: code :: l =>
      let r := rdGrp m l
      ((⟨a.toNat, c.toNat, D, B.toNat, d⟩, if tag = 0 then none else if tag = 1 then some (.st W.toNat H.toNat (rdProf code)) else some (.co W.toNat H.toNat)) :: r.1, r.2)
  | _, l => ([], l)

/-- first line: sum of the shifts; then `count m options` -/
def rdRes (t : String) : LRes :=
  match readInts t with
  | [dd] :: ls => (ls.filterMap fun l => match l with | cnt :: m :: l => some ((rdGrp m.toNat l).1, cnt.toNat) | _ => none, dd)
  | _ => ([], 0)

/-- lines `m options counts` -/
def rdAl (t : String) : List Alloc :=
  (readInts t).filterMap fun l => match l with | m :: l => let r := rdGrp m.toNat l; some (r.1, r.2.map Int.toNat) | _ => none

def rdSl : List Int → List Sl
  | up :: W :: H :: code :: l => ⟨up = 1, W.toNat, H.toNat, rdProf code⟩ :: rdSl l
  | _ => []

/-- lines `m (up W H code)*` for the blocks and `-1 W H` for a corner piece -/
def rdRuns (t : String) : List RunL :=
  ((readInts t).foldl (fun (s : List Blk × List RunL) l => match l with
    | [-1, W, H] => ([], ⟨s.1.reverse, W.toNat, H.toNat⟩ :: s.2)
    | m :: l => (⟨rdSl l, m.toNat⟩ :: s.1, s.2)
    | [] => s) ([], [])).2.reverse

end Fences.Lay
