
/-!
# The programs that Lean evaluates, first part: options, free polyominoes, one-arc bound (definitions only)

Everything is written with structural recursion on lists and arithmetic on `Nat` and `Int`, so that both the compiler and the
kernel can evaluate it.
-/

namespace Fences

/-- cells and darts, as in the other files, but without Mathlib (so that this file can be compiled) -/
abbrev CC := Int × Int
abbrev DD := CC × Fin 4
def cquad (v : CC) (k : Fin 4) : CC :=
  match k with
  | 0 => v
  | 1 => (v.1 - 1, v.2)
  | 2 => (v.1 - 1, v.2 - 1)
  | 3 => (v.1, v.2 - 1)
def cdest (d : DD) : CC :=
  match d.2 with
  | 0 => (d.1.1 + 1, d.1.2)
  | 1 => (d.1.1, d.1.2 + 1)
  | 2 => (d.1.1 - 1, d.1.2)
  | 3 => (d.1.1, d.1.2 - 1)
def cmid (d : DD) : CC := let e := cdest d; (d.1.1 + e.1, d.1.2 + e.2)
def cdet (v w : CC) : Int := v.1 * w.2 - v.2 * w.1

/-- an upper bound for the square root: `v < (isq v + 1)^2` -/
def isqGo (v : Nat) : Nat → Nat → Nat
  | 0, r => r
  | f + 1, r => let s := r + 2 ^ f; isqGo v f (if s * s ≤ v then s else r)
def isq (v : Nat) : Nat := let r := isqGo v (Nat.log2 v / 2 + 1) 0; if v < (r + 1) * (r + 1) then r else v

/-! ### Options of a piece -/

/-- `(a,c)`: doubled class, `D`: rotation, `B`: parity, `d = 8Δ` -/
structure Tup where
  a : Nat
  c : Nat
  D : Int
  B : Nat
  d : Int
deriving Repr, DecidableEq, Inhabited

def memL (L : List CC) (c : CC) : Bool :=
  match L with
  | [] => false
  | e :: L => (e.1 == c.1 && e.2 == c.2) || memL L c

/-- `nxt` for a list of cells -/
def nxtL (L : List CC) (d : DD) : DD :=
  let v := cdest d
  if memL L (cquad v (d.2 + 3)) then (if memL L (cquad v d.2) then (v, d.2 + 1) else (v, d.2)) else (v, d.2 + 3)

/-- the darts `It 1, It 2, ...` up to the first return to `a` -/
def orbL (L : List CC) (a : DD) : Nat → DD → List DD
  | 0, _ => []
  | f + 1, cur => if cur = a then [] else cur :: orbL L a f (nxtL L cur)

def turnH (h h' : Fin 4) : Int := if h' = h then 0 else if h' = h + 1 then 1 else -1

def mkTup (v : CC) (D : Int) (s : Int) (d : Int) : Tup :=
  let x := v.1.natAbs
  let y := v.2.natAbs
  if y ≤ x then ⟨x, y, D, s.natAbs % 2, d⟩ else ⟨y, x, D, s.natAbs % 2, d⟩

/-- all options with incoming edge `a`; the list contains the following darts.
`cur` = current dart, `D`, `r = rel`, `cross` are accumulated. -/
def optsGo (m0 : CC) (s0 : Int) : List DD → DD → Int → CC → Int → List Tup
  | [], _, _, _, _ => []
  | b :: bs, cur, D, r, cross =>
      let w := cmid b
      let v := (w.1 - m0.1, w.2 - m0.2)
      let D' := D + turnH cur.2 b.2
      let e := cdest b
      let r' := (e.1 + e.1 - m0.1, e.2 + e.2 - m0.2)
      mkTup v D' (b.1.1 + b.1.2 - s0) (cross + cdet r v) :: optsGo m0 s0 bs b D' r' (cross + cdet r r')

def optsFrom (a : DD) (bs : List DD) : List Tup :=
  let e := cdest a
  let m := cmid a
  optsGo m (e.1 + e.2) bs a 2 (e.1 + e.1 - m.1, e.2 + e.2 - m.2) 0

/-- options for all incoming edges of the closed list `pre ++ cur` -/
def rots : List DD → List DD → List (List Tup)
  | _, [] => []
  | pre, a :: post => optsFrom a (post ++ pre) :: rots (pre ++ [a]) post

/-- boundary darts of the cells of `L` -/
def bdL (L : List CC) : List DD :=
  L.flatMap fun c => [((c.1, c.2), 1), ((c.1, c.2 + 1), 0), ((c.1 + 1, c.2 + 1), 3), ((c.1 + 1, c.2), 2)].filter fun d => !memL L (cquad d.1 d.2)

/-- split the boundary darts into orbits -/
def orbits (L : List CC) : Nat → List DD → List (List DD)
  | 0, _ => []
  | _, [] => []
  | f + 1, a :: ds =>
      let o := a :: orbL L a (4 * L.length) (nxtL L a)
      o :: orbits L f (ds.filter fun d => !o.contains d)



/-- `l` follows the boundary, and the step after its last dart is `z` -/
def chainL (L : List CC) : List DD → DD → Bool
  | [], _ => true
  | x :: l, z => decide (nxtL L x = l.headD z) && chainL L l z

/-- check of `orbits`: closed walks that contain all boundary darts -/
def orbOK (L : List CC) (os : List (List DD)) : Bool :=
  (os.all fun o => chainL L o (o.headD ((0, 0), 0))) && (bdL L).all fun d => os.any fun o => o.contains d

/-! sorted lists of tuples, for equal `(a,c,D,B)` the largest `d` -/
def Tup.key (t : Tup) : Nat := ((t.a * 64 + t.c) * 64 + (t.D + 32).toNat) * 2 + t.B

def Tup.ins (t : Tup) : List Tup → List Tup
  | [] => [t]
  | u :: l => if t.key < u.key then t :: u :: l else if u.key < t.key then u :: Tup.ins t l
      else if t.a = u.a ∧ t.c = u.c ∧ t.D = u.D ∧ t.B = u.B then (if t.d ≤ u.d then u else t) :: l else u :: t :: l

def null : Tup := ⟨0, 0, 0, 0, 0⟩

def mirror (L : List CC) : List CC := L.map fun c => (c.2, c.1)

def insAll (os : List (List DD)) (acc : List Tup) : List Tup :=
  (os.flatMap fun o => rots [] o).foldl (fun acc o => o.foldl (fun acc t => t.ins acc) acc) acc

def allOrbits (L : List CC) : List (List DD) := orbits L 5 (bdL L)

/-- all options of the free polyomino of `L`, for equal `(a,c,D,B)` the one with the largest `d`; `none` if a check fails -/
def optsFree (L : List CC) : Option (List Tup) :=
  let o1 := allOrbits L
  let o2 := allOrbits (mirror L)
  if orbOK L o1 && orbOK (mirror L) o2 then some (insAll o2 (insAll o1 [null])) else none

/-! ### Free polyominoes -/

/-- polyominoes are stored as numbers: base 1024 digits `32 x + y`, sorted -/
def insN (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insN a l

def minZ (l : List Int) : Int := l.foldl min 1000

/-- normal form of a set of cells: smallest coordinates 0, sorted -/
def normN (L : List CC) : Nat :=
  let mx := minZ (L.map Prod.fst)
  let my := minZ (L.map Prod.snd)
  ((L.map fun c => ((c.1 - mx).toNat * 32 + (c.2 - my).toNat)).foldr insN []).foldl (fun k a => k * 1024 + a) 0

def syms (L : List CC) : List (List CC) :=
  [L, L.map fun c => (-c.1, c.2), L.map fun c => (c.1, -c.2), L.map fun c => (-c.1, -c.2),
   L.map fun c => (c.2, c.1), L.map fun c => (-c.2, c.1), L.map fun c => (c.2, -c.1), L.map fun c => (-c.2, -c.1)]

def canon (L : List CC) : Nat := (syms L).foldl (fun k M => min k (normN M)) (normN L)

def decodeN : Nat → Nat → List CC
  | 0, _ => []
  | m + 1, k => (((k % 1024 / 32 : Nat) : Int), ((k % 32 : Nat) : Int)) :: decodeN m (k / 1024)

/-- insertion into a strictly increasing list -/
def insS (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a < b then a :: b :: l else if a = b then b :: l else b :: insS a l

def nbrs (L : List CC) : List CC :=
  (L.flatMap fun c => [(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)]).filter fun c => !memL L c

def repsN : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | m + 1 => (repsN m).foldl (fun acc k => let L := decodeN m k; (nbrs L).foldl (fun acc c => insS (canon (c :: L)) acc) acc) []

/-! ### Step 2: the one-arc bound -/

def phiC (a c a' c' : Nat) : Nat := max (a * (a' + c')) ((a + c) * a')

/-- a class with its multiplicity -/
structure Cls where
  a : Nat
  c : Nat
  m : Nat
deriving Repr, DecidableEq, Inhabited

def Phi64 (M : List Cls) : Nat := (M.map fun v => v.m * (M.map fun w => w.m * phiC v.a v.c w.a w.c).sum).sum

/-- one threshold: slope `C/A`, `m` parallel vectors `(A,C)` (after cutting), weights, `X`, multiplier -/
structure Th where
  A : Nat
  C : Nat
  m : Nat
  ds : Int
  dt : Int
  X : Int
  lam : Int
deriving Repr, Inhabited

/-- a state of the one-arc program -/
structure PS where
  x : Int
  y : Int
  v : Int
deriving Repr, Inhabited

/-- merge two lists sorted by `(x,y)`; for equal `(x,y)` the smaller `v` is kept -/
def mrgP : List PS → List PS → List PS
  | [] => id
  | a :: as =>
      let f := mrgP as
      let rec go : List PS → List PS
        | [] => a :: as
        | b :: bs =>
            if a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y) then a :: f (b :: bs)
            else if a.x = b.x ∧ a.y = b.y then (if a.v ≤ b.v then a else b) :: f bs
            else b :: go bs
      go

def Th.cost (t : Th) (x y : Int) : Int := t.ds * (4 * x - t.X) ^ 2 + 16 * t.dt * y ^ 2

def iabsMax (l : List PS) (f : PS → Int) : Int := l.foldl (fun k s => max k (f s)) (-1000000000000000000)

/-- the numbers `lo, lo+1, ..., hi` -/
def irange (lo hi : Int) : List Int := (List.range (hi + 1 - lo).toNat).map fun (i : Nat) => lo + (i : Int)

def Th.step (t : Th) (bud : Int) (S : List PS) : List PS :=
  let e : Int := (isq (bud / t.ds).toNat : Nat)
  let xmax := iabsMax S (·.x)
  let xmin := - iabsMax S (- ·.x)
  let p0 := max 0 (((t.X - e) / 4 - xmax) / t.A)
  let p1 := min (t.m : Int) (((t.X + e) / 4 - xmin) / t.A)
  let ps := irange p0 p1
  let qb : Int := if t.C = 0 then 0 else
    ((isq (bud / (16 * t.dt)).toNat : Nat) + max (iabsMax S (·.y)) (iabsMax S (- ·.y))) / t.C
  ps.foldl (fun acc (p : Int) =>
    let qs : List Int := if t.C = 0 then [(0 : Int)] else (irange (-(min p qb)) (min p qb)).filter fun q => (p - q) % 2 = 0
    qs.foldl (fun acc (q : Int) =>
      mrgP acc (S.filterMap fun s =>
        let x : Int := s.x + (t.A : Int) * p
        let y : Int := s.y + (t.C : Int) * q
        let k := t.cost x y
        if k ≤ bud then some ⟨x, y, s.v + k + t.lam * (4 * x - t.X)⟩ else none)) acc) []

/-- `true` if every windowed path has `4 V > bud` -/
def oneArc (bud : Int) (ts : List Th) : Bool :=
  (ts.foldl (fun S t => t.step bud S) [⟨0, 0, 0⟩]).all fun s => decide (bud < 4 * s.v)

/-- insertion of a parallel class into the list of slopes (sorted, slopes < 1); `part` = gcd of the lengths, `len` = total length -/
def insSlope (pa pc h len : Nat) : List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | [] => [(pa, pc, h, len)]
  | (a, c, h', l') :: r =>
      if pa = a ∧ pc = c then (a, c, Nat.gcd h h', len + l') :: r
      else if pc * a < c * pa then (pa, pc, h, len) :: (a, c, h', l') :: r else (a, c, h', l') :: insSlope pa pc h len r

def slopes (M : List Cls) : List (Nat × Nat × Nat × Nat) :=
  M.foldl (fun r v => if v.c < v.a then let h := Nat.gcd v.a v.c; insSlope (v.a / h) (v.c / h) h (h * v.m) r else r) []

def lcmAll (r : List (Nat × Nat × Nat × Nat)) : Nat := r.foldl (fun q s => Nat.lcm q (if s.2.1 = 0 then s.1 * s.2.2.1 else Nat.lcm (s.1 * s.2.2.1) (s.2.1 * s.2.2.1))) 1

def mkTh (Q : Nat) : Int → List (Nat × Nat × Nat × Nat) → List Int → List Th
  | _, [], _ => []
  | X, (a, c, h, l) :: r, lam =>
      let X' := X + a * l
      let s : Int := Q * c / a
      let t : Int := if c = 0 then 0 else Q * a / c
      let (s', t') : Int × Int := match r with
        | [] => (Q, Q)
        | (a', c', _, _) :: _ => (Q * c' / a', Q * a' / c')
      ⟨a * h, c * h, l / h, s' - s, if c = 0 then 0 else t - t', X', lam.headD 0⟩ :: mkTh Q X' r lam.tail

/-- slope of `(a,c)` at most the slope of the threshold -/
def Th.sl (t : Th) (a c : Nat) : Bool := decide (c * t.A ≤ t.C * a)

/-- the data in the thresholds fit to the multiset `M`; `prev` = classes counted before -/
def validTh (M : List Cls) : (Nat → Nat → Bool) → List Th → Bool
  | _, [] => true
  | prev, t :: ts =>
      decide (0 < t.A) && decide (0 < t.ds) && decide (0 ≤ t.dt) && (decide (t.C = 0) || decide (0 < t.dt)) &&
      (M.all fun z => (!(prev z.a z.c) || t.sl z.a z.c) &&
        (!(t.sl z.a z.c && !prev z.a z.c) || (decide (t.A * (z.a / t.A) = z.a) && decide (t.C * (z.a / t.A) = z.c)))) &&
      decide ((M.map fun z => z.m * if t.sl z.a z.c && !prev z.a z.c then z.a / t.A else 0).sum ≤ t.m) &&
      decide (t.X = ((M.map fun z => z.m * if t.sl z.a z.c then z.a else 0).sum : Nat)) &&
      validTh M t.sl ts

/-- the thresholds represent the two kernels on the classes of `M` -/
def pairTh (M : List Cls) (Q : Int) (ts : List Th) : Bool :=
  M.all fun z => M.all fun w =>
    decide (Q * (max (z.a * w.c) (z.c * w.a) : Nat) =
      (z.a * w.a : Nat) * (Q - (ts.map fun t => if t.sl z.a z.c && t.sl w.a w.c then t.ds else 0).sum)) &&
    decide (Q * (min (z.a * w.c) (z.c * w.a) : Nat) =
      (z.c * w.c : Nat) * (Q + (ts.map fun t => if t.sl z.a z.c && t.sl w.a w.c then t.dt else 0).sum))

/-- exclude the multiset `M` with `8 ΣΔ = d` for the target `T` -/
def excl (M : List Cls) (d : Int) (T : Nat) (lam : List Int) : Bool :=
  let r := slopes M
  let Q := lcmAll r
  let e : Int := (Phi64 M : Int) + 8 * d - 64 * T
  let ts := mkTh Q 0 r lam
  decide (e < 0) || (decide (0 < Q) && validTh M (fun _ _ => false) ts && pairTh M Q ts && oneArc (4 * Q * e) ts)

end Fences
