import Fences.ComputeTree
import Std.Data.HashMap

/-!
# A fast pass over all pieces (definitions only)

* `gen`: Redelmeier's enumeration of all fixed polyominoes whose first cell (in the order of the rows) is `(0, 0)`;
  a polyomino is accepted if its key is the least one among its eight images.
* `cands`: all options of a piece, except those whose weight `g` is smaller than the largest one by more than `δ`.
* the pass counts equal lists of options (up to a shift of `d`).
-/

namespace Fences.Fast

/-! ### Enumeration -/

/-- number of a cell in the bit mask -/
def bitOf (c : CC) : Nat := c.2.toNat * 64 + (c.1 + 32).toNat

/-- the cell comes after `(0,0)` in the order of the rows, or is `(0,0)` -/
def after (c : CC) : Bool := decide (0 < c.2) || (decide (c.2 = 0) && decide (0 ≤ c.1))

/-- append the free neighbours to the list of untried cells and to the mask -/
def push1 (c : CC) (s : List CC × Nat) : List CC × Nat :=
  if after c && !s.2.testBit (bitOf c) then (c :: s.1, s.2 ||| 1 <<< bitOf c) else s

def pushN (c : CC) (s : List CC × Nat) : List CC × Nat :=
  push1 (c.1 + 1, c.2) (push1 (c.1 - 1, c.2) (push1 (c.1, c.2 + 1) (push1 (c.1, c.2 - 1) s)))

/-- fold over all polyominoes that consist of `cur` and `k` more cells; `un` = untried cells, `B` = mask of all cells seen so far -/
def genF {α : Type} (f : α → List CC → α) : Nat → List CC → Nat → List CC → α → α
  | 0, _, _, cur, a => f a cur
  | k + 1, un, B, cur, a => go k (genF f k) B cur un a
where
  go (k : Nat) (rec : List CC → Nat → List CC → α → α) (B : Nat) (cur : List CC) : List CC → α → α
    | [], a => a
    | c :: rest, a =>
        go k rec B cur rest (match k with
          | 0 => rec [] 0 (c :: cur) a
          | _ + 1 => let s := pushN c (rest, B); rec s.1 s.2 (c :: cur) a)

/-- the states after `k` more cells -/
structure GSt where
  un : List CC
  B : Nat
  cur : List CC
deriving Inhabited

def genS : Nat → GSt → List GSt
  | 0, s => [s]
  | k + 1, s => go s.B s.cur s.un (genS k)
where
  go (B : Nat) (cur : List CC) : List CC → (GSt → List GSt) → List GSt
    | [], _ => []
    | c :: rest, rec => (let s := pushN c (rest, B); rec ⟨s.1, s.2, c :: cur⟩) ++ go B cur rest rec

def start : GSt := ⟨[(0, 0)], 1 <<< bitOf (0, 0), []⟩

/-! ### Keys -/

/-- smallest `x`, largest `x`, largest `y`, sums of the coordinates (start values 0, for sets that contain `(0,0)` in the rows `≥ 0`) -/
structure Stat where
  mx : Int
  Mx : Int
  My : Int
  sx : Int
  sy : Int
deriving Inhabited

def stat : List CC → Int → Int → Int → Int → Int → Stat
  | [], mx, Mx, My, sx, sy => ⟨mx, Mx, My, sx, sy⟩
  | c :: l, mx, Mx, My, sx, sy =>
      stat l (if c.1 < mx then c.1 else mx) (if Mx < c.1 then c.1 else Mx) (if My < c.2 then c.2 else My) (sx + c.1) (sy + c.2)

/-- height, sums of the distances from the left and the lower side, code -/
def le4 (a b : Int × Int × Int) (ka kb : Unit → Nat) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1) &&
    (decide (a.2.2 < b.2.2) || (decide (a.2.2 = b.2.2) && Nat.ble (ka ()) (kb ()))))))

/-- key of the image under the symmetry number `i` (order of `syms`), from the key data `w h sx sy` of `L` -/
def imgKey (n w h sx sy : Int) (sw nx ny : Bool) : Int × Int × Int :=
  let tx := if nx then n * (if sw then h else w) - (if sw then sy else sx) else (if sw then sy else sx)
  let ty := if ny then n * (if sw then w else h) - (if sw then sx else sy) else (if sw then sx else sy)
  (if sw then w else h, tx, ty)

def symC (sw nx ny : Bool) (c : CC) : CC :=
  let q : CC := if sw then (c.2, c.1) else c
  (if nx then -q.1 else q.1, if ny then -q.2 else q.2)

def allSym : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, true, false), (false, false, true), (false, true, true), (true, false, false), (true, true, false), (true, false, true), (true, true, true)]

/-- `L` contains `(0,0)` and lies in the rows `≥ 0`: is its key the least one among the keys of the eight images? -/
def accept (n : Int) (L : List CC) : Bool :=
  let r := stat L 0 0 0 0 0
  let w := r.Mx - r.mx
  let h := r.My
  if w < h then false else
  let sx := r.sx - n * r.mx
  if n * w < 2 * sx then false else
  let sy := r.sy
  if n * h < 2 * sy then false else
  if h < w ∧ 2 * sx < n * w ∧ 2 * sy < n * h then true else
  allSym.all fun g => le4 (h, sx, sy) (imgKey n w h sx sy g.1 g.2.1 g.2.2) (fun _ => normN L) (fun _ => normN (L.map (symC g.1 g.2.1 g.2.2)))

/-! ### The closed boundary walk with prefix sums -/

/-- a dart of a closed walk: doubled midpoint, turning number and `d` from the start of the walk, parity of the start -/
structure WD where
  x : Int
  y : Int
  k : Int
  q : Int
  p : Nat
deriving Inhabited

def det2 (v w : CC) : Int := v.1 * w.2 - v.2 * w.1

/-- `s` = sum of `4 det (start, end)` of the darts before, `k` = turning number; the last component is (total turning number, total sum) -/
def walkD (z : DD) : List DD → Int → Int → List WD × Int × Int
  | [], k, s => ([], k, s)
  | b :: bs, k, s =>
      let e := cdest b
      let c := det2 b.1 e
      let r := walkD z bs (k + turnH b.2 (bs.headD z).2) (s + 4 * c)
      (⟨b.1.1 + e.1, b.1.2 + e.2, k, s + 2 * c, (b.1.1 + b.1.2).natAbs % 2⟩ :: r.1, r.2)

/-- weight table: `w[256 a + c] = g(a, c)` for `a, c < 256` (symmetric) -/
def wAt (w : Array Nat) (dx dy : Int) : Nat := w.getD (dx.natAbs * 256 + dy.natAbs) 0

/-- the two options of a pair of darts, `u` before `v` -/
def pairT (kt st : Int) (u v : WD) : Tup × Tup :=
  let a := (v.x - u.x).natAbs
  let c := (v.y - u.y).natAbs
  let dt := v.x * u.y - v.y * u.x
  let B := (u.p + v.p + 1) % 2
  if c ≤ a then (⟨a, c, 2 + v.k - u.k, B, v.q - u.q + dt⟩, ⟨a, c, 2 + u.k - v.k + kt, B, u.q - v.q + st - dt⟩)
  else (⟨c, a, 2 + v.k - u.k, B, v.q - u.q + dt⟩, ⟨c, a, 2 + u.k - v.k + kt, B, u.q - v.q + st - dt⟩)

/-- running maximum and the pairs that are not far below it -/
structure CSt where
  g : Nat
  l : List (Nat × Tup × Tup)
deriving Inhabited

def loopV (w : Array Nat) (δ : Nat) (kt st : Int) (u : WD) : List WD → CSt → CSt
  | [], s => s
  | v :: vs, s =>
      let g := wAt w (v.x - u.x) (v.y - u.y)
      loopV w δ kt st u vs (if s.g ≤ g + δ then ⟨if s.g < g then g else s.g, (g, pairT kt st u v) :: s.l⟩ else s)

def loopU (w : Array Nat) (δ : Nat) (kt st : Int) : List WD → CSt → CSt
  | [], s => s
  | u :: us, s => loopU w δ kt st us (loopV w δ kt st u us s)

/-- the darts after `cur` up to the first return to `a`; `none` if there is no return within the given number of steps -/
def orbC (L : List CC) (a : DD) : Nat → DD → Option (List DD)
  | 0, _ => none
  | f + 1, cur => if cur = a then some [] else match orbC L a f (nxtL L cur) with
      | none => none
      | some l => some (cur :: l)

/-- closed walks by the general program -/
def slowOrb (L : List CC) : Option (List (List DD)) := let os := allOrbits L; if orbOK L os then some os else none

/-- closed walks along the boundary that contain all boundary darts -/
def orbsF (L : List CC) : Option (List (List DD)) :=
  let a : DD := ((0, 0), 1)
  if memL L (0, 0) && !memL L (-1, 0) then
    match orbC L a (4 * L.length + 1) (nxtL L a) with
    | none => slowOrb L
    | some o => if o.length + 1 = (bdL L).length then some [a :: o] else slowOrb L
  else slowOrb L

def loW (f : WD → Int) : List WD → Int → Int
  | [], m => m
  | u :: l, m => loW f l (if f u < m then f u else m)

/-- bounds for the numbers that occur in the options; the walk lies in a box of side `A` (doubled) -/
def bndW (A : Nat) (r : List WD × Int × Int) : Bool :=
  let lx := loW (·.x) r.1 1000
  let ly := loW (·.y) r.1 1000
  (r.1.all fun u => Nat.ble u.x.natAbs 100 && Nat.ble u.y.natAbs 100 && Nat.ble u.k.natAbs 100 && Nat.ble u.q.natAbs 30000 &&
    decide (lx ≤ u.x) && decide (u.x ≤ lx + A) && decide (ly ≤ u.y) && decide (u.y ≤ ly + A)) &&
  Nat.ble r.2.1.natAbs 100 && Nat.ble r.2.2.natAbs 30000

def tupLt (t u : Tup) : Bool :=
  Nat.blt t.a u.a || (t.a == u.a && (Nat.blt t.c u.c || (t.c == u.c && (decide (t.D < u.D) || (t.D == u.D && Nat.blt t.B u.B)))))

/-- insertion into a sorted list; for equal `(a,c,D,B)` the larger `d` -/
def insT (t : Tup) : List Tup → List Tup
  | [] => [t]
  | u :: l => if t.a = u.a ∧ t.c = u.c ∧ t.D = u.D ∧ t.B = u.B then (if t.d ≤ u.d then u :: l else t :: l)
      else if tupLt t u then t :: u :: l else u :: insT t l

/-- the options of the piece `L` whose weight is at most `δ` below the largest one -/
def candL (w : Array Nat) (A δ : Nat) (L : List CC) : Option (List Tup) :=
  match orbsF L with
  | none => none
  | some os =>
    let ds := os.map fun o => walkD (o.headD ((0, 0), 0)) o 0 0
    if ds.all (bndW A) then
      let s := ds.foldl (fun s r => loopU w δ r.2.1 r.2.2 r.1 s) ⟨0, []⟩
      if δ < s.g then some (s.l.foldl (fun acc e => if s.g ≤ e.1 + δ then insT e.2.1 (insT e.2.2 acc) else acc) []) else none
    else none

/-! ### Counting types -/

deriving instance Hashable for Tup

/-- number of pieces for each list of options (shifted so that the first `d` is 0), sum of the shifts -/
structure TSt where
  m : Std.HashMap (List Tup) Nat
  dd : Int
  ok : Bool

def TSt.add (s : TSt) (L : List Tup) : TSt :=
  let b := (L.headD default).d
  let L' := L.map (·.shift b)
  ⟨s.m.insert L' (s.m.getD L' 0 + 1), s.dd + b, s.ok⟩

/-- the pass over the pieces that arise from the states `T` by adding `k` cells -/
def pass (w : Array Nat) (A δ n k : Nat) (T : List GSt) : TSt :=
  T.foldl (fun a s => genF (fun a L => if accept n L then (match candL w A δ L with
    | none => ⟨a.m, a.dd, false⟩
    | some C => a.add C) else a) k s.un s.B s.cur a) ⟨{}, 0, true⟩

/-- table of the weights `g` -/
def wTab (L : List Cls) : Array Nat := Array.ofFn (n := 65536) fun i => gOf L (max (i.val / 256) (i.val % 256)) (min (i.val / 256) (i.val % 256))

/-- result of a part: list of types with multiplicity -/
abbrev Res := List (List Tup × Nat) × Int

def sameRes (s : TSt) (r : Res) : Bool :=
  s.ok && decide (r.1.map (·.1)).Nodup && decide (s.dd = r.2) && decide (s.m.size = r.1.length) && r.1.all fun e => decide (s.m[e.1]? = some e.2)

/-- part of the pass: the states number `p, ..., q - 1` with `k0` cells -/
def partF (L : List Cls) (A δ n k0 p q : Nat) (r : Res) : Bool :=
  sameRes (pass (wTab L) A δ n (n - k0) (((genS k0 start).take q).drop p)) r

/-! ### Scores of the types -/

def bumpM (m : Nat) (L : List Tup) : List (Nat × List Tup) → List (Nat × List Tup)
  | [] => [(m, L)]
  | (c, M) :: r => if L = M then (c + m, M) :: r else (c, M) :: bumpM m L r

/-- `m` pieces with the options `t0 :: os`: the same as `m` times `Acc.add` -/
def addM (h8 mu : Int) (g : Nat → Nat → Nat) (K : Core) (a : Acc) (t0 : Tup) (os : List Tup) (m : Nat) : Acc :=
  let o0 := mkSc h8 mu g K t0
  let l := os.map (mkSc h8 mu g K)
  let b1 := best1 o0 l
  let b2 := best2 o0 l
  let kept := ((o0 :: l).filter fun o => !(beats K.drop b1 o || beats K.drop b2 o)).map (·.t)
  let base := (kept.headD default).d
  ⟨bumpM m (kept.map (·.shift base)) a.tys, a.dd + m * base,
   List.zipWith (fun s lam => s + m * maxS lam l (lam * o0.g + o0.y)) a.outer K.outer,
   a.gmax + m * maxGS l o0.g⟩

def accT (h8 mu : Int) (g : Nat → Nat → Nat) (K : Core) (T : List (List Tup × Nat)) (a : Acc) : Acc :=
  T.foldl (fun a e => match e.1 with
    | [] => a
    | t0 :: os => addM h8 mu g K a t0 os e.2) a

/-- result of all parts -/
def accOf (B : BigData) (rs : List Res) : Acc :=
  let tab := gTab B.P.L B.A
  let a := accT (8 * B.P.H) B.P.mu (fun a c => tab.getD (idx a c) 0) B.K (rs.flatMap (·.1)) B.init
  let s := (rs.map (·.2)).sum
  ⟨a.tys, a.dd + s, a.outer.map (· + 8 * B.P.H * s), a.gmax⟩

/-- the omitted options are far from the best ones for all `λ` -/
def marginOK (B : BigData) (δ : Nat) : Bool :=
  let y : Int := 16 * B.P.H * (110001 + 302 * B.P.mu.natAbs)
  decide (0 ≤ B.K.lam1) && decide (B.K.lam1 ≤ B.K.lam2) && decide (0 ≤ B.drop) && decide (B.drop + y ≤ B.K.lam1 * (δ + 1)) &&
    B.K.outer.all fun lam => decide (0 ≤ lam) && decide (y ≤ lam * (δ + 1))

def finF (B : BigData) (n δ : Nat) (rs : List Res) (a : Acc) : Bool :=
  (accOf B rs).eqb a && finOK B n a && marginOK B δ && decide (B.A < 256) &&
  decide (((rs.flatMap (·.1)).map (·.2)).sum < 2 ^ B.P.bits) && (rs.flatMap (·.1)).all fun e => decide (e.2 ≠ 0) && !e.1.isEmpty

/-- untrusted: a good order of the types for the core interval number `i`: first the types that change `D` or `B`, last the cheapest exchanges -/
def ordF (B : BigData) (a : Acc) (i : Nat) : List (Nat × List Tup) :=
  match (pairs B.core)[i]? with
  | none => a.tys
  | some e =>
      let lam := e.1 + e.2
      let bud := budOf B.P (a.tys.map fun ty => (ty.1, ty.2.map B.P.so)) a.dd e.1 e.2
      let key := fun ty : Nat × List Tup =>
        let it := mkItem lam bud (ty.1, ty.2.map B.P.so)
        if it.devs.isEmpty then (-2 : Int) else if it.devs.any fun o => o.D ≠ it.b.D || o.B ≠ it.b.B then -1 else
          bud - it.devs.foldl (fun m o => min m (it.b.score lam - o.score lam)) bud
      ((a.tys.map fun ty => (key ty, ty)).mergeSort fun x y => decide (x.1 ≤ y.1)).map (·.2)

/-- core interval number `i`; `tys` = the types of `a` in any order (the order influences only the running time) -/
def coreF (B : BigData) (a : Acc) (tys : List (Nat × List Tup)) (i : Nat) : Bool :=
  tys.isPerm a.tys && match (pairs B.core)[i]? with
    | none => true
    | some e =>
        let t := tys.map fun ty => (ty.1, ty.2.map B.P.so)
        decide (budOf B.P t a.dd e.1 e.2 ≤ B.drop) && (interval B.P B.A B.R B.cert t a.dd e.1 e.2).1

end Fences.Fast
