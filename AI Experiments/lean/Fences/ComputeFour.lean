import Fences.ComputeOne
import Std.Data.HashMap

/-!
# The exact search over four arcs (definitions only; the proof is in `FourArc.lean`)

Dynamic program over the slopes. A state consists of the four pairs `(x, |y|)` of the arcs (as a sorted list: the order of the
arcs and the signs of `y` are forgotten) and the least partial loss.
-/

namespace Fences.Four

abbrev Key := Int × Int

/-- a threshold with the number of parts, a modulus `G` and the bound `R` for the sum of the residues mod `G` -/
structure Th4 where
  t : Th
  m : Nat
  G : Nat
  R : Nat
deriving Inhabited

/-- number of parts of the class `z` counted first by `t` -/
def newPart (prev : Nat → Nat → Bool) (t : Th) (z : Cls) : Nat := if t.sl z.a z.c && !prev z.a z.c then z.a / t.A else 0

/-- the modulus (any number is correct): gcd of the lengths that occur often -/
def modG (M : List Cls) (prev : Nat → Nat → Bool) (t : Th) : Nat :=
  let g := M.foldl (fun g z => if 12 ≤ z.m then Nat.gcd g (newPart prev t z) else g) 0
  if g = 0 then 1 else g

def mkTh4 (M : List Cls) : (Nat → Nat → Bool) → List Th → List Th4
  | _, [] => []
  | prev, t :: ts =>
      let G := modG M prev t
      ⟨t, (M.map fun z => z.m * newPart prev t z).sum, G, (M.map fun z => z.m * (newPart prev t z % G)).sum⟩ :: mkTh4 M t.sl ts

/-! ### The cost-to-go of one arc -/

def omin : Option Int → Option Int → Option Int
  | none, b => b
  | some a, none => some a
  | some a, some b => some (if a ≤ b then a else b)

/-- smallest value of `f (x, |y|), f (x, |y + dy|), ...` (`n` values) and `acc` -/
def loopQ (f : Key → Option Int) (x dy : Int) : Nat → Int → Option Int → Option Int
  | 0, _, acc => acc
  | n + 1, y, acc => loopQ f x dy n (y + dy) (omin acc (f (x, (y.natAbs : Int))))

/-- range of `p` for the steps from `k` -/
def Th4.p0 (u : Th4) (e : Int) (k : Key) : Int := max 0 (-((k.1 + (e - u.t.X) / 4) / u.t.A))
def Th4.p1 (u : Th4) (e : Int) (k : Key) : Int := min (u.m : Int) (((u.t.X + e) / 4 - k.1) / u.t.A)

/-- first `q` and number of values of `q` (steps of 2) for `p` parts; `ey` = bound for `|y|` -/
def Th4.q0 (u : Th4) (ey : Int) (k : Key) (p : Int) : Int :=
  if u.t.C = 0 then p else let lo := max (-p) (-((ey + k.2) / u.t.C)); lo + (lo - p) % 2
def Th4.qn (u : Th4) (ey : Int) (k : Key) (p : Int) : Nat :=
  if u.t.C = 0 then 1 else ((min p ((ey - k.2) / u.t.C) - u.q0 ey k p) / 2 + 1).toNat

def Th4.ex (u : Th4) (bud : Int) : Int := (isq (bud / u.t.ds).toNat : Nat)
def Th4.ey (u : Th4) (bud : Int) : Int := (isq (bud / (16 * u.t.dt)).toNat : Nat)

def loopP (u : Th4) (f : Key → Option Int) (ey : Int) (k : Key) : Nat → Int → Option Int → Option Int
  | 0, _, acc => acc
  | n + 1, p, acc => loopP u f ey k n (p + 1) (loopQ f (k.1 + u.t.A * p) (2 * u.t.C) (u.qn ey k p) (k.2 + u.t.C * u.q0 ey k p) acc)

/-- the smallest value of `f` after one step from `k` -/
def Th4.best (u : Th4) (bud : Int) (f : Key → Option Int) (k : Key) : Option Int :=
  let e := u.ex bud
  let a := u.p0 e k
  loopP u f (u.ey bud) k (u.p1 e k + 1 - a).toNat a none

/-- cost of being in `k` after the class of `u`, if the rest costs `v` -/
def Th4.tot (u : Th4) (bud : Int) (k : Key) (v : Option Int) : Option Int :=
  let w := u.t.cost k.1 k.2
  if w ≤ bud then (match v with | none => none | some v => some (w + u.t.lam * (4 * k.1 - u.t.X) + v)) else none

/-- specification: least cost (with multipliers) of all classes, starting in `k` -/
def valS (bud : Int) : List Th4 → Key → Option Int
  | [], _ => some 0
  | u :: us, k => u.best bud (fun k' => u.tot bud k' (valS bud us k')) k

/-- specification: the cost of the state `k` after the first class, and of all following classes -/
def totS (bud : Int) (u : Th4) (us : List Th4) (k : Key) : Option Int := u.tot bud k (valS bud us k)

abbrev Tab := Std.HashMap Key (Option Int)

/-- table with fallback to the specification -/
def look (bud : Int) (u : Th4) (us : List Th4) (tab : Tab) (k : Key) : Option Int :=
  match tab[k]? with
  | some e => e
  | none => totS bud u us k

/-- `valS` computed with the first table -/
def valT (bud : Int) : List Th4 → List Tab → Key → Option Int
  | u :: us, tab :: _, k => u.best bud (look bud u us tab) k
  | us, _, k => valS bud us k

/-- the tables for the lists of pairs `kss` (any lists are correct) -/
def mkTabs (bud : Int) : List Th4 → List (List Key) → List Tab
  | u :: us, ks :: kss =>
      let r := mkTabs bud us kss
      ks.foldl (fun m k => m.insert k (u.tot bud k (if u.t.cost k.1 k.2 ≤ bud then valT bud us r k else none))) {} :: r
  | _, _ => []

/-! Untrusted: the pairs that can occur, as points of a lattice `{(g i, h i + g' j)}` in the window. -/

def redLat : Nat → (Int × Int) → (Int × Int) → Int → (Int × Int) × Int
  | 0, a, _, g => (a, g)
  | n + 1, a, b, g => if b.1 = 0 then (a, (Int.gcd g b.2 : Nat)) else redLat n b (a.1 - a.1 / b.1 * b.1, a.2 - a.1 / b.1 * b.2) g

def keysOf (bud : Int) (u : Th4) (L : (Int × Int) × Int) : List Key :=
  let e := u.ex bud
  let ey := if u.t.C = 0 then 0 else u.ey bud
  let g := L.1.1
  (irange (max 0 (((u.t.X - e) / 4 - 1) / g)) (((u.t.X + e) / 4 + 1) / g)).flatMap fun i =>
    let x := g * i
    if L.2 = 0 then [(x, 0)] else
    let y0 := (L.1.2 * i) % L.2
    let one := (irange 0 (ey / L.2 + 1)).map fun j => (x, y0 + L.2 * j)
    if y0 = 0 ∨ 2 * y0 = L.2 then one else one ++ (irange 1 (ey / L.2 + 1)).map fun j => (x, L.2 * j - y0)

def keysAll (bud : Int) : (Int × Int) × Int → List Th4 → List (List Key)
  | _, [] => []
  | L, u :: us =>
      let L1 := redLat 100 L.1 ((u.t.A : Int), (u.t.C : Int)) L.2
      let L2 := redLat 100 L1.1 ((u.t.A : Int), -(u.t.C : Int)) L1.2
      keysOf bud u L2 :: keysAll bud L2 us

/-- one arc makes a step: `p` parts, new pair `k`, cost `w`, `r` = sum of the residues of the two directions,
`red` = lower bound for everything that this arc still costs (with multipliers) -/
structure Opt where
  p : Int
  k : Key
  w : Int
  r : Int
  red : Int
deriving Inhabited

/-- the steps from `k`; `f` = lower bound for the cost of the new state and the rest -/
def Th4.opts (u : Th4) (bud : Int) (f : Key → Option Int) (k : Key) : List Opt :=
  let e := u.ex bud
  let ey := u.ey bud
  (irange (u.p0 e k) (u.p1 e k)).flatMap fun p =>
    (List.range (u.qn ey k p)).filterMap fun (i : Nat) =>
      let q := u.q0 ey k p + 2 * (i : Int)
      let k' : Key := (k.1 + u.t.A * p, ((k.2 + u.t.C * q).natAbs : Int))
      match f k' with
      | none => none
      | some v => some ⟨p, k', u.t.cost k'.1 k'.2, (p + q) / 2 % u.G + (p - q) / 2 % u.G, v⟩

/-- options sorted by `red`, with the smallest `red` -/
structure Ent where
  os : List Opt
  mn : Int
deriving Inhabited

def mkEnt (os : List Opt) : Ent :=
  let os := os.mergeSort fun a b => decide (a.red ≤ b.red)
  ⟨os, match os with | [] => 0 | o :: l => l.foldl (fun m z => min m z.red) o.red⟩

/-! ### The search -/

def Key.le (a b : Key) : Bool := decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 ≤ b.2))

def insK (a : Key) : List Key → List Key
  | [] => [a]
  | b :: l => if Key.le a b then a :: b :: l else b :: insK a l

abbrev SMap := Std.HashMap (List Key) Int

def SMap.add (m : SMap) (k : List Key) (v : Int) : SMap :=
  match m[k]? with
  | some v' => if v' ≤ v then m else m.insert k v
  | none => m.insert k v

/-- fold over a list sorted by `red`, up to the bound `r` -/
def foldW (r : Int) (g : SMap → Opt → SMap) : List Opt → SMap → SMap
  | [], acc => acc
  | z :: l, acc => if z.red ≤ r then foldW r g l (g acc z) else acc

/-- choose one option for each arc; `need` parts, residues `res` and costs `rem` are left, `ks` and `v`: new state -/
def ext : List Ent → Int → Int → Int → List Key → Int → SMap → SMap
  | [], need, res, rem, ks, v, acc => if need = 0 ∧ 0 ≤ res ∧ 0 ≤ rem then acc.add ks v else acc
  | e :: es, need, res, rem, ks, v, acc =>
      let rem' := rem - (es.map (·.mn)).sum
      let last := es.isEmpty
      foldW rem' (fun acc z => if z.p ≤ need ∧ (last = false ∨ z.p = need) ∧ z.r ≤ res then ext es (need - z.p) (res - z.r) (rem - z.red) (insK z.k ks) (v + z.w) acc else acc) e.os acc

/-- the options of all pairs that occur in `S` -/
def entTab (f : Key → Ent) (S : List (List Key × Int)) : Std.HashMap Key Ent :=
  S.foldl (fun m s => s.1.foldl (fun m k => if m.contains k then m else m.insert k (f k)) m) {}

def lookE (f : Key → Ent) (tab : Std.HashMap Key Ent) (k : Key) : Ent :=
  match tab[k]? with
  | some e => e
  | none => f k

def step4 (bud : Int) (u : Th4) (f : Key → Option Int) (S : List (List Key × Int)) : List (List Key × Int) :=
  let g := fun k => mkEnt (u.opts bud f k)
  let tab := entTab g S
  (S.foldl (fun acc s =>
    let es := s.1.map (lookE g tab)
    ext es u.m u.R (bud - s.2) [] s.2 acc) ({} : SMap)).toList

def run4 (bud : Int) : List Th4 → List Tab → List (List Key × Int) → List (List Key × Int)
  | [], _, S => S
  | u :: us, tabs, S => run4 bud us tabs.tail (step4 bud u (look bud u us (tabs.headD {})) S)

/-- `true` if no four paths together stay within the budget -/
def fourArc (bud : Int) (us : List Th4) : Bool :=
  (run4 bud us (mkTabs bud us (keysAll bud ((0, 0), 0) us)) [([(0, 0), (0, 0), (0, 0), (0, 0)], 0)]).isEmpty

end Four
open Four

/-- exclude the multiset `M` with `8 ΣΔ = d` for the target `T` by the exact search -/
def excl4 (M : List Cls) (d : Int) (T : Nat) (lam : List Int) : Bool :=
  let r := slopes M
  let Q := lcmAll r
  let e : Int := (Phi64 M : Int) + 8 * d - 64 * T
  let ts := mkTh Q 0 r lam
  decide (e < 0) || (decide (0 < Q) && validTh M (fun _ _ => false) ts && pairTh M Q ts && fourArc (4 * Q * e) (mkTh4 M (fun _ _ => false) ts))

/-- a multiset is excluded by the exact search (much faster) or by the one-arc bound -/
def exclA (M : List Cls) (d : Int) (T : Nat) (lam : List Int) : Bool := excl4 M d T lam || excl M d T lam

end Fences
