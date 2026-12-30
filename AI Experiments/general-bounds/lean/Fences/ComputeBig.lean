import Fences.Compute

/-!
# The check of the upper bound for larger `n` (definitions only)

As in `multisets.cpp`: options that are too expensive for all `λ` in the core are dropped, pieces with the same remaining options are
grouped, and values of `G` outside of the core are excluded by the sum of the best scores.
-/

namespace Fences

/-- remove repetitions from a sorted list (result in reverse order) -/
def dedupR (l : List Nat) : List Nat :=
  l.foldl (fun acc a => match acc with | b :: _ => if a = b then acc else a :: acc | [] => [a]) []

/-- the same list as `repsN`, computed by sorting -/
def repsF : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | m + 2 => (dedupR ((repsF (m + 1)).flatMap fun k => let L := decodeN (m + 1) k; (nbrs L).map fun c => canon (c :: L)).mergeSort).reverse

structure Core where
  lam1 : Int
  lam2 : Int
  drop : Int
  outer : List Int

/-- an option with `g`, `y = 8H(d - mu D)` and its scores at the two ends of the core -/
structure Sc where
  t : Tup
  g : Int
  y : Int
  s1 : Int
  s2 : Int
deriving Inhabited

/-- `h8 = 8 H` -/
def mkSc (h8 mu : Int) (g : Nat → Nat → Nat) (K : Core) (t : Tup) : Sc :=
  let y := h8 * (t.d - mu * t.D)
  let g := (g t.a t.c : Int)
  ⟨t, g, y, K.lam1 * g + y, K.lam2 * g + y⟩

def Tup.shift (t : Tup) (b : Int) : Tup := { t with d := t.d - b }

def bump (L : List Tup) : List (Nat × List Tup) → List (Nat × List Tup)
  | [] => [(1, L)]
  | (c, M) :: r => if L = M then (c + 1, M) :: r else (c, M) :: bump L r

structure Acc where
  tys : List (Nat × List Tup)
  dd : Int
  outer : List Int
  gmax : Int

/-- largest score for `lam` -/
def maxS (lam : Int) : List Sc → Int → Int
  | [], b => b
  | o :: l, b => let s := lam * o.g + o.y; maxS lam l (if b < s then s else b)

def maxGS : List Sc → Int → Int
  | [], b => b
  | o :: l, b => maxGS l (if b < o.g then o.g else b)

def best1 : Sc → List Sc → Sc
  | b, [] => b
  | b, o :: l => best1 (if b.s1 < o.s1 then o else b) l

def best2 : Sc → List Sc → Sc
  | b, [] => b
  | b, o :: l => best2 (if b.s2 < o.s2 then o else b) l

/-- `o` is more expensive than `b` by more than `drop` in the whole core -/
def beats (drop : Int) (b o : Sc) : Bool := decide (drop < b.s1 - o.s1) && decide (drop < b.s2 - o.s2)

/-- process one piece with the options `os` (the first one is used as start value) -/
def Acc.add (h8 mu : Int) (g : Nat → Nat → Nat) (K : Core) (a : Acc) (t0 : Tup) (os : List Tup) : Acc :=
  let o0 := mkSc h8 mu g K t0
  let l := os.map (mkSc h8 mu g K)
  let b1 := best1 o0 l
  let b2 := best2 o0 l
  let kept := ((o0 :: l).filter fun o => !(beats K.drop b1 o || beats K.drop b2 o)).map (·.t)
  let base := (kept.headD default).d
  ⟨bump (kept.map (·.shift base)) a.tys, a.dd + base,
   List.zipWith (fun s lam => s + maxS lam l (lam * o0.g + o0.y)) a.outer K.outer,
   a.gmax + maxGS l o0.g⟩

/-! ### Options by sorting -/

structure KT where
  k : Nat
  t : Tup
deriving Inhabited

def Tup.kt (t : Tup) : KT := ⟨((((t.a * 64 + t.c) * 64 + (t.D + 32).toNat) * 2 + t.B) * 1048576) + (t.d + 524288).toNat, t⟩

def collapse (l : List KT) : List Tup :=
  l.foldl (fun acc x => match acc with
    | u :: r => if x.t.a = u.a ∧ x.t.c = u.c ∧ x.t.D = u.D ∧ x.t.B = u.B then (if x.t.d ≤ u.d then u else x.t) :: r else x.t :: acc
    | [] => [x.t]) []

def optsFast (L : List CC) : Option (List Tup) :=
  let o1 := allOrbits L
  let L' := mirror L
  let o2 := allOrbits L'
  if orbOK L o1 && orbOK L' o2 then
    let raw := ((o1 ++ o2).flatMap fun o => rots [] o).flatMap fun l => l.map Tup.kt
    some (collapse ((null.kt :: raw).mergeSort fun x y => Nat.ble x.k y.k))
  else none

/-! ### The whole check -/

def gTab (L : List Cls) (A : Nat) : Array Nat :=
  ((List.range (A + 1)).flatMap fun a => (List.range (a + 1)).map fun c => gOf L a c).toArray

def gTabOK (L : List Cls) (A : Nat) (tab : Array Nat) : Bool :=
  (List.range (A + 1)).all fun a => (List.range (a + 1)).all fun c => decide (tab.getD (idx a c) 0 = gOf L a c)

def foldAcc (P : Par) (A n : Nat) (tab : Array Nat) (K : Core) : List Nat → Acc → Option Acc
  | [], a => some a
  | k :: ks, a => match optsFast (decodeN n k) with
      | none => none
      | some [] => none
      | some (t0 :: os) => if (Nat.ble t0.a A && Nat.ble t0.c t0.a && os.all fun t => Nat.ble t.a A && Nat.ble t.c t.a) then
          foldAcc P A n tab K ks (a.add (8 * P.H) P.mu (fun a c => tab.getD (idx a c) 0) K t0 os) else none

def pairs (l : List Int) : List (Int × Int) := l.zip l.tail

structure BigData where
  P : Par
  A : Nat
  R : Nat
  low : List Int      -- break points below the core
  core : List Int     -- break points of the core
  high : List Int     -- break points above the core
  drop : Int
  cert : List (List Cls × List Int)

def BigData.K (B : BigData) : Core :=
  ⟨2 * B.core.headD 0, 2 * lastI (B.core.headD 0) B.core.tail, B.drop, (pairs B.low ++ pairs B.high).map fun e => e.1 + e.2⟩

def BigData.run (B : BigData) (n : Nat) : Option Acc :=
  foldAcc B.P B.A n (gTab B.P.L B.A) B.K (repsF n) ⟨[], 0, (pairs B.low ++ pairs B.high).map fun _ => 0, 0⟩

def ascending : List Int → Bool
  | a :: b :: l => decide (a ≤ b) && ascending (b :: l)
  | _ => true

def budOf (P : Par) (tys : List (Nat × List SO)) (dd l u : Int) : Int :=
  (tys.map fun ty => (ty.1 : Int) * (bestO (l + u) (ty.2.headD default) ty.2).score (l + u)).sum + 8 * P.H * dd + 32 * P.H * P.mu - l * u - 64 * P.H * P.T

def finalTys (P : Par) (a : Acc) : List (Nat × List SO) :=
  (a.tys.mergeSort fun x y => Nat.ble x.2.length y.2.length).map fun ty => (ty.1, ty.2.map P.so)

def upperBig (B : BigData) (n : Nat) : Bool :=
  match B.run n with
  | none => false
  | some a =>
      let tys := finalTys B.P a
      decide (0 < B.P.H) && decide (B.P.H = Phi64 B.P.L) && (B.P.L.all fun w => decide (w.c ≤ w.a)) && decide (4 * n ^ 2 < B.P.T) &&
      gTabOK B.P.L B.A (gTab B.P.L B.A) && decide ((repsF n).length < 2 ^ B.P.bits) &&
      decide (B.low.headD 1 ≤ 0) && decide (lastI (B.low.headD 1) B.low.tail = B.core.headD 0) &&
      decide (lastI (B.core.headD 0) B.core.tail = B.high.headD 0) && decide (a.gmax < lastI (B.high.headD 0) B.high.tail) &&
      ascending B.core && decide (0 ≤ B.drop) &&
      ((a.outer.zip (pairs B.low ++ pairs B.high)).all fun e =>
        decide (e.1 - e.2.1 * e.2.2 + 32 * B.P.H * B.P.mu < 64 * B.P.H * B.P.T)) &&
      (pairs B.core).all fun e => decide (budOf B.P tys a.dd e.1 e.2 ≤ B.drop) && (interval B.P B.A B.R B.cert tys a.dd e.1 e.2).1

end Fences
