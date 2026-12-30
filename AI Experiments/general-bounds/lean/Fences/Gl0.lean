import Fences.Gc0
import Fences.Gd0

/-!
# The layout (Sections 11.2, 11.3): definitions and statements

Units: vectors are doubled (`optV = 2 v`), `phi v w = 4 φ`, hence `GG L w = 4 g(w)`, `T2 L = 2 T`; `optd = 8 Δ`, `Phi = 64 F`, `area2 = 8 area`.
Constants in these units: deficits `9 n²` become `36 n²`; the window constant is `260 n⁴`.
-/

namespace Fences
open Finset

/-- **Theorem 9.1**, lower bound: `F_opt(n) - 29 n² ≤ f(n) ` -/
def GapStatement : Prop := ∀ (n : ℕ) (X : ℤ), 50 ≤ n → IsFopt64 n X →
  ∃ F R, IsFence n F ∧ IsRegion F R ∧ X ≤ 64 * (R.card : ℤ) + 64 * (29 * (n : ℤ) ^ 2)

/-! ### Weights and support vectors -/

/-- `4 g(w)` -/
def GG (L : List Vec) (w : Vec) : ℤ := (L.map fun v => phi w v).sum
/-- `2 T` -/
def T2 (L : List Vec) : ℤ := (L.map cA).sum
/-- `u` lies in the polygon with the support function `GG L` -/
def Supp (L : List Vec) (u : Vec) : Prop := ∀ x, dot u x ≤ GG L x
/-- `2 μ`: the sum of `cA` over the vectors whose class is parallel to the class of `e` -/
def mu2 (L : List Vec) (e : Vec) : ℤ := ((L.filter fun v => det (cls v) (cls e) = 0).map cA).sum
/-- `2 t₀`: the sum of `cA` over the diagonal vectors -/
def diag2 (L : List Vec) : ℤ := ((L.filter fun v => cA v = cC v).map cA).sum

/-- Support vectors (equation (11.3) of the paper and the discussion before it): the two end points of the side with normal `e` -/
def SupportStatement : Prop := ∀ (L : List Vec) (e : Vec), e ≠ 0 →
  (∀ w, (cA w + cC w) * T2 L ≤ GG L w) ∧
  ∃ u u' : Vec, Supp L u ∧ Supp L u' ∧ dot u e = GG L e ∧ dot u' e = GG L e ∧ mu2 L e * GG L (1, 0) ≤ |det u u'|

/-- the vector number `i` of a cyclic list -/
def cyc (L : List Vec) (i : ℕ) : Vec := L.getD (i % L.length) 0

/-- Lemma 11.2 (window lemma) -/
def WindowStatement : Prop := ∀ (n : ℕ) (M : Multiset (Vec × ℤ)) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)), 50 ≤ n → IsInput n M → IsBalanced n M E K →
  diag2 (ringList E K) ≤ 128 * (n : ℤ) ^ 4 →
  ∀ i : ℕ, ∃ u, Supp (ringList E K) u ∧ ∀ j, j ≤ 10 * n ^ 2 →
    GG (ringList E K) (cyc (ringList E K) (i + j)) ≤ dot u (cyc (ringList E K) (i + j)) + 260 * (n : ℤ) ^ 4

/-! ### Deficits and separation -/

/-- the deficit of the option `(a, k)` of `P` is at most `d` -/
def DefLe (L : List Vec) (P : Finset Cell) (a : Dart) (k : ℕ) (d : ℤ) : Prop :=
  ∀ a' k', IsOuterOpt P a' k' → GG L (optV P a' k') ≤ GG L (optV P a k) + d

/-- Separating lines (Lemma 11.3, first two parts): all edges of cells of `P` lie between two lines -/
def SeparationStatement : Prop := ∀ (L : List Vec) (P : Finset Cell) (a : Dart) (k : ℕ) (u : Vec) (d l : ℤ), Connected Adj4 P → IsOuterOpt P a k →
  DefLe L P a k d → 0 ≤ d → Supp L u → GG L (optV P a k) ≤ dot u (optV P a k) + l →
  ∀ e : Dart, (rc e ∈ P ∨ lc e ∈ P) → dot u (mid e - mid (It P a k)) ≤ d + l ∧ -(d + l) ≤ dot u (mid e - mid a)

/-! ### The layout -/

/-- the ring with its blocks: vector, number of the arc or corner, rotation `D` (0 in the arcs) -/
def ringTag (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) : List (Vec × Fin 4 × ℤ) :=
  let e := fun q => (E q).map fun v => (v, q, (0 : ℤ))
  let c := fun q => (K q).map fun x => (x.1, q, x.2)
  e 0 ++ c 0 ++ (e 1 ++ c 1) ++ (e 2 ++ c 2) ++ (e 3 ++ c 3)

/-- The pieces `P 0, …, P (N-1)` with options `(a i, k i)`, placed one behind the other along the vectors of `ringList E K`; `q i` is the number of the arc or corner. -/
structure IsLayout (n N : ℕ) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ) (q : ℕ → Fin 4) : Prop where
  vec : (List.range N).map (fun i => (optV (P i) (a i) (k i), q i, optD (P i) (a i) (k i))) = ringTag E K
  piece : ∀ i < N, IsPolyomino n (P i)
  once : ∀ Q, IsPolyomino n Q → ∃! i, i < N ∧ Congruent Q (P i)
  opt : ∀ i < N, IsOuterOpt (P i) (a i) (k i)
  link : ∀ i < N, rev (It (P i) (a i) (k i)) = a ((i + 1) % N)
  /-- type (E) in arc `q`: from the side `q + 2` to the side `q` (outward normals) -/
  dirE : ∀ i < N, optD (P i) (a i) (k i) = 0 → (a i).2 = q i + 1 ∧ (It (P i) (a i) (k i)).2 = q i + 3
  /-- positive options at the corner between the arcs `q` and `q + 1` -/
  dirP : ∀ i < N, optD (P i) (a i) (k i) = 1 → (a i).2 = q i + 1 ∧ (It (P i) (a i) (k i)).2 = q i
  /-- negative options -/
  dirN : ∀ i < N, optD (P i) (a i) (k i) = -1 → (a i).2 = q i + 2 ∧ (It (P i) (a i) (k i)).2 = q i + 3

/-- deficits of the placed pieces (Lemma 9.10 (iii)); `x` is the index of the exceptional piece, or any number `≥ N` -/
structure Deficits (n N : ℕ) (L : List Vec) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ) (x : ℕ) (Dx : ℤ) : Prop where
  small : ∀ i < N, i ≠ x → DefLe L (P i) (a i) (k i) (36 * (n : ℤ) ^ 2)
  large : ∀ i < N, DefLe L (P i) (a i) (k i) Dx
  /-- `d_i + d_j + 3 L < 2 (2 T)`; a doubled vector has `|v|₁ ≥ 2`, so `GG L v ≥ 2 T2 L` -/
  gap : 36 * (n : ℤ) ^ 2 + Dx + 3 * (260 * (n : ℤ) ^ 4) < 2 * T2 L

/-- Lemma 11.4 -/
def DisjointStatement : Prop := ∀ (n N : ℕ) (M : Multiset (Vec × ℤ)) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ)
    (q : ℕ → Fin 4) (x : ℕ) (Dx : ℤ), 50 ≤ n → IsInput n M → IsBalanced n M E K → diag2 (ringList E K) ≤ 128 * (n : ℤ) ^ 4 → IsLayout n N E K P a k q →
  Deficits n N (ringList E K) P a k x Dx →
  (∀ i < N, ∀ j < N, i ≠ j → Disjoint (P i) (P j)) ∧
  (∀ i < N, ∀ j < N, i ≠ j → j ≠ (i + 1) % N → i ≠ (j + 1) % N → ∀ c ∈ P i, ∀ d ∈ P j, ¬ Adj4 c d)

/-- Same direction (Lemma 11.7), with a free bound `d` for the deficits: `μ > 4 d/4`, that is `2 μ > 2 d` -/
def SameDirectionStatement : Prop := ∀ (L : List Vec) (P Q : Finset Cell) (a a' : Dart) (k k' : ℕ) (d : ℤ), Connected Adj4 P → Connected Adj4 Q → Disjoint P Q →
  IsOuterOpt P a k → IsOuterOpt Q a' k' → rev (It P a k) = a' → 0 ≤ d → DefLe L P a k d → DefLe L Q a' k' d →
  det (optV P a k) (optV Q a' k') = 0 → 0 < dot (optV P a k) (optV Q a' k') → 2 * d < mu2 L (optV P a k) →
  ∀ e, rc e ∈ P → lc e ∈ Q → e = It P a k

/-! ### Pockets -/

/-- the improved Lemma 11.5: `8 Π ≤ (r + r')²`, where `r`, `r'` bound the distances (doubled, `ℓ¹`) between outer edges of `P` and of `Q`.
For the diagonal classes `(b, b)`, `(b', b')`: `r = 4 b`, `r' = 4 b'`, so `Π ≤ 2 (b + b')²`. -/
def PocketDiamondStatement : Prop := ∀ (P Q : Finset Cell) (e : Dart) (r r' : ℤ), OuterBd P e → OuterBd Q (rev e) →
  (∀ d d', OuterBd P d → OuterBd P d' → |(mid d - mid d').1| + |(mid d - mid d').2| ≤ r) →
  (∀ d d', OuterBd Q d → OuterBd Q d' → |(mid d - mid d').1| + |(mid d - mid d').2| ≤ r') →
  8 * ((pocket P Q).ncard : ℤ) ≤ (r + r') ^ 2

/-! ### The conclusion -/

/-- The area of the polygon -/
def PolygonStatement : Prop := ∀ (N : ℕ) (m : ℕ → Vec), 0 < N →
  area2 ((List.range N).map fun i => m ((i + 1) % N) - m i) = ∑ i ∈ range N, det (m i) (m ((i + 1) % N))

/-- The ring lemma for the layout; `S` bounds the sum of the pockets -/
def ConclusionStatement : Prop := ∀ (n N : ℕ) (M : Multiset (Vec × ℤ)) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ)
    (q : ℕ → Fin 4) (S : ℤ), 50 ≤ n → IsInput n M → IsBalanced n M E K → IsLayout n N E K P a k q →
  (∀ i < N, ∀ j < N, i ≠ j → Disjoint (P i) (P j)) →
  (∀ i < N, ∀ j < N, i ≠ j → j ≠ (i + 1) % N → i ≠ (j + 1) % N → ∀ c ∈ P i, ∀ d ∈ P j, ¬ Adj4 c d) →
  64 * (N : ℤ) * (n : ℤ) ^ 2 + 1024 * (n : ℤ) ^ 2 < Phi (ringList E K) →
  ∑ i ∈ range N, ((pocket (P i) (P ((i + 1) % N))).ncard : ℤ) ≤ S →
  ∃ F R, IsFence n F ∧ IsRegion F R ∧
    Phi (ringList E K) + 8 * ∑ i ∈ range N, optd (P i) (a i) (k i) ≤ 64 * (R.card : ℤ) + 432 * (n : ℤ) ^ 2 + 64 * S

/-! ### What is needed from Sections 9.1, 9.2 and from Lemma 9.10 -/

/-- type (E): opposite normals, `D = 0`, and the larger coordinate is in the direction of the outgoing normal -/
def TypeE (P : Finset Cell) (a : Dart) (k : ℕ) : Prop :=
  (It P a k).2 = a.2 + 2 ∧ optD P a k = 0 ∧ dot (nrm (It P a k)) (optV P a k) = cA (optV P a k) ∧ 0 < cA (optV P a k)

/-- type (C): perpendicular normals, both edges outward, class diagonal or the second class -/
def TypeC (n : ℕ) (P : Finset Cell) (a : Dart) (k : ℕ) : Prop :=
  (((It P a k).2 = a.2 + 3 ∧ optD P a k = 1) ∨ ((It P a k).2 = a.2 + 1 ∧ optD P a k = -1)) ∧
  dot (nrm a) (optV P a k) < 0 ∧ 0 < dot (nrm (It P a k)) (optV P a k) ∧
  (cA (optV P a k) = cC (optV P a k) ∨ cls (optV P a k) = ((n : ℤ) + 1, (n : ℤ) - 1))

/-- the vectors of a selection -/
def vecs (l : List (Finset Cell × Dart × ℕ)) : List Vec := l.map fun y => optV y.1 y.2.1 y.2.2

/-- an optimal selection after Sections 9.1, 9.2 and Lemma 9.10; `X` is the exceptional piece (or any other set) -/
structure IsGood (n : ℕ) (l : List (Finset Cell × Dart × ℕ)) (X : Finset Cell) : Prop where
  sel : IsSelection n l
  /-- no piece uses the null option -/
  all : ∀ Q, IsPolyomino n Q → ∃ y ∈ l, Congruent Q y.1
  type : ∀ y ∈ l, TypeE y.1 y.2.1 y.2.2 ∨ TypeC n y.1 y.2.1 y.2.2
  /-- the second class (type (C), not diagonal) is used only by the exceptional piece -/
  second : ∀ y ∈ l, optD y.1 y.2.1 y.2.2 ≠ 0 → cA (optV y.1 y.2.1 y.2.2) ≠ cC (optV y.1 y.2.1 y.2.2) → y.1 = X
  small : ∀ y ∈ l, y.1 ≠ X → DefLe (vecs l) y.1 y.2.1 y.2.2 (36 * (n : ℤ) ^ 2)
  large : ∃ Dx, (∀ y ∈ l, DefLe (vecs l) y.1 y.2.1 y.2.2 Dx) ∧ 36 * (n : ℤ) ^ 2 + Dx + 3 * (260 * (n : ℤ) ^ 4) < 2 * T2 (vecs l)
  /-- `t₀ ≤ 3 n + 3/2` -/
  diag : diag2 (vecs l) ≤ 6 * (n : ℤ) + 3
  steep : 100 * n ^ 2 ≤ (vecs l).countP fun v => cls v = steepC n
  /-- `F(M) > n² A + 16 n²` -/
  big : 64 * (l.length : ℤ) * (n : ℤ) ^ 2 + 1024 * (n : ℤ) ^ 2 < Phi (vecs l)

def StructureStatement : Prop := ∀ (n : ℕ) (X : ℤ) (l : List (Finset Cell × Dart × ℕ)), 50 ≤ n → IsFopt64 n X → IsSelection n l → value64 l = X → ∃ x, IsGood n l x

/-! ### What is needed from Lemmas 10.2 to 10.6 -/

/-- Lemma 10.4 (ii): every other outer edge is worse by more than `36 n²` -/
def IsCleanOpt (n : ℕ) (L : List Vec) (P : Finset Cell) (a : Dart) (k : ℕ) : Prop :=
  ∀ d, OuterBd P d → d ≠ a → d ≠ It P a k →
    GG L (mid d - mid a) + 36 * (n : ℤ) ^ 2 < GG L (optV P a k) ∧ GG L (mid (It P a k) - mid d) + 36 * (n : ℤ) ^ 2 < GG L (optV P a k)

open Classical in
/-- number of the pieces of class `w` in `l` with a property -/
noncomputable def cnt (l : List (Finset Cell × Dart × ℕ)) (w : Vec) (p : Finset Cell × Dart × ℕ → Prop) : ℕ :=
  l.countP fun y => cls (optV y.1 y.2.1 y.2.2) = w ∧ p y

/-- For every class below the steep slope either (generic) a parallel class has 24 pieces, 16 of them clean, and `μ > 36 n²`, or (classes `(n-1,1)` and `(n-2,2)`)
no other class is parallel, and there are at least 16 more clean pieces than others. -/
structure HasClean (n : ℕ) (l : List (Finset Cell × Dart × ℕ)) : Prop where
  long : ∀ h : ℕ, 2 ≤ h → 2 * h < n → h % 2 = n % 2 → 16 ≤ cnt l ((n : ℤ) + h, (n : ℤ) - h) fun y => optD y.1 y.2.1 y.2.2 = 0
  slope : ∀ y ∈ l, optD y.1 y.2.1 y.2.2 = 0 → cC (optV y.1 y.2.1 y.2.2) < cA (optV y.1 y.2.1 y.2.2) → cls (optV y.1 y.2.1 y.2.2) ≠ steepC n →
    (∃ w, det w (cls (optV y.1 y.2.1 y.2.2)) = 0 ∧ 24 ≤ cnt l w (fun _ => True) ∧ 16 ≤ cnt l w (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) ∧
      72 * (n : ℤ) ^ 2 < mu2 (vecs l) (optV y.1 y.2.1 y.2.2)) ∨
    ((∀ z ∈ l, det (cls (optV z.1 z.2.1 z.2.2)) (cls (optV y.1 y.2.1 y.2.2)) = 0 → cls (optV z.1 z.2.1 z.2.2) = cls (optV y.1 y.2.1 y.2.2)) ∧
      cnt l (cls (optV y.1 y.2.1 y.2.2)) (fun z => ¬ IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) + 16 ≤
        cnt l (cls (optV y.1 y.2.1 y.2.2)) (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2))

def CleanStatement : Prop := ∀ (n : ℕ) (l : List (Finset Cell × Dart × ℕ)) (X : Finset Cell), 50 ≤ n → IsGood n l X → HasClean n l

end Fences
