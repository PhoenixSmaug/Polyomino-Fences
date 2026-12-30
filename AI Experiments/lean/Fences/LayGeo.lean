import Fences.Chain
import Fences.ComputeLay

/-!
# Geometry of the arrangement: pieces of one run

All statements are in the frame of a run. `C` = cells of a piece, `E` = cells on the left of its facing edges. The four conditions `InR`, `OutR`, `InF`, `OutF`
describe a piece near its incoming and outgoing line (rising and falling). `Sep` = the pieces are disjoint and do not cover facing cells of each other.
-/

namespace Fences.Lay
open Finset

abbrev CS := Cell → Prop

def InR (X r : ℤ) (s g : ℕ) (C E : CS) : Prop :=
  (∀ c, C c → (c.1 < X → X - s ≤ c.1 ∧ r + 2 ≤ c.2) ∧ (X ≤ c.1 → c.1 ≤ X + g → r ≤ c.2)) ∧
  ∀ c, E c → X - s - 1 ≤ c.1 ∧ (c.1 < X → r + 1 ≤ c.2) ∧ (X ≤ c.1 → c.1 ≤ X + g → r ≤ c.2)

def OutR (X r : ℤ) (s' f : ℕ) (C E : CS) : Prop :=
  (∀ c, C c → (X ≤ c.1 → c.1 < X + s' ∧ c.2 < r) ∧ (c.1 < X → X - 1 - f ≤ c.1 → c.2 ≤ r)) ∧
  ∀ c, E c → c.1 < X ∧ (X - f ≤ c.1 → c.2 ≤ r + 1)

/-- mirror image of `OutR` -/
def InF (X r : ℤ) (s' f : ℕ) (C E : CS) : Prop :=
  (∀ c, C c → (c.1 < X → X - s' ≤ c.1 ∧ c.2 < r) ∧ (X ≤ c.1 → c.1 ≤ X + f → c.2 ≤ r)) ∧
  ∀ c, E c → X ≤ c.1 ∧ (c.1 < X + f → c.2 ≤ r + 1)

/-- mirror image of `InR` -/
def OutF (X r : ℤ) (s g : ℕ) (C E : CS) : Prop :=
  (∀ c, C c → (X ≤ c.1 → c.1 < X + s ∧ r + 2 ≤ c.2) ∧ (c.1 < X → X - 1 - g ≤ c.1 → r ≤ c.2)) ∧
  ∀ c, E c → c.1 ≤ X + s ∧ (X ≤ c.1 → r + 1 ≤ c.2) ∧ (c.1 < X → X - 1 - g ≤ c.1 → r ≤ c.2)

def Sep (C E C' E' : CS) : Prop := ∀ c, ¬ (C c ∧ C' c) ∧ ¬ (E c ∧ C' c) ∧ ¬ (C c ∧ E' c)

theorem Sep.symm {C E C' E' : CS} (h : Sep C E C' E') : Sep C' E' C E := fun c => by
  obtain ⟨h1, h2, h3⟩ := h c
  exact ⟨fun h => h1 ⟨h.2, h.1⟩, fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩⟩

theorem sep_R {X r : ℤ} {s s' f g : ℕ} {C E C' E' : CS} (h : OutR X r s' f C E) (h' : InR X r s g C' E') (h1 : s ≤ f) (h2 : s' ≤ g) : Sep C E C' E' := by
  intro c
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
  · have := h.1 c a; have := h'.1 c b; omega
  · have := h.2 c a; have := h'.1 c b; omega
  · have := h.1 c a; have := h'.2 c b; omega

theorem sep_F {X r : ℤ} {s s' f g : ℕ} {C E C' E' : CS} (h : OutF X r s g C E) (h' : InF X r s' f C' E') (h1 : s ≤ f) (h2 : s' ≤ g) : Sep C E C' E' := by
  intro c
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
  · have := h.1 c a; have := h'.1 c b; omega
  · have := h.2 c a; have := h'.1 c b; omega
  · have := h.1 c a; have := h'.2 c b; omega

/-- end vertex -/
def nx (x : Sl) (u : CC) : CC := (u.1 + x.W, u.2 + x.dy)

/-- a piece of a run that starts at the vertex `u` -/
def Fit (x : Sl) (u : CC) (C E : CS) : Prop :=
  let v := nx x u
  if x.H = 0 then InR u.1 u.2 0 0 C E ∧ OutR v.1 v.2 0 0 C E ∧ InF u.1 u.2 0 0 C E ∧ OutF v.1 v.2 0 0 C E
  else if x.up then InR u.1 u.2 x.p.s x.p.g C E ∧ OutR v.1 v.2 x.p.s' x.p.f C E
  else InF u.1 u.2 x.p.s' x.p.f C E ∧ OutF v.1 v.2 x.p.s x.p.g C E

/-- the corner piece at the end of a run, and seen from the next run -/
def FitCi (u : CC) (C E : CS) : Prop := InR u.1 u.2 0 0 C E
def FitCo (u : CC) (C E : CS) : Prop := OutF u.1 u.2 0 0 C E

theorem ty_cases (x : Sl) : (x.ty = 1 ∧ x.H = 0) ∨ (x.ty = 2 ∧ x.H ≠ 0 ∧ x.up = true) ∨ (x.ty = 0 ∧ x.H ≠ 0 ∧ x.up = false) := by
  unfold Sl.ty; by_cases h : x.H = 0
  · exact .inl ⟨by simp [h], h⟩
  · cases hu : x.up
    · exact .inr (.inr ⟨by simp [h], h, rfl⟩)
    · exact .inr (.inl ⟨by simp [h], h, rfl⟩)

theorem fit1 {x : Sl} {u : CC} {C E : CS} (h : Fit x u C E) (t : x.ty = 1) :
    InR u.1 u.2 0 0 C E ∧ OutR (nx x u).1 (nx x u).2 0 0 C E ∧ InF u.1 u.2 0 0 C E ∧ OutF (nx x u).1 (nx x u).2 0 0 C E := by
  rcases ty_cases x with ⟨t', k⟩ | ⟨t', k, l⟩ | ⟨t', k, l⟩
  · unfold Fit at h; simpa only [k, ite_true] using h
  · omega
  · omega
theorem fit2 {x : Sl} {u : CC} {C E : CS} (h : Fit x u C E) (t : x.ty = 2) :
    InR u.1 u.2 x.p.s x.p.g C E ∧ OutR (nx x u).1 (nx x u).2 x.p.s' x.p.f C E := by
  rcases ty_cases x with ⟨t', k⟩ | ⟨t', k, l⟩ | ⟨t', k, l⟩
  · omega
  · unfold Fit at h; simpa only [k, l, ite_true, ite_false] using h
  · omega
theorem fit0 {x : Sl} {u : CC} {C E : CS} (h : Fit x u C E) (t : x.ty = 0) :
    InF u.1 u.2 x.p.s' x.p.f C E ∧ OutF (nx x u).1 (nx x u).2 x.p.s x.p.g C E := by
  rcases ty_cases x with ⟨t', k⟩ | ⟨t', k, l⟩ | ⟨t', k, l⟩
  · omega
  · omega
  · unfold Fit at h; simpa only [k, l, ite_false, Bool.false_eq_true] using h

theorem ty3 (x : Sl) : x.ty = 0 ∨ x.ty = 1 ∨ x.ty = 2 := by rcases ty_cases x with ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ <;> omega

theorem adj_sep {a b : Sl} {u : CC} {C E C' E' : CS} (h : compat a b = true) (ha : Fit a u C E) (hb : Fit b (nx a u) C' E') : Sep C E C' E' := by
  unfold compat at h
  rcases ty3 a with t1 | t1 | t1 <;> rcases ty3 b with t2 | t2 | t2 <;> rw [t1, t2] at h <;> simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  · exact sep_F (fit0 ha t1).2 (fit0 hb t2).1 h.1 h.2
  · exact sep_F (fit0 ha t1).2 (fit1 hb t2).2.2.1 (by omega) (Nat.zero_le _)
  · simp at h
  · simp at h
  · exact sep_R (fit1 ha t1).2.1 (fit1 hb t2).1 le_rfl le_rfl
  · exact sep_R (fit1 ha t1).2.1 (fit2 hb t2).1 (by omega) (Nat.zero_le _)
  · simp at h
  · simp at h
  · exact sep_R (fit2 ha t1).2 (fit2 hb t2).1 h.1 h.2

/-! ### Pieces that are not consecutive -/

/-- what is known about a piece `i` for the later pieces: type, outgoing line and row, protrusion -/
structure Guard (S : ℕ) (t : ℕ) (X r : ℤ) (s : ℕ) (C E : CS) : Prop where
  bd : s ≤ S
  r2 : t = 2 → (∀ c, C c → c.1 < X + S ∧ (X ≤ c.1 → c.2 < r)) ∧ ∀ c, E c → c.1 < X
  r1 : t = 1 → (∀ c, C c → c.1 < X) ∧ ∀ c, E c → c.1 < X
  r0 : t = 0 → (∀ c, C c → c.1 < X + s ∧ (X ≤ c.1 → r + 2 ≤ c.2)) ∧ ∀ c, E c → c.1 ≤ X + s ∧ (X ≤ c.1 → r + 1 ≤ c.2)

/-- state of the walk behind the piece `i`: the next piece starts at `u`, the previous one has the type `τ` -/
def After (S : ℕ) (t : ℕ) (X r : ℤ) (s : ℕ) (τ : ℕ) (u : CC) : Prop :=
  X + S + 2 ≤ u.1 ∧ (t = 2 → τ = 2 ∧ r ≤ u.2) ∧ (t = 1 → 1 ≤ τ) ∧ (t = 0 → (τ = 0 ∧ u.2 ≤ r) ∨ (1 ≤ τ ∧ (s = 0 ∨ X + 2 * S + 4 ≤ u.1)))

theorem compat_ty {a b : Sl} (h : compat a b = true) : (a.ty = 2 → b.ty = 2) ∧ (a.ty = 1 → 1 ≤ b.ty) ∧ (a.ty = 0 → b.ty ≤ 1) ∧ (a.ty = 0 → b.ty = 1 → a.p.s = 0) := by
  unfold compat at h
  rcases ty3 a with t1 | t1 | t1 <;> rcases ty3 b with t2 | t2 | t2 <;> rw [t1, t2] at h ⊢ <;> simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h <;>
    first | (simp at h; done) | (refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)

/-- widths and protrusions -/
def Wide (S : ℕ) (x : Sl) : Prop := S + 2 ≤ x.W ∧ x.p.s ≤ S ∧ x.p.s' ≤ S

def sOut (x : Sl) : ℕ := if x.ty = 0 then x.p.s else 0

theorem guard_of {S : ℕ} {x : Sl} (hw : Wide S x) {u : CC} {C E : CS} (h : Fit x u C E) : Guard S x.ty (nx x u).1 (nx x u).2 (sOut x) C E := by
  obtain ⟨w1, w2, w3⟩ := hw
  refine ⟨by unfold sOut; split_ifs <;> omega, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨_, h1, h2⟩ := fit2 h t
    exact ⟨fun c hc => by have := h1 c hc; omega, fun c hc => (h2 c hc).1⟩
  · obtain ⟨_, ⟨h1, h2⟩, _⟩ := fit1 h t
    exact ⟨fun c hc => by have := h1 c hc; push_cast at this; omega, fun c hc => (h2 c hc).1⟩
  · obtain ⟨_, h1, h2⟩ := fit0 h t
    rw [show sOut x = x.p.s by unfold sOut; rw [ite_eq_left t]]
    exact ⟨fun c hc => by have := h1 c hc; omega, fun c hc => by have := h2 c hc; omega⟩

/-- extent of a piece to the left -/
def LeftB (S t : ℕ) (u : CC) (C E : CS) : Prop :=
  (t = 2 → (∀ c, C c → u.1 - S ≤ c.1 ∧ (c.1 < u.1 → u.2 + 2 ≤ c.2)) ∧ ∀ c, E c → u.1 - S - 1 ≤ c.1 ∧ (c.1 < u.1 → u.2 + 1 ≤ c.2)) ∧
  (t = 1 → (∀ c, C c → u.1 ≤ c.1) ∧ ∀ c, E c → u.1 ≤ c.1) ∧
  (t = 0 → (∀ c, C c → u.1 - S ≤ c.1 ∧ (c.1 < u.1 → c.2 < u.2)) ∧ ∀ c, E c → u.1 ≤ c.1)

theorem left_of {S : ℕ} {x : Sl} (hw : Wide S x) {u : CC} {C E : CS} (h : Fit x u C E) : LeftB S x.ty u C E := by
  obtain ⟨w1, w2, w3⟩ := hw
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨⟨h1, h2⟩, _⟩ := fit2 h t
    exact ⟨fun c hc => by have := h1 c hc; omega, fun c hc => by have := h2 c hc; omega⟩
  · obtain ⟨_, _, ⟨h1, h2⟩, _⟩ := fit1 h t
    exact ⟨fun c hc => by have := h1 c hc; push_cast at this; omega, fun c hc => (h2 c hc).1⟩
  · obtain ⟨⟨h1, h2⟩, _⟩ := fit0 h t
    exact ⟨fun c hc => by have := h1 c hc; omega, fun c hc => (h2 c hc).1⟩

theorem left_corner (S : ℕ) {u : CC} {C E : CS} (h : FitCi u C E) : LeftB S 2 u C E := by
  refine ⟨fun _ => ?_, by simp, by simp⟩
  exact ⟨fun c hc => by have := h.1 c hc; push_cast at this; omega, fun c hc => by have := h.2 c hc; push_cast at this; omega⟩

theorem far_sep {S t τ : ℕ} {X r : ℤ} {s : ℕ} {C E C' E' : CS} {u : CC} (hg : Guard S t X r s C E) (ht : t ≤ 2) (hA : After S t X r s τ u)
    {t' : ℕ} (ht' : t' ≤ 2) (hb : LeftB S t' u C' E') (hτ : (τ = 2 → t' = 2) ∧ (τ = 1 → 1 ≤ t') ∧ (τ = 0 → t' ≤ 1)) (hτ2 : τ ≤ 2) : Sep C E C' E' := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  have hbd := hg.bd
  obtain ⟨l2, l1, l0⟩ := hb
  have hbt : t' = 0 ∨ t' = 1 ∨ t' = 2 := by omega
  have htt : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  intro c
  rcases htt with rfl | rfl | rfl
  · obtain ⟨g1, g2⟩ := hg.r0 rfl
    have a4 := a4 rfl
    rcases hbt with hbt | hbt | hbt
    · obtain ⟨m1, m2⟩ := l0 hbt
      have : τ = 0 ∧ u.2 ≤ r := by rcases a4 with h | h; exacts [h, by omega]
      refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
      · have := g1 c a; have := m1 c b; omega
      · have := g2 c a; have := m1 c b; omega
      · have := g1 c a; have := m2 c b; omega
    · obtain ⟨m1, m2⟩ := l1 hbt
      refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
      · have := g1 c a; have := m1 c b; omega
      · have := g2 c a; have := m1 c b; omega
      · have := g1 c a; have := m2 c b; omega
    · obtain ⟨m1, m2⟩ := l2 hbt
      have : 1 ≤ τ ∧ (s = 0 ∨ X + 2 * S + 4 ≤ u.1) := by rcases a4 with h | h; exacts [by omega, h]
      refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
      · have := g1 c a; have := m1 c b; omega
      · have := g2 c a; have := m1 c b; omega
      · have := g1 c a; have := m2 c b; omega
  · obtain ⟨g1, g2⟩ := hg.r1 rfl
    have m : (∀ c, C' c → u.1 - S ≤ c.1) ∧ ∀ c, E' c → u.1 - S - 1 ≤ c.1 := by
      rcases hbt with hbt | hbt | hbt
      · exact ⟨fun c h => ((l0 hbt).1 c h).1, fun c h => by have := (l0 hbt).2 c h; omega⟩
      · exact ⟨fun c h => by have := (l1 hbt).1 c h; omega, fun c h => by have := (l1 hbt).2 c h; omega⟩
      · exact ⟨fun c h => ((l2 hbt).1 c h).1, fun c h => ((l2 hbt).2 c h).1⟩
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
    · have := g1 c a; have := m.1 c b; omega
    · have := g2 c a; have := m.1 c b; omega
    · have := g1 c a; have := m.2 c b; omega
  · obtain ⟨g1, g2⟩ := hg.r2 rfl
    obtain ⟨e, a2⟩ := a2 rfl
    obtain ⟨m1, m2⟩ := l2 (hτ.1 e)
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
    · have := g1 c a; have := m1 c b; omega
    · have := g2 c a; have := m1 c b; omega
    · have := g1 c a; have := m2 c b; omega

/-! ### A whole run -/

/-- the cells and facing cells of the pieces `xs` of a run that starts at `u`, followed by the corner piece `(C, E)` -/
def Placed : List Sl → CC → List (CS × CS) → CS × CS → Prop
  | [], u, [], c => FitCi u c.1 c.2
  | x :: xs, u, p :: ps, c => Fit x u p.1 p.2 ∧ Placed xs (nx x u) ps c
  | _, _, _, _ => False

def SepP (a b : CS × CS) : Prop := Sep a.1 a.2 b.1 b.2

/-- types that can follow in a run -/
theorem after_step {S t τ : ℕ} {X r : ℤ} {s : ℕ} {u : CC} (hA : After S t X r s τ u) {b : Sl} (hw : Wide S b) (hτ : (τ = 2 → b.ty = 2) ∧ (τ = 1 → 1 ≤ b.ty) ∧ (τ = 0 → b.ty ≤ 1))
    (hτ2 : τ ≤ 2) (ht : t ≤ 2) : After S t X r s b.ty (nx b u) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  have hw1 := hw.1
  have hd : (b.ty = 2 → 0 ≤ b.dy) ∧ (b.ty = 0 → b.dy ≤ 0) := by
    unfold Sl.dy
    rcases ty_cases b with ⟨t, k⟩ | ⟨t, k, l⟩ | ⟨t, k, l⟩
    · constructor <;> omega
    · simp only [l, ite_true]; constructor <;> omega
    · simp only [l, Bool.false_eq_true, ite_false]; constructor <;> omega
  have := ty3 b
  unfold After nx; simp only
  refine ⟨by omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨b1, b2⟩ := a2 h; have := hτ.1 b1; exact ⟨this, by have := hd.1 this; omega⟩
  · have := a3 h; omega
  · rcases a4 h with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · by_cases h0 : b.ty = 0
      · exact .inl ⟨h0, by have := hd.2 h0; omega⟩
      · exact .inr ⟨by omega, .inr (by omega)⟩
    · refine .inr ⟨by omega, ?_⟩
      rcases b2 with b2 | b2
      · exact .inl b2
      · exact .inr (by omega)

theorem far_run {S t : ℕ} {X r : ℤ} {s : ℕ} {C E : CS} (hg : Guard S t X r s C E) (ht : t ≤ 2) : ∀ (xs : List Sl) (u : CC) (ps : List (CS × CS)) (c : CS × CS) (τ : ℕ),
    Placed xs u ps c → (∀ x ∈ xs, Wide S x) → List.IsChain (fun a b => compat a b = true) xs → After S t X r s τ u → τ ≤ 2 →
    (∀ x ∈ xs.head?, (τ = 2 → x.ty = 2) ∧ (τ = 1 → 1 ≤ x.ty) ∧ (τ = 0 → x.ty ≤ 1)) → (∀ y, (xs.getLast? = some y → 1 ≤ y.ty)) → (xs = [] → 1 ≤ τ) →
    ∀ q ∈ ps ++ [c], SepP (C, E) q := by
  intro xs; induction xs with
  | nil =>
      intro u ps c τ hp _ _ hA hτ2 _ _ h0 q hq
      cases ps with
      | cons p ps => exact absurd hp (by simp [Placed])
      | nil =>
        simp only [List.nil_append, List.mem_singleton] at hq; subst hq
        have := h0 rfl
        exact far_sep hg ht hA le_rfl (left_corner S hp) ⟨fun _ => rfl, fun _ => by norm_num, fun h => by omega⟩ hτ2
  | cons x xs ih =>
      intro u ps c τ hp hw hc hA hτ2 hh hl _ q hq
      cases ps with
      | nil => exact absurd hp (by simp [Placed])
      | cons p ps =>
        obtain ⟨hp1, hp2⟩ := hp
        have hx := hh x (by simp)
        have hwx := hw x (by simp)
        have ht3 : x.ty ≤ 2 := by have := ty3 x; omega
        rw [List.cons_append] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact far_sep hg ht hA ht3 (left_of hwx hp1) hx hτ2
        · refine ih (nx x u) ps c x.ty hp2 (fun y hy => hw y (List.mem_cons_of_mem _ hy)) hc.tail (after_step hA hwx hx hτ2 ht) ht3 ?_ ?_ ?_ q hq
          · intro y hy
            cases xs with
            | nil => simp at hy
            | cons z zs =>
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
                have := compat_ty (List.isChain_cons_cons.mp hc).1
                exact ⟨this.1, this.2.1, this.2.2.1⟩
          · intro y hy
            refine hl y ?_
            cases xs with
            | nil => simp at hy
            | cons z zs => rw [List.getLast?_cons_cons]; exact hy
          · intro h; subst h; exact hl x (by simp)

/-- all pieces of a run and the corner piece at its end are separated -/
theorem run_sep {S : ℕ} : ∀ (xs : List Sl) (u : CC) (ps : List (CS × CS)) (c : CS × CS), Placed xs u ps c → (∀ x ∈ xs, Wide S x) →
    List.IsChain (fun a b => compat a b = true) xs → (∀ y, xs.getLast? = some y → lastOK y = true) → (ps ++ [c]).Pairwise SepP := by
  intro xs; induction xs with
  | nil =>
      intro u ps c hp _ _ _
      cases ps with
      | cons p ps => exact absurd hp (by simp [Placed])
      | nil => simp
  | cons x xs ih =>
      intro u ps c hp hw hc hl
      cases ps with
      | nil => exact absurd hp (by simp [Placed])
      | cons p ps =>
        obtain ⟨hp1, hp2⟩ := hp
        have hwx := hw x (by simp)
        have hw' : ∀ y ∈ xs, Wide S y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
        have hl' : ∀ y, xs.getLast? = some y → lastOK y = true := by
          intro y hy; refine hl y ?_
          cases xs with
          | nil => simp at hy
          | cons z zs => rw [List.getLast?_cons_cons]; exact hy
        rw [List.cons_append]
        refine List.pairwise_cons.mpr ⟨?_, ih _ _ _ hp2 hw' hc.tail hl'⟩
        have ht3 : x.ty ≤ 2 := by have := ty3 x; omega
        have hg := guard_of hwx hp1
        intro q hq
        cases xs with
        | nil =>
            cases ps with
            | cons p' ps => exact absurd hp2 (by simp [Placed])
            | nil =>
              simp only [List.nil_append, List.mem_singleton] at hq; subst hq
              have h1 := hl x (by simp)
              simp only [lastOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
              rcases h1 with h1 | ⟨h1, h2⟩
              · exact sep_R (fit1 hp1 h1).2.1 hp2 le_rfl le_rfl
              · exact sep_R (fit2 hp1 h1).2 hp2 (Nat.zero_le _) (by omega)
        | cons y ys =>
            cases ps with
            | nil => exact absurd hp2 (by simp [Placed])
            | cons p' ps =>
              obtain ⟨hp3, hp4⟩ := hp2
              have hxy := (List.isChain_cons_cons.mp hc).1
              rw [List.cons_append] at hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact adj_sep hxy hp1 hp3
              · have hwy := hw' y (by simp)
                have ht := compat_ty hxy
                have hty : y.ty ≤ 2 := by have := ty3 y; omega
                have hdy : (y.ty = 2 → 0 ≤ y.dy) ∧ (y.ty = 0 → y.dy ≤ 0) := by
                  unfold Sl.dy
                  rcases ty_cases y with ⟨t, k⟩ | ⟨t, k, l⟩ | ⟨t, k, l⟩
                  · constructor <;> omega
                  · simp only [l, ite_true]; constructor <;> omega
                  · simp only [l, Bool.false_eq_true, ite_false]; constructor <;> omega
                refine far_run hg ht3 ys (nx y (nx x u)) ps c y.ty hp4 (fun z hz => hw' z (List.mem_cons_of_mem _ hz)) hc.tail.tail ?_ hty ?_ ?_ ?_ q hq
                · have hw1 := hwy.1
                  unfold After; simp only [show ∀ v, (nx y v).1 = v.1 + y.W from fun _ => rfl, show ∀ v, (nx y v).2 = v.2 + y.dy from fun _ => rfl]
                  refine ⟨by omega, fun h => ⟨ht.1 h, by have := hdy.1 (ht.1 h); omega⟩, fun h => ht.2.1 h, fun h => ?_⟩
                  by_cases h0 : y.ty = 0
                  · exact .inl ⟨h0, by have := hdy.2 h0; omega⟩
                  · refine .inr ⟨by omega, .inl ?_⟩
                    unfold sOut; rw [ite_eq_left h]; exact ht.2.2.2 h (by have := ht.2.2.1 h; omega)
                · intro z hz
                  cases ys with
                  | nil => simp at hz
                  | cons a as =>
                      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz; subst hz
                      have := compat_ty (List.isChain_cons_cons.mp hc.tail).1
                      exact ⟨this.1, this.2.1, this.2.2.1⟩
                · intro z hz
                  have : lastOK z = true := hl' z (by
                    cases ys with
                    | nil => simp at hz
                    | cons a as => rw [List.getLast?_cons_cons]; exact hz)
                  simp only [lastOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega
                · intro h; subst h
                  have : lastOK y = true := hl' y (by simp)
                  simp only [lastOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega

/-- the corner piece before a run is separated from all pieces of the run and from the next corner piece -/
theorem corner_sep {S : ℕ} {x : Sl} {xs : List Sl} {u : CC} {ps : List (CS × CS)} {c c' : CS × CS} (hp : Placed (x :: xs) u ps c) (hw : ∀ y ∈ x :: xs, Wide S y)
    (hc : List.IsChain (fun a b => compat a b = true) (x :: xs)) (hl : ∀ y, (x :: xs).getLast? = some y → lastOK y = true) (hf : firstOK x = true)
    (hco : FitCo u c'.1 c'.2) : ∀ q ∈ ps ++ [c], SepP c' q := by
  cases ps with
  | nil => exact absurd hp (by simp [Placed])
  | cons p ps =>
    obtain ⟨hp1, hp2⟩ := hp
    simp only [firstOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    have hwx := hw x (by simp)
    have hw1 := hwx.1
    have hg : Guard S 0 u.1 u.2 0 c'.1 c'.2 := by
      refine ⟨Nat.zero_le _, by simp, by simp, fun _ => ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
      · have := hco.1 c hc; push_cast at this ⊢; omega
      · have := hco.2 c hc; push_cast at this ⊢; omega
    intro q hq
    rw [List.cons_append] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rcases hf with h1 | ⟨h1, h2⟩
      · exact sep_F hco (fit1 hp1 h1).2.2.1 le_rfl le_rfl
      · exact sep_F hco (fit0 hp1 h1).1 (Nat.zero_le _) (by omega)
    · have ht3 : x.ty ≤ 2 := by have := ty3 x; omega
      refine far_run hg (by norm_num) xs (nx x u) ps c x.ty hp2 (fun z hz => hw z (List.mem_cons_of_mem _ hz)) hc.tail ?_ ht3 ?_ ?_ ?_ q hq
      · unfold After; simp only [show ∀ v, (nx x v).1 = v.1 + x.W from fun _ => rfl, show ∀ v, (nx x v).2 = v.2 + x.dy from fun _ => rfl]
        refine ⟨by omega, by simp, by simp, fun _ => ?_⟩
        by_cases h0 : x.ty = 0
        · refine .inl ⟨h0, ?_⟩
          have : x.dy ≤ 0 := by
            unfold Sl.dy
            rcases ty_cases x with ⟨t, k⟩ | ⟨t, k, l⟩ | ⟨t, k, l⟩
            · omega
            · omega
            · simp only [l, Bool.false_eq_true, ite_false]; omega
          omega
        · exact .inr ⟨by omega, .inl trivial⟩
      · intro z hz
        cases xs with
        | nil => simp at hz
        | cons a as =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz; subst hz
            have := compat_ty (List.isChain_cons_cons.mp hc).1
            exact ⟨this.1, this.2.1, this.2.2.1⟩
      · intro z hz
        have : lastOK z = true := hl z (by
          cases xs with
          | nil => simp at hz
          | cons a as => rw [List.getLast?_cons_cons]; exact hz)
        simp only [lastOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega
      · intro h; subst h
        have : lastOK x = true := hl x (by simp)
        simp only [lastOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega

end Fences.Lay
