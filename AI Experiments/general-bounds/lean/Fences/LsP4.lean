import Fences.LsP3

/-! Lattice kernels with (P1), (P2): damping, mass of the boxes, the two frames. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset ComplexConjugate
open Complex (I)

/-! ### positive forms -/

/-- the form of a kernel on a finite set -/
def PosF {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ) : Prop := ∀ c : ι → ℝ, 0 ≤ ∑ x ∈ S, ∑ y ∈ S, c x * c y * K x y

/-- families instead of sets -/
theorem PosF.fam {ι κ : Type*} [DecidableEq κ] {T : Finset ι} {X : ι → κ} {K : κ → κ → ℝ} (h : PosF (T.image X) K) : PosF T fun i j => K (X i) (X j) := by
  intro c
  have h1 := h fun x => ∑ i ∈ T.filter fun i => X i = x, c i
  refine h1.trans (le_of_eq ?_)
  have e : ∀ f : κ → ℝ, ∑ x ∈ T.image X, (∑ i ∈ T.filter fun i => X i = x, c i) * f x = ∑ i ∈ T, c i * f (X i) := fun f => by
    rw [← sum_fiberwise_of_maps_to (t := T.image X) (g := X) fun i hi => mem_image_of_mem _ hi]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  calc _ = ∑ x ∈ T.image X, (∑ i ∈ T.filter fun i => X i = x, c i) * ∑ y ∈ T.image X, (∑ i ∈ T.filter fun i => X i = y, c i) * K x y := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ = ∑ i ∈ T, c i * ∑ y ∈ T.image X, (∑ i ∈ T.filter fun i => X i = y, c i) * K (X i) y := e _
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [e fun y => K (X i) y, mul_sum]; exact sum_congr rfl fun j _ => by ring

/-- the factor `r^{|β(x)-β(y)|}` -/
theorem PosF.damp {ι : Type*} {S : Finset ι} {K : ι → ι → ℝ} (h : PosF S K) (β : ι → ℤ) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : PosF S fun x y => K x y * r ^ (β x - β y).natAbs := by
  intro c
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ S, |β x| ≤ M := ⟨S.sup fun x => (β x).natAbs, fun x hx => by
    have := le_sup (f := fun x => (β x).natAbs) hx; rw [Int.abs_eq_natAbs]; exact_mod_cast this⟩
  set n : ι → ℕ := fun x => (β x + M).toNat with hn
  set q := (r ^ 2)⁻¹ with hq
  have hq1 : 1 ≤ q := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ h0.le h1)
  have key : ∀ x ∈ S, ∀ y ∈ S, r ^ (β x - β y).natAbs = r ^ n x * r ^ n y + ∑ i ∈ range (2 * M), (q - 1) * q ^ i * ((r ^ n x * if i < n x then 1 else 0) * (r ^ n y * if i < n y then 1 else 0)) := fun x hx y hy => by
    have a := abs_le.1 (hM x hx); have b := abs_le.1 (hM y hy)
    have e1 : ∑ i ∈ range (2 * M), (q - 1) * q ^ i * ((r ^ n x * if i < n x then 1 else 0) * (r ^ n y * if i < n y then 1 else 0)) = r ^ n x * r ^ n y * (q ^ min (n x) (n y) - 1) := by
      have hsub : range (min (n x) (n y)) ⊆ range (2 * M) := range_mono (by simp only [hn]; omega)
      rw [← sum_subset hsub fun i _ hi => ?_, ← geom_sum_mul, sum_mul, mul_sum]
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        rw [ite_eq_left (by omega : i < n x), ite_eq_left (by omega : i < n y)]; ring
      · rw [mem_range] at hi
        rcases Nat.lt_or_ge i (n x) with h | h
        · rw [ite_eq_right (by omega : ¬ i < n y)]; ring
        · rw [ite_eq_right (by omega : ¬ i < n x)]; ring
    rw [e1]
    have e2 : n x + n y = (β x - β y).natAbs + 2 * min (n x) (n y) := by simp only [hn]; omega
    calc r ^ (β x - β y).natAbs = r ^ (β x - β y).natAbs * (r ^ (2 * min (n x) (n y)) * q ^ min (n x) (n y)) := by
          rw [hq, inv_pow, ← pow_mul, mul_inv_cancel₀ (by positivity), mul_one]
      _ = r ^ (n x + n y) * q ^ min (n x) (n y) := by rw [e2, pow_add]; ring
      _ = _ := by rw [pow_add]; ring
  have e : ∑ x ∈ S, ∑ y ∈ S, c x * c y * (K x y * r ^ (β x - β y).natAbs) = ∑ x ∈ S, ∑ y ∈ S, (c x * r ^ n x) * (c y * r ^ n y) * K x y +
      ∑ i ∈ range (2 * M), (q - 1) * q ^ i * ∑ x ∈ S, ∑ y ∈ S, (c x * (r ^ n x * if i < n x then 1 else 0)) * (c y * (r ^ n y * if i < n y then 1 else 0)) * K x y := by
    simp_rw [mul_sum]
    rw [sum_comm (s := range (2 * M)), ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm (s := range (2 * M)), ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [key x hx y hy, mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact add_nonneg (h fun x => c x * r ^ n x) (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by linarith) (by positivity)) (h fun x => c x * (r ^ n x * if i < n x then 1 else 0)))

/-! ### the mass of the boxes -/

/-- the cells of the box of side `R` around `R n` -/
def Win (R : ℕ) (n : Cell) : Finset Cell := (Icc (R * n.1 - R) (R * n.1 + R) ×ˢ Icc (R * n.2 - R) (R * n.2 + R)).filter fun x : Cell => 2 * |x.1 - R * n.1| ≤ R ∧ 2 * |x.2 - R * n.2| ≤ R
theorem mem_Win {R : ℕ} {n x : Cell} : x ∈ Win R n ↔ 2 * |x.1 - R * n.1| ≤ R ∧ 2 * |x.2 - R * n.2| ≤ R := by
  unfold Win; rw [mem_filter, and_iff_right_iff_imp]
  rintro ⟨h1, h2⟩
  have h1 : |x.1 - R * n.1| ≤ R := by have := abs_nonneg (x.1 - R * n.1); omega
  have h2 : |x.2 - R * n.2| ≤ R := by have := abs_nonneg (x.2 - R * n.2); omega
  rw [abs_le] at h1 h2; rw [mem_product, mem_Icc, mem_Icc]; omega

theorem shift_count (m : ℕ) {d : ℤ} (hd : 2 * |d| ≤ m) : m ≤ 2 * ((Ico (0 : ℤ) m).filter fun u => u + d ∈ Ico (0 : ℤ) m).card := by
  have e : (Ico (0 : ℤ) m).filter (fun u => u + d ∈ Ico (0 : ℤ) m) = Ico (max 0 (-d)) (min m (m - d)) := by
    ext u; simp only [mem_filter, mem_Ico]; omega
  rw [e, Int.card_Ico]; have := abs_le.1 (show |d| ≤ |d| from le_rfl); omega

theorem box_mass {w : Cell → ℝ} (h0 : ∀ x, 0 ≤ w x) (he : ∀ x, w (-x) = w x) (hp : ∀ S : Finset Cell, PosF S fun x y => w (x - y)) {m : ℕ} (hm : 1 ≤ m) (n : Cell) :
    ∑ x ∈ Win m n, w x ≤ 4 * chiR w m := by
  classical
  let B : Finset Cell := Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m
  have hBc : (B.card : ℝ) = m ^ 2 := by simp [B]; ring
  set b : Cell := (m * n.1, m * n.2) with hb
  let T : Cell → ℝ := fun b => ∑ u ∈ B, ∑ u' ∈ B, w (u - u' + b)
  -- positivity
  have h1 : T b ≤ T 0 := by
    have h2 := (hp ((B ×ˢ (univ : Finset Bool)).image fun p => p.1 + if p.2 then b else 0)).fam (X := fun p : Cell × Bool => p.1 + if p.2 then b else 0) (T := B ×ˢ univ) fun p => if p.2 then -1 else 1
    simp only [sum_product, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, add_zero] at h2
    have e : ∑ u ∈ B, (∑ u' ∈ B, ((-1 : ℝ) * -1 * w (u + b - (u' + b)) + -1 * 1 * w (u + b - u')) + ∑ u' ∈ B, (1 * -1 * w (u - (u' + b)) + 1 * 1 * w (u - u'))) = 2 * T 0 - 2 * T b := by
      have a1 : ∑ u ∈ B, ∑ u' ∈ B, w (u - (u' + b)) = T b := by
        rw [sum_comm]; refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_
        rw [← he]; congr 1; abel
      have a2 : ∑ u ∈ B, ∑ u' ∈ B, w (u + b - u') = T b := sum_congr rfl fun u _ => sum_congr rfl fun u' _ => by congr 1; abel
      have a3 : ∑ u ∈ B, ∑ u' ∈ B, w (u + b - (u' + b)) = T 0 := sum_congr rfl fun u _ => sum_congr rfl fun u' _ => by congr 1; abel
      have a4 : ∑ u ∈ B, ∑ u' ∈ B, w (u - u') = T 0 := sum_congr rfl fun u _ => sum_congr rfl fun u' _ => by rw [add_zero]
      simp only [sum_add_distrib, ← mul_sum, a1, a2, a3, a4]; ring
    rw [e] at h2; linarith
  -- the upper bound
  have h2 : T 0 ≤ m ^ 2 * chiR w m := by
    rw [← hBc, ← nsmul_eq_mul]
    simp only [T]; rw [sum_comm]
    refine sum_le_card_nsmul _ _ _ fun u' hu' => ?_
    unfold chiR
    rw [← sum_image (s := B) (g := fun u => u - u' + 0) (f := w) fun x _ y _ h => by simpa using h]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => h0 _
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    simp only [B, mem_product, mem_Ico, mem_Icc, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at *; omega
  -- the lower bound
  have h3 : (m : ℝ) ^ 2 / 4 * ∑ x ∈ Win m n, w x ≤ T b := by
    have e : T b = ∑ x ∈ (B ×ˢ B).image (fun p => p.1 - p.2 + b), (((B ×ˢ B).filter fun p => p.1 - p.2 + b = x).card : ℝ) * w x := by
      simp only [T]; rw [← sum_product', sum_comp w fun p : Cell × Cell => p.1 - p.2 + b]
      exact sum_congr rfl fun x _ => by rw [nsmul_eq_mul]
    have hc : ∀ x ∈ Win m n, m ^ 2 ≤ 4 * ((B ×ˢ B).filter fun p => p.1 - p.2 + b = x).card := fun x hx => by
      obtain ⟨g1, g2⟩ := mem_Win.1 hx
      have c1 := shift_count m g1; have c2 := shift_count m g2
      have c3 : (((Ico (0 : ℤ) m).filter fun u => u + (x.1 - m * n.1) ∈ Ico (0 : ℤ) m) ×ˢ ((Ico (0 : ℤ) m).filter fun u => u + (x.2 - m * n.2) ∈ Ico (0 : ℤ) m)).card ≤ ((B ×ˢ B).filter fun p => p.1 - p.2 + b = x).card := by
        refine card_le_card_of_injOn (fun u : Cell => (u + (x - b), u)) (fun u hu => ?_) fun u _ v _ h => (Prod.mk.inj h).2
        have hu := mem_coe.1 hu
        refine mem_coe.2 (mem_filter.2 ⟨?_, by simp only; abel⟩)
        simp only [B, hb, mem_product, mem_filter, mem_Ico, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; tauto
      rw [card_product] at c3; nlinarith
    rw [e, mul_sum]
    have hsub : Win m n ⊆ (B ×ˢ B).image fun p => p.1 - p.2 + b := fun x hx => by
      have := hc x hx
      have h4 : ((B ×ˢ B).filter fun p => p.1 - p.2 + b = x).Nonempty := by rw [← card_pos]; by_contra h; have : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm; omega
      obtain ⟨p, hp⟩ := h4; exact mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 x))
    refine mul_le_mul_of_nonneg_right ?_ (h0 x)
    have : (m : ℝ) ^ 2 ≤ 4 * ((B ×ˢ B).filter fun p => p.1 - p.2 + b = x).card := by exact_mod_cast hc x hx
    linarith
  have hm0 : (0 : ℝ) < m ^ 2 := by positivity
  have h4 : (m : ℝ) ^ 2 * ∑ x ∈ Win m n, w x ≤ m ^ 2 * (4 * chiR w m) := by linarith
  exact le_of_mul_le_mul_left h4 hm0

/-! ### the frames -/

/-- the coordinates of a cell in the two frames (for the diagonal frame without the factor `1/√2`) -/
def fA (b : Bool) (x : Cell) : ℤ := if b then x.1 - x.2 else x.1
def fB (b : Bool) (x : Cell) : ℤ := if b then x.1 + x.2 else x.2
def fE (b : Bool) (x : Cell) : ℤ × ℤ := (fA b x, fB b x)
/-- the reflections of the coordinates -/
def rA (b : Bool) (x : Cell) : Cell := if b then (x.2, x.1) else (-x.1, x.2)
def rB (b : Bool) (x : Cell) : Cell := if b then (-x.2, -x.1) else (x.1, -x.2)
theorem fE_inj (b : Bool) : Function.Injective (fE b) := fun x y h => by
  cases b <;> simp only [fE, fA, fB, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false] at h <;> ext <;> omega
theorem rA_inv (b : Bool) : Function.Involutive (rA b) := fun x => by cases b <;> simp [rA]
theorem rB_inv (b : Bool) : Function.Involutive (rB b) := fun x => by cases b <;> simp [rB]
theorem rA_f (b : Bool) (x : Cell) : fA b (rA b x) = -fA b x ∧ fB b (rA b x) = fB b x := by cases b <;> simp [rA, fA, fB]; ring
theorem rB_f (b : Bool) (x : Cell) : fA b (rB b x) = fA b x ∧ fB b (rB b x) = -fB b x := by cases b <;> simp [rB, fA, fB] <;> ring

theorem D4l.neg {g : Cell → ℝ} (h : D4l g) (x : Cell) : g (-x) = g x := by
  have := (h (-x.2, x.1)).1; rw [(h x).1] at this; exact this
theorem D4l.rA {g : Cell → ℝ} (h : D4l g) (b : Bool) (x : Cell) : g (LS.rA b x) = g x := by
  cases b
  · have := h.neg (x.1, -x.2); rw [(h x).2] at this; simpa [LS.rA] using this
  · have := (h (x.1, -x.2)).1; rw [(h x).2] at this; simpa [LS.rA] using this
theorem D4l.rB {g : Cell → ℝ} (h : D4l g) (b : Bool) (x : Cell) : g (LS.rB b x) = g x := by
  cases b
  · simpa [LS.rB] using (h x).2
  · have h1 := h.rA true x; have h2 := h.neg (x.2, x.1); simp only [LS.rA, if_true] at h1; rw [h1] at h2; simpa [LS.rB] using h2

/-- the damped function -/
def dG (b : Bool) (r : ℝ) (g : Cell → ℝ) (x : Cell) : ℝ := g x * r ^ ((fA b x).natAbs + (fB b x).natAbs)

variable {g : Cell → ℝ} {r : ℝ}

theorem dG_nn (h : ∀ x, 0 ≤ g x) (h0 : 0 < r) (b : Bool) (x : Cell) : 0 ≤ dG b r g x := mul_nonneg (h x) (by positivity)
theorem dG_le (h : ∀ x, 0 ≤ g x) (h0 : 0 < r) (h1 : r ≤ 1) (b : Bool) (x : Cell) : dG b r g x ≤ g x := mul_le_of_le_one_right (h x) (pow_le_one₀ h0.le h1)
theorem dG_D4 (h : D4l g) (b : Bool) : D4l (dG b r g) := fun x => by
  constructor
  · unfold dG; rw [(h x).1]; congr 2; cases b <;> simp only [fA, fB, if_true, Bool.false_eq_true, if_false] <;> omega
  · unfold dG; rw [(h x).2]; congr 2; cases b <;> simp only [fA, fB, if_true, Bool.false_eq_true, if_false] <;> omega

theorem RP.p1 (h : RP g) (S : Finset Cell) : PosF S fun x y => g (x - y) := fun c => (h S c).1
theorem RP.p2 (h : RP g) (b : Bool) (S : Finset Cell) (hS : ∀ x ∈ S, 0 ≤ fA b x) : PosF S fun x y => g (x - rA b y) := fun c => by
  cases b
  · exact (h S c).2.1 fun x hx => by simpa [fA] using hS x hx
  · exact (h S c).2.2 fun x hx => by have := hS x hx; simp only [fA, if_true] at this; omega

theorem g_le_zero (h : RP g) (hD : D4l g) (x : Cell) : |g x| ≤ g 0 := by
  classical
  have key : ∀ s : ℝ, 0 ≤ (1 + s ^ 2) * g 0 + 2 * s * g x := fun s => by
    have h1 := ((h.p1 (({false, true} : Finset Bool).image fun b => if b then x else 0)).fam (X := fun b : Bool => if b then x else 0)) fun b => if b then s else 1
    simp at h1; rw [hD.neg] at h1; linarith
  have a := key 1; have b := key (-1); rw [abs_le]; constructor <;> linarith

theorem dG_p1 (h : RP g) (h0 : 0 < r) (h1 : r ≤ 1) (b : Bool) (S : Finset Cell) : PosF S fun x y => dG b r g (x - y) := fun c => by
  have := ((h.p1 S).damp (fA b) h0 h1).damp (fB b) h0 h1 c
  refine this.trans (le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_))
  simp only [dG]; rw [pow_add, show fA b (x - y) = fA b x - fA b y by cases b <;> simp [fA]; ring, show fB b (x - y) = fB b x - fB b y by cases b <;> simp [fB]; ring]; ring

theorem dG_p2 (h : RP g) (h0 : 0 < r) (h1 : r ≤ 1) (b : Bool) (S : Finset Cell) (hS : ∀ x ∈ S, 0 ≤ fA b x) : PosF S fun x y => dG b r g (x - rA b y) := fun c => by
  have := ((h.p2 b S hS).damp (fB b) h0 h1) fun x => c x * r ^ (fA b x).natAbs
  refine this.trans (le_of_eq (sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_))
  have a := hS x hx; have a' := hS y hy
  have e1 : (fA b (x - rA b y)).natAbs = (fA b x).natAbs + (fA b y).natAbs := by cases b <;> simp only [fA, rA, if_true, Bool.false_eq_true, if_false, Prod.fst_sub, Prod.snd_sub] at * <;> omega
  have e2 : fB b (x - rA b y) = fB b x - fB b y := by cases b <;> simp only [fB, rA, if_true, Bool.false_eq_true, if_false, Prod.fst_sub, Prod.snd_sub]; ring
  simp only [dG]; rw [e1, e2, pow_add, pow_add]; ring

theorem dG_sum (h : RP g) (hD : D4l g) (hg : ∀ x, 0 ≤ g x) (h0 : 0 < r) (h1 : r < 1) (b : Bool) : Summable (dG b r g) := by
  have hs : Summable fun n : ℤ => r ^ n.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using summable_geometric_of_lt_one h0.le h1
  have h2 : Summable fun p : ℤ × ℤ => r ^ p.1.natAbs * r ^ p.2.natAbs := hs.mul_of_nonneg hs (fun _ => by positivity) fun _ => by positivity
  refine Summable.of_nonneg_of_le (dG_nn hg h0 b) (fun x => ?_) ((h2.comp_injective (fE_inj b)).mul_left (g 0))
  unfold dG; rw [pow_add]; exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (g_le_zero h hD x)) (by positivity)

/-- the kernel in the coordinates of the frame -/
noncomputable def Hk (b : Bool) (w : Cell → ℝ) : ℤ × ℤ → ℝ := Function.extend (fE b) w 0
theorem Hk_E (b : Bool) (w : Cell → ℝ) (x : Cell) : Hk b w (fE b x) = w x := (fE_inj b).extend_apply _ _ _
theorem Hk_0 (b : Bool) (w : Cell → ℝ) {p : ℤ × ℤ} (h : ¬ ∃ x, fE b x = p) : Hk b w p = 0 := by unfold Hk; rw [Function.extend_apply' _ _ _ h]; rfl

theorem Hk_ker (h : RP g) (hD : D4l g) (hg : ∀ x, 0 ≤ g x) (h0 : 0 < r) (h1 : r < 1) (b : Bool) : Ker (Hk b (dG b r g)) where
  nn p := by
    by_cases hp : ∃ x, fE b x = p
    · obtain ⟨x, rfl⟩ := hp; rw [Hk_E]; exact dG_nn hg h0 b x
    · rw [Hk_0 b _ hp]
  sum := (summable_extend_zero (fE_inj b)).2 (dG_sum h hD hg h0 h1 b)
  ea a c := by
    have key : ∀ a c : ℤ, (∃ x, fE b x = (a, c)) → Hk b (dG b r g) (-a, c) = Hk b (dG b r g) (a, c) := by
      rintro a c ⟨x, hx⟩
      have h2 : fE b (rA b x) = (-a, c) := by
        simp only [fE, Prod.mk.injEq] at hx ⊢; rw [(rA_f b x).1, (rA_f b x).2, hx.1, hx.2]; exact ⟨rfl, rfl⟩
      rw [← hx, ← h2, Hk_E, Hk_E, (dG_D4 hD b).rA]
    by_cases hp : ∃ x, fE b x = (a, c)
    · exact key a c hp
    · by_cases hq : ∃ x, fE b x = (-a, c)
      · have := key (-a) c hq; rw [neg_neg] at this; exact this.symm
      · rw [Hk_0 b _ hp, Hk_0 b _ hq]
  rp S c hS := by
    classical
    -- every point is a lattice point or its neighbour
    have hex : ∀ p : ℤ × ℤ, ∃ x : Cell, ∃ j : Bool, p = fE b x + (0, if j then 1 else 0) ∧ (b = false → j = false) := fun p => by
      cases b
      · exact ⟨p, false, by simp [fE, fA, fB], fun _ => rfl⟩
      · rcases Int.even_or_odd' (p.1 + p.2) with ⟨m, hm | hm⟩
        · exact ⟨(m, m - p.1), false, by simp only [fE, fA, fB]; ext <;> simp; omega, fun h => by cases h⟩
        · exact ⟨(m, m - p.1), true, by simp only [fE, fA, fB]; ext <;> simp; omega, fun h => by cases h⟩
    choose X J hX hJ using hex
    have hA : ∀ p, fA b (X p) = p.1 := fun p => by have := congrArg Prod.fst (hX p); simpa [fE] using this.symm
    have hB : ∀ p, p.2 = fB b (X p) + if J p then 1 else 0 := fun p => by have := congrArg Prod.snd (hX p); simpa [fE] using this
    have e1 : ∀ p q, J p = J q → Hk b (dG b r g) (p.1 + q.1, p.2 - q.2) = dG b r g (X p - rA b (X q)) := fun p q hpq => by
      rw [← Hk_E b (dG b r g) (X p - rA b (X q))]; congr 1
      have a := hA p; have a' := hA q; have b1 := hB p; have b2 := hB q
      rw [hpq] at b1
      have c1 := rA_f b (X q)
      have d1 : fA b (X p - rA b (X q)) = fA b (X p) - fA b (rA b (X q)) := by cases b <;> simp [fA]; ring
      have d2 : fB b (X p - rA b (X q)) = fB b (X p) - fB b (rA b (X q)) := by cases b <;> simp [fB]; ring
      simp only [fE, d1, d2, c1.1, c1.2]; ext <;> simp only <;> omega
    have e2 : ∀ p q, J p ≠ J q → Hk b (dG b r g) (p.1 + q.1, p.2 - q.2) = 0 := fun p q hpq => by
      refine Hk_0 b _ ?_
      rintro ⟨x, hx⟩
      cases b
      · exact hpq ((hJ p rfl).trans (hJ q rfl).symm)
      · have a := hA p; have a' := hA q; have b1 := hB p; have b2 := hB q
        simp only [fE, fA, fB, if_true, Prod.mk.injEq] at hx a a' b1 b2
        cases hp : J p <;> cases hq : J q <;> simp only [hp, hq, if_true, Bool.false_eq_true, if_false] at b1 b2 <;> first | exact hpq (hp.trans hq.symm) | omega
    have e3 : ∑ p ∈ S, ∑ q ∈ S, c p * c q * Hk b (dG b r g) (p.1 + q.1, p.2 - q.2) = ∑ j : Bool, ∑ p ∈ S.filter (fun p => J p = j), ∑ q ∈ S.filter (fun p => J p = j), c p * c q * dG b r g (X p - rA b (X q)) := by
      rw [← sum_fiberwise_of_maps_to (s := S) (t := univ) (g := J) fun _ _ => mem_univ _]
      refine sum_congr rfl fun j _ => sum_congr rfl fun p hp => ?_
      rw [sum_filter]; refine sum_congr rfl fun q _ => ?_
      have hp := (mem_filter.1 hp).2
      split_ifs with hq
      · rw [e1 p q (hp.trans hq.symm)]
      · rw [e2 p q fun h => hq (h.symm.trans hp), mul_zero]
    rw [e3]
    refine sum_nonneg fun j _ => ?_
    exact (dG_p2 h h0 h1.le b ((S.filter fun p => J p = j).image X) fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; rw [hA]; exact hS p (mem_filter.1 hp).1).fam (X := X) c

/-! ### the Fourier transform of the rescaled measure -/

noncomputable def sc (b : Bool) : ℝ := if b then 1 / Real.sqrt 2 else 1
theorem sc_pos (b : Bool) : 0 < sc b := by unfold sc; split_ifs <;> positivity
theorem ip_frame (b : Bool) (ω k : ℝ) (x : Cell) : ip (ω * fn b + k * fe b) (pt x) = sc b * (ω * fA b x + k * fB b x) := by
  have h2 : (Real.sqrt 2) ≠ 0 := by positivity
  cases b
  · simp [ip, fn, fe, pt, sc, fA, fB]
  · have e1 : ((ω : ℂ) * fn true + k * fe true).re = (ω + k) / Real.sqrt 2 := by
      simp [fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
    have e2 : ((ω : ℂ) * fn true + k * fe true).im = (-ω + k) / Real.sqrt 2 := by
      simp [fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
    unfold ip; rw [e1, e2]; simp only [pt, sc, fA, fB, if_true]; push_cast; field_simp; ring

theorem FT_frame {w : Cell → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable w) (hD : D4l w) (R : ℝ) (b : Bool) (ω k : ℝ) :
    FT (lm w R) (ω * fn b + k * fe b) = (Fk (Hk b w) (sc b / R * ω) (sc b / R * k) : ℝ) := by
  set α : Cell → ℝ := fun x => sc b / R * ω * fA b x with hα
  set β : Cell → ℝ := fun x => sc b / R * k * fB b x with hβ
  have hcs : ∀ f : Cell → ℝ, (∀ x, |f x| ≤ 1) → Summable fun x => w x * f x := fun f hf => by
    refine Summable.of_norm_bounded hs fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]; exact mul_le_of_le_one_right (hw x) (hf x)
  have hAn : ∀ x, α (rA b x) = -α x ∧ β (rA b x) = β x := fun x => by simp only [hα, hβ]; rw [(rA_f b x).1, (rA_f b x).2]; push_cast; constructor <;> ring
  have hBn : ∀ x, α (rB b x) = α x ∧ β (rB b x) = -β x := fun x => by simp only [hα, hβ]; rw [(rB_f b x).1, (rB_f b x).2]; push_cast; constructor <;> ring
  have odd : ∀ {e : Cell → Cell}, Function.Involutive e → (∀ x, w (e x) = w x) → ∀ f : Cell → ℝ, (∀ x, f (e x) = -f x) → ∑' x, w x * f x = 0 := fun {e} he hwe f hf => by
    have h1 := (Function.Involutive.toPerm e he).tsum_eq fun x => w x * f x
    have h2 : ∑' x, w (e x) * f (e x) = ∑' x, w x * f x := h1
    simp_rw [hwe, hf, mul_neg] at h2; rw [tsum_neg] at h2; linarith
  have hexp : ∀ x, Complex.exp (-(I * ip (ω * fn b + k * fe b) (pt x / R))) = ((Real.cos (α x) * Real.cos (β x) - Real.sin (α x) * Real.sin (β x) : ℝ) : ℂ) - (Real.sin (α x) * Real.cos (β x) + Real.cos (α x) * Real.sin (β x) : ℝ) * I := fun x => by
    have e1 : ip (ω * fn b + k * fe b) (pt x / R) = α x + β x := by
      have : ip (ω * fn b + k * fe b) (pt x / R) = ip (ω * fn b + k * fe b) (pt x) / R := by simp only [ip, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
      rw [this, ip_frame]; simp only [hα, hβ]; ring
    rw [e1, show -(I * ((α x + β x : ℝ) : ℂ)) = ((-(α x + β x) : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_add]; simp [-Complex.ofReal_mul, -Complex.ofReal_sub, -Complex.ofReal_add]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_add]; simp [-Complex.ofReal_mul, -Complex.ofReal_sub, -Complex.ofReal_add]
  have h1 := (lm_int hw R (f := fun x : ℂ => Complex.exp (-(I * ip (ω * fn b + k * fe b) x))) (by
    refine hs.congr fun x => ?_
    rw [show -(I * ((ip (ω * fn b + k * fe b) (pt x / R) : ℝ) : ℂ)) = ((-ip (ω * fn b + k * fe b) (pt x / R) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])).2
  have c1 : ∀ x y : ℝ, |Real.cos x * Real.cos y| ≤ 1 := fun x y => by rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have c2 : ∀ x y : ℝ, |Real.sin x * Real.sin y| ≤ 1 := fun x y => by rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have c3 : ∀ x y : ℝ, |Real.sin x * Real.cos y| ≤ 1 := fun x y => by rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have c4 : ∀ x y : ℝ, |Real.cos x * Real.sin y| ≤ 1 := fun x y => by rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have s1 := (hcs (fun x => Real.cos (α x) * Real.cos (β x)) fun x => c1 _ _).hasSum
  have s2 := (hcs (fun x => Real.sin (α x) * Real.sin (β x)) fun x => c2 _ _).hasSum
  have s3 := (hcs (fun x => Real.sin (α x) * Real.cos (β x)) fun x => c3 _ _).hasSum
  have s4 := (hcs (fun x => Real.cos (α x) * Real.sin (β x)) fun x => c4 _ _).hasSum
  rw [odd (rA_inv b) (hD.rA b) _ fun x => by rw [(hAn x).1, (hAn x).2, Real.sin_neg]; ring] at s2 s3
  rw [odd (rB_inv b) (hD.rB b) _ fun x => by rw [(hBn x).1, (hBn x).2, Real.sin_neg]; ring] at s4
  have h2 : HasSum (fun x => w x • Complex.exp (-(I * ip (ω * fn b + k * fe b) (pt x / R)))) (((∑' x, w x * (Real.cos (α x) * Real.cos (β x)) - 0 : ℝ) : ℂ) - ((0 + 0 : ℝ) : ℂ) * I) := by
    refine ((Complex.hasSum_ofReal.2 (s1.sub s2)).sub ((Complex.hasSum_ofReal.2 (s3.add s4)).mul_right I)).congr_fun fun x => ?_
    rw [hexp, Complex.real_smul]; push_cast; ring
  unfold FT
  rw [h1.unique h2]
  have h3 : Fk (Hk b w) (sc b / R * ω) (sc b / R * k) = ∑' x, w x * (Real.cos (α x) * Real.cos (β x)) := by
    unfold Fk
    rw [← (fE_inj b).tsum_eq (f := fun x : ℤ × ℤ => Hk b w x * (Real.cos (sc b / R * ω * x.1) * Real.cos (sc b / R * k * x.2))) fun p hp => ?_]
    · refine tsum_congr fun x => ?_; rw [Hk_E]; rfl
    · by_contra hc; exact hp (by simp only; rw [Hk_0 b w fun ⟨x, hx⟩ => hc ⟨x, hx⟩, zero_mul])
  rw [h3]; push_cast; ring

end Fences.LS
