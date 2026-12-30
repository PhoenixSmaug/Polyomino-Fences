import Fences.LsH1

/-! [Theorem 14.2], (ii) => (i), conclusion -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

/-- widths of a polygon that is close to a disc after scaling -/
theorem widths {n : ℕ} {d : RD} (_hd : d.n = n) {ω : ℝ} (hω : 0 < ω) {q s : ℝ} (hs0 : 0 ≤ s) (hq : 0 < q) (hωq : 4 * ω * q < 1) {c₀ : ℂ}
    (hK : Metric.hausdorffDist ((fun u : ℂ => ((s⁻¹ : ℝ) : ℂ) * u) '' d.K) (Metric.closedBall c₀ (1 / q)) ≤ ω) :
    0 < s ∧ (∀ φ : ℝ, ∀ j ≤ d.N, ∀ k ≤ d.N, ip (ps d.v j) (Complex.exp (φ * I)) - ip (ps d.v k) (Complex.exp (φ * I)) ≤ s * (2 / q + 4 * ω)) ∧
    ∀ φ : ℝ, ∃ j k, s * (2 / q - 4 * ω) ≤ ip (ps d.v j) (Complex.exp (φ * I)) - ip (ps d.v k) (Complex.exp (φ * I)) := by
  obtain ⟨c, hhull⟩ := d.h.hull
  have hfin : {x | ∃ j ≤ d.N, x = c + ps d.v j}.Finite := by
    refine ((range (d.N + 1)).image fun j => c + ps d.v j).finite_toSet.subset ?_
    rintro x ⟨j, hj, rfl⟩; exact mem_coe.2 (mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩)
  have hKc : IsCompact d.K := by rw [hhull]; exact hfin.isCompact_convexHull (𝕜 := ℝ)
  have hKne : d.K.Nonempty := by rw [hhull]; exact ⟨_, subset_convexHull ℝ _ ⟨0, Nat.zero_le _, rfl⟩⟩
  set S := (fun u : ℂ => ((s⁻¹ : ℝ) : ℂ) * u) '' d.K with hS
  have hSc : IsCompact S := hKc.image (by fun_prop)
  have hBne : (Metric.closedBall c₀ (1 / q)).Nonempty := ⟨c₀, Metric.mem_closedBall_self (by positivity)⟩
  have hedist : Metric.hausdorffEDist S (Metric.closedBall c₀ (1 / q)) ≠ ⊤ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hKne.image _) hBne hSc.isBounded Metric.isBounded_closedBall
  have hlt : Metric.hausdorffDist S (Metric.closedBall c₀ (1 / q)) < 2 * ω := by linarith
  have near1 : ∀ x ∈ S, ∃ y ∈ Metric.closedBall c₀ (1 / q), dist x y < 2 * ω := fun x hx => Metric.exists_dist_lt_of_hausdorffDist_lt hx hlt hedist
  have near2 : ∀ y ∈ Metric.closedBall c₀ (1 / q), ∃ x ∈ S, dist x y < 2 * ω := fun y hy => Metric.exists_dist_lt_of_hausdorffDist_lt' hy hlt hedist
  have hun : ∀ φ : ℝ, ‖Complex.exp (φ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have ipu : ∀ (x y : ℂ) (φ : ℝ), |ip x (Complex.exp (φ * I)) - ip y (Complex.exp (φ * I))| ≤ dist x y := fun x y φ => by
    have h1 := ip_leb (x - y) (Complex.exp (φ * I)); have h2 := ip_leb (y - x) (Complex.exp (φ * I))
    rw [hun, mul_one] at h1 h2
    have e1 : ip (x - y) (Complex.exp (φ * I)) = ip x (Complex.exp (φ * I)) - ip y (Complex.exp (φ * I)) := by simp [ip]; ring
    have e2 : ip (y - x) (Complex.exp (φ * I)) = ip y (Complex.exp (φ * I)) - ip x (Complex.exp (φ * I)) := by simp [ip]; ring
    rw [e1] at h1; rw [e2, norm_sub_rev] at h2
    rw [dist_eq_norm, abs_le]; constructor <;> linarith
  -- points of `S` in both directions
  have ext : ∀ φ : ℝ, (∃ x ∈ S, ip c₀ (Complex.exp (φ * I)) + 1 / q - 2 * ω ≤ ip x (Complex.exp (φ * I))) ∧ ∃ x ∈ S, ip x (Complex.exp (φ * I)) ≤ ip c₀ (Complex.exp (φ * I)) - 1 / q + 2 * ω := fun φ => by
    have hself : ip (Complex.exp (φ * I)) (Complex.exp (φ * I)) = 1 := by
      have : ip (Complex.exp (φ * I)) (Complex.exp (φ * I)) = ‖Complex.exp (φ * I)‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; rfl
      rw [this, hun]; norm_num
    constructor
    · obtain ⟨x, hx, hd⟩ := near2 (c₀ + (1 / q : ℝ) * Complex.exp (φ * I)) (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      refine ⟨x, hx, ?_⟩
      have h1 := (abs_le.1 (ipu x (c₀ + (1 / q : ℝ) * Complex.exp (φ * I)) φ)).1
      rw [ip_add, ip_smul, hself] at h1; linarith
    · obtain ⟨x, hx, hd⟩ := near2 (c₀ + (-(1 / q) : ℝ) * Complex.exp (φ * I)) (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)])
      refine ⟨x, hx, ?_⟩
      have h1 := (abs_le.1 (ipu x (c₀ + (-(1 / q) : ℝ) * Complex.exp (φ * I)) φ)).2
      rw [ip_add, ip_smul, hself] at h1; linarith
  have h1q : 4 * ω < 1 / q := by rw [lt_div_iff₀ hq]; exact hωq
  have hs : 0 < s := by
    rcases hs0.eq_or_lt with h | h
    · exfalso
      obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := ext 0
      rw [hS, ← h] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
      simp only [inv_zero, Complex.ofReal_zero, zero_mul] at h1 h2; linarith
    · exact h
  have hmem : ∀ j ≤ d.N, c + ps d.v j ∈ d.K := fun j hj => by rw [hhull]; exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  refine ⟨hs, fun φ j hj k hk => ?_, fun φ => ?_⟩
  · obtain ⟨x, hx, hdx⟩ := near1 _ ⟨_, hmem j hj, rfl⟩
    obtain ⟨y, hy, hdy⟩ := near1 _ ⟨_, hmem k hk, rfl⟩
    have a1 := (abs_le.1 (ipu (((s⁻¹ : ℝ) : ℂ) * (c + ps d.v j)) x φ)).2
    have a2 := (abs_le.1 (ipu (((s⁻¹ : ℝ) : ℂ) * (c + ps d.v k)) y φ)).1
    have a3 := (abs_le.1 (ipu x c₀ φ)).2; have a4 := (abs_le.1 (ipu y c₀ φ)).1
    rw [Metric.mem_closedBall] at hx hy
    simp only at hdx hdy
    rw [ip_smul, ip_add] at a1 a2
    have h3 : s⁻¹ * (ip (ps d.v j) (Complex.exp (φ * I)) - ip (ps d.v k) (Complex.exp (φ * I))) ≤ 2 / q + 4 * ω := by
      have : 2 / q = 1 / q + 1 / q := by ring
      rw [this]; linarith
    rwa [inv_mul_le_iff₀ hs] at h3
  · obtain ⟨⟨_, ⟨x, hx, rfl⟩, h1⟩, _, ⟨y, hy, rfl⟩, h2⟩ := ext φ
    simp only at h1 h2
    rw [ip_smul] at h1 h2
    -- vertices
    have hv1 : ∃ j, ip x (Complex.exp (φ * I)) ≤ ip (c + ps d.v j) (Complex.exp (φ * I)) := by
      by_contra hcon
      push Not at hcon
      have : d.K ⊆ {z | ip z (Complex.exp (φ * I)) < ip x (Complex.exp (φ * I))} := by
        rw [hhull]; refine convexHull_min ?_ ?_
        · rintro z ⟨j, -, rfl⟩; exact hcon j
        · intro z hz z' hz' a b ha hb hab
          have e : ip (a • z + b • z') (Complex.exp (φ * I)) = a * ip z (Complex.exp (φ * I)) + b * ip z' (Complex.exp (φ * I)) := by simp [ip]; ring
          show ip _ _ < _
          rw [e]
          have e2 : ip x (Complex.exp (φ * I)) = a * ip x (Complex.exp (φ * I)) + b * ip x (Complex.exp (φ * I)) := by rw [← add_mul, hab, one_mul]
          rw [e2]
          rcases ha.eq_or_lt with h | h
          · rw [← h] at hab ⊢; have : b = 1 := by linarith
            rw [this]; simpa using hz'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz h) (mul_le_mul_of_nonneg_left (le_of_lt hz') hb)
      exact lt_irrefl (ip x (Complex.exp (φ * I))) (this hx)
    have hv2 : ∃ j, ip (c + ps d.v j) (Complex.exp (φ * I)) ≤ ip y (Complex.exp (φ * I)) := by
      by_contra hcon
      push Not at hcon
      have : d.K ⊆ {z | ip y (Complex.exp (φ * I)) < ip z (Complex.exp (φ * I))} := by
        rw [hhull]; refine convexHull_min ?_ ?_
        · rintro z ⟨j, -, rfl⟩; exact hcon j
        · intro z hz z' hz' a b ha hb hab
          have e : ip (a • z + b • z') (Complex.exp (φ * I)) = a * ip z (Complex.exp (φ * I)) + b * ip z' (Complex.exp (φ * I)) := by simp [ip]; ring
          show _ < ip _ _
          rw [e]
          have e2 : ip y (Complex.exp (φ * I)) = a * ip y (Complex.exp (φ * I)) + b * ip y (Complex.exp (φ * I)) := by rw [← add_mul, hab, one_mul]
          rw [e2]
          rcases ha.eq_or_lt with h | h
          · rw [← h] at hab ⊢; have : b = 1 := by linarith
            rw [this]; simpa using hz'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz h) (mul_le_mul_of_nonneg_left (le_of_lt hz') hb)
      exact lt_irrefl (ip y (Complex.exp (φ * I))) (this hy)
    obtain ⟨j, hj⟩ := hv1; obtain ⟨k, hk⟩ := hv2
    refine ⟨j, k, ?_⟩
    rw [ip_add] at hj hk
    have h3 : 2 / q - 4 * ω ≤ s⁻¹ * (ip x (Complex.exp (φ * I)) - ip y (Complex.exp (φ * I))) := by
      have : 2 / q = 1 / q + 1 / q := by ring
      rw [this]; linarith
    rw [le_inv_mul_iff₀ hs] at h3; linarith

/-- the quadratic form for two choices on the fixed representatives -/
noncomputable def Qf (n : ℕ) (f g : Finset Cell → Tup) : ℝ := ∑ P ∈ freeSys n, ∑ Q ∈ freeSys n, ph (tv (f P)) (tv (g Q))

theorem Qf_cs {n : ℕ} {f g h : Finset Cell → Tup} (hf : ∀ P ∈ freeSys n, f P ∈ Op P) (hg : ∀ P ∈ freeSys n, g P ∈ Op P) (hh : ∀ P ∈ freeSys n, h P ∈ Op P) {t : ℝ} (ht : 0 ≤ t) :
    (Qf n f f + 2 * t * Qf n f g + t ^ 2 * Qf n g g) * Qf n h h ≤ (Qf n f h + t * Qf n g h) ^ 2 := by
  classical
  set S := freeSys n
  let sl : Tup → ℝ := fun t => (t.c : ℝ) / t.a
  let r : Tup → ℝ := fun t => (t.a : ℝ) / 2
  have shp : ∀ {f : Finset Cell → Tup}, (∀ P ∈ S, f P ∈ Op P) → ∀ P ∈ S, (f P).c ≤ (f P).a := fun hf P hP => (op_shape (fs_poly hP) (hf P hP)).ca
  have h01 : ∀ {f : Finset Cell → Tup}, (∀ P ∈ S, f P ∈ Op P) → ∀ P ∈ S, 0 ≤ sl (f P) ∧ sl (f P) ≤ 1 := fun hf P hP => ⟨by simp only [sl]; positivity, div_le_one_of_le₀ (by exact_mod_cast shp hf P hP) (by positivity)⟩
  have hph : ∀ s t : Tup, s.c ≤ s.a → t.c ≤ t.a → ph (tv s) (tv t) = r s * r t * (1 + max (sl s) (sl t)) := fun s t h1 h2 => by
    have hac : ∀ s : Tup, s.c ≤ s.a → (s.a : ℝ) * sl s = s.c := fun s h => by
      simp only [sl]
      rcases Nat.eq_zero_or_pos s.a with h' | h'
      · rw [h'] at h; rw [h', Nat.le_zero.1 h]; simp
      · have : (s.a : ℝ) ≠ 0 := by exact_mod_cast h'.ne'
        field_simp
    have a1 := hac s h1; have a2 := hac t h2
    have p : 0 ≤ r s * r t := by simp only [r]; positivity
    rw [mul_add, mul_one, mul_max_of_nonneg _ _ p]
    unfold ph tv; simp only
    rw [← max_add_add_left, max_comm]
    congr 1
    · simp only [r]; rw [← a1]; ring
    · simp only [r]; rw [← a2]; ring
  let a : Bool × Finset Cell → ℝ := fun x => if x.1 then t * r (g x.2) else r (f x.2)
  let s : Bool × Finset Cell → ℝ := fun x => if x.1 then sl (g x.2) else sl (f x.2)
  have key := form_cs ((univ : Finset Bool) ×ˢ S) S a s (fun P => r (h P)) (fun P => sl (h P))
    (fun x hx => by have hx := (mem_product.1 hx).2; simp only [s]; split_ifs; exacts [h01 hg _ hx, h01 hf _ hx]) (h01 hh)
    (fun x _ => by simp only [a, r]; split_ifs <;> positivity) (fun P _ => by simp only [r]; positivity)
  have q1 : ∀ {f g : Finset Cell → Tup}, (∀ P ∈ S, f P ∈ Op P) → (∀ P ∈ S, g P ∈ Op P) → ∑ P ∈ S, ∑ Q ∈ S, r (f P) * r (g Q) * (1 + max (sl (f P)) (sl (g Q))) = Qf n f g := fun hf hg =>
    sum_congr rfl fun P hP => sum_congr rfl fun Q hQ => (hph _ _ (shp hf P hP) (shp hg Q hQ)).symm
  have sym : Qf n g f = Qf n f g := by
    unfold Qf; rw [sum_comm]; refine sum_congr rfl fun P hP => sum_congr rfl fun Q hQ => ?_
    rw [hph _ _ (shp hg Q hQ) (shp hf P hP), hph _ _ (shp hf P hP) (shp hg Q hQ), max_comm]; ring
  simp only [sum_product, Fintype.sum_bool, a, s, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib] at key
  rw [q1 hh hh] at key
  have p1 : ∀ {f g : Finset Cell → Tup}, (∀ P ∈ S, f P ∈ Op P) → (∀ P ∈ S, g P ∈ Op P) → ∀ x y : ℝ, ∑ P ∈ S, ∑ Q ∈ S, x * r (f P) * (y * r (g Q)) * (1 + max (sl (f P)) (sl (g Q))) = x * y * Qf n f g := fun hf hg x y => by
    rw [← q1 hf hg, mul_sum]; refine sum_congr rfl fun P _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun Q _ => by ring
  have e1 := p1 hg hg t t
  have e2 := p1 hg hf t 1; have e3 := p1 hf hg 1 t; have e4 := p1 hf hf 1 1; have e5 := p1 hg hh t 1; have e6 := p1 hf hh 1 1
  simp only [one_mul, mul_one] at e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, e5, e6, sym] at key
  linarith

end Fences.LS
