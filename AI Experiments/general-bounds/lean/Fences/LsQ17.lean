import Fences.LsQ16

/-! [Theorem 27.1] -/

namespace Fences.LS
open Filter Topology
open Complex (I)
open ComplexConjugate

variable {η z k : ℝ}

/-! ### the continued function -/

section fn
variable {K : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Dat E K z k) (U : E)

noncomputable def Dat.Num (l : ℂ) : ℂ := l * (D.D0 l * D.W (Rs D.Tc l U) + D.W (D.psi l) * D.e (Rs D.Tc l U))
/-- the part with the nonpositive powers -/
noncomputable def Dat.Aw (w : ℂ) : ℂ := Complex.exp (-(I * w)) * D.W (Rs D.T (Complex.exp (-(I * w))) U) - D.W U
noncomputable def Dat.gw (w : ℂ) : ℂ := D.Aw U w + D.Num U (Complex.exp (I * w)) / D.D0 (Complex.exp (I * w))

theorem Dat.norms (h0 : 0 < z) (h1 : z * (2 * (3 * K + K ^ 3)) ≤ 1) : ‖D.T‖ ≤ 1 / 2 ∧ ‖D.Tc‖ ≤ 1 / 2 := by
  have hK := D.hK
  obtain ⟨n1, n2, n3⟩ := D.nT
  have hK3 : 0 < K ^ 3 := by positivity
  have hz1 : z ≤ 1 := by nlinarith
  have z2 : z ^ 2 ≤ z := by nlinarith
  have z3 : z ^ 3 ≤ z := by nlinarith [mul_nonneg h0.le h0.le]
  have a1 : ‖D.T‖ ≤ 3 * K * z := by
    unfold Dat.T
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans ?_)
    have : K * z ^ 2 ≤ K * z := by gcongr
    have : K * z ^ 3 ≤ K * z := by gcongr
    linarith
  have a2 : ‖D.e.smulRight (D.T3 D.d)‖ ≤ K ^ 3 * z := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ K * (K * z ^ 3 * K) := mul_le_mul D.nd.2.2 (opb n3 D.nd.1) (norm_nonneg _) (by linarith)
      _ = K ^ 3 * z ^ 3 := by ring
      _ ≤ _ := by gcongr
  constructor
  · nlinarith
  · unfold Dat.Tc; refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans ?_); nlinarith

variable [CompleteSpace E]

/-- both sides of the formula agree for large `λ` -/
theorem Dat.Num_big (n1 : ‖D.T‖ ≤ 1 / 2) (n2 : ‖D.Tc‖ ≤ 1 / 2) {l : ℂ} (hl : 1 / 2 < ‖l‖) : D.Num U l / D.D0 l = l * D.W (Rs D.T l U) := by
  have r1 := reg_big (n1.trans_lt hl); have r2 := reg_big (n2.trans_lt hl)
  have h0 := D.D0_ne r1 r2
  have h1 := congrArg D.W (D.sherman r1 r2 U)
  simp only [map_add, map_smul, smul_eq_mul] at h1
  rw [div_eq_iff h0]; unfold Dat.Num
  rw [mul_comm (D.W (D.psi l)), ← h1]; ring

theorem Dat.series (n1 : ‖D.T‖ ≤ 1 / 2) {l : ℂ} (hl : 1 / 2 < ‖l‖) : HasSum (fun t : ℕ => (l⁻¹) ^ t * D.W ((D.T ^ t) U)) (l * D.W (Rs D.T l U)) := by
  have h0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := ((Rs_series (n1.trans_lt hl) U).mapL D.W).mul_left l
  refine h1.congr_fun fun t => ?_
  simp only [Function.comp, map_smul, smul_eq_mul]; rw [pow_succ]; field_simp

set_option maxHeartbeats 1600000 in
theorem Dat.sumZ (n1 : ‖D.T‖ ≤ 1 / 2) (n2 : ‖D.Tc‖ ≤ 1 / 2) {G : ℤ → ℂ} (hG : ∀ t : ℕ, G t = D.W ((D.T ^ t) U)) (hG' : ∀ t : ℤ, G (-t) = G t) (w : ℝ) : HasSum (fun t : ℤ => G t * Complex.exp (-(I * w * t))) (D.gw U w) := by
  have hn : ‖Complex.exp (I * w)‖ = 1 ∧ ‖Complex.exp (-(I * w))‖ = 1 := by have := exp_norm (w : ℂ); simpa using this
  have e1 : ∀ t : ℕ, Complex.exp (-(I * w * t)) = (Complex.exp (I * w))⁻¹ ^ t := fun t => by rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
  have e2 : ∀ t : ℕ, Complex.exp (I * w * t) = (Complex.exp (-(I * w)))⁻¹ ^ t := fun t => by rw [← Complex.exp_neg, neg_neg, ← Complex.exp_nat_mul]; congr 1; ring
  have s1 := D.series U n1 (l := Complex.exp (I * w)) (by rw [hn.1]; norm_num)
  have s2 := D.series U n1 (l := Complex.exp (-(I * w))) (by rw [hn.2]; norm_num)
  have s3 := (hasSum_nat_add_iff' (f := fun t : ℕ => ((Complex.exp (-(I * w)))⁻¹) ^ t * D.W ((D.T ^ t) U)) 1).2 s2
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, ContinuousLinearMap.one_apply] at s3
  have h1 : HasSum (fun t : ℕ => (fun t : ℤ => G t * Complex.exp (-(I * w * t))) (t : ℤ)) (Complex.exp (I * w) * D.W (Rs D.T (Complex.exp (I * w)) U)) := by
    refine s1.congr_fun fun t => ?_
    simp only; rw [hG, ← e1, mul_comm]; push_cast; rfl
  have h2 : HasSum (fun t : ℕ => (fun t : ℤ => G t * Complex.exp (-(I * w * t))) (-((t : ℤ) + 1))) (D.Aw U w) := by
    refine s3.congr_fun fun t => ?_
    simp only
    rw [hG', show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring, hG, ← e2, mul_comm]; congr 2; push_cast; ring
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun t : ℤ => G t * Complex.exp (-(I * w * t))) h1 h2
  have e3 : D.gw U w = Complex.exp (I * w) * D.W (Rs D.T (Complex.exp (I * w)) U) + D.Aw U w := by
    unfold Dat.gw; rw [D.Num_big U n1 n2 (by rw [hn.1]; norm_num)]; ring
  rw [e3]; exact h3

theorem half_exp : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-! ### analyticity -/

theorem Dat.an_Aw (n1 : ‖D.T‖ ≤ 1 / 2) {w : ℂ} (hw : -Real.log 2 < w.im) : AnalyticAt ℂ (D.Aw U) w := by
  have ho : IsOpen {w : ℂ | -Real.log 2 < w.im} := isOpen_lt continuous_const (by fun_prop)
  refine DifferentiableOn.analyticAt (s := {w : ℂ | -Real.log 2 < w.im}) (fun u hu => ?_) (ho.mem_nhds hw)
  have hb : 1 / 2 < ‖Complex.exp (-(I * u))‖ := by
    rw [(exp_norm u).2, half_exp]
    exact Real.exp_lt_exp.2 hu
  have h1 : DifferentiableAt ℂ (fun u => Complex.exp (-(I * u))) u := by fun_prop
  have h2 : DifferentiableAt ℂ (fun u => Rs D.T (Complex.exp (-(I * u))) U) u := ((Rs_diff (reg_big (n1.trans_lt hb))).comp u h1).clm_apply (differentiableAt_const U)
  exact ((h1.mul (D.W.differentiableAt.comp u h2)).sub_const _).differentiableWithinAt

theorem Dat.an_reg {l : ℂ} (hl : Rgl D.Tc l) : AnalyticAt ℂ (D.Num U) l ∧ AnalyticAt ℂ D.D0 l := by
  have ho := (reg_open D.Tc).mem_nhds hl
  have r : ∀ (g : E) (Φ : E →L[ℂ] ℂ), ∀ l ∈ {l | Rgl D.Tc l}, DifferentiableAt ℂ (fun l => Φ (Rs D.Tc l g)) l := fun g Φ l hl =>
    Φ.differentiableAt.comp l ((Rs_diff hl).clm_apply (differentiableAt_const g))
  constructor
  · refine DifferentiableOn.analyticAt (fun l hl => ?_) ho
    exact (differentiableAt_id.mul (((D.D0_diff hl).mul (r U D.W l hl)).add ((r (D.T3 D.d) D.W l hl).mul (r U D.e l hl)))).differentiableWithinAt
  · exact DifferentiableOn.analyticAt (fun l hl => (D.D0_diff hl).differentiableWithinAt) ho

theorem an_exp (w : ℂ) : AnalyticAt ℂ (fun w => Complex.exp (I * w)) w := (by fun_prop : Differentiable ℂ fun w => Complex.exp (I * w)).analyticAt w

theorem an_comp {f : ℂ → ℂ} {w : ℂ} (h : AnalyticAt ℂ f (Complex.exp (I * w))) : AnalyticAt ℂ (fun w => f (Complex.exp (I * w))) w :=
  AnalyticAt.comp_of_eq (g := f) (f := fun w => Complex.exp (I * w)) h (an_exp w) rfl

theorem UDm_reg (n2 : ‖D.Tc‖ ≤ 1 / 2) {h : ℝ} (h0 : 0 < h) (reg : ∀ ν, Strip ν → Rgl D.Tc (lz h ν)) {w : ℂ} (hw : w ∈ UDm h) : Rgl D.Tc (Complex.exp (I * w)) ∧ -Real.log 2 < w.im := by
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → w ∈ Us h σ → Rgl D.Tc (Complex.exp (I * w)) ∧ -Real.log 2 < w.im := fun σ hσ hw => by
    obtain ⟨ν, hν, e⟩ := La_lz h0 hw.2.1
    refine ⟨by rw [e]; exact reg ν (SP_strip hσ hν), ?_⟩
    have h2 := hw.2.2
    rw [(exp_norm w).1, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_lt_exp] at h2; linarith
  rcases hw with (hw | hw) | hw
  · have h2 := abs_lt.1 (show |w.im| < Real.log 2 from hw)
    refine ⟨reg_big (n2.trans_lt ?_), h2.1⟩
    rw [(exp_norm w).1, half_exp]
    exact Real.exp_lt_exp.2 (by linarith [h2.2])
  · exact key 1 (Or.inl rfl) hw
  · exact key (-1) (Or.inr rfl) hw

theorem Dat.mero (n1 : ‖D.T‖ ≤ 1 / 2) (n2 : ‖D.Tc‖ ≤ 1 / 2) {h : ℝ} (h0 : 0 < h) (reg : ∀ ν, Strip ν → Rgl D.Tc (lz h ν)) : MeromorphicOn (D.gw U) (UDm h) := fun w hw => by
  obtain ⟨r1, r2⟩ := UDm_reg D n2 h0 reg hw
  obtain ⟨a1, a2⟩ := D.an_reg U r1
  exact (D.an_Aw U n1 r2).meromorphicAt.add ((an_comp a1).meromorphicAt.div (an_comp a2).meromorphicAt)

/-- **the poles** -/
theorem Dat.pole (n1 : ‖D.T‖ ≤ 1 / 2) (n2 : ‖D.Tc‖ ≤ 1 / 2) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2) (reg : ∀ ν, Strip ν → Rgl D.Tc (lz h ν)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ν : ℂ} (hν : ‖ν - cc σ‖ ≤ 1 / 4)
    (hz0 : D.D0 (lz h ν) = 0) (hd : deriv D.D0 (lz h ν) ≠ 0) (hW : D.W (D.psi (lz h ν)) ≠ 0) (he : D.e (Rs D.Tc (lz h ν) U) ≠ 0) :
    om (lz h ν) ∈ UDm h ∧ meromorphicOrderAt (D.gw U) (om (lz h ν)) = -1 ∧ 0 < σ * (lz h ν).im ∧ ‖lz h ν‖ < 1 := by
  obtain ⟨b1, b2, b3, -⟩ := cc_ball hσ (hν.trans (by norm_num))
  have hla := lz_La h0 b1
  have hh4 : h ^ 4 ≤ 1 / 16 := by calc h ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
                                   _ = _ := by norm_num
  have hn : ‖lz h ν‖ < 1 := by
    rw [lz_norm h0]
    have : ‖1 + (h : ℂ) * ν‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]; nlinarith
    have h2 : h ^ 4 * ‖1 + (h : ℂ) * ν‖ ≤ 1 / 16 * 2 := by gcongr
    linarith
  have hl : lz h ν ∈ La h σ := ⟨hla, by linarith⟩
  have hi := La_im' h0 hl
  have hex := om_exp hi
  have hU := Us_sub hσ (om_mem hσ h0 hl)
  refine ⟨hU, ?_, La_im h0 hl, hn⟩
  obtain ⟨r1, r2⟩ := UDm_reg D n2 h0 reg hU
  obtain ⟨a1, a2⟩ := D.an_reg U r1
  refine pole_order (a := D.Aw U) (n := fun w => D.Num U (Complex.exp (I * w))) (d := fun w => D.D0 (Complex.exp (I * w))) (D.an_Aw U n1 r2) (an_comp a1) (an_comp a2) ?_ ?_ ?_
  · rw [hex]; exact hz0
  · have g1 : HasDerivAt (fun w => Complex.exp (I * w)) (Complex.exp (I * om (lz h ν)) * (I * 1)) (om (lz h ν)) := ((hasDerivAt_id _).const_mul I).cexp
    have g2 := a2.differentiableAt.hasDerivAt.comp (om (lz h ν)) g1
    have g3 : deriv (fun w => D.D0 (Complex.exp (I * w))) (om (lz h ν)) = _ := g2.deriv
    rw [g3, hex]
    have : lz h ν ≠ 0 := by intro h'; rw [h'] at hi; simp at hi
    exact mul_ne_zero hd (mul_ne_zero this (mul_ne_zero Complex.I_ne_zero one_ne_zero))
  · rw [hex]; unfold Dat.Num
    have : lz h ν ≠ 0 := by intro h'; rw [h'] at hi; simp at hi
    rw [hz0, zero_mul, zero_add]; exact mul_ne_zero this (mul_ne_zero hW he)

end fn

/-! ### conjugation for `k = 0` -/

section cj
variable (O : Ops η z 0)

/-- the closed real span of the states -/
noncomputable def RS (η : ℝ) : Submodule ℝ ES := (Submodule.span ℝ {v | ∃ R, IsSt R ∧ v = br η 0 R}).topologicalClosure

theorem fph0 (a : ℤ) : fph 0 a = 1 := by simp [fph]
theorem RS_br {R : Rel2} (hR : IsSt R) : br η 0 R ∈ RS η := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨R, hR, rfl⟩)
theorem RS_smul {v : ES} (hv : v ∈ RS η) (r : ℝ) : (r : ℂ) • v ∈ RS η := by
  have : (r : ℂ) • v = r • v := rfl
  rw [this]; exact (RS η).smul_mem r hv
theorem RS_closed : IsClosed (RS η : Set ES) := Submodule.isClosed_topologicalClosure _

theorem RS_T {v : ES} (hv : v ∈ RS η) : O.dat.T v ∈ RS η := by
  have h1 : RS η ≤ (RS η).comap (O.dat.T.restrictScalars ℝ : ES →ₗ[ℝ] ES) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (RS_closed.preimage O.dat.T.continuous)
    rintro _ ⟨R, hR, rfl⟩
    change O.dat.T (br η 0 R) ∈ RS η
    rw [O.dat_T R hR]
    have hs := (ct_sum (k := 0) (q := fun _ _ => True) O.hη O.hzc O.hz O.hzη hR (m := 0) fun _ _ => Nat.zero_le _).1
    refine RS_closed.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s => (RS η).sum_mem fun S _ => ?_)
    unfold ct
    by_cases hc : Tc R S ∧ True
    · rw [ite_eq_left hc]; exact RS_smul (RS_br (hnS hR hc.1)) _
    · rw [ite_eq_right hc, zero_smul]; exact (RS η).zero_mem
  exact h1 hv
theorem RS_e {v : ES} (hv : v ∈ RS η) : (O.dat.e v).im = 0 := by
  have h1 : RS η ≤ LinearMap.ker (Complex.imLm.comp (O.dat.e.restrictScalars ℝ : ES →ₗ[ℝ] ℂ)) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (isClosed_eq (Complex.continuous_im.comp O.dat.e.continuous) continuous_const)
    rintro _ ⟨R, hR, rfl⟩
    change (O.e (br η 0 R)).im = 0
    rw [O.he R hR]; split_ifs
    · rw [fph0]; simp
    · simp
  exact h1 hv

theorem RS_b : O.dat.T3 O.dat.d ∈ RS η := by
  have hd : O.dat.d ∈ RS η := RS_br st_d2
  have e : O.dat.T3 O.dat.d = O.dat.T O.dat.d - ((z ^ 2 : ℝ) : ℂ) • O.dat.d := by
    have a1 := O.dat.t1d O.dat.d; have a2 := O.dat.t2d O.dat.d
    rw [O.dat.da.1] at a1 a2
    unfold Dat.T; simp only [ContinuousLinearMap.add_apply]; rw [a1, a2]; push_cast; module
  rw [e]; exact (RS η).sub_mem (RS_T O hd) (RS_smul hd _)
theorem RS_Tc {v : ES} (hv : v ∈ RS η) : O.dat.Tc v ∈ RS η := by
  have e : O.dat.Tc v = O.dat.T v - (((O.dat.e v).re : ℝ) : ℂ) • O.dat.T3 O.dat.d := by
    have : (((O.dat.e v).re : ℝ) : ℂ) = O.dat.e v := Complex.ext (by simp) (by simp [RS_e O hv])
    rw [this]; simp [Dat.Tc]
  rw [e]; exact (RS η).sub_mem (RS_T O hv) (RS_smul (RS_b O) _)

theorem D0_conj_big {l : ℂ} (hl : ‖O.dat.Tc‖ < ‖l‖) : O.dat.D0 (conj l) = conj (O.dat.D0 l) := by
  have hr : ∀ t : ℕ, (O.dat.Tc ^ t) (O.dat.T3 O.dat.d) ∈ RS η := fun t => by
    induction t with
    | zero => simpa using RS_b O
    | succ t ih => rw [pow_succ']; exact RS_Tc O ih
  have hl' : ‖O.dat.Tc‖ < ‖conj l‖ := by rwa [Complex.norm_conj]
  have s1 := (Rs_series hl (O.dat.T3 O.dat.d)).mapL O.dat.e
  have s2 := (Rs_series hl' (O.dat.T3 O.dat.d)).mapL O.dat.e
  have s3 := s1.map (starRingEnd ℂ) Complex.continuous_conj
  have h1 : O.dat.e (O.dat.psi (conj l)) = conj (O.dat.e (O.dat.psi l)) := by
    refine s2.unique (s3.congr_fun fun t => ?_)
    simp only [Function.comp, map_smul, smul_eq_mul, map_mul, map_pow, map_inv₀]
    rw [Complex.conj_eq_iff_im.2 (RS_e O (hr t))]
  unfold Dat.D0; rw [h1, map_sub, map_one]

theorem lz_conj (h : ℝ) (ν : ℂ) : lz h (conj ν) = conj (lz h ν) := by unfold lz; simp

/-- the zeros are symmetric -/
theorem D0_conj {h : ℝ} (h0 : 0 < h) (reg : ∀ ν, Strip ν → Rgl O.dat.Tc (lz h ν)) {ν : ℂ} (hν : ν ∈ SP 1) : O.dat.D0 (lz h (conj ν)) = conj (O.dat.D0 (lz h ν)) := by
  have hc : ∀ ν ∈ SP 1, conj ν ∈ SP (-1) := fun ν hν => ⟨by rw [Complex.conj_re]; exact hν.1, by rw [Complex.conj_im]; have := hν.2; linarith⟩
  let f : ℂ → ℂ := fun ν => conj (O.dat.D0 (lz h (conj ν)))
  let g : ℂ → ℂ := fun ν => O.dat.D0 (lz h ν)
  have hg : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → DifferentiableOn ℂ g (SP σ) := fun hσ ν hν => ((O.dat.D0_diff (reg ν (SP_strip hσ hν))).comp ν (lz_diff h ν)).differentiableWithinAt
  have hf : DifferentiableOn ℂ f (SP 1) := fun ν hν => by
    have h1 := (hg (Or.inr rfl) (conj ν) (hc ν hν)).differentiableAt ((SP_open (-1)).mem_nhds (hc ν hν))
    have h2 : DifferentiableAt ℂ (conj ∘ g ∘ conj) ν := differentiableAt_conj_conj_iff.2 h1
    exact h2.differentiableWithinAt
  obtain ⟨ν₁, hν₁, hbig⟩ := SP_big (Or.inl rfl) h0 ‖O.dat.Tc‖
  have hev : f =ᶠ[𝓝 ν₁] g := by
    have h2 : ∀ᶠ ν in 𝓝 ν₁, ‖O.dat.Tc‖ < ‖lz h ν‖ := continuousAt_const.eventually_lt (lz_cont h).norm.continuousAt hbig
    filter_upwards [h2] with ν hν2
    simp only [f, g]; rw [lz_conj, D0_conj_big O hν2, Complex.conj_conj]
  have := (hf.analyticOnNhd (SP_open 1)).eqOn_of_preconnected_of_eventuallyEq ((hg (Or.inl rfl)).analyticOnNhd (SP_open 1)) (SP_conv 1).isPreconnected hν₁ hev hν
  simp only [f, g] at this
  rw [← this, Complex.conj_conj]

end cj

end Fences.LS
