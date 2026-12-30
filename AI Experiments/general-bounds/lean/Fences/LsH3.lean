import Fences.LsH2

/-! [Theorem 14.2], (ii) => (i) and the complete theorem -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

theorem ph_comm (v w : ℂ) : ph v w = ph w v := by unfold ph; rw [max_comm]; congr 1 <;> ring
theorem Qf_comm (n : ℕ) (f g : Finset Cell → Tup) : Qf n f g = Qf n g f := by
  unfold Qf; rw [sum_comm]; exact sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ph_comm _ _

theorem srt_op {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {t : Tup} (ht : t ∈ Op P) : srt (tv t) = tv t := by
  refine srt_of (tv_nn _).2 ?_
  have : (t.c : ℝ) ≤ t.a := by exact_mod_cast (op_shape hP ht).ca
  unfold tv; simp only; linarith

/-- the norm of a polygon in terms of its widths -/
theorem norm_width {n : ℕ} {K : Set ℂ} {N : ℕ} {v : Fin N → ℂ} {f : Finset Cell → Tup} (d : RefD n K N v f) {w : ℝ}
    (hw : ∀ φ : ℝ, ∃ j k, w ≤ ip (ps v j) (Complex.exp (φ * I)) - ip (ps v k) (Complex.exp (φ * I))) (z : ℂ) : 4 * w * ‖z‖ ≤ ∑ P ∈ freeSys n, ph (srt z) (tv (f P)) := by
  have h1 := d.link (fun u => ph (srt z) (srt u)) (fun u => by simp only; rw [srt_of (srt_ge u).1 (srt_ge u).2]) (by simp only [srt_zero, ph]; simp)
  have h2 : ∑ P ∈ freeSys n, ph (srt z) (tv (f P)) = ∑ P ∈ freeSys n, ph (srt z) (srt (tv (f P))) := sum_congr rfl fun P hP => by
    rw [srt_of (tv_nn _).2]
    unfold tv; simp only
    have := (op_shape (fs_poly hP) (d.op P hP)).ca
    have : ((f P).c : ℝ) ≤ (f P).a := by exact_mod_cast this
    linarith
  rw [h2, h1]
  have key : ∀ y : ℂ, ‖y‖ = ‖z‖ → 2 * w * ‖z‖ ≤ ∑ i, |ip (v i) y| := fun y hy => by
    obtain ⟨j, k, h⟩ := hw y.arg
    have h3 := tv_ge d.closed (Complex.exp (y.arg * I)) j k
    have e : ∑ i, |ip (v i) y| = ‖z‖ * ∑ i, |ip (v i) (Complex.exp (y.arg * I))| := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I y, ip_smul', abs_mul, abs_of_nonneg (norm_nonneg _), hy]
    rw [e]
    calc 2 * w * ‖z‖ = ‖z‖ * (2 * w) := by ring
      _ ≤ _ := by gcongr; linarith
  have k1 := key z rfl; have k2 := key (I * z) (by simp); have k3 := key (conj z) (by simp); have k4 := key (I * conj z) (by simp)
  simp only [ph_dt]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  linarith

theorem ff_big {n : ℕ} (hn : 50 ≤ n) : (n : ℝ) ^ 2 * Afree n ≤ 1 / n * ff n := by
  obtain ⟨J, f, hB, hc, h1, -, -⟩ := core hn
  obtain ⟨b1, b2⟩ := PI_big hn hB
  rw [hc] at b1 b2 h1
  have h1' : (PI J f : ℝ) ≤ 64 * ff n + 64 * (29 * (n : ℝ) ^ 2) + 8 * ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) * Afree n := by exact_mod_cast h1
  have b1' : (Afree n : ℝ) ^ 2 ≤ 4 * PI J f := by exact_mod_cast b1
  have b2' : 6400 * (n : ℝ) ^ 4 ≤ Afree n := by exact_mod_cast b2
  have hn0 : (50 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := (Afree n : ℝ)
  have n2 : 2500 ≤ (n : ℝ) ^ 2 := by nlinarith
  have n4 : 2500 * (n : ℝ) ^ 2 ≤ n ^ 4 := by nlinarith
  have hA : 0 < A := lt_of_lt_of_le (by positivity) b2'
  have c3 : ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have c4 : ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) * A ≤ 4 * (n : ℝ) ^ 2 * A := by gcongr
  have c5 : (6400 * (n : ℝ) ^ 4) * A ≤ A ^ 2 := by rw [sq]; gcongr
  have c6 : (n : ℝ) ^ 2 * A * 2500 ≤ (n : ℝ) ^ 4 * A := by nlinarith
  have c7 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * A := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have c8 : (n : ℝ) ^ 3 * A ≤ (n : ℝ) ^ 4 * A := by gcongr ?_ * A; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

set_option maxHeartbeats 2000000 in
theorem circ_asymp (h : CircularLimit) : Asymp := by
  classical
  have hpi := Real.pi_pos
  -- a sequence of accuracies
  let E : ℕ → Set ℝ := fun n => {ε | 0 < ε ∧ ∀ K, IsRefPolygon n K → ∃ c, Metric.hausdorffDist ((fun u : ℂ => ((Real.sqrt (area K))⁻¹ : ℂ) * u) '' K) (Metric.closedBall c (1 / Real.sqrt Real.pi)) ≤ ε}
  have hE : ∀ ε > 0, ∀ᶠ n in atTop, ε ∈ E n := fun ε hε => by
    obtain ⟨n₀, hn₀⟩ := h ε hε; exact eventually_atTop.2 ⟨n₀, fun n hn => ⟨hε, hn₀ n hn⟩⟩
  have hbdd : ∀ n, BddBelow (E n) := fun n => ⟨0, fun ε hε => hε.1.le⟩
  let ω : ℕ → ℝ := fun n => sInf (E n) + 1 / ((n : ℝ) + 1)
  have hω0 : ∀ n, 0 < ω n := fun n => add_pos_of_nonneg_of_pos (Real.sInf_nonneg fun ε hε => hε.1.le) (by positivity)
  have hωl : Tendsto ω atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => sInf (E n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hE (ε / 2) (by positivity)] with n hn
      have a := csInf_le (hbdd n) hn
      have b : 0 ≤ sInf (E n) := Real.sInf_nonneg fun ε hε => hε.1.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg b]; linarith
    have := h1.add tendsto_one_div_add_atTop_nhds_zero_nat; rwa [add_zero] at this
  have hωE : ∀ᶠ n in atTop, ∀ K, IsRefPolygon n K → ∃ c, Metric.hausdorffDist ((fun u : ℂ => ((Real.sqrt (area K))⁻¹ : ℂ) * u) '' K) (Metric.closedBall c (1 / Real.sqrt Real.pi)) ≤ ω n := by
    filter_upwards [hE 1 one_pos] with n hn K hK
    obtain ⟨ε, hε, hlt⟩ := exists_lt_of_csInf_lt ⟨1, hn⟩ (show sInf (E n) < ω n from lt_add_of_pos_right _ (by positivity))
    obtain ⟨c, hc⟩ := hε.2 K hK; exact ⟨c, hc.trans hlt.le⟩
  set q := Real.sqrt Real.pi with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hpi
  have hq2 : q ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  let δ : ℕ → ℝ := fun n => 1 / (n : ℝ)
  have hδl : Tendsto δ atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- the auxiliary sequences
  let m : ℕ → ℝ := fun n => Real.sqrt (4 * Real.pi - Real.pi / 2 * δ n)
  let g : ℕ → ℝ := fun n => 2 / q - 4 * ω n
  let y₀ : ℕ → ℝ := fun n => m n / (Real.pi * (2 / q + 4 * ω n))
  have hml : Tendsto m atTop (𝓝 (2 * q)) := by
    have := ((hδl.const_mul (Real.pi / 2)).const_sub (4 * Real.pi)).sqrt
    have e : Real.sqrt (4 * Real.pi) = 2 * q := by rw [show 4 * Real.pi = (2 * q) ^ 2 by rw [mul_pow, hq2]; ring, Real.sqrt_sq (by positivity)]
    rwa [mul_zero, sub_zero, e] at this
  have hgl : Tendsto g atTop (𝓝 (2 / q)) := by
    have := (hωl.const_mul 4).const_sub (2 / q); rwa [mul_zero, sub_zero] at this
  have hyl : Tendsto y₀ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => Real.pi * (2 / q + 4 * ω n)) atTop (𝓝 (2 * q)) := by
      have := ((hωl.const_mul 4).const_add (2 / q)).const_mul Real.pi
      rwa [mul_zero, add_zero, show Real.pi * (2 / q) = 2 * q by rw [← hq2]; field_simp] at this
    have := hml.div h1 (by positivity); rwa [div_self (by positivity)] at this
  -- the main inequality
  have main : ∀ t > 0, ∀ᶠ n in atTop, mu n * Afree n / Real.sqrt (ff n) * (8 * t * (y₀ n * g n)) ≤ (1 + t) ^ 2 * ((16 + 18 * δ n) ^ 2 / (16 - 2 * δ n)) - 4 * (y₀ n * g n) * m n := by
    intro t ht
    filter_upwards [hωE, hωl.eventually_lt_const (show 0 < 1 / (4 * q) by positivity), eventually_ge_atTop 50] with n h1 h2 hn
    obtain ⟨K, hK⟩ := ref_exists hn
    obtain ⟨N, v, f, hd⟩ := refd hK
    obtain ⟨c, hc⟩ := h1 K hK
    have himg : (fun u : ℂ => ((Real.sqrt (area K))⁻¹ : ℂ) * u) '' K = (fun u : ℂ => (((Real.sqrt (area K))⁻¹ : ℝ) : ℂ) * u) '' K := by congr 1; funext u; push_cast; rfl
    rw [himg] at hc
    have hωq : 4 * ω n * q < 1 := by rw [lt_div_iff₀ (by positivity)] at h2; linarith
    obtain ⟨hs, w1, w2⟩ := widths (d := ⟨n, K, N, v, f, hd⟩) rfl (hω0 n) (Real.sqrt_nonneg _) hq0 hωq hc
    set s := Real.sqrt (area K)
    simp only at w1 w2
    have hn1 : 1 ≤ n := by omega
    have hn0 : (50 : ℝ) ≤ n := by exact_mod_cast hn
    have hmu := mu_ge hn1
    have hA : (0 : ℝ) < Afree n := by exact_mod_cast Afree_pos hn1
    set F : ℝ := (ff n : ℝ) with hF
    have hbig := ff_big hn
    have hF0 : 0 < F := by
      have : (0 : ℝ) < (n : ℝ) ^ 2 * Afree n := by positivity
      by_contra hcon; have : 1 / (n : ℝ) * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hcon)
      linarith
    have hδ0 : 0 < δ n := by simp only [δ]; positivity
    have hδ1 : δ n ≤ 1 / 50 := by simp only [δ]; gcongr
    have hbig' : (n : ℝ) ^ 2 * Afree n ≤ δ n * F := hbig
    set r := Real.sqrt F with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hF0
    have hr2 : r ^ 2 = F := Real.sq_sqrt hF0.le
    have hg0 : 0 < g n := by
      have : 4 * ω n < 1 / q := by rw [lt_div_iff₀ hq0]; exact hωq
      have e : 2 / q = 1 / q + 1 / q := by ring
      have : 0 < 1 / q := by positivity
      simp only [g]; rw [e]; linarith
    have hm0 : 0 ≤ m n := Real.sqrt_nonneg _
    -- the length
    have l1 : len1 v ≤ Real.pi * (s * (2 / q + 4 * ω n)) := len_width hd.closed hd.sorted w1
    have l2 : m n * r ≤ len1 v := by
      have h3 := deficit v hd.closed hd.sorted (k := 2) le_rfl
      have h4 : 0 ≤ ‖sig v 2‖ ^ 2 / (((2 : ℤ) : ℝ) ^ 2 - 1) := by norm_num; positivity
      have h5 := hd.area
      have h6 : (4 * Real.pi - Real.pi / 2 * δ n) * F ≤ len1 v ^ 2 := by
        have h7 : 2 * Real.pi * (2 * F - n ^ 2 * Afree n / 4) ≤ 2 * Real.pi * ar2 v := by gcongr
        nlinarith
      have hl0 : 0 ≤ len1 v := sum_nonneg fun _ _ => norm_nonneg _
      rw [← Real.sqrt_sq hl0, ← Real.sqrt_mul (by nlinarith)]
      exact Real.sqrt_le_sqrt h6
    have l3 : y₀ n * r ≤ s := by
      simp only [y₀]
      have hp : 0 < Real.pi * (2 / q + 4 * ω n) := by have := hω0 n; positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith
    have hy0 : 0 ≤ y₀ n := div_nonneg hm0 (by have := hω0 n; positivity)
    -- the norm of the polygon
    have nw := norm_width hd (w := s * g n) w2
    -- longest vectors
    have ex : ∀ P ∈ freeSys n, ∃ t ∈ Op P, ell P = ‖tv t‖ := fun P hP => by rw [ell_dN]; exact dN_attain_op (fs_poly hP) norm_inv
    choose! L hL hL2 using ex
    have srtv : ∀ {e : Finset Cell → Tup}, (∀ P ∈ freeSys n, e P ∈ Op P) → ∀ P ∈ freeSys n, srt (tv (e P)) = tv (e P) := fun he P hP => srt_op (fs_poly hP) (he P hP)
    have hX : ∑ P ∈ freeSys n, ell P = mu n * Afree n := by rw [← Ef_sum hn1]; unfold mu; ring
    have b1 : 4 * (s * g n) * (mu n * Afree n) ≤ Qf n f L := by
      rw [Qf_comm, ← hX, mul_sum]; unfold Qf
      refine sum_le_sum fun P hP => ?_
      have := nw (tv (L P)); rw [srtv hL P hP] at this; rwa [hL2 P hP]
    have b2 : 4 * (s * g n) * len1 v ≤ Qf n f f := by
      have e := hd.link (fun v => ‖v‖) norm_inv norm_zero
      unfold len1; rw [← e, mul_sum]; unfold Qf
      refine sum_le_sum fun P hP => ?_
      have := nw (tv (f P)); rwa [srtv hd.op P hP] at this
    -- the optimal selection
    obtain ⟨J, f₀, hB, hcard, c1, c2, -⟩ := core hn
    obtain ⟨u, hu, hsum⟩ := to_free hB.reps hB.sel.mem
    have hG : ∀ z, GG J f₀ z = ∑ P ∈ freeSys n, ph (srt z) (tv (u P)) := fun z => hsum fun t => ph (srt z) (tv t)
    have hQu : Qf n u u = PI J f₀ / 4 := by
      have e1 : (PI J f₀ : ℝ) / 4 = ∑ P ∈ J, GG J f₀ (tv (f₀ P)) := by
        unfold PI; push_cast; rw [sum_div]; refine sum_congr rfl fun P hP => ?_
        rw [GG_op J f₀ (hB.shapef hP).ca]; unfold gW; push_cast; rfl
      rw [e1, hsum fun t => GG J f₀ (tv t)]; unfold Qf
      exact sum_congr rfl fun P hP => by rw [hG, srtv hu P hP]
    have hQe : ∀ e : Finset Cell → Tup, (∀ P ∈ freeSys n, e P ∈ Op P) → Qf n e u ≤ Qf n u u + 10 * ((n : ℝ) ^ 2 * Afree n) := fun e he => by
      have ex : ∀ P ∈ J, ∃ t ∈ Op P, dN (GG J f₀) P = GG J f₀ (tv t) := fun P hP => dN_attain_op (hB.reps.poly P hP) (GG_inv J f₀)
      choose! b hb hb2 using ex
      have h3 := best_choice hn hB b hb
      have h3' : (∑ P ∈ J, (gW J f₀ (b P) : ℝ)) ≤ PI J f₀ + 40 * (n : ℝ) ^ 2 * Afree n := by rw [← hcard]; exact_mod_cast h3
      have h4 : Qf n e u ≤ ∑ P ∈ freeSys n, dN (GG J f₀) P := by
        unfold Qf; refine sum_le_sum fun P hP => ?_
        have := le_dN_op (fs_poly hP) (GG_inv J f₀) (he P hP)
        rwa [hG, srtv he P hP] at this
      have h5 : ∑ P ∈ freeSys n, dN (GG J f₀) P = ∑ P ∈ J, dN (GG J f₀) P := sum_free (fs_spec n) (reps_free hB.reps) fun P Q hP hc => dN_congr hc hP (GG_inv J f₀)
      have h6 : ∑ P ∈ J, dN (GG J f₀) P = (∑ P ∈ J, (gW J f₀ (b P) : ℝ)) / 4 := by
        rw [sum_div]; refine sum_congr rfl fun P hP => ?_
        rw [hb2 P hP, GG_op J f₀ (hB.shape hP (hb P hP)).ca]
      rw [hQu]; linarith
    -- bounds for the optimal form
    have c1' : (PI J f₀ : ℝ) ≤ 64 * F + 64 * (29 * (n : ℝ) ^ 2) + 8 * ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) * Afree n := by rw [← hcard, hF]; exact_mod_cast c1
    have c2' : 64 * F ≤ PI J f₀ + 8 * (n : ℝ) ^ 2 * Afree n := by rw [← hcard, hF]; exact_mod_cast c2
    have hAb := A_big hn
    set Y : ℝ := (n : ℝ) ^ 2 * Afree n with hY
    have hYF : Y ≤ δ n * F := hbig'
    have hY0 : 0 < Y := by positivity
    have n2 : 2500 ≤ (n : ℝ) ^ 2 := by nlinarith
    have d1 : 624 * (n : ℝ) ^ 2 ≤ Y := by
      have : (624 : ℝ) ≤ Afree n := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ n by linarith) 4]
      rw [hY]; nlinarith
    have d2 : ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) * Afree n ≤ 3.5 * Y := by
      have : ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) ≤ 3.5 * (n : ℝ) ^ 2 := by nlinarith
      rw [hY, ← mul_assoc]; gcongr
    set Q0 := Qf n u u with hQ0
    have o1 : Q0 ≤ (16 + 8 * δ n) * F := by rw [hQu]; nlinarith
    have o2 : (16 - 2 * δ n) * F ≤ Q0 := by rw [hQu]; nlinarith
    have hQ0p : 0 < Q0 := lt_of_lt_of_le (mul_pos (by linarith) hF0) o2
    have hcs := Qf_cs hd.op hL hu ht.le
    have hLL : 0 ≤ Qf n L L := sum_nonneg fun P _ => sum_nonneg fun Q _ => by
      unfold ph; have a := tv_nn (L P); have b := tv_nn (L Q); exact le_max_of_le_left (mul_nonneg a.1 (add_nonneg b.1 b.2))
    have hfu0 : 0 ≤ Qf n f u + t * Qf n L u := by
      have nn : ∀ e e' : Finset Cell → Tup, 0 ≤ Qf n e e' := fun e e' => sum_nonneg fun P _ => sum_nonneg fun Q _ => by
        unfold ph; have a := tv_nn (e P); have b := tv_nn (e' Q); exact le_max_of_le_left (mul_nonneg a.1 (add_nonneg b.1 b.2))
      have := nn f u; have := nn L u; positivity
    have hup : Qf n f u + t * Qf n L u ≤ (1 + t) * ((16 + 18 * δ n) * F) := by
      have a := hQe f hd.op; have b := hQe L hL
      have a' : Qf n f u ≤ (16 + 18 * δ n) * F := by linarith
      have b' : Qf n L u ≤ (16 + 18 * δ n) * F := by linarith
      nlinarith
    have hfin : (Qf n f f + 2 * t * Qf n f L) * ((16 - 2 * δ n) * F) ≤ ((1 + t) * ((16 + 18 * δ n) * F)) ^ 2 := by
      have nnf : 0 ≤ Qf n f f + 2 * t * Qf n f L := by
        have : 0 ≤ Qf n f f := le_trans (by have : 0 ≤ len1 v := sum_nonneg fun _ _ => norm_nonneg _
                                            positivity) b2
        have : 0 ≤ Qf n f L := le_trans (by positivity) b1
        positivity
      calc _ ≤ (Qf n f f + 2 * t * Qf n f L) * Q0 := by gcongr
        _ ≤ (Qf n f f + 2 * t * Qf n f L + t ^ 2 * Qf n L L) * Q0 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) hLL)) hQ0p.le
        _ ≤ _ := hcs
        _ ≤ _ := pow_le_pow_left₀ hfu0 hup 2
    -- normalise
    have h16 : 0 < 16 - 2 * δ n := by linarith
    have hfin2 : Qf n f f + 2 * t * Qf n f L ≤ (1 + t) ^ 2 * ((16 + 18 * δ n) ^ 2 / (16 - 2 * δ n)) * F := by
      have e : (1 + t) ^ 2 * ((16 + 18 * δ n) ^ 2 / (16 - 2 * δ n)) * F = ((1 + t) * ((16 + 18 * δ n) * F)) ^ 2 / ((16 - 2 * δ n) * F) := by field_simp
      rw [e, le_div_iff₀ (by positivity)]; exact hfin
    have b1' : 4 * (y₀ n * r * g n) * (mu n * Afree n) ≤ Qf n f L := le_trans (by gcongr) b1
    have b2' : 4 * (y₀ n * r * g n) * (m n * r) ≤ Qf n f f := le_trans (by gcongr) b2
    have e1 : mu n * Afree n / r * (8 * t * (y₀ n * g n)) * F = 2 * t * (4 * (y₀ n * r * g n) * (mu n * Afree n)) := by rw [← hr2]; field_simp; ring
    have e2 : 4 * (y₀ n * g n) * m n * F = 4 * (y₀ n * r * g n) * (m n * r) := by rw [← hr2]; ring
    refine le_of_mul_le_mul_right ?_ hF0
    rw [e1, sub_mul, e2]
    have : 2 * t * (4 * (y₀ n * r * g n) * (mu n * Afree n)) ≤ 2 * t * Qf n f L := by gcongr
    linarith
  -- the limit
  have upper : ∀ t > 0, ∀ᶠ n in atTop, mu n * Afree n / Real.sqrt (ff n) ≤ q * (2 + 2 * t) := by
    intro t ht
    have l1 : Tendsto (fun n => 8 * t * (y₀ n * g n)) atTop (𝓝 (8 * t * (1 * (2 / q)))) := (hyl.mul hgl).const_mul _
    have l2 : Tendsto (fun n => (1 + t) ^ 2 * ((16 + 18 * δ n) ^ 2 / (16 - 2 * δ n)) - 4 * (y₀ n * g n) * m n) atTop (𝓝 ((1 + t) ^ 2 * ((16 + 18 * 0) ^ 2 / (16 - 2 * 0)) - 4 * (1 * (2 / q)) * (2 * q))) := by
      refine Tendsto.sub ?_ (((hyl.mul hgl).const_mul 4).mul hml)
      refine Tendsto.const_mul _ (Tendsto.div ?_ ((hδl.const_mul 2).const_sub 16) (by norm_num))
      exact ((hδl.const_mul 18).const_add 16).pow 2
    have hp : 0 < 8 * t * (1 * (2 / q)) := by positivity
    have l3 := l2.div l1 hp.ne'
    have e : ((1 + t) ^ 2 * ((16 + 18 * 0) ^ 2 / (16 - 2 * 0)) - 4 * (1 * (2 / q)) * (2 * q)) / (8 * t * (1 * (2 / q))) = q * (2 + t) := by field_simp; ring
    rw [e] at l3
    filter_upwards [main t ht, l1.eventually_const_lt hp, l3.eventually_le_const (show q * (2 + t) < q * (2 + 2 * t) by gcongr; linarith)] with n h1 h2 h3
    refine le_trans ?_ h3
    simp only [Pi.div_apply]
    rw [le_div_iff₀ h2]; exact h1
  unfold Asymp
  rw [Metric.tendsto_atTop]
  intro ε hε
  set t := min 1 ε with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((upper t ht0).and ((tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (show 0 < ε / 2 by positivity)).and (eventually_ge_atTop 50)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hn₀ n hn
  have hmu := mu_ge (n := n) (by omega)
  have hA : (0 : ℝ) < Afree n := by exact_mod_cast Afree_pos (n := n) (by omega)
  have hF0 : (0 : ℝ) < ff n := by
    have h1 := ff_big g3
    have hn0 : (50 : ℝ) ≤ n := by exact_mod_cast g3
    have : (0 : ℝ) < (n : ℝ) ^ 2 * Afree n := by positivity
    by_contra hcon; have : 1 / (n : ℝ) * ff n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hcon)
    linarith
  have u1 := (abs_le.1 (ratio_close g3)).2
  have u2 : Psi n / mu n ^ 2 ≤ 1 / (4 * Real.pi) := by rw [div_le_iff₀ (by positivity)]; refine (Psi_le n).trans (le_of_eq ?_); ring
  have hr0 : 0 < Real.sqrt (ff n) := Real.sqrt_pos.2 hF0
  have v1 : 1 / (4 * Real.pi) * (1 - 2 * t) ≤ (ff n : ℝ) / (mu n ^ 2 * (Afree n : ℝ) ^ 2) := by
    rw [div_le_iff₀ hr0] at g1
    have h3 := pow_le_pow_left₀ (by positivity) g1 2
    rw [mul_pow, mul_pow (q * (2 + 2 * t)), mul_pow, hq2, Real.sq_sqrt hF0.le] at h3
    rw [le_div_iff₀ (by positivity)]
    have h4 : (1 - 2 * t) * (1 + t) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
    by_cases h5 : 1 - 2 * t ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h5) (by positivity)).trans hF0.le
    · push Not at h5
      calc 1 / (4 * Real.pi) * (1 - 2 * t) * (mu n ^ 2 * (Afree n : ℝ) ^ 2) ≤ 1 / (4 * Real.pi) * (1 - 2 * t) * (Real.pi * (2 + 2 * t) ^ 2 * ff n) := by gcongr
        _ = ((1 - 2 * t) * (1 + t) ^ 2) * ff n := by field_simp; ring
        _ ≤ 1 * ff n := by gcongr
        _ = _ := one_mul _
  have hpi12 : 1 / (4 * Real.pi) ≤ 1 / 12 := by gcongr; linarith [Real.pi_gt_three]
  have t1 : t ≤ ε := min_le_right _ _
  have w0 : 0 < 1 / (4 * Real.pi) := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 / (4 * Real.pi) * (2 * t) ≤ 1 / 12 * (2 * ε) := by gcongr
    linarith
  · linarith

theorem iff_statement : IffStatement :=
  have a1 : Asymp → Isotropic := fun h => mean_iso (angles_mean (asymp_angles h))
  have a2 : Isotropic → Asymp := fun h => mean_asymp (first_mean (iso_first h))
  ⟨⟨asymp_circ, circ_asymp⟩, ⟨a1, a2⟩, ⟨asymp_angles, fun h => mean_asymp (angles_mean h)⟩⟩

end Fences.LS
#print axioms Fences.LS.iff_statement
