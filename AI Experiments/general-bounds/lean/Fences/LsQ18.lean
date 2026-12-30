import Fences.LsQ17

/-! **[Theorem 27.1]**: the assembly. -/

namespace Fences.LS
open Finset
open Complex (I)
open ComplexConjugate

variable {η z k : ℝ}

/-! ### the reflection in the first axis -/

def rfy (P : Finset Cell) : Finset Cell := P.image fun c => (c.1, -c.2)
theorem mem_rfy {P : Finset Cell} {u v : ℤ} : (u, v) ∈ rfy P ↔ (u, -v) ∈ P := by
  unfold rfy; rw [mem_image]; constructor
  · rintro ⟨c, hc, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simpa using hc
  · exact fun h => ⟨_, h, by simp⟩
theorem rfy_rfy (P : Finset Cell) : rfy (rfy P) = P := by ext ⟨u, v⟩; rw [mem_rfy, mem_rfy, neg_neg]
theorem rfy_card (P : Finset Cell) : (rfy P).card = P.card := card_image_of_injective _ fun c d h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h1 (neg_injective h2)
theorem rfy_con {P : Finset Cell} (h : Connected Adj4 P) : Connected Adj4 (rfy P) :=
  GS.con_image h _ fun p _ q _ hpq => Or.inr (by rw [GS.adj_iff] at *; simp only; omega)
theorem rfy_row (P : Finset Cell) (t : ℤ) : row (rfy P) t = row P (-t) := by ext u; rw [mem_row, mem_row, mem_rfy]
def rfE : P0 ≃ P0 where
  toFun P := ⟨rfy P.1, rfy_con P.2.1, by rw [mem_rfy, neg_zero]; exact P.2.2⟩
  invFun P := ⟨rfy P.1, rfy_con P.2.1, by rw [mem_rfy, neg_zero]; exact P.2.2⟩
  left_inv P := Subtype.ext (rfy_rfy P.1)
  right_inv P := Subtype.ext (rfy_rfy P.1)

theorem Gk_even (hη : 0 < η) (hzc : η < zc) (hz : 0 < z) (hzη : 2 * z ≤ η) (t : ℤ) : Gk z k (-t) = Gk z k t := by
  rw [(Gk_eq hη hzc hz hzη (-t)).2, (Gk_eq hη hzc hz hzη t).2, ← rfE.tsum_eq]
  refine tsum_congr fun P => ?_
  change ((z ^ (rfy P.1).card : ℝ) : ℂ) * wk k (row (rfy P.1) (-t)) = _
  rw [rfy_card, rfy_row, neg_neg]

/-! ### the theorem -/

theorem cc_conj : conj (cc 1) = cc (-1) := by unfold cc; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem complex_statement : ComplexStatement := by
  have hzc := zc_pos
  set η := zc / 2 with hηd
  have hη : 0 < η := by linarith
  have hηc : η < zc := by linarith
  set K := KK η with hKd
  have hK : 1 ≤ K := by linarith [(KK_pow hη hηc 0 (by norm_num)).2.2.1]
  obtain ⟨C, hC, hZ⟩ := zeros hK
  set M := 2 * (3 * K + K ^ 3) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min ((1 / C) ^ 2) (min (η / 2) (1 / M)), by positivity, C, fun z hz0 hz1 => ?_⟩
  obtain ⟨b1, b2⟩ := lt_min_iff.1 hz1; obtain ⟨b2, b3⟩ := lt_min_iff.1 b2
  have hzη : 2 * z ≤ η := by linarith
  have hzM : z * M ≤ 1 := by rw [lt_div_iff₀ hM0] at b3; exact b3.le
  set h := Real.sqrt z with hh
  have h0 : 0 < h := Real.sqrt_pos.2 hz0
  have hzh : z = h ^ 2 := (Real.sq_sqrt hz0.le).symm
  have hhC : h * C ≤ 1 := by
    have : h < 1 / C := (Real.sqrt_lt' (by positivity)).2 b1
    rw [lt_div_iff₀ (by linarith)] at this; exact this.le
  have hh2 : h ≤ 1 / 2 := by nlinarith
  -- everything for one momentum
  have key : ∀ (k : ℝ) (O : Ops η z k), (∀ ν, Strip ν → Rgl O.dat.Tc (lz h ν)) ∧ MeromorphicOn (O.dat.gw (Uv η z k)) (UDm h) ∧
      (∀ ω : ℝ, HasSum (fun t : ℤ => Gk z k t * Complex.exp (-(I * ω * t))) (O.dat.gw (Uv η z k) ω)) ∧
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∃ ν, ‖ν - cc σ‖ ≤ 1 / 4 ∧ O.dat.D0 (lz h ν) = 0) ∧ ∀ ν, ‖ν - cc σ‖ ≤ 1 / 4 → O.dat.D0 (lz h ν) = 0 → ‖ν - cc σ‖ ≤ C * h ∧
        om (lz h ν) ∈ UDm h ∧ meromorphicOrderAt (O.dat.gw (Uv η z k)) (om (lz h ν)) = -1 ∧ 0 < σ * (lz h ν).im ∧ ‖lz h ν‖ < 1 := fun k O => by
    obtain ⟨n1, n2⟩ := O.dat.norms hz0 hzM
    have reg := (hZ h h0 hhC z k hzh O.dat 1 (Or.inl rfl)).1
    refine ⟨reg, O.dat.mero _ n1 n2 h0 reg, fun ω => O.dat.sumZ _ n1 n2 (G := Gk z k) (fun t => ?_) (Gk_even hη hηc hz0 hzη) ω, fun σ hσ => ?_⟩
    · rw [WTU O t, (Gk_eq hη hηc hz0 hzη _).2]
    · obtain ⟨-, hex, hall⟩ := hZ h h0 hhC z k hzh O.dat σ hσ
      refine ⟨hex, fun ν hν hν0 => ?_⟩
      obtain ⟨a1, a2, a3⟩ := hall ν hν hν0
      obtain ⟨e2, q1, q2⟩ := e2_ex (k := k) hη hηc
      have hc : ((z ^ 2 : ℝ) : ℂ) * fph k (-2) ≠ 0 := by
        refine mul_ne_zero (by exact_mod_cast (pow_pos hz0 2).ne') (norm_pos_iff.1 ?_)
        rw [fph_norm]; exact one_pos
      have he := O.dat.dual h0 hzh hσ reg hc (dual_eq O q1 q2) (cc_ball hσ (hν.trans (by norm_num))).1 hν0 a3
      exact ⟨a1, O.dat.pole _ n1 n2 h0 hh2 reg hσ hν hν0 a2 a3 he⟩
  have sq0 : ∀ {σ : ℝ} {l : ℂ}, 0 < σ * l.im → ‖l‖ < 1 → (om l ^ 2).im ≠ 0 := fun h1 h2 => om_sq (fun h' => by rw [h', mul_zero] at h1; exact lt_irrefl _ h1) h2
  refine ⟨?_, 1, one_pos, fun k _ => ?_⟩
  · obtain ⟨O⟩ := ops_ex (k := 0) hη hηc hz0 hzη
    obtain ⟨reg, me, su, po⟩ := key 0 O
    obtain ⟨⟨ν, hν, hν0⟩, po1⟩ := po 1 (Or.inl rfl)
    obtain ⟨c0, c1, c2, c3, c4⟩ := po1 ν hν hν0
    have hν' : ‖conj ν - cc (-1)‖ ≤ 1 / 4 := by rw [← cc_conj, ← map_sub, Complex.norm_conj]; exact hν
    have hν0' : O.dat.D0 (lz h (conj ν)) = 0 := by rw [D0_conj O h0 reg (cc_ball (Or.inl rfl) (hν.trans (by norm_num))).1, hν0, map_zero]
    obtain ⟨-, d1, d2, d3, d4⟩ := (po (-1) (Or.inr rfl)).2 _ hν' hν0'
    refine ⟨lz h ν, ?_, UDm h, _, UDm_open h, UDm_conn h0 hh2, UDm_real h, me, su, ?_⟩
    · have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have hs : Real.sqrt (2 * z) = Real.sqrt 2 * h := Real.sqrt_mul (by norm_num) z
      have e : lz h ν / (z : ℂ) ^ 2 - (1 + I * Real.sqrt (2 * z)) = h * (ν - cc 1) := by
        rw [hs, show (z : ℂ) = (h : ℂ) ^ 2 by rw [hzh]; push_cast; rfl]; unfold lz cc; push_cast; field_simp; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      calc _ ≤ h * (C * h) := by gcongr
        _ = C * z := by rw [hzh]; ring
    · intro l' hl'
      rcases hl' with rfl | hl'
      · exact ⟨c1, c2, sq0 c3 c4⟩
      · rw [Set.mem_singleton_iff] at hl'; rw [hl', ← lz_conj]; exact ⟨d1, d2, sq0 d3 d4⟩
  · obtain ⟨O⟩ := ops_ex (k := k) hη hηc hz0 hzη
    obtain ⟨-, me, su, po⟩ := key k O
    obtain ⟨⟨ν, hν, hν0⟩, p1⟩ := po 1 (Or.inl rfl); obtain ⟨⟨ν', hν', hν0'⟩, p2⟩ := po (-1) (Or.inr rfl)
    obtain ⟨-, c1, c2, c3, c4⟩ := p1 ν hν hν0; obtain ⟨-, d1, d2, d3, d4⟩ := p2 ν' hν' hν0'
    exact ⟨UDm h, _, UDm_open h, UDm_conn h0 hh2, UDm_real h, me, su, _, c1, _, d1, om_ne (by linarith) (by linarith) c4 d4, c2, d2, sq0 c3 c4, sq0 d3 d4⟩

end Fences.LS
