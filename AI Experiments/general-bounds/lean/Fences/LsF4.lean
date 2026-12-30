import Fences.LsF3
import Fences.LsD1
import Fences.GapExist
import Fences.GsAll
import Fences.Gu13

/-! Reference vectors, options and means over the free polyominoes; `f(n)` and optimal selections -/

namespace Fences.LS
open Filter Topology Finset GS GE
open Complex (I)

/-- the class of an option (not doubled) -/
noncomputable def tv (t : Tup) : ℂ := ⟨(t.a : ℝ) / 2, (t.c : ℝ) / 2⟩

theorem srt_cls (d e : Dart) : srt ⟨(((mid d).1 - (mid e).1 : ℤ) : ℝ) / 2, (((mid d).2 - (mid e).2 : ℤ) : ℝ) / 2⟩ = ⟨((cA (mid d - mid e) : ℤ) : ℝ) / 2, ((cC (mid d - mid e) : ℤ) : ℝ) / 2⟩ := by
  unfold srt cA cC
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [abs_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), max_div_div_right (by norm_num), min_div_div_right (by norm_num)]
  push_cast; rfl

theorem outer_ex {P : Finset Cell} (hP : P.Nonempty) : ∃ d, OuterBd P d := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨_, d, _, _, _, _, h⟩ := exists_outermost hc 0; exact ⟨d, h⟩

theorem srt_zero : srt 0 = 0 := by unfold srt; apply Complex.ext <;> simp
theorem tv_nul : tv nul = 0 := by unfold tv nul; apply Complex.ext <;> simp

theorem refs_op {P : Finset Cell} (hP : Connected Adj4 P) {v : ℂ} (hv : v ∈ refs P) : ∃ t ∈ Op P, srt v = tv t := by
  obtain ⟨d, e, hd, he, rfl⟩ := hv
  by_cases h : e = d
  · refine ⟨nul, Set.mem_insert _ _, ?_⟩
    subst h; rw [tv_nul, ← srt_zero]; congr 1; apply Complex.ext <;> simp
  · obtain ⟨k, hk, hk2⟩ := outer_opt_exists hP he hd h
    refine ⟨tupOf P e k, Set.mem_insert_of_mem _ ⟨e, k, hk, rfl⟩, ?_⟩
    rw [srt_cls]; unfold tv
    have h1 := tup_ac P e k
    unfold optV at h1; rw [hk2] at h1
    rw [← h1.1, ← h1.2]; simp

theorem op_refs {P : Finset Cell} (hP : P.Nonempty) {t : Tup} (ht : t ∈ Op P) : ∃ v ∈ refs P, srt v = tv t := by
  rcases ht with rfl | ⟨a, k, h, rfl⟩
  · obtain ⟨d, hd⟩ := outer_ex hP
    refine ⟨_, ⟨d, d, hd, hd, rfl⟩, ?_⟩
    rw [tv_nul, ← srt_zero]; congr 1; apply Complex.ext <;> simp
  · refine ⟨_, ⟨It P a k, a, outer_It h.2 k, h.2, rfl⟩, ?_⟩
    rw [srt_cls]; unfold tv
    have h1 := tup_ac P a k
    unfold optV at h1
    rw [← h1.1, ← h1.2]; simp

/-! ### the longest reference vector in a norm -/

/-- invariance under the symmetries of the square -/
def Inv4 (N : ℂ → ℝ) : Prop := ∀ v, N v = N (srt v)
theorem hW_inv {W : Set ℂ} (hb : IsBody W) : Inv4 (hW W) := D4_srt (hW_I hb) (hW_conj hb)
theorem norm_inv : Inv4 (fun v => ‖v‖) := D4_srt (fun v => by simp) (fun v => by simp)

noncomputable def dN (N : ℂ → ℝ) (P : Finset Cell) : ℝ := sSup (N '' refs P)
theorem dW_eq (W : Set ℂ) (P : Finset Cell) : dW W P = dN (hW W) P := rfl

theorem op_finite {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : (tv '' Op P).Finite := by
  refine (((range (2 * n + 1)) ×ˢ (range (2 * n + 1))).image fun x : ℕ × ℕ => (⟨(x.1 : ℝ) / 2, (x.2 : ℝ) / 2⟩ : ℂ)).finite_toSet.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have h := op_shape hP ht
  have h1 := h.ca; have h2 := h.size
  rw [mem_coe, mem_image]
  exact ⟨(t.a, t.c), by rw [mem_product, mem_range, mem_range]; omega, rfl⟩

theorem dN_image {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {N : ℂ → ℝ} (hN : Inv4 N) : N '' refs P = N '' (tv '' Op P) := by
  ext x; constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨t, ht, h⟩ := refs_op hP.2 hv
    exact ⟨tv t, ⟨t, ht, rfl⟩, by rw [← h]; exact (hN v).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨v, hv, h⟩ := op_refs hP.2.1 ht
    exact ⟨v, hv, by rw [← h]; exact hN v⟩

theorem dN_fin {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {N : ℂ → ℝ} (hN : Inv4 N) : (N '' refs P).Finite ∧ (N '' refs P).Nonempty := by
  rw [dN_image hP hN]
  exact ⟨(op_finite hP).image _, ⟨_, _, ⟨nul, Set.mem_insert _ _, rfl⟩, rfl⟩⟩
theorem le_dN {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {N : ℂ → ℝ} (hN : Inv4 N) {v : ℂ} (hv : v ∈ refs P) : N v ≤ dN N P :=
  le_csSup (dN_fin hP hN).1.bddAbove ⟨v, hv, rfl⟩
theorem dN_attain {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {N : ℂ → ℝ} (hN : Inv4 N) : ∃ v ∈ refs P, dN N P = N v := by
  have h := dN_fin hP hN
  obtain ⟨v, hv, e⟩ := h.2.csSup_mem h.1; exact ⟨v, hv, e.symm⟩
theorem le_dN_op {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {N : ℂ → ℝ} (hN : Inv4 N) {t : Tup} (ht : t ∈ Op P) : N (tv t) ≤ dN N P := by
  obtain ⟨v, hv, h⟩ := op_refs hP.2.1 ht
  rw [← h, ← hN]; exact le_dN hP hN hv
theorem dN_attain_op {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {N : ℂ → ℝ} (hN : Inv4 N) : ∃ t ∈ Op P, dN N P = N (tv t) := by
  obtain ⟨v, hv, h⟩ := dN_attain hP hN
  obtain ⟨t, ht, h'⟩ := refs_op hP.2 hv
  exact ⟨t, ht, by rw [h, hN, h']⟩
theorem Op_congr {P Q : Finset Cell} (h : Congruent P Q) : Op P = Op Q := by unfold Op; rw [Opts_congr h]
theorem poly_congr {n : ℕ} {P Q : Finset Cell} (h : Congruent P Q) (hP : IsPolyomino n P) : IsPolyomino n Q := by
  obtain ⟨F, hF⟩ := free_system n
  obtain ⟨s, x, y, t, rfl⟩ := h
  refine ⟨?_, con_image hP.2 _ fun p _ q _ hpq => Or.inr ?_⟩
  · rw [card_image_of_injective, hP.1]
    intro p q h
    have h := add_right_cancel h
    cases s <;> cases x <;> cases y <;> simp [sym, Prod.ext_iff] at h ⊢ <;> omega
  · rw [adj_iff] at hpq ⊢
    cases s <;> cases x <;> cases y <;> simp [sym] <;> omega
theorem dN_congr {n : ℕ} {P Q : Finset Cell} (h : Congruent P Q) (hP : IsPolyomino n P) {N : ℂ → ℝ} (hN : Inv4 N) : dN N P = dN N Q := by
  unfold dN; rw [dN_image hP hN, dN_image (poly_congr h hP) hN, Op_congr h]

theorem norm_half (x y : ℝ) : ‖(⟨x / 2, y / 2⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) / 2 := by
  rw [Complex.norm_def, Complex.normSq_mk, show x / 2 * (x / 2) + y / 2 * (y / 2) = (x ^ 2 + y ^ 2) / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

theorem ell_dN (P : Finset Cell) : ell P = dN (fun v => ‖v‖) P := by
  unfold ell dN refs; congr 1; ext r; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨_, ⟨a, b, ha, hb, rfl⟩, norm_half _ _⟩
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, norm_half _ _⟩

theorem ell_ge {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {v : ℂ} (hv : v ∈ refs P) : ‖v‖ ≤ ell P := by
  rw [ell_dN]; exact le_dN hP norm_inv hv
theorem ell_attain {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : ∃ v ∈ refs P, ell P = ‖v‖ := by
  rw [ell_dN]; exact dN_attain hP norm_inv
theorem ell_pos {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : 1 ≤ ell P := by
  obtain ⟨t, ht, h2⟩ := exists_wide hP.2
  rw [ell_dN]
  refine le_trans ?_ (le_dN_op hP norm_inv (Set.mem_insert_of_mem _ ht))
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  unfold tv; simp only
  have : (2 : ℝ) ≤ t.a := by exact_mod_cast h2
  linarith

/-! ### sums over the free polyominoes -/

theorem fs_spec (n : ℕ) : IsFreeSystem n (freeSys n) := (free_system n).choose_spec
theorem fs_poly {n : ℕ} {P : Finset Cell} (h : P ∈ freeSys n) : IsPolyomino n P := (fs_spec n).1 P h
theorem reps_free {n : ℕ} {I : Finset (Finset Cell)} (h : IsReps n I) : IsFreeSystem n I := ⟨h.poly, fun P hP => by
  obtain ⟨Q, hQ, hc⟩ := h.ex P hP
  exact ⟨Q, ⟨hQ, hc.symm⟩, fun Q' hQ' => h.uniq Q' hQ'.1 Q hQ (hQ'.2.symm.trans hc.symm)⟩⟩
theorem free_reps {n : ℕ} {S : Finset (Finset Cell)} (h : IsFreeSystem n S) : IsReps n S := ⟨h.1, fun Q hQ => by
  obtain ⟨P, ⟨h1, h2⟩, _⟩ := h.2 Q hQ; exact ⟨P, h1, h2.symm⟩, fun P hP Q hQ hc => free_inj h hP hQ hc⟩

theorem sum_free {n : ℕ} {S S' : Finset (Finset Cell)} (h : IsFreeSystem n S) (h' : IsFreeSystem n S') {g : Finset Cell → ℝ} (hg : ∀ P Q, IsPolyomino n P → Congruent P Q → g P = g Q) :
    ∑ P ∈ S, g P = ∑ P ∈ S', g P := by
  have ex : ∀ P ∈ S, ∃ Q ∈ S', Congruent P Q := fun P hP => by obtain ⟨Q, hQ, -⟩ := h'.2 P (h.1 P hP); exact ⟨Q, hQ⟩
  choose! φ h1 h2 using ex
  refine sum_nbij φ h1 (fun P hP Q hQ e => ?_) (fun Q hQ => ?_) fun P hP => hg P _ (h.1 P hP) (h2 P hP)
  · have a := h2 P hP; have b := h2 Q hQ
    rw [show φ P = φ Q from e] at a
    exact free_inj h hP hQ (a.trans b.symm)
  · obtain ⟨P, ⟨hP, hc⟩, -⟩ := h.2 Q (h'.1 Q hQ)
    refine ⟨P, hP, ?_⟩
    exact free_inj h' (h1 P hP) hQ ((h2 P hP).symm.trans hc.symm)
theorem card_free {n : ℕ} {S S' : Finset (Finset Cell)} (h : IsFreeSystem n S) (h' : IsFreeSystem n S') : S.card = S'.card := by
  have := sum_free h h' (g := fun _ => 1) fun _ _ _ _ => rfl
  simp only [sum_const, nsmul_eq_mul, mul_one] at this; exact_mod_cast this

theorem Afree_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Afree n := by
  have h1 := a_le (fs_spec n); have h2 := a_pos hn
  unfold Afree; omega
theorem Ef_sum {n : ℕ} (hn : 1 ≤ n) (f : Finset Cell → ℝ) : Afree n * Ef n f = ∑ P ∈ freeSys n, f P := by
  have : ((freeSys n).card : ℝ) ≠ 0 := by exact_mod_cast (Afree_pos hn).ne'
  unfold Ef Afree; field_simp
theorem Ef_mono {n : ℕ} {f g : Finset Cell → ℝ} (h : ∀ P ∈ freeSys n, f P ≤ g P) : Ef n f ≤ Ef n g := by
  unfold Ef; gcongr with P hP; exact h P hP
theorem Ef_add (n : ℕ) (f g : Finset Cell → ℝ) : Ef n (fun P => f P + g P) = Ef n f + Ef n g := by unfold Ef; rw [sum_add_distrib, add_div]
theorem Ef_mul (n : ℕ) (c : ℝ) (f : Finset Cell → ℝ) : Ef n (fun P => c * f P) = c * Ef n f := by unfold Ef; rw [← mul_sum, mul_div_assoc]
theorem mu_ge {n : ℕ} (hn : 1 ≤ n) : 1 ≤ mu n := by
  have hA : (0 : ℝ) < (freeSys n).card := by exact_mod_cast Afree_pos hn
  unfold mu Ef; rw [le_div_iff₀ hA, one_mul]
  have := card_nsmul_le_sum (freeSys n) ell 1 fun P hP => ell_pos (fs_poly hP)
  simpa using this

/-! ### the largest area -/

theorem region_area {n : ℕ} (hn : 5 ≤ n) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : ∃ A, IsArea F A ∧ R.card ≤ A := by
  classical
  have hb : BddAbove {k | ∃ R, IsRegion F R ∧ R.card = k} := ⟨n ^ 2 * F.card ^ 2, by
    rintro k ⟨R', hR', rfl⟩; have := GU.upper_statement n F R' hn hF hR'; omega⟩
  have hne : {k | ∃ R, IsRegion F R ∧ R.card = k}.Nonempty := ⟨_, R, hR, rfl⟩
  exact ⟨_, ⟨Nat.sSup_mem hne hb, fun k hk => le_csSup hb hk⟩, le_csSup hb ⟨R, hR, rfl⟩⟩

theorem ff_statement : FfStatement := by
  intro n hn
  obtain ⟨X, -, ⟨F, R, hF, hR, -⟩, -⟩ := gap_theorem n hn
  obtain ⟨A, hA, -⟩ := region_area (by omega) hF hR
  have hb : BddAbove {A | ∃ F, IsFence n F ∧ IsArea F A} := ⟨n ^ 2 * GU.freeCount n ^ 2, by
    rintro B ⟨F', hF', hB⟩
    obtain ⟨⟨R', hR', rfl⟩, -⟩ := hB
    have h1 := GU.upper_statement n F' R' (by omega) hF' hR'
    have h2 := card_free (fence_free hF') (fence_free hF)
    have h3 : ∀ F'', IsFence n F'' → F''.card = GU.freeCount n := fun F'' h => (GU.fence_card h).symm
    rw [h3 F' hF'] at h1; omega⟩
  exact ⟨Nat.sSup_mem ⟨A, F, hF, hA⟩ hb, fun B hB => le_csSup hb hB⟩

theorem ff_region {n : ℕ} (hn : 50 ≤ n) : ∃ F R, IsFence n F ∧ IsRegion F R ∧ R.card = ff n := by
  obtain ⟨⟨F, hF, ⟨R, hR, h⟩, -⟩, -⟩ := ff_statement n hn; exact ⟨F, R, hF, hR, h⟩
theorem le_ff {n : ℕ} (hn : 50 ≤ n) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card ≤ ff n := by
  obtain ⟨A, hA, h⟩ := region_area (by omega) hF hR
  exact h.trans ((ff_statement n hn).2 ⟨F, hF, hA⟩)

/-! ### the optimal selection -/

/-- the quadratic form of a choice (`64 F(M)`) -/
def PI (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : ℤ := ∑ P ∈ I, ∑ Q ∈ I, pT (f P) (f Q)

variable {n : ℕ} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}

theorem PI_ge (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : TT I f ^ 2 ≤ PI I f := by
  unfold TT PI; rw [sq, sum_mul_sum]
  refine sum_le_sum fun P _ => sum_le_sum fun Q _ => ?_
  unfold pT; refine le_max_of_le_left ?_
  have : (0 : ℤ) ≤ (f P).a * (f Q).c := by positivity
  nlinarith

theorem PI_le (hf : ∀ P ∈ I, (f P).c ≤ (f P).a) : PI I f ≤ 2 * TT I f ^ 2 := by
  unfold TT PI; rw [sq, sum_mul_sum, mul_sum]
  refine sum_le_sum fun P hP => ?_
  rw [mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  have h1 : ((f P).c : ℤ) ≤ (f P).a := by exact_mod_cast hf P hP
  have h2 : ((f Q).c : ℤ) ≤ (f Q).a := by exact_mod_cast hf Q hQ
  have p1 : (0 : ℤ) ≤ (f P).a := by positivity
  have p2 : (0 : ℤ) ≤ (f Q).a := by positivity
  unfold pT; refine max_le ?_ ?_ <;> nlinarith

/-- the choice of the best options for the norm of an optimal selection -/
theorem best_choice (hn : 50 ≤ n) (hB : Best n I f) (e : Finset Cell → Tup) (he : ∀ P ∈ I, e P ∈ Op P) :
    ∑ P ∈ I, gW I f (e P) ≤ PI I f + 40 * (n : ℤ) ^ 2 * I.card := by
  classical
  obtain ⟨X, hX⟩ := deficits hn hB
  have hS : ∑ P ∈ I, gW I f (f P) = PI I f := rfl
  have gnn : ∀ t, 0 ≤ gW I f t := fun t => sum_nonneg fun Q _ => by unfold pT; exact le_max_of_le_left (by positivity)
  have big : ∀ P ∈ I, gW I f (e P) ≤ 4 * (n : ℤ) ^ 2 * I.card := fun P hP => by
    have h1 := hB.shape hP (he P hP)
    have : ∀ Q ∈ I, pT (e P) (f Q) ≤ 4 * (n : ℤ) ^ 2 := fun Q hQ => by
      have h2 := hB.shapef hQ
      have a1 : ((e P).a : ℤ) + (e P).c ≤ 2 * n := by exact_mod_cast h1.size
      have a2 : ((f Q).a : ℤ) + (f Q).c ≤ 2 * n := by exact_mod_cast h2.size
      have p1 : (0 : ℤ) ≤ (e P).a := by positivity
      have p2 : (0 : ℤ) ≤ (e P).c := by positivity
      have p3 : (0 : ℤ) ≤ (f Q).a := by positivity
      have p4 : (0 : ℤ) ≤ (f Q).c := by positivity
      unfold pT; refine max_le ?_ ?_ <;> nlinarith
    have := sum_le_card_nsmul I _ _ this
    rw [nsmul_eq_mul] at this; unfold gW; linarith
  have key : ∀ P ∈ I, gW I f (e P) ≤ gW I f (f P) + 36 * (n : ℤ) ^ 2 + if P = X then 4 * (n : ℤ) ^ 2 * I.card else 0 := fun P hP => by
    split_ifs with h
    · have := big P hP; have := gnn (f P); have : (0 : ℤ) ≤ 36 * (n : ℤ) ^ 2 := by positivity
      linarith
    · have := hX P hP h _ (he P hP); linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib, hS, sum_const, nsmul_eq_mul, sum_ite_eq']
  have : (0 : ℤ) ≤ 4 * (n : ℤ) ^ 2 * I.card := by positivity
  split_ifs <;> linarith

/-- the total length is large -/
theorem TT_half (hn : 50 ≤ n) (hB : Best n I f) : (I.card : ℤ) ≤ 2 * TT I f ∧ 6400 * (n : ℤ) ^ 4 ≤ I.card := by
  have hT := TT_big hn hB
  have hn0 : (50 : ℤ) ≤ n := by exact_mod_cast hn
  have hT0 : 0 < TT I f := lt_of_lt_of_le (by positivity) hT
  have hTc : TT I f ≤ I.card * (2 * n) := by
    unfold TT; rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun P hP => ?_
    have := (hB.shapef hP).size; exact_mod_cast (by omega : (f P).a ≤ 2 * n)
  refine ⟨?_, ?_⟩
  · have ex : ∀ P ∈ I, ∃ t ∈ Op P, 2 ≤ t.a := fun P hP => by
      obtain ⟨t, ht, h⟩ := exists_wide (hB.reps.poly P hP).2; exact ⟨t, Set.mem_insert_of_mem _ ht, h⟩
    choose! e he h2 using ex
    have h1 := best_choice hn hB e he
    have h3 := PI_le (I := I) (f := f) fun P hP => (hB.shapef hP).ca
    have h4 : ∑ P ∈ I, 2 * TT I f ≤ ∑ P ∈ I, gW I f (e P) := sum_le_sum fun P hP => by
      unfold TT gW; rw [mul_sum]
      refine sum_le_sum fun Q _ => ?_
      have a1 : (2 : ℤ) ≤ (e P).a := by exact_mod_cast h2 P hP
      have p2 : (0 : ℤ) ≤ (f Q).a := by positivity
      have p3 : (0 : ℤ) ≤ (f Q).c := by positivity
      unfold pT; refine le_max_of_le_left ?_; nlinarith
    rw [sum_const, nsmul_eq_mul] at h4
    by_contra hcon
    push Not at hcon
    -- `T (A - T) ≤ 20 n² A` with `T < A/2`
    have h5 : (I.card : ℤ) * (2 * TT I f) ≤ 2 * TT I f ^ 2 + 40 * (n : ℤ) ^ 2 * I.card := by linarith
    have h6 : 40 * (n : ℤ) ^ 2 < TT I f := by nlinarith [sq_nonneg (n : ℤ), pow_pos (show (0 : ℤ) < n by linarith) 3, pow_pos (show (0 : ℤ) < n by linarith) 5, mul_pos (show (0 : ℤ) < n by linarith) (show (0 : ℤ) < n by linarith)]
    nlinarith
  · have : 12800 * (n : ℤ) ^ 5 ≤ I.card * (2 * n) := hT.trans hTc
    have h1 : (6400 * (n : ℤ) ^ 4) * (2 * n) ≤ I.card * (2 * n) := by linarith [show (6400 * (n : ℤ) ^ 4) * (2 * n) = 12800 * (n : ℤ) ^ 5 by ring]
    exact le_of_mul_le_mul_right h1 (by linarith)

/-- `f(n)` and an optimal selection -/
theorem core {n : ℕ} (hn : 50 ≤ n) : ∃ I f, Best n I f ∧ I.card = Afree n ∧ PI I f ≤ 64 * ff n + 64 * (29 * (n : ℤ) ^ 2) + 8 * ((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2) * I.card ∧
    64 * (ff n : ℤ) ≤ PI I f + 8 * (n : ℤ) ^ 2 * I.card ∧ 4 * n ^ 2 < ff n := by
  obtain ⟨X, hX, ⟨F, R, hF, hR, h1⟩, h2⟩ := gap_theorem n hn
  obtain ⟨⟨l, hl, hv⟩, _⟩ := id hX
  obtain ⟨I, f, hB, -, -, h5⟩ := exists_best hX hl hv
  have hVV : GE.VV I f = X := by rw [VV_eq h5, hv]
  have hV : X = PI I f + 8 * ∑ P ∈ I, (f P).d := by rw [← hVV]; rfl
  have d1 : ∑ P ∈ I, (f P).d ≤ I.card * (n : ℤ) ^ 2 := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun P hP => (hB.shapef hP).hi
  have d2 : I.card * (-((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2)) ≤ ∑ P ∈ I, (f P).d := by
    rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun P hP => (hB.shapef hP).lo
  have h6 : (R.card : ℤ) ≤ ff n := by exact_mod_cast le_ff hn hF hR
  have hlow : PI I f ≤ 64 * ff n + 64 * (29 * (n : ℤ) ^ 2) + 8 * ((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2) * I.card := by nlinarith
  have hn0 : (50 : ℤ) ≤ n := by exact_mod_cast hn
  have hbig : 4 * n ^ 2 < ff n := by
    obtain ⟨g1, g2⟩ := TT_half hn hB
    have g3 := PI_ge I f
    have g4 := TT_big hn hB
    have g5 : (I.card : ℤ) ^ 2 ≤ 4 * PI I f := by nlinarith
    have g6 : (I.card : ℤ) * (6400 * (n : ℤ) ^ 4) ≤ 4 * PI I f := by nlinarith
    have n4 : 2500 * (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 := (pow_big hn).2.1
    have g7 : (n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by nlinarith
    have c0 : (0 : ℤ) ≤ I.card := by positivity
    have g8 : 8 * ((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2) * I.card ≤ 32 * (n : ℤ) ^ 2 * I.card := by nlinarith
    have g9 : (I.card : ℤ) * (4000000 * (n : ℤ) ^ 2) ≤ PI I f := by nlinarith
    have g10 : (n : ℤ) ^ 4 ≤ I.card := by nlinarith [pow_pos (show (0 : ℤ) < n by linarith) 4]
    have g11 : 2500 * (n : ℤ) ^ 2 ≤ I.card := n4.trans g10
    have g12 : (I.card : ℤ) * (n : ℤ) ^ 2 * 3999968 ≤ 64 * ff n + 2496 * (n : ℤ) ^ 2 := by nlinarith
    have g13 : (1 : ℤ) ≤ I.card := by nlinarith
    have g14 : (n : ℤ) ^ 2 ≤ I.card * (n : ℤ) ^ 2 := by nlinarith [sq_nonneg (n : ℤ)]
    have : 4 * (n : ℤ) ^ 2 < ff n := by nlinarith
    exact_mod_cast this
  refine ⟨I, f, hB, card_free (reps_free hB.reps) (fs_spec n), hlow, ?_, hbig⟩
  obtain ⟨F', R', hF', hR', e⟩ := ff_region hn
  have := h2 F' R' hF' hR' (by rw [e]; exact hbig)
  rw [e] at this; linarith

end Fences.LS
