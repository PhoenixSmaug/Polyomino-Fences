import Fences.LsG3
import Fences.LsE2

/-! Means over fixed and over free polyominoes; functions of the filled shape; [Corollary 21.7] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE
open Complex (I)

/-! ### fixed and free polyominoes -/

theorem sym_comp (a b c a' b' c' : Bool) : ∃ s x y : Bool, (∀ p : Cell, sym a b c p = sym a' b' c' (sym s x y p)) ∧ ((a, b, c) ≠ (a', b', c') → (s, x, y) ≠ (false, false, false)) := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
  first
  | (refine ⟨false, false, false, fun p => ?_, ?_⟩ <;> (simp [sym]; done))
  | (refine ⟨false, false, true, fun p => ?_, ?_⟩ <;> (simp [sym]; done))
  | (refine ⟨false, true, false, fun p => ?_, ?_⟩ <;> (simp [sym]; done))
  | (refine ⟨false, true, true, fun p => ?_, ?_⟩ <;> (simp [sym]; done))
  | (refine ⟨true, false, false, fun p => ?_, ?_⟩ <;> (simp [sym]; done))
  | (refine ⟨true, false, true, fun p => ?_, ?_⟩ <;> (simp [sym]; done))
  | (refine ⟨true, true, false, fun p => ?_, ?_⟩ <;> (simp [sym]; done))
  | (refine ⟨true, true, true, fun p => ?_, ?_⟩ <;> (simp [sym]; done))

theorem sym_con (a b c : Bool) {P : Finset Cell} (h : Connected Adj4 P) : Connected Adj4 (P.image (sym a b c)) ∧ (P.image (sym a b c)).card = P.card := by
  refine ⟨con_image h _ fun p _ q _ hpq => Or.inr ?_, card_image_of_injective _ (sym_inj a b c)⟩
  rw [adj_iff] at hpq ⊢
  cases a <;> cases b <;> cases c <;> simp [sym] <;> omega

open Classical in
/-- the fixed version of the image under a symmetry -/
noncomputable def fx (P : Finset Cell) (g : Bool × Bool × Bool) : Finset Cell := if h : Connected Adj4 (P.image (sym g.1 g.2.1 g.2.2)) then (fixed_ex h).choose else ∅
theorem fx_spec {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) (g : Bool × Bool × Bool) : fx P g ∈ Fixed n ∧ ∃ t, fx P g = GS.tr t (P.image (sym g.1 g.2.1 g.2.2)) := by
  have h := sym_con g.1 g.2.1 g.2.2 hP.2
  have h1 := (fixed_ex h.1).choose_spec.1
  unfold fx; rw [dif_pos h.1]
  have e : (P.image (sym g.1 g.2.1 g.2.2)).card = n := h.2.trans hP.1
  have key : ∀ Q, Q ∈ Fixed (P.image (sym g.1 g.2.1 g.2.2)).card → Q ∈ Fixed n := fun Q hQ => by rwa [e] at hQ
  exact ⟨key _ h1.1, h1.2⟩
theorem fx_cong {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) (g : Bool × Bool × Bool) : Congruent P (fx P g) := by
  obtain ⟨-, t, h⟩ := fx_spec hP g
  refine ⟨g.1, g.2.1, g.2.2, t, ?_⟩
  rw [h]; unfold GS.tr; rw [image_image]; rfl

open Classical in
/-- the fixed versions of a polyomino -/
noncomputable def orb (n : ℕ) (P : Finset Cell) : Finset (Finset Cell) := (FA n).filter fun Q => Congruent P Q

theorem orb_eq {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : orb n P = univ.image (fx P) := by
  classical
  ext Q
  unfold orb; rw [mem_filter, mem_FA, mem_image]
  constructor
  · rintro ⟨hQ, s, x, y, t, h⟩
    refine ⟨(s, x, y), mem_univ _, ?_⟩
    obtain ⟨h1, t', h2⟩ := fx_spec hP (s, x, y)
    have h3 : Q = GS.tr t (P.image (sym s x y)) := by rw [h]; unfold GS.tr; rw [image_image]; rfl
    refine fixed_eq h1 hQ (-t' + t) ?_
    rw [h2, h3, GS.tr_tr]; congr 1; abel
  · rintro ⟨g, -, rfl⟩; exact ⟨(fx_spec hP g).1, fx_cong hP g⟩

theorem orb_card {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : 1 ≤ (orb n P).card ∧ (orb n P).card ≤ 8 ∧ (¬ Smt P → (orb n P).card = 8) := by
  classical
  rw [orb_eq hP]
  have h8 : (univ : Finset (Bool × Bool × Bool)).card = 8 := rfl
  refine ⟨card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (false, false, false))⟩, card_image_le.trans h8.le, fun hs => ?_⟩
  rw [card_image_of_injective, h8]
  intro g g' hgg
  by_contra hne
  obtain ⟨-, t, h1⟩ := fx_spec hP g; obtain ⟨-, t', h2⟩ := fx_spec hP g'
  rw [h1, h2] at hgg
  obtain ⟨a, b, c⟩ := g; obtain ⟨a', b', c'⟩ := g'
  obtain ⟨s, x, y, h3, h4⟩ := sym_comp a b c a' b' c'
  -- `ρ' (ρ'' P) = ρ' P + u`
  refine hs ⟨s, x, y, h4 hne, ?_⟩
  have h5 : P.image (sym a b c) = GS.tr (t' - t) (P.image (sym a' b' c')) := by
    have := congrArg (GS.tr (-t)) hgg
    rw [GS.tr_tr, GS.tr_tr, add_neg_cancel, GS.tr_zero, ← sub_eq_add_neg] at this; exact this
  -- the translation in the coordinates before `ρ'`
  obtain ⟨w, hw⟩ : ∃ w : Cell, ∀ p, sym a' b' c' (p + w) + (t' - t) = sym a' b' c' p := by
    cases a' <;> cases b' <;> cases c' <;>
    [exact ⟨(-(t' - t).1, -(t' - t).2), fun p => by ext <;> simp [sym] <;> ring⟩; exact ⟨(-(t' - t).1, (t' - t).2), fun p => by ext <;> simp [sym] <;> ring⟩;
     exact ⟨((t' - t).1, -(t' - t).2), fun p => by ext <;> simp [sym] <;> ring⟩; exact ⟨((t' - t).1, (t' - t).2), fun p => by ext <;> simp [sym] <;> ring⟩;
     exact ⟨(-(t' - t).2, -(t' - t).1), fun p => by ext <;> simp [sym] <;> ring⟩; exact ⟨((t' - t).2, -(t' - t).1), fun p => by ext <;> simp [sym] <;> ring⟩;
     exact ⟨(-(t' - t).2, (t' - t).1), fun p => by ext <;> simp [sym] <;> ring⟩; exact ⟨((t' - t).2, (t' - t).1), fun p => by ext <;> simp [sym] <;> ring⟩]
  refine ⟨w, ?_⟩
  ext p
  constructor
  · intro hp
    -- `ρ' p + (t'-t) ∈ ρ P`
    have h6 : sym a' b' c' p + (t' - t) ∈ P.image (sym a b c) := by rw [h5, GS.mem_tr, add_sub_cancel_right]; exact mem_image_of_mem _ hp
    obtain ⟨r, hr, e⟩ := mem_image.1 h6
    rw [h3] at e
    refine mem_image.2 ⟨r, hr, ?_⟩
    have h7 := hw (sym s x y r)
    rw [e] at h7
    exact sym_inj a' b' c' (add_right_cancel h7)
  · intro hp
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hp
    have h6 : sym a b c r ∈ P.image (sym a b c) := mem_image_of_mem _ hr
    rw [h5, GS.mem_tr, h3] at h6
    obtain ⟨r', hr', e⟩ := mem_image.1 h6
    have h7 := hw (sym s x y r)
    have : sym a' b' c' (sym s x y r + w) = sym a' b' c' r' := by rw [e, ← h7]; abel
    rw [sym_inj a' b' c' this]; exact hr'

/-- the sums over the fixed and over the free polyominoes -/
theorem fixed_free {n : ℕ} {ψ : Finset Cell → ℝ} (hψ : ∀ P Q, IsPolyomino n P → Congruent P Q → ψ P = ψ Q) : ∑ Q ∈ FA n, ψ Q = ∑ P ∈ freeSys n, (orb n P).card * ψ P := by
  classical
  have h1 : FA n = (freeSys n).biUnion (orb n) := by
    ext Q; rw [mem_biUnion]; constructor
    · intro hQ
      obtain ⟨P, ⟨hP, hc⟩, -⟩ := (fs_spec n).2 Q (mem_FA.1 hQ).1
      exact ⟨P, hP, mem_filter.2 ⟨hQ, hc.symm⟩⟩
    · rintro ⟨P, -, h⟩; exact (mem_filter.1 h).1
  rw [h1, sum_biUnion]
  · refine sum_congr rfl fun P hP => ?_
    have e : ∑ Q ∈ orb n P, ψ Q = ∑ _Q ∈ orb n P, ψ P := sum_congr rfl fun Q hQ => (hψ P Q (fs_poly hP) (mem_filter.1 hQ).2).symm
    rw [e, sum_const, nsmul_eq_mul]
  · intro P hP Q hQ hne
    rw [Function.onFun, disjoint_left]; intro R h1 h2
    exact hne (free_inj (fs_spec n) hP hQ ((mem_filter.1 h1).2.trans (mem_filter.1 h2).2.symm))

theorem smt_congr {n : ℕ} {P Q : Finset Cell} (hP : IsPolyomino n P) (h : Congruent P Q) (hs : Smt P) : (orb n P).card = (orb n Q).card := by
  classical
  have : orb n P = orb n Q := by unfold orb; ext R; simp only [mem_filter]; exact and_congr_right fun _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  rw [this]

/-- comparison of the two means -/
theorem free_close {n : ℕ} (hn : 1 ≤ n) {ψ : Finset Cell → ℝ} (hψ : ∀ P Q, IsPolyomino n P → Congruent P Q → ψ P = ψ Q) {B : ℝ} (h0 : ∀ P, IsPolyomino n P → 0 ≤ ψ P ∧ ψ P ≤ B) :
    |(a n : ℝ) * Ex n ψ - 8 * (Afree n * Ef n ψ)| ≤ 8 * B * (a n * Pr n Smt) := by
  classical
  have ha : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hB : 0 ≤ B := by obtain ⟨P, hP⟩ := card_pos.1 (Afree_pos hn); have := h0 P (fs_poly hP); linarith
  rw [Ef_sum hn, Ex_eq, mul_div_cancel₀ _ ha.ne', fixed_free hψ, mul_sum, ← sum_sub_distrib]
  have hPr : (a n : ℝ) * Pr n Smt = ((FA n).filter Smt).card := by
    unfold Pr; rw [mul_div_cancel₀ _ ha.ne', ← Set.ncard_coe_finset]; congr 2; ext P; rw [mem_coe, mem_filter, mem_FA]; rfl
  rw [hPr]
  have h1 : ∀ P ∈ freeSys n, |((orb n P).card : ℝ) * ψ P - 8 * ψ P| ≤ if Smt P then 8 * B else 0 := fun P hP => by
    obtain ⟨c1, c2, c3⟩ := orb_card (fs_poly hP)
    obtain ⟨b1, b2⟩ := h0 P (fs_poly hP)
    split_ifs with h
    · have c2' : ((orb n P).card : ℝ) ≤ 8 := by exact_mod_cast c2
      have c1' : (0 : ℝ) ≤ (orb n P).card := Nat.cast_nonneg _
      rw [← sub_mul, abs_mul, abs_of_nonneg b1, abs_of_nonpos (by linarith)]
      nlinarith
    · rw [c3 h]; simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  -- every symmetric free polyomino has a symmetric fixed version
  have h2 : ((freeSys n).filter Smt).card ≤ ((FA n).filter Smt).card := by
    refine card_le_card_of_injOn (fun P => fx P (false, false, false)) (fun P hP => ?_) fun P hP Q hQ e => ?_
    · obtain ⟨hP, hs⟩ := mem_filter.1 hP
      obtain ⟨h3, t, h4⟩ := fx_spec (fs_poly hP) (false, false, false)
      refine mem_filter.2 ⟨mem_FA.2 h3, ?_⟩
      have e : P.image (sym false false false) = P := by rw [show sym false false false = id from funext fun p => by simp [sym]]; exact image_id
      simp only at h4; rw [e] at h4
      obtain ⟨s, x, y, h5, u, h6⟩ := hs
      -- conjugate the symmetry with the translation
      refine ⟨s, x, y, h5, u + t - sym s x y t, ?_⟩
      have lin : ∀ p q : Cell, sym s x y (p + q) = sym s x y p + sym s x y q := fun p q => by cases s <;> cases x <;> cases y <;> ext <;> simp [sym] <;> ring
      show fx P (false, false, false) = (fx P (false, false, false)).image _
      rw [h4]; ext p
      rw [GS.mem_tr, mem_image]
      constructor
      · intro hp; rw [h6] at hp; obtain ⟨r, hr, e⟩ := mem_image.1 hp
        exact ⟨r + t, by rw [GS.mem_tr, add_sub_cancel_right]; exact hr, by rw [lin, ← sub_add_cancel p t, ← e]; abel⟩
      · rintro ⟨r, hr, e⟩; rw [GS.mem_tr] at hr
        rw [h6]; refine mem_image.2 ⟨r - t, hr, ?_⟩
        have := lin (r - t) t; rw [sub_add_cancel] at this
        rw [← e, this]; abel
    · have a := fx_cong (fs_poly (mem_filter.1 hP).1) (false, false, false); have b := fx_cong (fs_poly (mem_filter.1 hQ).1) (false, false, false)
      rw [show fx P (false, false, false) = fx Q (false, false, false) from e] at a
      exact free_inj (fs_spec n) (mem_filter.1 hP).1 (mem_filter.1 hQ).1 (a.trans b.symm)
  calc _ = 8 * B * (((freeSys n).filter Smt).card : ℝ) := by ring
    _ ≤ _ := by gcongr

/-! ### functions of the filled shape -/

theorem fil_fill (P : Finset Cell) : fil P = ↑(fill P) := by ext c; unfold fil; rw [mem_coe, mem_fill]; rfl

/-- `diam_W` as a function of the filled shape -/
noncomputable def dF (N : ℂ → ℝ) (S : Set Cell) : ℝ :=
  sSup (N '' {v | ∃ d e : Dart, (rc d ∈ S ∧ lc d ∉ S) ∧ (rc e ∈ S ∧ lc e ∉ S) ∧ v = ⟨(((mid d).1 - (mid e).1 : ℤ) : ℝ) / 2, (((mid d).2 - (mid e).2 : ℤ) : ℝ) / 2⟩})
theorem dN_fil (N : ℂ → ℝ) (P : Finset Cell) : dN N P = dF N (fil P) := by
  unfold dN dF refs; rw [fil_fill]; simp only [mem_coe, outer_iff]

theorem mean_layer (n : ℕ) {φ : Finset Cell → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ P ∈ FA n, 0 ≤ φ P ∧ φ P ≤ B) : Ex n φ = ∫ t in (0 : ℝ)..B, Pr n (fun P => t < φ P) := by
  classical
  have e : ∀ t : ℝ, Pr n (fun P => t < φ P) = (∑ P ∈ FA n, (Set.Iio (φ P)).indicator (fun _ => (1 : ℝ)) t) / a n := fun t => by
    unfold Pr; congr 1
    have : {P ∈ Fixed n | t < φ P} = ↑((FA n).filter fun P => t < φ P) := by ext P; rw [mem_coe, mem_filter, mem_FA]; rfl
    rw [this, Set.ncard_coe_finset, card_filter]; push_cast
    exact sum_congr rfl fun P _ => by simp [Set.indicator]
  have hi : ∀ P ∈ FA n, IntervalIntegrable ((Set.Iio (φ P)).indicator fun _ => (1 : ℝ)) volume 0 B := fun P _ => by
    rw [intervalIntegrable_iff]; exact (integrableOn_const (by simp)).indicator measurableSet_Iio
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum hi, Ex_eq]; congr 1
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨h1, h2⟩ := h P hP
  rw [intervalIntegral.integral_of_le hB, setIntegral_indicator measurableSet_Iio]
  have : (Set.Ioc 0 B ∩ Set.Iio (φ P) : Set ℝ) =ᵐ[volume] Set.Ioc 0 (φ P) := by
    have e2 : Set.Ioc 0 B ∩ Set.Iio (φ P) = Set.Ioo 0 (φ P) := by ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> (try constructor) <;> linarith [h.1, h.2]
    rw [e2]; exact Ioo_ae_eq_Ioc
  rw [setIntegral_congr_set this, setIntegral_const]; simp [Measure.real, h1]

theorem Pr_meas (n : ℕ) (φ : Finset Cell → ℝ) (B : ℝ) : IntervalIntegrable (fun t => Pr n (fun P => t < φ P)) volume 0 B := by
  have : Antitone fun t => Pr n (fun P => t < φ P) := fun s t hst => by
    show Pr n _ ≤ Pr n _
    unfold Pr; refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
    exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, hst.trans_lt hP.2⟩) ((fixed_finite n).subset (Set.sep_subset _ _))
  exact this.intervalIntegrable

/-- **the means of functions of the filled shape for `n` and `n + k`** -/
theorem shape_mean : ∃ C : ℝ, 0 < C ∧ ∃ n₁ : ℕ, 3 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ k : ℕ, (k : ℝ) ≤ Real.sqrt n / Real.log n → ∀ (F : Set Cell → ℝ) (B : ℝ), 0 ≤ B →
    (∀ P ∈ FA n, 0 ≤ F (fil P) ∧ F (fil P) ≤ B) → (∀ P ∈ FA (n + k), 0 ≤ F (fil P) ∧ F (fil P) ≤ B) →
    Ex (n + k) (fun P => F (fil P)) ≤ Real.exp (C * k * Real.log n / Real.sqrt n) * Ex n (fun P => F (fil P)) + B * Real.exp (-(Real.log n) ^ 2) ∧
    Ex n (fun P => F (fil P)) ≤ Real.exp (C * k * Real.log n / Real.sqrt n) * Ex (n + k) (fun P => F (fil P)) + B * Real.exp (-(Real.log n) ^ 2) := by
  obtain ⟨C, n₁, hw⟩ := window_statement
  refine ⟨max C 1, by positivity, max n₁ 3, le_max_right _ _, fun n hn k hk F B hB h1 h2 => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set η := max C 1 * k * Real.log n / Real.sqrt n with hη
  have hη0 : 0 ≤ η := by positivity
  set θ := Real.exp (-(Real.log n) ^ 2)
  have hθ : 0 < θ := Real.exp_pos _
  have key : ∀ t : ℝ, Pr (n + k) (fun P => t < F (fil P)) ≤ Real.exp η * Pr n (fun P => t < F (fil P)) + θ ∧ Pr n (fun P => t < F (fil P)) ≤ Real.exp η * Pr (n + k) (fun P => t < F (fil P)) + θ := fun t => by
    have he : 1 ≤ Real.exp η := Real.one_le_exp hη0
    have p1 := Pr_nonneg n (fun P => t < F (fil P)); have p2 := Pr_nonneg (n + k) (fun P => t < F (fil P))
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; rw [Nat.add_zero] at *; constructor <;> nlinarith
    have h3 := (hw n ((le_max_left _ _).trans hn) k hk0 hk {S | t < F S}).1
    by_cases h4 : θ ≤ Pr n (fun P => t < F (fil P)) ∨ θ ≤ Pr (n + k) (fun P => t < F (fil P))
    · obtain ⟨g1, g2, g3⟩ := h3 h4
      change 0 < Pr n (fun P => t < F (fil P)) at g1; change 0 < Pr (n + k) (fun P => t < F (fil P)) at g2
      change |Real.log (Pr (n + k) (fun P => t < F (fil P)) / Pr n (fun P => t < F (fil P)))| ≤ _ at g3
      have g4 : C * k * Real.log n / Real.sqrt n ≤ η := by rw [hη]; gcongr; exact le_max_left _ _
      have g5 := abs_le.1 (g3.trans g4)
      rw [Real.log_div g2.ne' g1.ne'] at g5
      have a1 : Pr (n + k) (fun P => t < F (fil P)) ≤ Real.exp η * Pr n (fun P => t < F (fil P)) := by
        rw [← Real.exp_log g2, ← Real.exp_log g1, ← Real.exp_add, Real.exp_le_exp]; linarith [g5.2]
      have a2 : Pr n (fun P => t < F (fil P)) ≤ Real.exp η * Pr (n + k) (fun P => t < F (fil P)) := by
        rw [← Real.exp_log g2, ← Real.exp_log g1, ← Real.exp_add, Real.exp_le_exp]; linarith [g5.1]
      constructor <;> linarith
    · push Not at h4; constructor
      · have := mul_nonneg (Real.exp_pos η).le p1; linarith [h4.2]
      · have := mul_nonneg (Real.exp_pos η).le p2; linarith [h4.1]
  have fin : ∀ m m' : ℕ, (∀ t : ℝ, Pr m (fun P => t < F (fil P)) ≤ Real.exp η * Pr m' (fun P => t < F (fil P)) + θ) → (∀ P ∈ FA m, 0 ≤ F (fil P) ∧ F (fil P) ≤ B) → (∀ P ∈ FA m', 0 ≤ F (fil P) ∧ F (fil P) ≤ B) →
      Ex m (fun P => F (fil P)) ≤ Real.exp η * Ex m' (fun P => F (fil P)) + B * θ := fun m m' h h3 h4 => by
    rw [mean_layer m hB h3, mean_layer m' hB h4, ← intervalIntegral.integral_const_mul]
    have e : B * θ = ∫ t in (0 : ℝ)..B, θ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [e, ← intervalIntegral.integral_add ((Pr_meas m' _ B).const_mul _) (by simp)]
    exact intervalIntegral.integral_mono_on hB (Pr_meas m _ B) (((Pr_meas m' _ B).const_mul _).add (by simp)) fun t _ => h t
  exact ⟨fin (n + k) n (fun t => (key t).1) h2 h1, fin n (n + k) (fun t => (key t).2) h1 h2⟩

end Fences.LS
