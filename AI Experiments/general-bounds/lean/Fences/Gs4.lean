import Fences.Gs3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Lists of animals; cutting into pieces costs little (E3). -/

namespace Fences.GS
open Finset

/-! ### products of lists -/

/-- the product of a list of animals -/
noncomputable def gl : List (Finset Cell) → Finset Cell
  | [] => ∅
  | [X] => X
  | X :: Y :: l => glue X (gl (Y :: l))

theorem gl_cons (X : Finset Cell) {l : List (Finset Cell)} (h : l ≠ []) : gl (X :: l) = glue X (gl l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons Y l => rfl

theorem gl_spec : ∀ l : List (Finset Cell), l ≠ [] → (∀ X ∈ l, IsAn X) →
    IsAn (gl l) ∧ (gl l).card = (l.map card).sum ∧ width (gl l) = (l.map width).sum
  | [], h, _ => absurd rfl h
  | [X], _, h => ⟨h X (by simp), by simp [gl], by simp [gl]⟩
  | X :: Y :: l, _, h => by
    obtain ⟨h1, h2, h3⟩ := gl_spec (Y :: l) (by simp) fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)
    have h0 := h X (by simp)
    rw [gl_cons X (by simp), glue_card h0 h1, glue_width h0 h1, h2, h3, List.map_cons (f := card) (a := X), List.map_cons (f := width) (a := X), List.sum_cons, List.sum_cons]
    exact ⟨glue_an h0 h1, rfl, rfl⟩

theorem gl_inj : ∀ l l' : List (Finset Cell), (∀ X ∈ l, IsAn X) → (∀ X ∈ l', IsAn X) → l.map card = l'.map card → gl l = gl l' → l = l'
  | [], l', _, _, h, _ => by symm; simpa using h.symm
  | [X], l', _, _, h, h' => by
    cases l' with
    | nil => simp at h
    | cons X' l' => cases l' with
      | nil => simpa [gl] using h'
      | cons Y' l' => simp at h
  | X :: Y :: l, l', a, a', h, h' => by
    cases l' with
    | nil => simp at h
    | cons X' l' => cases l' with
      | nil => simp at h
      | cons Y' l' =>
        rw [List.map_cons, List.map_cons (a := X'), List.cons.injEq] at h
        rw [gl_cons X (by simp), gl_cons X' (by simp)] at h'
        have b := fun Z (hZ : Z ∈ Y :: l) => a Z (List.mem_cons_of_mem _ hZ)
        have b' := fun Z (hZ : Z ∈ Y' :: l') => a' Z (List.mem_cons_of_mem _ hZ)
        have := glue_cancel_card (a X (by simp)) (gl_spec _ (by simp) b).1 (a' X' (by simp)) (gl_spec _ (by simp) b').1 h' h.1
        rw [this.1, gl_inj (Y :: l) (Y' :: l') b b' h.2 this.2]

/-- lists of animals with given sizes and total width `≥ u` -/
def Lists (ss : List ℕ) (u : ℝ) : Set (List (Finset Cell)) := {l | (∀ X ∈ l, IsAn X) ∧ l.map card = ss ∧ u ≤ ((l.map width).sum : ℕ)}

theorem lists_count (ss : List ℕ) (u : ℝ) (h : ss ≠ []) : (Lists ss u).Finite ∧ (Lists ss u).ncard ≤ cnt ss.sum u := by
  have h1 : Set.MapsTo gl (Lists ss u) {P | IsAn P ∧ P.card = ss.sum ∧ u ≤ width P} := by
    rintro l ⟨a1, a2, a3⟩
    obtain ⟨b1, b2, b3⟩ := gl_spec l (by rintro rfl; exact h a2.symm) a1
    exact ⟨b1, by rw [b2, a2], by rw [b3]; exact a3⟩
  have h2 : Set.InjOn gl (Lists ss u) := fun l hl l' hl' h => gl_inj l l' hl.1 hl'.1 (hl.2.1.trans hl'.2.1.symm) h
  exact ⟨Set.Finite.of_injOn h1 h2 (cnt_finite _ _), Set.ncard_le_ncard_of_injOn _ h1 h2 (cnt_finite _ _)⟩

/-! ### placing shapes along a word -/

/-- the union of the shapes `Xs` at the positions `ps` -/
def place (ps : List Cell) (Xs : List (Finset Cell)) : Finset Cell := ((ps.zip Xs).map fun x => tr x.1 x.2).foldr (· ∪ ·) ∅

theorem mem_foldr (l : List (Finset Cell)) (p : Cell) : p ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ l, p ∈ A := by
  induction l with
  | nil => simp
  | cons A l ih => simp [ih]

/-- the marked entries of a word (size not 0) with their positions -/
def marked (w : List (Cell × ℕ)) : List (Cell × ℕ) := (dec 0 w).filter (·.2 ≠ 0)

theorem dec_pad (k : ℕ) : ∀ (w : List (Cell × ℕ)) (p : Cell),
    (dec p (w ++ List.replicate k ((0, 0), 0))).filter (·.2 ≠ 0) = (dec p w).filter (·.2 ≠ 0)
  | [], p => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : p + (0, 0) = p := by ext <;> simp
      simp only [List.nil_append, List.replicate_succ, dec, this] at ih ⊢
      rw [List.filter_cons]; simpa using ih
  | (u, b) :: w, p => by
    simp only [List.cons_append, dec, List.filter_cons]; rw [dec_pad k w]

/-- the alphabet -/
def letters (r : ℕ) : Finset (Cell × ℕ) := (Finset.Icc (-(8 * r : ℕ) : ℤ) (8 * r : ℕ) ×ˢ Finset.Icc (-(8 * r : ℕ) : ℤ) (8 * r : ℕ)) ×ˢ Finset.range (4 * r + 1)

theorem letters_card (r : ℕ) : (letters r).card = (16 * r + 1) ^ 2 * (4 * r + 1) := by
  unfold letters; rw [card_product, card_product, Int.card_Icc, card_range]
  have : ((8 * r : ℕ) + 1 - -(8 * r : ℕ) : ℤ).toNat = 16 * r + 1 := by omega
  rw [this]; ring

/-- E3 for fixed `r` and `n` -/
theorem cut_count (r n : ℕ) (hr : 1 ≤ r) (u : ℝ) : {P | IsAn P ∧ P.card = n ∧ ∃ S : Finset (Finset Cell),
    (∀ A ∈ S, Connected Adj4 A ∧ A.card ≤ 4 * r) ∧ (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧ S.biUnion id = P ∧ S.card * r ≤ P.card + r ∧
    u ≤ ∑ A ∈ S, (width A : ℝ)}.ncard ≤ (letters r).card ^ (2 * (n / r) + 1) * cnt n u := by
  classical
  obtain ⟨hW, hW'⟩ := words (letters r) (2 * (n / r) + 1)
  set W := {w : List (Cell × ℕ) | w.length = 2 * (n / r) + 1 ∧ ∀ x ∈ w, x ∈ letters r} with hWd
  let T : List (Cell × ℕ) → Set (Finset Cell) := fun w =>
    if ((marked w).map Prod.snd).sum = n ∧ marked w ≠ [] then place ((marked w).map Prod.fst) '' Lists ((marked w).map Prod.snd) u else ∅
  have hT : ∀ w, (T w).Finite ∧ (T w).ncard ≤ cnt n u := by
    intro w
    by_cases h : ((marked w).map Prod.snd).sum = n ∧ marked w ≠ []
    · simp only [T, h, ne_eq, not_false_eq_true, and_self, ite_true]
      obtain ⟨a, b⟩ := lists_count ((marked w).map Prod.snd) u (by simpa using h.2)
      rw [h.1] at b
      exact ⟨a.image _, (Set.ncard_image_le a).trans b⟩
    · simp only [T]; rw [ite_eq_right h]; simp
  have hsub : {P | IsAn P ∧ P.card = n ∧ ∃ S : Finset (Finset Cell),
      (∀ A ∈ S, Connected Adj4 A ∧ A.card ≤ 4 * r) ∧ (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧ S.biUnion id = P ∧ S.card * r ≤ P.card + r ∧
      u ≤ ∑ A ∈ S, (width A : ℝ)} ⊆ ⋃ w ∈ hW.toFinset, T w := by
    rintro P ⟨hP, hn, S, s1, s2, s3, s4, s5⟩
    have h0 : (0, 0) ∈ S.biUnion id := by rw [s3]; exact hP.2.1
    obtain ⟨A0, hA0, h0⟩ := mem_biUnion.1 h0
    obtain ⟨l, ⟨t, ht⟩, l1, l2, l3, l4, l5⟩ := cover_walk S (fun A B => ∃ x ∈ A, ∃ y ∈ B, Adj4 x y)
      (fun A B ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, adj_symm h⟩) A0 hA0 (by
        intro φ f0 fs A hA
        obtain ⟨x, hx⟩ := (s1 A hA).1.1
        have key := con_ind (φ := fun x => ∀ A ∈ S, x ∈ A → φ A) hP.1 hP.2.1 (fun A hA h => by
            by_cases hAA : A = A0
            · rw [hAA]; exact f0
            · exact absurd h0 (disjoint_left.1 (s2 A hA A0 hA0 hAA) h))
          (fun x hx y hy hxy ih B hB hyB => by
            rw [← s3] at hx; obtain ⟨C, hC, hxC⟩ := mem_biUnion.1 hx
            exact fs C hC B hB ⟨x, hxC, y, hyB, hxy⟩ (ih C hC hxC))
        exact key x (by rw [← s3]; exact mem_biUnion.2 ⟨A, hA, hx⟩) A hA hx)
    let f : Finset Cell × Bool → Cell × ℕ := fun x => (bt x.1, if x.2 then x.1.card else 0)
    let w0 := enc 0 (l.map f)
    have hN : S.card ≤ n / r + 1 := by
      rw [← Nat.add_div_right _ hr, Nat.le_div_iff_mul_le hr, ← hn]; exact s4
    have hlen : w0.length ≤ 2 * (n / r) + 1 := by
      simp only [w0]; rw [enc_length, List.length_map]; omega
    have hbt0 : bt A0 = 0 := bt_eq h0 fun p hp => hP.2.2 p (by rw [← s3]; exact mem_biUnion.2 ⟨A0, hA0, hp⟩)
    have hw0 : ∀ x ∈ w0, x ∈ letters r := by
      refine enc_mem (· ∈ letters r) _ _ ?_ ?_
      · rw [ht]; have := (s1 A0 hA0).2
        simp [f, letters, hbt0]; omega
      · rw [List.isChain_map]
        refine List.IsChain.imp_of_mem_imp ?_ l1
        rintro ⟨A, b⟩ ⟨B, b'⟩ hA hB ⟨x, hx, y, hy, hxy⟩
        have hA := s1 A (l5 _ hA); have hB := s1 B (l5 _ hB)
        simp only at hx hy
        have bA := (bt_spec hA.1.1).1; have bB := (bt_spec hB.1.1).1
        have a1 := con_dist hA.1 bA hx; have a2 := con_dist hA.1 hx bA
        have a3 := con_dist' hA.1 bA hx; have a4 := con_dist' hA.1 hx bA
        have b1 := con_dist hB.1 bB hy; have b2 := con_dist hB.1 hy bB
        have b3 := con_dist' hB.1 bB hy; have b4 := con_dist' hB.1 hy bB
        have := width_le A; have := width_le B; have := height_le A; have := height_le B
        rw [adj_iff] at hxy
        simp only [letters, f, mem_product, mem_Icc, mem_range, Prod.fst_sub, Prod.snd_sub]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        split_ifs <;> omega
    let w := w0 ++ List.replicate (2 * (n / r) + 1 - w0.length) ((0, 0), 0)
    have hw : w ∈ W := by
      refine ⟨by simp only [w, List.length_append, List.length_replicate]; omega, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with h | h
      · exact hw0 x h
      · rw [List.eq_of_mem_replicate h]; simp [letters]
    have hmk : marked w = (l.filter (·.2)).map fun x => (bt x.1, x.1.card) := by
      unfold marked; simp only [w]; rw [dec_pad]; simp only [w0]; rw [dec_enc, List.filter_map]
      have : l.filter ((fun x : Cell × ℕ => decide (x.2 ≠ 0)) ∘ f) = l.filter (·.2) := by
        refine List.filter_congr fun x hx => ?_
        have : x.1.card ≠ 0 := (card_pos.2 (s1 _ (l5 x hx)).1.1).ne'
        cases hb : x.2 <;> simp [f, hb]
        exact (s1 _ (l5 x hx)).1.1.ne_empty
      rw [this]
      refine List.map_congr_left fun x hx => ?_
      have := (List.mem_filter.1 hx).2
      simp only [f]; rw [ite_eq_left this]
    set m := (l.filter (·.2)).map Prod.fst with hm
    have hmk' : marked w = m.map fun A => (bt A, A.card) := by rw [hmk, hm, List.map_map]; rfl
    have hsum : ∀ g : Finset Cell → ℕ, (m.map g).sum = ∑ A ∈ S, g A := by
      intro g
      have : m.toFinset = S := by ext A; rw [List.mem_toFinset, l3 A]
      rw [← this, List.sum_toFinset g l2]
    have hc : ∑ A ∈ S, A.card = n := by rw [← hn, ← s3]; exact (card_biUnion s2).symm
    refine Set.mem_iUnion₂.2 ⟨w, hW.mem_toFinset.2 hw, ?_⟩
    have hcond : ((marked w).map Prod.snd).sum = n ∧ marked w ≠ [] := by
      refine ⟨by rw [hmk', List.map_map]; exact (hsum card).trans hc, ?_⟩
      rw [hmk']; have := (l3 A0).2 hA0
      intro h; rw [List.map_eq_nil_iff] at h; rw [h] at this; simp at this
    simp only [T]; rw [ite_eq_left hcond]
    refine ⟨m.map nf, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro X hX; obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hX; exact nf_an (s1 A ((l3 A).1 hA)).1
    · rw [hmk']; simp only [List.map_map, Function.comp_def, nf_card]
    · rw [List.map_map, show width ∘ nf = width from funext nf_width, hsum]; push_cast; exact s5
    · unfold place
      rw [hmk', List.map_map, List.zip_map', List.map_map]
      ext p
      rw [mem_foldr, ← s3, mem_biUnion]
      constructor
      · rintro ⟨A, hA, hp⟩; obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
        refine ⟨B, (l3 B).1 hB, ?_⟩
        simpa [tr_nf] using hp
      · rintro ⟨B, hB, hp⟩
        exact ⟨_, List.mem_map.2 ⟨B, (l3 B).2 hB, rfl⟩, by simpa [tr_nf] using hp⟩
  refine (Set.ncard_le_ncard hsub (Set.Finite.biUnion (Finset.finite_toSet _) fun w _ => (hT w).1)).trans ?_
  refine (Finset.set_ncard_biUnion_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun w _ => (hT w).2).trans ?_
  rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hW]
  exact Nat.mul_le_mul_right _ hW'

theorem cut_statement : CutStatement := by
  intro ε hε
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, |Real.log x| ≤ ε / 12 * |x| := by
    simpa using Real.isLittleO_log_id_atTop.bound (show 0 < ε / 12 by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 h1
  obtain ⟨r, hr⟩ := exists_nat_ge (max (max X 1) (4 * Real.log 1445 / ε))
  have r1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have r2 := hX r ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
  have r3 : 4 * Real.log 1445 / ε ≤ r := (le_max_right _ _).trans hr
  have r1' : 1 ≤ r := by exact_mod_cast r1
  refine ⟨r, r1', ((letters r).card : ℝ), fun n u => ?_⟩
  set k : ℝ := ((letters r).card : ℝ) with hk
  have k1 : 1 ≤ k := by rw [hk, letters_card]; push_cast; nlinarith [sq_nonneg (16 * (r : ℝ) + 1)]
  have k2 : Real.log k ≤ ε / 2 * r := by
    have : k ≤ 1445 * (r : ℝ) ^ 3 := by
      rw [hk, letters_card]; push_cast
      have a1 : (16 * (r : ℝ) + 1) ^ 2 ≤ (17 * r) ^ 2 := by gcongr; linarith
      have a2 : 4 * (r : ℝ) + 1 ≤ 5 * r := by linarith
      calc _ ≤ (17 * (r : ℝ)) ^ 2 * (5 * r) := by gcongr
        _ = _ := by ring
    refine (Real.log_le_log (by linarith) this).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := (le_abs_self _).trans r2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)] at this
    rw [div_le_iff₀ hε] at r3
    push_cast; nlinarith
  have hc := cut_count r n r1' u
  have hc' : (_ : ℝ) ≤ _ := Nat.cast_le.2 hc
  refine hc'.trans ?_
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← hk, pow_succ, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← Real.exp_log (show 0 < k by linarith), ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h5 : ((n / r : ℕ) : ℝ) * r ≤ n := by exact_mod_cast Nat.div_mul_le_self n r
  push_cast
  have h6 : (0 : ℝ) ≤ ((n / r : ℕ) : ℝ) := Nat.cast_nonneg _
  calc 2 * ((n / r : ℕ) : ℝ) * Real.log k ≤ 2 * ((n / r : ℕ) : ℝ) * (ε / 2 * r) := by gcongr
    _ = ε * (((n / r : ℕ) : ℝ) * r) := by ring
    _ ≤ _ := by gcongr

end Fences.GS
