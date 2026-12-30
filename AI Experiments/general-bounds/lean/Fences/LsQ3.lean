import Fences.LsQ2

/-! The sums over the futures of a state. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset

/-! ### translations -/

def sh (a : ℤ) (R : Rel2) : Rel2 := R.image fun p => (p.1 + a, p.2 + a)
def shS (a : ℤ) (S : Finset ℤ) : Finset ℤ := S.image fun x => x + a
theorem mem_sh {a : ℤ} {R : Rel2} {x y : ℤ} : (x, y) ∈ sh a R ↔ (x - a, y - a) ∈ R := by
  unfold sh; rw [mem_image]; constructor
  · rintro ⟨⟨u, v⟩, hp, h⟩; simp only [Prod.mk.injEq] at h; rw [← h.1, ← h.2]; simpa using hp
  · exact fun h => ⟨_, h, by simp⟩
theorem mem_shS {a : ℤ} {S : Finset ℤ} {x : ℤ} : x ∈ shS a S ↔ x - a ∈ S := by
  unfold shS; rw [mem_image]; constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · exact fun h => ⟨_, h, by simp⟩
theorem shS_card (a : ℤ) (S : Finset ℤ) : (shS a S).card = S.card := card_image_of_injective _ (add_left_injective a)
theorem spp_sh (a : ℤ) (R : Rel2) : spp (sh a R) = shS a (spp R) := by unfold spp sh shS; rw [image_image, image_image]; rfl
theorem sh_sh (a b : ℤ) (R : Rel2) : sh a (sh b R) = sh (b + a) R := by ext ⟨x, y⟩; rw [mem_sh, mem_sh, mem_sh, sub_sub, sub_sub, add_comm a b]
theorem sh_zero (R : Rel2) : sh 0 R = R := by ext ⟨x, y⟩; rw [mem_sh, sub_zero, sub_zero]
theorem shS_shS (a b : ℤ) (S : Finset ℤ) : shS a (shS b S) = shS (b + a) S := by ext x; rw [mem_shS, mem_shS, mem_shS, sub_sub, add_comm a b]
theorem shS_zero (S : Finset ℤ) : shS 0 S = S := by ext x; rw [mem_shS, sub_zero]
def shE (a : ℤ) : Finset ℤ ≃ Finset ℤ := ⟨shS a, shS (-a), fun S => by rw [shS_shS, add_neg_cancel, shS_zero], fun S => by rw [shS_shS, neg_add_cancel, shS_zero]⟩

theorem st_sh {R : Rel2} (h : IsSt R) (a : ℤ) : IsSt (sh a R) where
  ne := h.ne.image _
  sy x y hp := mem_sh.2 (h.sy _ _ (mem_sh.1 hp))
  tr x y z h1 h2 := mem_sh.2 (h.tr _ _ _ (mem_sh.1 h1) (mem_sh.1 h2))
  nb x h1 h2 := by
    have a1 := mem_sh.1 h1; have a2 := mem_sh.1 h2
    rw [show x + 1 - a = x - a + 1 by ring] at a2
    refine mem_sh.2 ?_; rw [show x + 1 - a = x - a + 1 by ring]; exact h.nb _ a1 a2

theorem lk_sh {a : ℤ} {R : Rel2} {S : Finset ℤ} {x y : ℤ} (h : LkT R S x y) : LkT (sh a R) (shS a S) (x + a) (y + a) := by
  induction h with
  | refl => exact .refl
  | tail _ h1 ih =>
    refine ih.tail ⟨mem_shS.2 (by simpa using h1.1), mem_shS.2 (by simpa using h1.2.1), ?_⟩
    rcases h1.2.2 with h2 | h2 | h2
    · left; omega
    · right; left; omega
    · right; right; exact mem_sh.2 (by simpa using h2)
theorem nx_sh (a : ℤ) (R : Rel2) (S : Finset ℤ) : nx (sh a R) (shS a S) = sh a (nx R S) := by
  ext ⟨x, y⟩; rw [mem_sh, mem_nx, mem_nx, mem_shS, mem_shS]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have := lk_sh (a := -a) h
    rw [sh_sh, shS_shS, add_neg_cancel, sh_zero, shS_zero] at this
    simpa [sub_eq_add_neg] using this
  · have := lk_sh (a := a) h; simpa using this
theorem tc_sh (a : ℤ) (R : Rel2) (S : Finset ℤ) : Tc (sh a R) (shS a S) ↔ Tc R S := by
  unfold Tc; rw [spp_sh]; constructor
  · intro h x hx
    obtain ⟨y, hy, h1⟩ := h (x + a) (mem_shS.2 (by simpa using hx))
    exact ⟨y - a, mem_shS.1 hy, by simpa using mem_sh.1 h1⟩
  · intro h x hx
    obtain ⟨y, hy, h1⟩ := h (x - a) (mem_shS.1 hx)
    exact ⟨y + a, mem_shS.2 (by simpa using hy), mem_sh.2 (by simpa using h1)⟩
theorem one_sh (a : ℤ) (R : Rel2) : One (sh a R) ↔ One R := by
  unfold One; rw [spp_sh]; constructor
  · intro h x hx y hy; simpa using mem_sh.1 (h (x + a) (mem_shS.2 (by simpa using hx)) (y + a) (mem_shS.2 (by simpa using hy)))
  · intro h x hx y hy; exact mem_sh.2 (h _ (mem_shS.1 hx) _ (mem_shS.1 hy))
theorem rn_sh (a : ℤ) (R : Rel2) (L : List (Finset ℤ)) : rn (sh a R) (L.map (shS a)) = sh a (rn R L) := by
  induction L generalizing R with
  | nil => rfl
  | cons S L ih => rw [List.map_cons, rn_cons, rn_cons, nx_sh, ih]
theorem ok_sh (a : ℤ) (R : Rel2) (L : List (Finset ℤ)) : Ok (sh a R) (L.map (shS a)) ↔ Ok R L := by
  induction L generalizing R with
  | nil => simp [Ok]
  | cons S L ih => rw [List.map_cons, Ok, Ok, tc_sh, nx_sh, ih]
theorem wt_sh (a : ℤ) (L : List (Finset ℤ)) : wt (L.map (shS a)) = wt L := by
  induction L with
  | nil => rfl
  | cons S L ih => rw [List.map_cons, wt_cons, wt_cons, ih, shS_card]

/-! ### sums over lists -/

theorem tsum_list {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : List α → E} (h : Summable f) : ∑' L, f L = f [] + ∑' p : α × List α, f (p.1 :: p.2) := by
  classical
  rw [h.tsum_eq_add_tsum_ite []]
  congr 1
  have hi : Function.Injective fun p : α × List α => p.1 :: p.2 := fun p q h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h; exact Prod.ext h1 h2
  rw [← hi.tsum_eq (f := fun L => if L = [] then 0 else f L) fun L hL => ?_]
  · exact tsum_congr fun p => by simp
  · cases L with
    | nil => simp at hL
    | cons a L => exact ⟨(a, L), rfl⟩

open Classical in
/-- the weight of a future -/
noncomputable def fw (z : ℝ) (R : Rel2) (L : List (Finset ℤ)) : ℝ := if Ok R L ∧ One (rn R L) then z ^ wt L else 0
/-- `F_z(R)` -/
noncomputable def Fz (z : ℝ) (R : Rel2) : ℝ := ∑' L, fw z R L

variable {η z : ℝ}
theorem fw_nn (h : 0 ≤ z) (R : Rel2) (L : List (Finset ℤ)) : 0 ≤ fw z R L := by unfold fw; split_ifs <;> positivity
theorem fw_mono (h : 0 ≤ z) (h1 : z ≤ η) (R : Rel2) (L : List (Finset ℤ)) : fw z R L ≤ fw η R L := by unfold fw; split_ifs; exacts [pow_le_pow_left₀ h h1 _, le_rfl]
open Classical in
theorem fw_cons (z : ℝ) (R : Rel2) (S : Finset ℤ) (L : List (Finset ℤ)) : fw z R (S :: L) = (if Tc R S then z ^ S.card else 0) * fw z (nx R S) L := by
  unfold fw; rw [rn_cons, Ok, wt_cons, pow_add]
  by_cases h1 : Tc R S <;> by_cases h2 : Ok (nx R S) L ∧ One (rn (nx R S) L)
  · rw [ite_eq_left ⟨⟨h1, h2.1⟩, h2.2⟩, ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right fun h => h2 ⟨h.1.2, h.2⟩, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h => h1 h.1.1, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right fun h => h1 h.1.1, ite_eq_right h1, zero_mul]

/-- the sum over the positioned animals -/
theorem P0_summable (hη : 0 < η) (h : η < zc) : Summable fun P : P0 => η ^ P.1.card := by
  have h1 : ∑' P : P0, zw η P.1.card ≠ ⊤ := by
    refine ne_top_of_le_ne_top (geo_fin hη le_rfl (by simpa using h)) ((P0_sum _).trans (ENNReal.tsum_le_tsum fun n => ?_))
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · unfold zw; gcongr
      rw [zero_mul, Real.exp_zero, mul_one]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h0)
  have h2 := ENNReal.summable_toReal h1
  exact h2.congr fun P => by unfold zw; exact ENNReal.toReal_ofReal (by positivity)

/-- the smallest cell -/
noncomputable def mn (R : Rel2) : ℤ := if h : (spp R).Nonempty then (spp R).min' h else 0
theorem IsSt.spp_ne {R : Rel2} (h : IsSt R) : (spp R).Nonempty := h.ne.image _
theorem mn_mem {R : Rel2} (h : IsSt R) : mn R ∈ spp R ∧ ∀ x ∈ spp R, mn R ≤ x := by
  unfold mn; rw [dif_pos h.spp_ne]; exact ⟨min'_mem _ _, fun x hx => min'_le _ _ hx⟩
theorem mn_sh {R : Rel2} (h : IsSt R) (a : ℤ) : mn (sh a R) = mn R + a := by
  obtain ⟨h1, h2⟩ := mn_mem h; obtain ⟨h3, h4⟩ := mn_mem (st_sh h a)
  rw [spp_sh] at h3 h4
  have a1 := h2 _ (mem_shS.1 h3); have a2 := h4 (mn R + a) (mem_shS.2 (by simpa using h1))
  omega

/-- the futures of a state can be summed -/
theorem fw_sum (hη : 0 < η) (h : η < zc) {R : Rel2} (hR : IsSt R) : Summable (fw η R) := by
  classical
  obtain ⟨m1, m2⟩ := mn_mem hR
  obtain ⟨b, hb⟩ : ∃ b, ∀ x ∈ spp R, x ≤ b := ⟨(spp R).max' hR.spp_ne, fun x hx => le_max' _ _ hx⟩
  set J := Icc (mn R) b with hJ
  have hv : ∀ L : {L : List (Finset ℤ) // Ok R L ∧ One (rn R L)}, Val J L.1 := fun L => to_Icc hR (fun x hx => mem_Icc.2 ⟨m2 x hx, hb x hx⟩) L.2.1 L.2.2
  let t : Cell := (-mn R, 0)
  let Φ : {L : List (Finset ℤ) // Ok R L ∧ One (rn R L)} → P0 := fun L => ⟨GS.tr t (cel 0 (J :: L.1)), GS.tr_con ((hv L).con 0) t, by
    rw [GS.mem_tr]
    have : ((0, 0) : Cell) - t = (mn R, 0) := by ext <;> simp [t]
    rw [this]
    exact mem_union_left _ (mem_image.2 ⟨mn R, mem_Icc.2 ⟨le_rfl, hb _ m1⟩, rfl⟩)⟩
  have hΦ : Function.Injective Φ := fun L L' he => by
    have h1 := congrArg (GS.tr (-t)) (congrArg Subtype.val he)
    simp only [Φ, GS.tr_tr, add_neg_cancel, GS.tr_zero] at h1
    exact Subtype.ext (List.cons.inj (cel_inj (hv L).ne (hv L').ne h1)).2
  have h1 : Summable fun L : {L : List (Finset ℤ) // Ok R L ∧ One (rn R L)} => η ^ wt L.1 := by
    refine (((P0_summable hη h).comp_injective hΦ).mul_left (η ^ J.card)⁻¹).congr fun L => ?_
    simp only [Function.comp, Φ]; rw [GS.tr_card, cel_card]; change _ * η ^ wt (J :: L.1) = _
    rw [wt_cons, pow_add]; field_simp
  rw [← Subtype.val_injective.summable_iff (f := fw η R) (g := fun L : {L : List (Finset ℤ) // Ok R L ∧ One (rn R L)} => L.1) fun L hL => ?_]
  · exact h1.congr fun L => by simp only [Function.comp, fw]; rw [ite_eq_left L.2]
  · unfold fw; exact ite_eq_right fun h' => hL ⟨⟨L, h'⟩, rfl⟩

theorem Fz_nn (h : 0 ≤ z) (R : Rel2) : 0 ≤ Fz z R := tsum_nonneg (fw_nn h R)
theorem fw_sum' (hη : 0 < η) (h : η < zc) (hz : 0 ≤ z) (hzη : z ≤ η) {R : Rel2} (hR : IsSt R) : Summable (fw z R) :=
  Summable.of_nonneg_of_le (fw_nn hz R) (fw_mono hz hzη R) (fw_sum hη h hR)
theorem Fz_mono (hη : 0 < η) (h : η < zc) (hz : 0 ≤ z) (hzη : z ≤ η) {R : Rel2} (hR : IsSt R) : Fz z R ≤ Fz η R :=
  (fw_sum' hη h hz hzη hR).tsum_le_tsum (fw_mono hz hzη R) (fw_sum hη h hR)
theorem Fz_sh (a : ℤ) (R : Rel2) : Fz z (sh a R) = Fz z R := by
  unfold Fz
  let e : List (Finset ℤ) ≃ List (Finset ℤ) := Equiv.listEquivOfEquiv (shE a)
  rw [← e.tsum_eq]
  refine tsum_congr fun L => ?_
  change fw z (sh a R) (L.map (shS a)) = _
  unfold fw; rw [ok_sh, rn_sh, one_sh, wt_sh]
theorem Fz_one (hη : 0 < η) (h : η < zc) (hz : 0 ≤ z) (hzη : z ≤ η) {R : Rel2} (hR : IsSt R) (h1 : One R) : 1 ≤ Fz z R := by
  have := (fw_sum' hη h hz hzη hR).le_tsum [] fun L _ => fw_nn hz R L
  refine le_trans ?_ this
  unfold fw; rw [ite_eq_left ⟨trivial, h1⟩]; simp [wt]

open Classical in
/-- the equation for `F` -/
theorem Fz_eq (hη : 0 < η) (h : η < zc) (hz : 0 ≤ z) (hzη : z ≤ η) {R : Rel2} (hR : IsSt R) :
    (Summable fun S => (if Tc R S then z ^ S.card else 0) * Fz z (nx R S)) ∧ Fz z R = (if One R then 1 else 0) + ∑' S, (if Tc R S then z ^ S.card else 0) * Fz z (nx R S) := by
  have hs := fw_sum' hη h hz hzη hR
  have hi : Function.Injective fun p : Finset ℤ × List (Finset ℤ) => p.1 :: p.2 := fun p q h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h; exact Prod.ext h1 h2
  have h2 : Summable fun p : Finset ℤ × List (Finset ℤ) => (if Tc R p.1 then z ^ p.1.card else 0) * fw z (nx R p.1) p.2 := (hs.comp_injective hi).congr fun p => by rw [← fw_cons]; rfl
  have e : ∀ S, ∑' L, (if Tc R S then z ^ S.card else 0) * fw z (nx R S) L = (if Tc R S then z ^ S.card else 0) * Fz z (nx R S) := fun S => tsum_mul_left
  constructor
  · exact h2.prod.congr fun S => (e S)
  · unfold Fz; rw [tsum_list hs]
    congr 1
    · unfold fw; simp [Ok, rn, wt]
    · simp_rw [fw_cons]; rw [h2.tsum_prod]; exact tsum_congr fun S => e S

theorem Fz_pos (hη : 0 < η) (h : η < zc) {R : Rel2} (hR : IsSt R) : 0 < Fz η R := by
  classical
  obtain ⟨m1, m2⟩ := mn_mem hR
  obtain ⟨b, hb⟩ : ∃ b, ∀ x ∈ spp R, x ≤ b := ⟨(spp R).max' hR.spp_ne, fun x hx => le_max' _ _ hx⟩
  set J := Icc (mn R) b with hJ
  have hJR : ∀ x ∈ spp R, x ∈ J := fun x hx => mem_Icc.2 ⟨m2 x hx, hb x hx⟩
  have ho : Ok R [J] ∧ One (rn R [J]) := by
    refine ⟨⟨fun x hx => ⟨x, hJR x hx, (mem_spp hR).1 hx⟩, trivial⟩, fun x hx y hy => ?_⟩
    change x ∈ spp (nx R J) at hx; change y ∈ spp (nx R J) at hy; rw [spp_nx] at hx hy
    exact nx_mono (empty_subset R) J (ini_Icc _ _ x hx y hy)
  have := (fw_sum hη h hR).le_tsum [J] fun L _ => fw_nn hη.le R L
  refine lt_of_lt_of_le ?_ this
  unfold fw; rw [ite_eq_left ho]; positivity

/-! ### the norm of a state -/

noncomputable def NN (η : ℝ) (R : Rel2) : ℝ := 2 ^ (spp R).card * Fz η R
theorem NN_pos (hη : 0 < η) (h : η < zc) {R : Rel2} (hR : IsSt R) : 0 < NN η R := mul_pos (by positivity) (Fz_pos hη h hR)
theorem NN_sh (a : ℤ) (R : Rel2) : NN η (sh a R) = NN η R := by unfold NN; rw [Fz_sh, spp_sh, shS_card]
theorem F_le_NN (hη : 0 < η) (R : Rel2) : Fz η R ≤ NN η R := le_mul_of_one_le_left (Fz_nn hη.le R) (one_le_pow₀ one_le_two)

open Classical in
/-- the rows with at least `m` cells -/
theorem NN_tail (hη : 0 < η) (h : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {R : Rel2} (hR : IsSt R) (m : ℕ) :
    (Summable fun S => (if Tc R S ∧ m ≤ S.card then z ^ S.card else 0) * NN η (nx R S)) ∧ ∑' S, (if Tc R S ∧ m ≤ S.card then z ^ S.card else 0) * NN η (nx R S) ≤ (2 * z / η) ^ m * NN η R := by
  obtain ⟨s1, e1⟩ := Fz_eq hη h hη.le le_rfl hR
  have hq : 0 ≤ 2 * z / η := by positivity
  have hq1 : 2 * z / η ≤ 1 := (div_le_one hη).2 hzη
  have hb : ∀ S, (if Tc R S ∧ m ≤ S.card then z ^ S.card else 0) * NN η (nx R S) ≤ (2 * z / η) ^ m * ((if Tc R S then η ^ S.card else 0) * Fz η (nx R S)) := fun S => by
    have hF := Fz_nn hη.le (nx R S)
    by_cases h1 : Tc R S
    · by_cases h2 : m ≤ S.card
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]; unfold NN; rw [spp_nx]
        have h3 : z ^ S.card * 2 ^ S.card = (2 * z / η) ^ S.card * η ^ S.card := by rw [← mul_pow, ← mul_pow]; congr 1; field_simp
        have h4 : (2 * z / η) ^ S.card ≤ (2 * z / η) ^ m := pow_le_pow_of_le_one hq hq1 h2
        calc _ = (2 * z / η) ^ S.card * (η ^ S.card * Fz η (nx R S)) := by rw [← mul_assoc, h3]; ring
          _ ≤ _ := by gcongr
      · rw [ite_eq_right fun h => h2 h.2, zero_mul]; split_ifs <;> positivity
    · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1]; simp
  have h0 : ∀ S, 0 ≤ (if Tc R S ∧ m ≤ S.card then z ^ S.card else 0) * NN η (nx R S) := fun S => by
    have hF := Fz_nn hη.le (nx R S); unfold NN; split_ifs <;> positivity
  have s2 := s1.mul_left ((2 * z / η) ^ m)
  have s3 := Summable.of_nonneg_of_le h0 hb s2
  refine ⟨s3, (s3.tsum_le_tsum hb s2).trans ?_⟩
  rw [tsum_mul_left]
  have h5 : ∑' S, (if Tc R S then η ^ S.card else 0) * Fz η (nx R S) ≤ Fz η R := by
    rw [e1]; have : (0 : ℝ) ≤ if One R then 1 else 0 := by { split_ifs <;> norm_num }
    linarith
  have := F_le_NN hη R
  gcongr; linarith

end Fences.LS
