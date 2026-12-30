import Fences.LsQ8

/-! Pairs, triples and their transitions. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)

/-- one cell; the full relation -/
def sg (x : ℤ) : Rel2 := {(x, x)}
def fl (S : Finset ℤ) : Rel2 := S ×ˢ S
def dg (S : Finset ℤ) : Rel2 := S.image fun x => (x, x)

theorem mem_sg {x u v : ℤ} : (u, v) ∈ sg x ↔ u = x ∧ v = x := by simp [sg]
theorem mem_fl {S : Finset ℤ} {u v : ℤ} : (u, v) ∈ fl S ↔ u ∈ S ∧ v ∈ S := mem_product
theorem mem_dg {S : Finset ℤ} {u v : ℤ} : (u, v) ∈ dg S ↔ u ∈ S ∧ u = v := by
  unfold dg; rw [mem_image]; constructor
  · rintro ⟨x, hx, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hx, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨u, h, rfl⟩

theorem spp_sg (x : ℤ) : spp (sg x) = {x} := by simp [spp, sg]
theorem spp_fl (S : Finset ℤ) : spp (fl S) = S := by
  ext x; unfold spp; rw [mem_image]; constructor
  · rintro ⟨⟨u, v⟩, h, rfl⟩; exact (mem_fl.1 h).1
  · exact fun h => ⟨(x, x), mem_fl.2 ⟨h, h⟩, rfl⟩
theorem spp_dg (S : Finset ℤ) : spp (dg S) = S := by unfold spp dg; rw [image_image]; exact image_id
theorem st_fl {S : Finset ℤ} (h : S.Nonempty) : IsSt (fl S) where
  ne := h.product h
  sy x y hp := mem_fl.2 (mem_fl.1 hp).symm
  tr x y w h1 h2 := mem_fl.2 ⟨(mem_fl.1 h1).1, (mem_fl.1 h2).2⟩
  nb x h1 h2 := mem_fl.2 ⟨(mem_fl.1 h1).1, (mem_fl.1 h2).1⟩
theorem one_fl (S : Finset ℤ) : One (fl S) := by unfold One; rw [spp_fl]; exact fun x hx y hy => mem_fl.2 ⟨hx, hy⟩
theorem sg_fl (x : ℤ) : sg x = fl {x} := by ext ⟨u, v⟩; rw [mem_sg, mem_fl]; simp
theorem st_sg (x : ℤ) : IsSt (sg x) := by rw [sg_fl]; exact st_fl ⟨x, by simp⟩
theorem sh_sg (a x : ℤ) : sh a (sg x) = sg (x + a) := by ext ⟨u, v⟩; rw [mem_sh, mem_sg, mem_sg]; omega
theorem sh_fl (a : ℤ) (S : Finset ℤ) : sh a (fl S) = fl (shS a S) := by ext ⟨u, v⟩; rw [mem_sh, mem_fl, mem_fl, mem_shS, mem_shS]
theorem sh_dg (a : ℤ) (S : Finset ℤ) : sh a (dg S) = dg (shS a S) := by ext ⟨u, v⟩; rw [mem_sh, mem_dg, mem_dg, mem_shS]; exact and_congr_right fun _ => by omega
theorem st_dg {S : Finset ℤ} (h : S.Nonempty) (hn : ∀ x ∈ S, x + 1 ∉ S) : IsSt (dg S) where
  ne := h.image _
  sy x y hp := by obtain ⟨a, rfl⟩ := mem_dg.1 hp; exact hp
  tr x y w h1 h2 := by obtain ⟨a, rfl⟩ := mem_dg.1 h1; exact h2
  nb x h1 h2 := absurd (mem_dg.1 h2).1 (hn x (mem_dg.1 h1).1)

/-- one block means the full relation -/
theorem one_eq {R : Rel2} (h : IsSt R) (h1 : One R) : R = fl (spp R) := by
  ext ⟨u, v⟩; rw [mem_fl]; exact ⟨fun hp => h.mem hp, fun hp => h1 u hp.1 v hp.2⟩

/-- the relation of the row alone is contained in every state -/
theorem ini_sub {R : Rel2} (h : IsSt R) : ini (spp R) ⊆ R := by
  rintro ⟨u, v⟩ hp
  obtain ⟨h1, h2, h3⟩ := mem_nx.1 hp
  have key : ∀ w, LkT ∅ (spp R) u w → (u, w) ∈ R := fun w hw => by
    induction hw with
    | refl => exact (mem_spp h).1 h1
    | tail _ hs ih =>
      rename_i a b _
      obtain ⟨h4, h5, h6⟩ := hs
      rcases h6 with h6 | h6 | h6
      · subst h6; exact h.tr _ _ _ ih (h.sy _ _ (h.nb _ ((mem_spp h).1 h5) ((mem_spp h).1 h4)))
      · subst h6; exact h.tr _ _ _ ih (h.nb _ ((mem_spp h).1 h4) ((mem_spp h).1 h5))
      · simp at h6
  exact key v h3

/-- links that are only adjacencies pass over all cells between -/
theorem lk_between {R : Rel2} {S : Finset ℤ} (hR : ∀ x ∈ S, ∀ y ∈ S, (x, y) ∈ R → x = y) {x y : ℤ} (h : LkT R S x y) (hx : x ∈ S) : ∀ w, (x ≤ w ∧ w ≤ y) ∨ (y ≤ w ∧ w ≤ x) → w ∈ S := by
  induction h with
  | refl =>
    intro w hw
    have : w = x := by omega
    rw [this]; exact hx
  | tail _ h1 ih =>
    rename_i a b _
    obtain ⟨h2, h3, h4⟩ := h1
    have h5 : a = b ∨ a = b + 1 ∨ b = a + 1 := by
      rcases h4 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (hR _ h2 _ h3 h)
    intro w hw
    by_cases hwb : w = b
    · rw [hwb]; exact h3
    · exact ih w (by omega)

/-! ### pairs -/

def Adjp (S : Finset ℤ) : Prop := ∃ x ∈ S, x + 1 ∈ S
theorem pair_ex {S : Finset ℤ} (h : S.card = 2) : ∃ x y, x < y ∧ S = {x, y} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · exact ⟨x, y, h1, rfl⟩
  · exact ⟨y, x, h1, pair_comm x y⟩

theorem nx_pair_adj {R : Rel2} (hR : ∀ x y, (x, y) ∈ R → (y, x) ∈ R) {S : Finset ℤ} (h : S.card = 2) (ha : Adjp S) : nx R S = fl S := by
  obtain ⟨x, y, hxy, rfl⟩ := pair_ex h
  obtain ⟨u, hu, hu1⟩ := ha
  simp only [mem_insert, mem_singleton] at hu hu1
  have e : y = x + 1 := by omega
  subst e
  ext ⟨a, b⟩; rw [mem_nx, mem_fl, ← and_assoc, and_iff_left_iff_imp]
  rintro ⟨h1, h2⟩
  simp only [mem_insert, mem_singleton] at h1 h2
  have hl : LkT R {x, x + 1} x (x + 1) := .single ⟨by simp, by simp, Or.inr (Or.inl rfl)⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact .refl
  · exact hl
  · exact hl.symm hR
  · exact .refl
theorem nx_pair_rel {R : Rel2} (hR : ∀ x y, (x, y) ∈ R → (y, x) ∈ R) {x y : ℤ} (h : (x, y) ∈ R) : nx R {x, y} = fl {x, y} := by
  ext ⟨a, b⟩; rw [mem_nx, mem_fl, ← and_assoc, and_iff_left_iff_imp]
  rintro ⟨h1, h2⟩
  simp only [mem_insert, mem_singleton] at h1 h2
  have hl : LkT R {x, y} x y := .single ⟨by simp, by simp, Or.inr (Or.inr h)⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact .refl
  · exact hl
  · exact hl.symm hR
  · exact .refl
theorem nx_diag {R : Rel2} {S : Finset ℤ} (hna : ¬ Adjp S) (hR : ∀ x ∈ S, ∀ y ∈ S, (x, y) ∈ R → x = y) : nx R S = dg S := by
  ext ⟨a, b⟩; rw [mem_nx, mem_dg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have := lk_between hR h3 h1
    rcases lt_trichotomy a b with h | h | h
    · exact absurd ⟨a, h1, this (a + 1) (by omega)⟩ hna
    · exact h
    · exact absurd ⟨a - 1, this (a - 1) (by omega), by rw [sub_add_cancel]; exact h1⟩ hna
  · rintro ⟨h1, rfl⟩; exact ⟨h1, h1, .refl⟩

open Classical in
theorem ini_pair {S : Finset ℤ} (h : S.card = 2) : ini S = if Adjp S then fl S else dg S := by
  classical
  split_ifs with ha
  · exact nx_pair_adj (fun _ _ h => by simp at h) h ha
  · exact nx_diag ha fun _ _ _ _ h => by simp at h
theorem nx_pair_free {R : Rel2} (hs : ∀ x y, (x, y) ∈ R → (y, x) ∈ R) {S : Finset ℤ} (h : S.card = 2) (hR : ∀ x ∈ S, ∀ y ∈ S, (x, y) ∈ R → x = y) : nx R S = ini S := by
  classical
  rw [ini_pair h]; split_ifs with ha
  · exact nx_pair_adj hs h ha
  · exact nx_diag ha hR
theorem one_dg {S : Finset ℤ} (h : S.card = 2) : ¬ One (dg S) := fun h1 => by
  obtain ⟨x, y, hxy, rfl⟩ := pair_ex h
  have := h1 x (by rw [spp_dg]; simp) y (by rw [spp_dg]; simp)
  have := (mem_dg.1 this).2; omega
theorem one_ini {S : Finset ℤ} (h : S.card = 2) : One (ini S) ↔ Adjp S := by
  classical
  rw [ini_pair h]; split_ifs with ha
  · exact ⟨fun _ => ha, fun _ => one_fl S⟩
  · exact ⟨fun h1 => absurd h1 (one_dg h), fun h1 => absurd h1 ha⟩

/-- a pair in two blocks -/
theorem two_eq {R : Rel2} (h : IsSt R) (hc : (spp R).card = 2) (h1 : ¬ One R) : R = dg (spp R) ∧ ¬ Adjp (spp R) := by
  obtain ⟨x, y, hxy, e⟩ := pair_ex hc
  have hx : (x, x) ∈ R := (mem_spp h).1 (by rw [e]; simp)
  have hy : (y, y) ∈ R := (mem_spp h).1 (by rw [e]; simp)
  have hn : (x, y) ∉ R := fun h2 => h1 fun u hu v hv => by
    rw [e] at hu hv; simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hx
    · exact h2
    · exact h.sy _ _ h2
    · exact hy
  constructor
  · ext ⟨u, v⟩; rw [mem_dg]; constructor
    · intro hp
      obtain ⟨hu, hv⟩ := h.mem hp
      refine ⟨hu, ?_⟩
      rw [e] at hu hv; simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact absurd hp hn
      · exact absurd (h.sy _ _ hp) hn
      · rfl
    · rintro ⟨hu, rfl⟩; exact (mem_spp h).1 hu
  · rintro ⟨u, hu, hu1⟩
    have h3 := h.nb u ((mem_spp h).1 hu) ((mem_spp h).1 hu1)
    rw [e] at hu hu1; simp only [mem_insert, mem_singleton] at hu hu1
    have : u = x ∧ u + 1 = y := by omega
    rw [this.1, ← this.1, this.2, this.1] at h3; exact hn h3

/-! ### transitions -/

/-- to one cell -/
theorem tc_one {R : Rel2} (h : IsSt R) (x : ℤ) : Tc R {x} ↔ One R ∧ x ∈ spp R := by
  constructor
  · intro ht
    have h1 : ∀ u ∈ spp R, (u, x) ∈ R := fun u hu => by obtain ⟨y, hy, h2⟩ := ht u hu; rw [mem_singleton.1 hy] at h2; exact h2
    refine ⟨fun u hu v hv => h.tr _ _ _ (h1 u hu) (h.sy _ _ (h1 v hv)), ?_⟩
    obtain ⟨u, hu⟩ := h.spp_ne; exact (h.mem (h1 u hu)).2
  · rintro ⟨h1, hx⟩ u hu; exact ⟨x, by simp, h1 u hu x hx⟩
theorem nx_one (R : Rel2) (x : ℤ) : nx R {x} = sg x := by
  ext ⟨u, v⟩; rw [mem_nx, mem_sg, mem_singleton, mem_singleton, ← and_assoc, and_iff_left_iff_imp]
  rintro ⟨rfl, rfl⟩; exact .refl
/-- from one block -/
theorem tc_fl {X S : Finset ℤ} (hX : X.Nonempty) : Tc (fl X) S ↔ ∃ x ∈ X, x ∈ S := by
  unfold Tc; rw [spp_fl]; constructor
  · intro h; obtain ⟨u, hu⟩ := hX; obtain ⟨y, hy, h1⟩ := h u hu; exact ⟨y, (mem_fl.1 h1).2, hy⟩
  · rintro ⟨x, h1, h2⟩ u hu; exact ⟨x, h2, mem_fl.2 ⟨hu, h1⟩⟩
theorem nx_sg {x : ℤ} {S : Finset ℤ} (h : S.card = 2) : nx (sg x) S = ini S :=
  nx_pair_free (fun u v hp => mem_sg.2 (mem_sg.1 hp).symm) h fun u _ v _ hp => by obtain ⟨rfl, rfl⟩ := mem_sg.1 hp; rfl
/-- from a pair in two blocks -/
theorem tc_dg {X S : Finset ℤ} : Tc (dg X) S ↔ X ⊆ S := by
  unfold Tc; rw [spp_dg]; constructor
  · intro h x hx; obtain ⟨y, hy, h1⟩ := h x hx; rw [(mem_dg.1 h1).2]; exact hy
  · intro h x hx; exact ⟨x, h hx, mem_dg.2 ⟨hx, rfl⟩⟩

/-- three cells above a pair in two blocks that contain two related cells which are not adjacent -/
theorem triple {p q : ℤ} (hpq : p + 2 ≤ q) {S : Finset ℤ} (hS : S.card = 3) (hp : p ∈ S) (hq : q ∈ S) {u v : ℤ} (huv : u + 2 ≤ v) (h : (u, v) ∈ nx (dg {p, q}) S) :
    q = p + 2 ∧ S = {p, p + 1, p + 2} ∧ u = p ∧ v = p + 2 := by
  obtain ⟨h1, h2, h3⟩ := mem_nx.1 h
  have hb := lk_between (fun x _ y _ hp => (mem_dg.1 hp).2) h3 h1
  have hsub : ({u, u + 1, u + 2} : Finset ℤ) ⊆ S := fun w hw => by
    simp only [mem_insert, mem_singleton] at hw; exact hb w (by omega)
  have hc : ({u, u + 1, u + 2} : Finset ℤ).card = 3 := by rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]
  have he : ({u, u + 1, u + 2} : Finset ℤ) = S := eq_of_subset_of_card_le hsub (by rw [hS, hc])
  rw [← he] at hp hq h2
  simp only [mem_insert, mem_singleton] at hp hq h2
  have e1 : u = p := by omega
  subst e1
  exact ⟨by omega, he.symm, rfl, by omega⟩

theorem triple_one (p : ℤ) : nx (dg {p, p + 2}) {p, p + 1, p + 2} = fl {p, p + 1, p + 2} := by
  ext ⟨a, b⟩; rw [mem_nx, mem_fl, ← and_assoc, and_iff_left_iff_imp]
  rintro ⟨h1, h2⟩
  have hs : ∀ x y, (x, y) ∈ dg ({p, p + 2} : Finset ℤ) → (y, x) ∈ dg ({p, p + 2} : Finset ℤ) := fun x y h => by obtain ⟨_, rfl⟩ := mem_dg.1 h; exact h
  have l1 : LkT (dg {p, p + 2}) {p, p + 1, p + 2} p (p + 1) := .single ⟨by simp, by simp, Or.inr (Or.inl rfl)⟩
  have l2 : LkT (dg {p, p + 2}) {p, p + 1, p + 2} (p + 1) (p + 2) := .single ⟨by simp, by simp, Or.inr (Or.inl (by ring))⟩
  have k1 : ∀ w ∈ ({p, p + 1, p + 2} : Finset ℤ), LkT (dg {p, p + 2}) {p, p + 1, p + 2} p w := fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact .refl
    · exact l1
    · exact l1.trans l2
  exact ((k1 a h1).symm hs).trans (k1 b h2)

end Fences.LS
