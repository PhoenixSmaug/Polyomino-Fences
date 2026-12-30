import Fences.GbGood
import Fences.GbBox

/-!
# The bounds for the corrections (Lemma 2.5)
-/

namespace Fences
open Finset

theorem cells_head (x : Cell) (gs : List (Fin 4)) : x ∈ cells x gs := by cases gs <;> simp [cells]

theorem cells_suffix : ∀ (gs : List (Fin 4)) (x c : Cell), c ∈ cells x gs → ∃ gs', cells c gs' <:+ cells x gs ∧ fin c gs' = fin x gs := by
  intro gs; induction gs with
  | nil => intro x c h; simp only [cells, List.mem_singleton] at h; subst h; exact ⟨[], List.suffix_refl _, rfl⟩
  | cons g gs ih =>
      intro x c h
      simp only [cells, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨g :: gs, List.suffix_refl _, rfl⟩
      · obtain ⟨gs', h1, h2⟩ := ih _ _ h
        exact ⟨gs', h1.trans (List.suffix_cons _ _), h2⟩

/-- a path of different cells -/
theorem exists_path {P : Finset Cell} (hP : Connected Adj4 P) {x y : Cell} (hx : x ∈ P) (hy : y ∈ P) :
    ∃ gs, (∀ c ∈ cells x gs, c ∈ P) ∧ (cells x gs).Nodup ∧ fin x gs = y := by
  have := hP.2 x hx y hy
  clear hx
  induction this using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simpa [cells] using hy, by simp [cells], rfl⟩
  | @head x z h _ ih =>
      obtain ⟨gs, h1, h2, h3⟩ := ih
      by_cases hm : x ∈ cells z gs
      · obtain ⟨gs', s1, s2⟩ := cells_suffix gs z x hm
        exact ⟨gs', fun c hc => h1 c (s1.subset hc), h2.sublist s1.sublist, s2.trans h3⟩
      · have : ∃ g, z = x + dir g := by
          rcases adj4_iff.mp h.2.2 with e | e | e | e
          · exact ⟨0, by rw [e]; ext <;> simp [dir]⟩
          · exact ⟨2, by rw [e]; ext <;> simp [dir]⟩
          · exact ⟨1, by rw [e]; ext <;> simp [dir]⟩
          · exact ⟨3, by rw [e]; ext <;> simp [dir]⟩
        obtain ⟨g, rfl⟩ := this
        refine ⟨g :: gs, ?_, ?_, h3⟩
        · intro c hc; simp only [cells, List.mem_cons] at hc
          rcases hc with rfl | hc; exacts [h.1, h1 c hc]
        · simp only [cells, List.nodup_cons]; exact ⟨hm, h2⟩

theorem bet_coords {P : Finset Cell} {a : Dart} (hb : Bd P a) (k : ℕ) {d : Dart} (hd : d ∈ bet P a k) : par (rc d) ∈ P := by
  obtain ⟨j, _, h⟩ := mem_bet.mp hd
  rcases h with rfl | rfl
  · rw [(par_h2 _).2]; exact (hb.It _).1
  · rw [(par_h1 _).2]; exact (hb.It _).1

/-- a dart of the half grid with its right side in a cell lies in this cell -/
theorem dart_in_cell {d : Dart} {c : Cell} (h : par (rc d) = c) : (2 * c.1 ≤ d.1.1 ∧ d.1.1 ≤ 2 * c.1 + 2 ∧ 2 * c.2 ≤ d.1.2 ∧ d.1.2 ≤ 2 * c.2 + 2) ∧
    (2 * c.2 ≤ (dest d).2 ∧ (dest d).2 ≤ 2 * c.2 + 2) := by
  subst h
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [rc, quad, par, dest, dir] <;> omega

theorem correction_bounds : CorrectionStatement := by
  intro n P a k hP ho
  have hb := ho.1.bd.It k
  obtain ⟨gs, p1, p2, p3⟩ := exists_path hP.2 hb.1 ho.1.bd.1
  have hp : IsPath P a k gs := ⟨p1, p2, p3⟩
  obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox n P hP
  have hdarts : ∀ d ∈ curve P a k gs, (2 * X0 ≤ d.1.1 ∧ d.1.1 ≤ 2 * X1 ∧ 2 * Y0 ≤ d.1.2 ∧ d.1.2 ≤ 2 * Y1) ∧ (2 * Y0 ≤ (dest d).2 ∧ (dest d).2 ≤ 2 * Y1) := by
    intro d hd
    have : par (rc d) ∈ P := by
      rcases List.mem_append.mp hd with h | h
      · exact bet_coords ho.1.bd k h
      · obtain ⟨y, hy, l, rfl | rfl⟩ := mem_gam _ _ _ h
        · rw [(par_sp _ _).2]; exact p1 y hy
        · rw [(par_ins _ _).2]; exact p1 y hy
    have h1 := hbox _ this; have h2 := dart_in_cell (d := d) rfl
    omega
  let B : Finset Cell := Ico (2 * X0) (2 * X1) ×ˢ Ico (2 * Y0) (2 * Y1)
  have hB : ∀ q, wd (curve P a k gs) q ≠ 0 → q ∈ B := fun q hq => by
    have := wd_support (curve_closed hp) hdarts hq
    simp only [B, mem_product, mem_Ico]; omega
  have hg := wd_green (curve_closed hp) B hB
  have hle : ∑ q ∈ B, wd (curve P a k gs) q ≤ 0 :=
    Finset.sum_nonpos fun q _ => by rcases all_good ho hp q with h | h <;> omega
  have hge : -(B.card : ℤ) ≤ ∑ q ∈ B, wd (curve P a k gs) q := by
    have := Finset.card_nsmul_le_sum B (fun q => wd (curve P a k gs) q) (-1) fun q _ => by rcases all_good ho hp q with h | h <;> omega
    simpa using this
  have hcard : (B.card : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by
    have : (B.card : ℤ) = (2 * X1 - 2 * X0) * (2 * Y1 - 2 * Y0) := by
      simp only [B, card_product, Int.card_Ico]; push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    rw [this]; nlinarith [sq_nonneg ((X1 - X0) - (Y1 - Y0)), mul_pos (sub_pos.mpr hX) (sub_pos.mpr hY)]
  have hlen : ((cells (rc (It P a k)) gs).length : ℤ) ≤ n := by
    rw [← List.toFinset_card_of_nodup p2, ← hP.1]
    exact_mod_cast card_le_card fun c hc => p1 c (List.mem_toFinset.mp hc)
  have ha := (gam_area (a.2 + 1) gs (rc (It P a k)) ((It P a k).2 + 3)).bound
  rw [p3, ← (mid_ce a).1, ← (mid_ce (It P a k)).2, abs_le] at ha
  have hsq : ((cells (rc (It P a k)) gs).length : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
    have : (0 : ℤ) ≤ (cells (rc (It P a k)) gs).length := by positivity
    nlinarith
  have ho' := bet_dd2 P a k ho.1.pos
  unfold curve at hg hle hge
  rw [List.map_append, List.sum_append] at hg
  have hd := det_swap (mid (It P a k)) (mid a)
  constructor <;> linarith [ha.1, ha.2]

end Fences
