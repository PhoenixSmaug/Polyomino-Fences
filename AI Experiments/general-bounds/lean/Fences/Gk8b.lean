import Fences.Gk8a

/-!
# Clean pieces, part 8b: the classes `(n-1, 1)` and `(n-2, 2)`
-/

namespace Fences
open Finset

def BadS (n c : ℕ) : Finset (Finset ℕ) := (powersetCard c (range (n - 1))).filter fun S => 0 ∈ S ∨ n - 2 ∈ S

theorem badS_card {n c : ℕ} (hc : c = 1 ∨ c = 2) : (BadS n c).card ≤ if c = 1 then 2 else 2 * (n - 1) := by
  rcases hc with rfl | rfl
  · refine (card_le_card (t := {{0}, {n - 2}}) fun S hS => ?_).trans card_le_two
    obtain ⟨h1, h2⟩ := mem_filter.mp hS
    obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp h1).2
    simp only [mem_singleton] at h2
    rcases h2 with rfl | rfl <;> simp
  · refine (card_le_card (t := (range (n - 1)).image (fun i => {0, i}) ∪ (range (n - 1)).image fun i => {n - 2, i}) fun S hS => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp hS
      obtain ⟨h1, h3⟩ := mem_powersetCard.mp h1
      obtain ⟨x, y, -, rfl⟩ := card_eq_two.mp h3
      have hx := h1 (mem_insert_self x {y}); have hy := h1 (mem_insert_of_mem (mem_singleton_self y))
      simp only [mem_insert, mem_singleton] at h2
      rw [mem_union, mem_image, mem_image]
      rcases h2 with (rfl | rfl) | (rfl | rfl)
      · exact .inl ⟨y, hy, rfl⟩
      · exact .inl ⟨x, hx, pair_comm _ _⟩
      · exact .inr ⟨y, hy, rfl⟩
      · exact .inr ⟨x, hx, pair_comm _ _⟩
    · refine (card_union_le _ _).trans ?_
      have h1 := card_image_le (s := range (n - 1)) (f := fun i => ({0, i} : Finset ℕ))
      have h2 := card_image_le (s := range (n - 1)) (f := fun i => ({n - 2, i} : Finset ℕ))
      rw [card_range] at h1 h2; simp only [OfNat.ofNat_ne_one, ite_false]; omega

/-- pairwise incongruent pieces that are congruent to paths with `S ∈ B` -/
theorem count_paths {l : List (Finset Cell × Dart × ℕ)} (hl : l.Pairwise fun x y => ¬ Congruent x.1 y.1) {N : ℕ} {B : Finset (Finset ℕ)}
    (h : ∀ y ∈ l, ∃ S ∈ B, Congruent y.1 (pathP (0, 0) S N)) : l.length ≤ B.card := by
  classical
  choose! g h1 h2 using h
  have hd : (l.map g).Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    refine hl.imp_of_mem fun {x y} hx hy hne he => hne ?_
    have := h2 x hx; rw [he] at this
    exact this.trans (h2 y hy).symm
  rw [← List.length_map (f := g), ← List.toFinset_card_of_nodup hd]
  refine card_le_card fun S hS => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
  exact h1 y hy

theorem slope_top {n c : ℕ} (hn : 50 ≤ n) (hc : c = 1 ∨ c = 2) : c * ((n + 1) / 2) < (n - c) * ((n - 1) / 2) := by
  have : 48 * ((n - 1) / 2) ≤ (n - c) * ((n - 1) / 2) := Nat.mul_le_mul_right _ (by omega)
  rcases hc with rfl | rfl <;> omega

open Classical in
theorem IsGood.unclean {n c : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) (hc : c = 1 ∨ c = 2) :
    cnt l (2 * ((n - c : ℕ) : ℤ), 2 * (c : ℤ)) (fun z => ¬ IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) ≤ (BadS n c).card := by
  unfold cnt; rw [List.countP_eq_length_filter]
  refine count_paths (N := n - 1) (hG.sel.distinct.filter _) fun y hy => ?_
  obtain ⟨hy, h⟩ := List.mem_filter.mp hy
  obtain ⟨hV, hcl⟩ : cls (optV y.1 y.2.1 y.2.2) = (2 * ((n - c : ℕ) : ℤ), 2 * (c : ℤ)) ∧ ¬ IsCleanOpt n (vecs l) y.1 y.2.1 y.2.2 := by simpa using h
  obtain ⟨o1, o2⟩ := hG.sel.options y hy
  have e1 : cA (optV y.1 y.2.1 y.2.2) = 2 * ((n - c : ℕ) : ℤ) := congrArg Prod.fst hV
  have e2 : cC (optV y.1 y.2.1 y.2.2) = 2 * (c : ℤ) := congrArg Prod.snd hV
  have hE := hG.typeE hy (by omega) (by rw [hV]; intro h; have := congrArg Prod.fst h; simp only at this; omega)
  obtain ⟨S, hS, hS', hcon⟩ := hE.path o1 o2 hV (by omega)
  refine ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS, hS'⟩, ?_⟩, hcon⟩
  by_contra hb; push Not at hb
  have hstd := path_std (n := n) (c := c) (by omega) (by omega) hS hS' hb.1 hb.2
  have h1 := (hstd.clean hn (by omega) (by omega) hG.steep (slope_top hn hc) (by omega)).congr hcon.symm
  refine hcl (h1.opt o2 ?_).2
  rw [← hV, GG_cls]; have := sq_nonneg (n : ℤ); omega

theorem famOKtop {n c : ℕ} (hn : 50 ≤ n) (hc : c = 1 ∨ c = 2) : FamOK n (n - c) c c 0 1 0 0 0 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩

/-- the second alternative of `HasClean.slope`, numbers -/
theorem IsGood.top {n c : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) (hc : c = 1 ∨ c = 2) :
    cnt l (2 * ((n - c : ℕ) : ℤ), 2 * (c : ℤ)) (fun z => ¬ IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) + 16 ≤
      cnt l (2 * ((n - c : ℕ) : ℤ), 2 * (c : ℤ)) (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) := by
  have h1 := (hG.unclean hn hc).trans (badS_card hc)
  have h2 := hG.supply (κ := 2) hn (by omega) (by omega) (slope_top hn hc) (by omega) (fun Q hQ => fam_mem (famOKtop hn hc) hQ) (.inr ⟨rfl, by omega, by omega⟩)
  rw [fam_card (famOKtop hn hc), Nat.choose_zero_right, mul_one] at h2
  generalize cnt l _ (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) = N at *
  generalize cnt l _ _ = N' at *
  rcases hc with rfl | rfl
  · rw [Nat.choose_one_right] at h2; simp only [ite_true] at h1; omega
  · simp only [OfNat.ofNat_ne_one, ite_false] at h1
    obtain ⟨x, rfl⟩ : ∃ x, n = x + 50 := ⟨n - 50, by omega⟩
    have h := ch2 (x + 45)
    rw [show x + 50 - 2 - 3 + 2 = x + 45 + 2 by omega] at h2
    generalize (x + 45 + 2).choose 2 = C at *
    have : (x + 45 + 1) * (x + 45 + 2) = x ^ 2 + 93 * x + 2162 := by ring
    omega

/-- the second alternative of `HasClean.slope`: no other class is parallel -/
theorem IsGood.lonely {n c : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) (hc : c = 1 ∨ c = 2 ∧ n % 2 = 1) :
    ∀ z ∈ l, det (cls (optV z.1 z.2.1 z.2.2)) (2 * ((n - c : ℕ) : ℤ), 2 * (c : ℤ)) = 0 → cls (optV z.1 z.2.1 z.2.2) = (2 * ((n - c : ℕ) : ℤ), 2 * (c : ℤ)) := by
  intro z hz hd
  obtain ⟨o1, o2⟩ := hG.sel.options z hz
  have key : TypeE z.1 z.2.1 z.2.2 := by
    refine (hG.type z hz).resolve_right fun h => ?_
    have hpos : 0 < cA (optV z.1 z.2.1 z.2.2) := by
      rcases (cA_nonneg (optV z.1 z.2.1 z.2.2)).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have a1 : |(optV z.1 z.2.1 z.2.2).1| ≤ 0 := h1 ▸ le_max_left _ _
        have a2 : |(optV z.1 z.2.1 z.2.2).2| ≤ 0 := h1 ▸ le_max_right _ _
        have h3 := h.2.2.1; unfold dot at h3
        rw [abs_nonpos_iff.mp a1, abs_nonpos_iff.mp a2] at h3; simp at h3
    rcases h.2.2.2 with h | h
    · have e : cls (optV z.1 z.2.1 z.2.2) = (cA (optV z.1 z.2.1 z.2.2), cA (optV z.1 z.2.1 z.2.2)) := Prod.ext rfl h.symm
      rw [e] at hd; simp only [det] at hd
      generalize cA (optV z.1 z.2.1 z.2.2) = A at *
      have : A * (2 * (c : ℤ) - 2 * ((n - c : ℕ) : ℤ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> omega
    · rw [h] at hd; simp only [det] at hd
      rcases hc with rfl | ⟨rfl, -⟩
      · rw [Nat.cast_sub (by omega)] at hd; push_cast at hd
        have : (50 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith
      · rw [Nat.cast_sub (by omega)] at hd; push_cast at hd
        have : (50 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith
  obtain ⟨x, y, h1, h2, h3, h4⟩ := key.class o1 o2
  rw [h1] at hd ⊢
  simp only [det] at hd
  have hd' : x * c = y * (n - c) := by
    have : (x : ℤ) * c = y * ((n - c : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  have hy : y ≤ 2 := by
    by_contra h
    have : 3 * (n - c) ≤ y * (n - c) := Nat.mul_le_mul_right _ (by omega)
    rcases hc with rfl | ⟨rfl, -⟩ <;> omega
  have : x = n - c ∧ y = c := by
    rcases hc with rfl | ⟨rfl, hh⟩ <;> obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    all_goals omega
  rw [this.1, this.2]

end Fences
