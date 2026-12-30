import Fences.LsD4

/-! [Lemma 21.2]: one-cell holes against full cells -/

namespace Fences.LS
open Finset GS

theorem hole_nb {P : Finset Cell} {x : Cell} (h : IsHole P x) (u : Cell) (hu : u ∈ rg 0) : x + u ∈ P := by
  refine h.2 _ (mem_rg.1 ?_)
  simp only [rg, mem_insert, mem_singleton, zero_add] at hu ⊢
  simpa using hu

theorem hole_mem {P : Finset Cell} {x : Cell} (h : IsHole P x) : x ∈ holes P := by
  refine encl_of_closed {x} (mem_singleton_self x) (by simpa [cover] using h.1) ?_
  intro a ha b hab hb
  rw [mem_singleton.1 ha] at hab
  exact absurd (h.2 b hab) (by simpa [cover] using hb)

theorem holes_insert {P : Finset Cell} {x : Cell} (h : IsHole P x) : holes (insert x P) = holes P \ {x} := by
  ext c
  constructor
  · intro hc
    have hcP := not_mem_of_holes hc
    rw [mem_insert, not_or] at hcP
    refine ⟨?_, hcP.1⟩
    obtain ⟨R, hR, hcR⟩ := hc
    have hf : ∀ p ∈ R, p ≠ x ∧ p ∉ P := fun p hp => by have := hR.free p hp; simpa [cover] using this
    refine encl_of_closed R hcR (by simpa [cover] using hcP.2) fun p hp q hpq hq => ?_
    have hq' : q ∉ P := by simpa [cover] using hq
    refine hR.maximal p hp q hpq ?_
    have : q ≠ x := by rintro rfl; exact (hf p hp).2 (h.2 p (LS.adj8_symm hpq))
    simpa [cover] using ⟨this, hq'⟩
  · rintro ⟨hc, hcx⟩
    have hcP := not_mem_of_holes hc
    obtain ⟨R, hR, hcR⟩ := hc
    have hxR : x ∉ R := by
      intro hx
      have key : ∀ q, Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ Adj8 a b) x q → q = x := fun q hq => by
        induction hq with
        | refl => rfl
        | tail _ h2 ih =>
          have h3 := hR.free _ h2.2.1
          rw [ih] at h2
          exact absurd (h.2 _ h2.2.2) (by simpa [cover] using h3)
      exact hcx (key c (hR.connected.2 x hx c hcR))
    refine encl_of_closed R hcR (by simpa [cover] using ⟨hcx, hcP⟩) fun p hp q hpq hq => ?_
    have hq' : q ≠ x ∧ q ∉ P := by simpa [cover] using hq
    exact hR.maximal p hp q hpq (by simpa [cover] using hq'.2)

theorem fil_insert {P : Finset Cell} {x : Cell} (h : IsHole P x) : fil (insert x P) = fil P := by
  unfold fil; rw [holes_insert h]
  have := hole_mem h
  ext c; simp only [coe_insert, Set.mem_union, Set.mem_insert_iff, mem_coe, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hc : c = x
  · subst hc; tauto
  · tauto

/-- an exchange at one cell -/
theorem full_insert {P : Finset Cell} {x : Cell} (h : IsHole P x) : IsFull (insert x P) x := ⟨mem_insert_self _ _, fun y hy => mem_insert_of_mem (h.2 y hy)⟩
theorem hole_erase {P : Finset Cell} {x : Cell} (h : IsFull P x) : IsHole (P.erase x) x := ⟨notMem_erase _ _, fun y hy => mem_erase.2 ⟨hy.1.symm, h.2 y hy⟩⟩

theorem fixed_insert {n : ℕ} {P : Finset Cell} {x : Cell} (hP : P ∈ Fixed n) (h : IsHole P x) : insert x P ∈ Fixed (n + 1) := by
  obtain ⟨⟨h1, h2⟩, h3, ⟨p, hp, hp0⟩, q, hq, hq0⟩ := hP
  have hl := hole_nb h (-1, 0) (by simp [rg]); have hd := hole_nb h (0, -1) (by simp [rg])
  have hl' := h3 _ hl; have hd' := h3 _ hd
  simp only [Prod.fst_add, Prod.snd_add] at hl' hd'
  refine ⟨⟨by rw [card_insert_of_notMem h.1, h1], ?_⟩, ?_, ⟨p, mem_insert_of_mem hp, hp0⟩, q, mem_insert_of_mem hq, hq0⟩
  · rw [insert_eq]
    exact con_union (con_single x) h2 (mem_singleton_self x) hl (by rw [adj_iff]; simp)
  · intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · omega
    · exact h3 c hc

theorem fixed_erase {n : ℕ} {P : Finset Cell} {x : Cell} (hP : P ∈ Fixed (n + 1)) (h : IsFull P x) : P.erase x ∈ Fixed n := by
  obtain ⟨⟨h1, h2⟩, h3, ⟨p, hp, hp0⟩, q, hq, hq0⟩ := hP
  have hn := fun u hu => mem_of_mem_erase (hole_nb (hole_erase h) u hu)
  have hl' := h3 _ (hn (-1, 0) (by simp [rg])); have hd' := h3 _ (hn (0, -1) (by simp [rg]))
  simp only [Prod.fst_add, Prod.snd_add] at hl' hd'
  refine ⟨⟨by rw [card_erase_of_mem h.1, h1]; rfl, ?_⟩, fun c hc => h3 c (mem_of_mem_erase hc), ⟨p, mem_erase.2 ⟨by rintro rfl; omega, hp⟩, hp0⟩, q, mem_erase.2 ⟨by rintro rfl; omega, hq⟩, hq0⟩
  have hr : x + (1, 0) ∈ P := hn (1, 0) (by simp [rg])
  have := (md_con true h2 hr (X := {x}) (by simp) (by simpa using h.1) (by intro a ha b hb _ _; rw [mem_singleton.1 ha, mem_singleton.1 hb])).1
  have e : md true P {x} = P.erase x := by
    ext c; rw [mem_md, mem_erase]
    simp only [mem_singleton, exists_eq_left, true_imp_iff]
    constructor
    · rintro ⟨h4 | h4, h5⟩
      · exact ⟨h5, h4⟩
      · exact ⟨h5, h.2 c (mem_rg.1 h4)⟩
    · exact fun h => ⟨Or.inl h.2, h.1⟩
  rwa [e] at this

/-! ### numbers of holes and full cells after an exchange -/

theorem HH_insert {P : Finset Cell} {x : Cell} (h : IsHole P x) : HH (insert x P) + 1 = HH P := by
  rw [HH_eq, HH_eq]
  have e : SpF true (insert x P) = (SpF true P).erase x := by
    ext y
    rw [mem_erase, mem_SpF, mem_SpF, sp_true, sp_true]
    constructor
    · intro hy
      have hyx : y ≠ x := by rintro rfl; exact hy.1 (mem_insert_self _ _)
      have hyP : y ∉ P := fun h' => hy.1 (mem_insert_of_mem h')
      refine ⟨hyx, hyP, fun z hz => ?_⟩
      rcases mem_insert.1 (hy.2 z hz) with rfl | h'
      · exact absurd (h.2 y (LS.adj8_symm hz)) hyP
      · exact h'
    · rintro ⟨hyx, hy⟩
      exact ⟨by rw [mem_insert, not_or]; exact ⟨hyx, hy.1⟩, fun z hz => mem_insert_of_mem (hy.2 z hz)⟩
  rw [e]
  exact card_erase_add_one (mem_SpF.2 (sp_true.2 h))

theorem FF_insert {P : Finset Cell} {x : Cell} (h : IsHole P x) : FF P + 1 ≤ FF (insert x P) ∧ FF (insert x P) ≤ FF P + 9 := by
  rw [FF_eq, FF_eq]
  constructor
  · rw [← card_insert_of_notMem (a := x) (s := SpF false P) (by rw [mem_SpF, sp_false]; exact fun h' => h.1 h'.1)]
    refine card_le_card (insert_subset (mem_SpF.2 (sp_false.2 (full_insert h))) fun y hy => ?_)
    rw [mem_SpF, sp_false] at *
    exact ⟨mem_insert_of_mem hy.1, fun z hz => mem_insert_of_mem (hy.2 z hz)⟩
  · have h1 : SpF false (insert x P) ⊆ SpF false P ∪ insert x (rg x) := by
      intro y hy
      rw [mem_SpF, sp_false] at hy
      rw [mem_union, mem_SpF, sp_false, mem_insert, mem_rg]
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      exact c1 ⟨(mem_insert.1 hy.1).resolve_left c2, fun z hz => (mem_insert.1 (hy.2 z hz)).resolve_left (by rintro rfl; exact c3 (LS.adj8_symm hz))⟩
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_insert_le _ _).trans ?_) _))
    have := rg_card x; omega

/-! ### the exchange identity -/

open Classical in
/-- the fixed `n`-ominoes whose filled shape lies in `𝒞` -/
noncomputable def FV (𝒞 : Set (Set Cell)) (n : ℕ) : Finset (Finset Cell) := (fixed_finite n).toFinset.filter fun P => fil P ∈ 𝒞
theorem mem_FV {𝒞 : Set (Set Cell)} {n : ℕ} {P : Finset Cell} : P ∈ FV 𝒞 n ↔ P ∈ Fixed n ∧ fil P ∈ 𝒞 := by classical unfold FV; simp

/-- (S): summing over the holes of the `n`-ominoes = summing over the full cells of the `(n+1)`-ominoes -/
theorem swap_sum (𝒞 : Set (Set Cell)) (n : ℕ) (g : Finset Cell → ℝ) :
    ∑ P ∈ FV 𝒞 n, ∑ x ∈ SpF true P, g (insert x P) = ∑ P ∈ FV 𝒞 (n + 1), FF P * g P := by
  have e : ∀ P : Finset Cell, (FF P : ℝ) * g P = ∑ _x ∈ SpF false P, g P := fun P => by rw [sum_const, FF_eq, nsmul_eq_mul]
  simp only [e]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, x⟩ h
    rw [mem_sigma, mem_FV, mem_SpF, sp_true] at h
    rw [mem_sigma, mem_FV, mem_SpF, sp_false]
    exact ⟨⟨fixed_insert h.1.1 h.2, by rw [fil_insert h.2]; exact h.1.2⟩, full_insert h.2⟩
  · rintro ⟨P, x⟩ h
    rw [mem_sigma, mem_FV, mem_SpF, sp_false] at h
    rw [mem_sigma, mem_FV, mem_SpF, sp_true]
    have h1 := hole_erase h.2
    refine ⟨⟨fixed_erase h.1.1 h.2, ?_⟩, h1⟩
    have := fil_insert h1
    rw [insert_erase h.2.1] at this
    simp only at *
    rw [← this]; exact h.1.2
  · rintro ⟨P, x⟩ h
    rw [mem_sigma, mem_FV, mem_SpF, sp_true] at h
    simp only [erase_insert h.2.1]
  · rintro ⟨P, x⟩ h
    rw [mem_sigma, mem_FV, mem_SpF, sp_false] at h
    simp only [insert_erase h.2.1]
  · intro _ _; rfl

theorem HH_real {P : Finset Cell} {x : Cell} (h : IsHole P x) : (HH (insert x P) : ℝ) = HH P - 1 := by
  have := HH_insert h; rw [← this]; push_cast; ring

/-- the number of the pieces with a full cell is at most `∑ φ` … -/
theorem swap_up (𝒞 : Set (Set Cell)) (n : ℕ) : (((FV 𝒞 (n + 1)).filter fun P => FF P ≠ 0).card : ℝ) ≤ ∑ P ∈ FV 𝒞 n, phiH P := by
  have h := swap_sum 𝒞 n fun P => (FF P : ℝ)⁻¹
  have e : ∑ P ∈ FV 𝒞 (n + 1), (FF P : ℝ) * (FF P : ℝ)⁻¹ = (((FV 𝒞 (n + 1)).filter fun P => FF P ≠ 0).card : ℝ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun P _ => ?_
    split_ifs with h
    · exact mul_inv_cancel₀ (by exact_mod_cast h)
    · push Not at h; simp [h]
  rw [← e, ← h]
  refine sum_le_sum fun P _ => ?_
  rw [phiH, HH_eq, div_eq_mul_inv, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  have := (FF_insert (sp_true.1 (mem_SpF.1 hx))).1
  gcongr; exact_mod_cast this
/-- … and at least the same sum with `F + 9` -/
theorem swap_low (𝒞 : Set (Set Cell)) (n : ℕ) : ∑ P ∈ FV 𝒞 n, (HH P : ℝ) / (FF P + 9) ≤ ((FV 𝒞 (n + 1)).filter fun P => FF P ≠ 0).card := by
  have h := swap_sum 𝒞 n fun P => (FF P : ℝ)⁻¹
  have e : ∑ P ∈ FV 𝒞 (n + 1), (FF P : ℝ) * (FF P : ℝ)⁻¹ = (((FV 𝒞 (n + 1)).filter fun P => FF P ≠ 0).card : ℝ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun P _ => ?_
    split_ifs with h
    · exact mul_inv_cancel₀ (by exact_mod_cast h)
    · push Not at h; simp [h]
  rw [← e, ← h]
  refine sum_le_sum fun P _ => ?_
  rw [HH_eq, div_eq_mul_inv, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  have h1 := FF_insert (sp_true.1 (mem_SpF.1 hx))
  have : (0 : ℝ) < FF (insert x P) := by exact_mod_cast (by omega : 0 < FF (insert x P))
  gcongr; exact_mod_cast h1.2

/-- two exchanges -/
theorem swap_two (𝒞 : Set (Set Cell)) (n : ℕ) : ∑ P ∈ FV 𝒞 n, (HH P : ℝ) * (HH P - 1) / ((FF P + 9) * (FF P + 18)) ≤ (FV 𝒞 (n + 2)).card := by
  refine le_trans ?_ (Nat.cast_le.2 (card_filter_le _ fun P => FF P ≠ 0))
  refine le_trans ?_ (swap_low 𝒞 (n + 1))
  have h := swap_sum 𝒞 n fun P => (FF P : ℝ)⁻¹ * ((HH P : ℝ) / (FF P + 9))
  have h1 : ∑ P ∈ FV 𝒞 (n + 1), (FF P : ℝ) * ((FF P : ℝ)⁻¹ * ((HH P : ℝ) / (FF P + 9))) ≤ ∑ P ∈ FV 𝒞 (n + 1), (HH P : ℝ) / (FF P + 9) := by
    refine sum_le_sum fun P _ => ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) mul_inv_le_one
  refine le_trans ?_ (h ▸ h1)
  refine sum_le_sum fun P _ => ?_
  have : (HH P : ℝ) * (HH P - 1) / ((FF P + 9) * (FF P + 18)) = (SpF true P).card • (((FF P : ℝ) + 9)⁻¹ * ((HH P - 1) / (FF P + 18))) := by
    rw [nsmul_eq_mul, ← HH_eq]; field_simp
  rw [this]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  have hx' := sp_true.1 (mem_SpF.1 hx)
  have h1 := FF_insert hx'
  have h2 : (0 : ℝ) < FF (insert x P) := by exact_mod_cast (by omega : 0 < FF (insert x P))
  have h3 : (FF (insert x P) : ℝ) ≤ FF P + 9 := by exact_mod_cast h1.2
  have h4 : (0 : ℝ) ≤ HH (insert x P) := Nat.cast_nonneg _
  rw [HH_real hx'] at h4 ⊢
  exact mul_le_mul (inv_anti₀ h2 h3) (div_le_div_of_nonneg_left h4 (by positivity) (by linarith)) (div_nonneg h4 (by positivity)) (by positivity)

end Fences.LS
