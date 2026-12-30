import Fences.Gs8

/-! Products along a sequence of irreducible animals, typical animals, and the contradiction for a single typical animal. -/

namespace Fences.GS
open Finset

theorem gl_snoc (l : List (Finset Cell)) (X : Finset Cell) (h : l ≠ []) (hl : ∀ Y ∈ l, IsAn Y) : gl (l ++ [X]) = glue (gl l) X := by
  induction l with
  | nil => exact absurd rfl h
  | cons Y l ih =>
    rcases eq_or_ne l [] with rfl | hne
    · rfl
    · have hl' := fun Z (hZ : Z ∈ l) => hl Z (List.mem_cons_of_mem _ hZ)
      rw [List.cons_append, gl_cons Y (by simp), gl_cons Y hne, ih hne hl', glue_assoc (hl Y (by simp)) (gl_spec l hne hl').1]

/-- the product of the first `k+1` members of a sequence -/
noncomputable def Gw (ω : ℕ → Ir) : ℕ → Finset Cell
  | 0 => (ω 0).1
  | k + 1 => glue (Gw ω k) (ω (k + 1)).1

theorem Gw_an (ω : ℕ → Ir) : ∀ k, IsAn (Gw ω k)
  | 0 => (ω 0).2.1
  | k + 1 => glue_an (Gw_an ω k) (ω (k + 1)).2.1

theorem Gw_eq (ω : ℕ → Ir) : ∀ k, gl (List.ofFn fun i : Fin (k + 1) => (ω i).1) = Gw ω k
  | 0 => by simp [gl, Gw]
  | k + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, gl_snoc _ _ (by simp) fun X hX => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hX; exact (ω _).2.1]
    have := Gw_eq ω k
    simp only [Fin.val_castSucc, Fin.val_last] at this ⊢
    rw [this]; rfl

/-- the size of the first `k` members -/
def Sz (ω : ℕ → Ir) (k : ℕ) : ℕ := ∑ i ∈ range k, (ω i).1.card
/-- the height difference along the first `k` members -/
noncomputable def Dz (ω : ℕ → Ir) (k : ℕ) : ℤ := ∑ i ∈ range k, (tp (ω i).1).2

theorem Gw_card (ω : ℕ → Ir) : ∀ k, (Gw ω k).card = Sz ω (k + 1)
  | 0 => by simp [Gw, Sz]
  | k + 1 => by rw [Gw, glue_card (Gw_an ω k) (ω (k + 1)).2.1, Gw_card ω k, Sz, Sz, sum_range_succ _ (k + 1)]

theorem st_snd (P : Finset Cell) : (st P).2 = (tp P).2 := by simp [st]

theorem Gw_st (ω : ℕ → Ir) : ∀ k, (st (Gw ω k)).2 = Dz ω (k + 1)
  | 0 => by simp [Gw, Dz, st_snd]
  | k + 1 => by rw [Gw, glue_st (Gw_an ω k) (ω (k + 1)).2.1, Prod.snd_add, Gw_st ω k, Dz, Dz, sum_range_succ _ (k + 1), st_snd, add_comm]

theorem Gw_width (ω : ℕ → Ir) : ∀ k, k + 1 ≤ width (Gw ω k)
  | 0 => width_pos (Gw_an ω 0).ne
  | k + 1 => by rw [Gw, glue_width (Gw_an ω k) (ω (k + 1)).2.1]; have := Gw_width ω k; have := width_pos (ω (k + 1)).2.1.ne; omega

theorem an_height {P : Finset Cell} (h : IsAn P) {p : Cell} (hp : p ∈ P) : |p.2| ≤ P.card := by
  have h1 := con_dist' h.1 h.2.1 hp; have h2 := con_dist' h.1 hp h.2.1
  have := height_le P
  simp only at h1 h2; rw [abs_le]; omega

theorem Gw_cells (ω : ℕ → Ir) : ∀ k, ∀ p ∈ Gw ω k, ∃ j ≤ k, |p.2 - Dz ω j| ≤ (ω j).1.card ∧ (p.1 = 0 → j = 0) ∧ (p.1 = width (Gw ω k) - 1 → j = k)
  | 0 => fun p hp => ⟨0, le_rfl, by simpa [Dz] using an_height (ω 0).2.1 hp, fun _ => rfl, fun _ => rfl⟩
  | k + 1 => fun p hp => by
    have hG := Gw_an ω k; have hX := (ω (k + 1)).2.1
    have hw := glue_width hG hX; have w1 := width_pos hX.ne; have w2 := width_pos hG.ne
    rcases (mem_glue hG hX).1 hp with h | h
    · obtain ⟨j, h1, h2, h3, h4⟩ := Gw_cells ω k p h.2
      refine ⟨j, by omega, h2, h3, fun h5 => ?_⟩
      rw [Gw, hw] at h5; push_cast at h5; have := h.1; omega
    · refine ⟨k + 1, le_rfl, ?_, fun h5 => by have := h.1; omega, fun _ => rfl⟩
      have := an_height hX h.2
      rwa [Prod.snd_sub, Gw_st] at this

/-! ### typical animals -/

/-- the properties of a typical animal; `m`: mean size, `d`: mean height difference of the irreducible parts -/
def Typ (m d ε C : ℝ) (P : Finset Cell) : Prop := ∃ k : ℕ, k ≤ width P ∧ (P.card : ℝ) ≤ k * m + ε * P.card + C ∧
  (∀ p ∈ P, p.1 = 0 → |(p.2 : ℝ)| ≤ 3 * ε * P.card + C) ∧ (∀ p ∈ P, p.1 = width P - 1 → |(p.2 : ℝ) - k * d| ≤ 3 * ε * P.card + C) ∧
  ∀ p ∈ P, ∃ j : ℕ, |(p.2 : ℝ) - j * d| ≤ 3 * ε * P.card + C

/-- the sequence stays near its mean -/
def Near (m d ε C : ℝ) (ω : ℕ → Ir) : Prop := ∀ k : ℕ, |(Sz ω k : ℝ) - k * m| ≤ ε * k + C ∧ |(Dz ω k : ℝ) - k * d| ≤ ε * k + C

theorem Sz_ge (ω : ℕ → Ir) (k : ℕ) : k ≤ Sz ω k := by
  unfold Sz
  calc k = ∑ _i ∈ range k, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => card_pos.2 (ω i).2.1.ne

theorem near_typ {m d ε C : ℝ} (hm : 0 ≤ m) (hε : 0 ≤ ε) (hC : 0 ≤ C) {ω : ℕ → Ir} (h : Near m d ε C ω) (k : ℕ) :
    Typ m d ε (3 * C + m + |d|) (Gw ω k) := by
  have hn := Gw_card ω k
  have hkn := Sz_ge ω (k + 1)
  rw [← hn] at hkn
  have hkn' : (k : ℝ) + 1 ≤ (Gw ω k).card := by exact_mod_cast hkn
  have hd := abs_nonneg d
  have key : ∀ p ∈ Gw ω k, ∀ j ≤ k, |p.2 - Dz ω j| ≤ (ω j).1.card → |(p.2 : ℝ) - j * d| ≤ 3 * ε * (Gw ω k).card + (3 * C + m) := by
    intro p _ j hj hp
    have hp' : |(p.2 : ℝ) - Dz ω j| ≤ (ω j).1.card := by exact_mod_cast hp
    have h1 := h j; have h2 := h (j + 1)
    have h3 : (Sz ω (j + 1) : ℝ) = Sz ω j + (ω j).1.card := by unfold Sz; rw [sum_range_succ]; push_cast; rfl
    have h4 := abs_le.1 h1.1; have h5 := abs_le.1 h2.1; have h6 := abs_le.1 h1.2; have h7 := abs_le.1 hp'
    have hj' : (j : ℝ) + 1 ≤ (Gw ω k).card := le_trans (by gcongr) hkn'
    have h8 := mul_le_mul_of_nonneg_left hj' hε
    push_cast at h5
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨k + 1, Gw_width ω k, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_le.1 (h (k + 1)).1
    rw [← hn] at h1; push_cast at h1 ⊢
    have := mul_le_mul_of_nonneg_left hkn' hε
    linarith [h1.2]
  · intro p hp h0
    obtain ⟨j, h1, h2, h3, -⟩ := Gw_cells ω k p hp
    have := key p hp j h1 h2
    rw [h3 h0] at this; simp only [Nat.cast_zero, zero_mul, sub_zero] at this; linarith
  · intro p hp h0
    obtain ⟨j, h1, h2, -, h3⟩ := Gw_cells ω k p hp
    have := key p hp j h1 h2
    rw [h3 h0] at this
    push_cast
    rw [show (p.2 : ℝ) - (k + 1) * d = (p.2 - k * d) - d by ring]
    linarith [abs_sub ((p.2 : ℝ) - k * d) d]
  · intro p hp
    obtain ⟨j, h1, h2, -, -⟩ := Gw_cells ω k p hp
    exact ⟨j, by linarith [key p hp j h1 h2]⟩

/-! ### reflection and transposition in normal form -/

def mir (P : Finset Cell) : Finset Cell := P.image fun p => (p.1, -p.2)
theorem mem_mir {P : Finset Cell} {p : Cell} : p ∈ mir P ↔ (p.1, -p.2) ∈ P := by
  constructor
  · intro h; obtain ⟨q, hq, rfl⟩ := mem_image.1 h; simpa using hq
  · intro h; exact mem_image.2 ⟨_, h, by simp⟩
theorem mir_mir (P : Finset Cell) : mir (mir P) = P := by ext p; rw [mem_mir, mem_mir]; simp
theorem mir_con {P : Finset Cell} (h : Connected Adj4 P) : Connected Adj4 (mir P) :=
  con_image h _ fun p _ q _ hpq => Or.inr (by rw [adj_iff] at *; dsimp only; omega)
theorem mir_card (P : Finset Cell) : (mir P).card = P.card := card_image_of_injective _ fun p q h => by
  simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2
theorem mir_width (P : Finset Cell) : width (mir P) = width P := by unfold width mir; rw [image_image]; rfl
theorem mir_tr (v : Cell) (P : Finset Cell) : mir (tr v P) = tr (v.1, -v.2) (mir P) := by
  ext p; rw [mem_mir, mem_tr, mem_tr, mem_mir]
  rw [show (p.1, -p.2) - v = ((p - (v.1, -v.2)).1, -(p - (v.1, -v.2)).2) from Prod.ext (by simp) (by simp; ring)]
theorem sw_tr (v : Cell) (P : Finset Cell) : sw (tr v P) = tr v.swap (sw P) := by
  ext p; rw [mem_sw, mem_tr, mem_tr, mem_sw]; rfl

/-- a symmetry in normal form is injective -/
theorem nf_inj (F : Finset Cell → Finset Cell) (hF : ∀ P, F (F P) = P) (hc : ∀ P, Connected Adj4 P → Connected Adj4 (F P))
    (ht : ∀ v P, ∃ u, F (tr v P) = tr u (F P)) {P Q : Finset Cell} (hP : IsAn P) (hQ : IsAn Q) (h : nf (F P) = nf (F Q)) : P = Q := by
  have h1 : F P = tr (bt (F P) - bt (F Q)) (F Q) := by
    have e : F Q = tr (bt (F Q)) (nf (F Q)) := (tr_nf _).symm
    conv_lhs => rw [← tr_nf (F P), h]
    conv_rhs => rw [e]
    rw [tr_tr, ← e]; congr 1; abel
  obtain ⟨u, hu⟩ := ht (bt (F P) - bt (F Q)) (F Q)
  have h2 : P = tr u Q := by rw [← hF P, h1, hu, hF]
  rw [← nf_of_an hP, h2, nf_tr hQ.ne, nf_of_an hQ]

/-- no typical animal of large size has a typical mirror image if the mean height difference is not 0 -/
theorem mir_contra {m d ε C : ℝ} (hm : 1 ≤ m) (hd : d ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1 / 2) (h2 : 24 * m * ε ≤ |d|) (hC : 0 ≤ C)
    {P : Finset Cell} (hP : IsAn P) (hn : 2 * (2 * C * |d| + 4 * m * C) < P.card * |d|) (a : Typ m d ε C P) (b : Typ m d ε C (nf (mir P))) : False := by
  obtain ⟨k, k1, k2, k3, k4, -⟩ := a
  obtain ⟨l, l1, l2, l3, l4, -⟩ := b
  have hM : IsAn (nf (mir P)) := nf_an (mir_con hP.1)
  have cM : (nf (mir P)).card = P.card := by rw [nf_card, mir_card]
  have wM : width (nf (mir P)) = width P := by rw [nf_width, mir_width]
  rw [cM] at l2 l3 l4; rw [wM] at l4
  set t := -bt (mir P) with ht
  have hw := width_pos hP.ne
  have hmem : ∀ p ∈ P, (p.1 + t.1, -p.2 + t.2) ∈ nf (mir P) := fun p hp => by
    unfold nf; rw [mem_tr, mem_mir]
    rw [show (((p.1 + t.1, -p.2 + t.2) - t).1, -((p.1 + t.1, -p.2 + t.2) - t).2) = p from Prod.ext (by simp) (by simp)]; exact hp
  obtain ⟨q, hq, hq1⟩ := an_col_ex hP (x := width P - 1) (by omega) (by omega)
  -- the translation does not move the columns
  have t0 : t.1 = 0 := by
    have e1 := (an_col_lt hM (hmem _ hP.2.1)).1; have e2 := (an_col_lt hM (hmem _ hq)).2
    rw [wM] at e2; simp only at e1 e2; omega
  have e1 := k4 q hq hq1
  have e2 := l3 _ (hmem _ hP.2.1) (by simp only; omega)
  have e3 := l4 _ (hmem _ hq) (by simp only; omega)
  simp only [neg_zero, zero_add] at e2
  push_cast at e3
  set E := 3 * ε * (P.card : ℝ) + C with hE
  have hsum : ((k : ℝ) + l) * |d| ≤ 3 * E := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) + l by positivity), ← abs_mul]
    have f1 := abs_le.1 e1; have f2 := abs_le.1 e2; have f3 := abs_le.1 e3
    rw [abs_le]; constructor <;> nlinarith
  have hd0 : 0 < |d| := abs_pos.2 hd
  have hc0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hkl : 2 * (P.card : ℝ) ≤ (k + l) * m + 2 * ε * P.card + 2 * C := by linarith
  have g1 : 2 * (P.card : ℝ) * |d| ≤ m * (3 * E) + (2 * ε * P.card + 2 * C) * |d| := by nlinarith [mul_le_mul_of_nonneg_right hkl hd0.le, mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ m)]
  have g2 : 24 * m * ε * P.card ≤ |d| * P.card := by gcongr
  have g3 : ε * (P.card * |d|) ≤ 1 / 2 * (P.card * |d|) := by gcongr
  have g4 : 0 ≤ m * C := by positivity
  have g5 : 0 ≤ C * |d| := by positivity
  rw [hE] at g1
  nlinarith

/-- no typical animal of large size has a typical transposed image if the mean height difference is 0 -/
theorem sw_contra {m ε C : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) (h1 : ε * (1 + 6 * m) ≤ 1 / 2) (hC : 0 ≤ C)
    {P : Finset Cell} (hP : IsAn P) (hn : 2 * ((2 * C + 1) * m + C) < P.card) (a : Typ m 0 ε C P) (b : Typ m 0 ε C (nf (sw P))) : False := by
  obtain ⟨k, -, -, -, -, k5⟩ := a
  obtain ⟨l, l1, l2, -, -, -⟩ := b
  rw [nf_width, width_sw] at l1
  rw [nf_card, sw_card] at l2
  set E := 3 * ε * (P.card : ℝ) + C with hE
  have hc0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := by positivity
  have h2 : ∀ p ∈ P, |(p.2 : ℝ)| ≤ E := fun p hp => by obtain ⟨j, hj⟩ := k5 p hp; simpa using hj
  have h3 : (height P : ℝ) ≤ 2 * E + 1 := by
    have : P.image Prod.snd ⊆ Finset.Icc (-⌊E⌋) ⌊E⌋ := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      have := abs_le.1 (h2 p hp)
      rw [mem_Icc]; constructor
      · rw [neg_le]; exact Int.le_floor.2 (by push_cast; linarith)
      · exact Int.le_floor.2 this.2
    have h4 := card_le_card this
    rw [Int.card_Icc] at h4
    have h5 : 0 ≤ ⌊E⌋ := Int.floor_nonneg.2 hE0
    have h6 : (height P : ℤ) ≤ 2 * ⌊E⌋ + 1 := by unfold height; omega
    have h7 : (height P : ℝ) ≤ 2 * ⌊E⌋ + 1 := by exact_mod_cast h6
    linarith [Int.floor_le E]
  have h4 : (l : ℝ) ≤ 2 * E + 1 := le_trans (by exact_mod_cast l1) h3
  have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ m)
  have h6 := mul_le_mul_of_nonneg_right h1 hc0
  rw [hE] at h5
  nlinarith

end Fences.GS
