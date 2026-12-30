import Fences.Gl13
import Fences.Gl16

/-!
# OrderStatement, part 2: the pieces of each class are distributed over the vectors of this class
-/

namespace Fences
open Finset Win Fences.Dist

/-! ### Parallel classes -/

theorem par_trans {a b c : Vec} (hb : 0 < b.1) (h1 : det a b = 0) (h2 : det b c = 0) : det a c = 0 := by
  simp only [det] at *
  have : b.1 * (a.1 * c.2 - a.2 * c.1) = 0 := by linear_combination a.1 * h2 + c.1 * h1
  exact (mul_eq_zero.mp this).resolve_left (by omega)
theorem par_symm {a b : Vec} (h : det a b = 0) : det b a = 0 := by rw [det_swap, h, neg_zero]

theorem mu2_par {L : List Vec} {e e' : Vec} (h1 : 0 < cA e) (h2 : 0 < cA e') (h : det (cls e) (cls e') = 0) : mu2 L e = mu2 L e' := by
  unfold mu2; congr 2
  refine List.filter_congr fun v _ => ?_
  exact decide_eq_decide.mpr ⟨fun k => par_trans h1 k h, fun k => par_trans h2 k (par_symm h)⟩

theorem countP_toFinset (L : List Vec) (p : Vec → Prop) [DecidablePred p] : ∑ v ∈ L.toFinset with p v, L.count v = L.countP fun v => p v := by
  rw [sum_filter]
  have := Finset.sum_list_map_count L (fun v => if p v then 1 else 0)
  have e : (L.map fun v => if p v then 1 else 0).sum = L.countP fun v => p v := by
    clear this
    induction L with
    | nil => rfl
    | cons v L ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons]; by_cases h : p v <;> simp [h, add_comm]
  rw [← e, this]
  exact sum_congr rfl fun v _ => by by_cases h : p v <;> simp [h]

section
variable {n : ℕ} {l : List Opt3} {X : Finset Cell} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

/-- the places: arc and vector -/
def plc (E : Fin 4 → List Vec) : Finset (Σ _ : Fin 4, Vec) := Finset.univ.sigma fun q => (E q).toFinset
theorem mem_plc {q : Fin 4} {v : Vec} : (⟨q, v⟩ : Σ _ : Fin 4, Vec) ∈ plc E ↔ v ∈ E q := by simp [plc]
/-- the places of one class -/
def plC (E : Fin 4 → List Vec) (c : Vec) : Finset (Σ _ : Fin 4, Vec) := (plc E).filter fun d => cls d.2 = c
/-- the pieces of one class of type (E) -/
def pcs (l : List Opt3) (c : Vec) : Multiset Opt3 := (l : Multiset Opt3).filter fun y => tagOf y = (c, 0)

theorem pcs_card (l : List Opt3) (c : Vec) : (pcs l c).card = (inputM l).count (c, 0) := by
  unfold pcs inputM
  rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP, Multiset.coe_count, List.count_eq_countP, List.countP_map]
  exact List.countP_congr fun y _ => by simp

theorem plC_sum (hB : IsBalanced n (inputM l) E K) (c : Vec) : (pcs l c).card = ∑ d ∈ plC E c, (E d.1).count d.2 := by
  rw [pcs_card, ← hB.classes, Multiset.count_add]
  have h1 : ∑ d ∈ plC E c, (E d.1).count d.2 = ∑ q : Fin 4, (E q).countP fun v => cls v = c := by
    unfold plC plc
    rw [sum_filter, sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    rw [← countP_toFinset, sum_filter]
  have h2 : (((K 0 ++ K 1 ++ K 2 ++ K 3 : List (Vec × ℤ)) : Multiset (Vec × ℤ)).map fun x => (cls x.1, x.2)).count (c, 0) = 0 := by
    rw [Multiset.count_eq_zero]; intro h
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.mp h
    have hD : x.2 = 0 := congrArg Prod.snd e
    simp only [Multiset.mem_coe, List.mem_append] at hx
    rcases hx with ((h | h) | h) | h <;> have := K_D hB h <;> omega
  rw [h2, add_zero, h1, Multiset.map_coe, Multiset.coe_count, List.count_eq_countP, List.countP_map]
  simp only [List.countP_append, Fin.sum_univ_four]
  have e : ∀ L : List Vec, L.countP ((fun x => x == (c, 0)) ∘ fun v => (cls v, (0 : ℤ))) = L.countP fun v => cls v = c := fun L =>
    List.countP_congr fun v _ => by simp
  simp only [e]

/-- a place of a pure class -/
theorem plC_frame (hI : IsInput n (inputM l)) (hB : IsBalanced n (inputM l) E K) {c : Vec} {q : Fin 4} {v : Vec} (h : (⟨q, v⟩ : Σ _ : Fin 4, Vec) ∈ plC E c) :
    v ∈ E q ∧ cls v = c ∧ ∃ z, v = rotV q (c.1, z) ∧ |z| = c.2 ∧ 0 < c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ c.1 := by
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  have h1 := mem_plc.mp h1
  simp only at h2
  obtain ⟨x, y, e, p1, p2, _⟩ := frame_E hI hB h1
  obtain ⟨a, b⟩ := cls_wide p2
  have h3 := h2; rw [e, rot_cls] at h3
  have a1 : x = c.1 := a.symm.trans (congrArg Prod.fst h3)
  have a2 : |y| = c.2 := b.symm.trans (congrArg Prod.snd h3)
  exact ⟨h1, h2, y, by rw [e, a1], a2, by omega, by rw [← a2]; exact abs_nonneg y, by omega⟩

theorem plC_card (hI : IsInput n (inputM l)) (hB : IsBalanced n (inputM l) E K) (c : Vec) : (plC E c).card ≤ 8 := by
  have h : plC E c ⊆ (Finset.univ : Finset (Fin 4 × Bool)).image fun x => (⟨x.1, rotV x.1 (c.1, if x.2 then c.2 else -c.2)⟩ : Σ _ : Fin 4, Vec) := by
    rintro ⟨q, v⟩ hd
    obtain ⟨_, _, z, e, hz, _, h0, _⟩ := plC_frame hI hB hd
    rw [mem_image]
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨(q, true), mem_univ _, by rw [e]; simp only [ite_true]; rw [show z = c.2 by omega]⟩
    · exact ⟨(q, false), mem_univ _, by rw [e]; simp only [Bool.false_eq_true, ite_false]; rw [show z = -c.2 by omega]⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

/-- multiplicities of the places -/
theorem plC_mult (hI : IsInput n (inputM l)) (hB : IsBalanced n (inputM l) E K) {c : Vec} (hc : c.2 < c.1) {d : Σ _ : Fin 4, Vec} (h : d ∈ plC E c) :
    (c = steepC n → 12 * n ^ 2 < (E d.1).count d.2) ∧ (c ≠ steepC n → (inputM l).count (c, 0) / 8 ≤ (E d.1).count d.2 + 1 ∧
      (16 ≤ (inputM l).count (c, 0) → 1 ≤ (E d.1).count d.2) ∧ (24 ≤ (inputM l).count (c, 0) → 2 ≤ (E d.1).count d.2)) := by
  obtain ⟨q, v⟩ := d
  obtain ⟨_, h2, z, e, hz, h3, h0, _⟩ := plC_frame hI hB h
  have a1 : cA v = c.1 := congrArg Prod.fst h2
  have a2 : cC v = c.2 := congrArg Prod.snd h2
  have hs := hB.count_steep v; have ha := hB.count_axis v; have hp := hB.count v
  rw [e, count_arc hB (by omega), ← e, h2, a1, a2] at hp
  rw [e, count_arc hB (by omega), ← e, h2, a1, a2] at ha
  rw [e, count_arc hB (by omega), ← e, h2] at hs
  refine ⟨hs, fun hst => ?_⟩
  simp only
  rcases h0.eq_or_lt with h5 | h5
  · have := ha h5.symm h3; omega
  · have := hp h5 hc hst; omega

open Classical in
/-- `cl`: clean options -/
def Cln (n : ℕ) (l : List Opt3) (y : Opt3) : Prop := IsCleanOpt n (vecs l) y.1 y.2.1 y.2.2
open Classical in
def Rich (n : ℕ) (l : List Opt3) (c : Vec) : Prop := 24 ≤ (pcs l c).card ∧ 16 ≤ (pcs l c).countP (Cln n l)
/-- a rich parallel class and `μ > 36 n²` -/
def Gen (n : ℕ) (l : List Opt3) (c : Vec) : Prop := ∃ w : Vec, 0 ≤ w.2 ∧ w.2 < w.1 ∧ det w c = 0 ∧ Rich n l w ∧ 72 * (n : ℤ) ^ 2 < mu2 (vecs l) c

/-- the places get the pieces of the class, with ranks -/
structure Dst (n : ℕ) (l : List Opt3) (E : Fin 4 → List Vec) (c : Vec) (F : (Σ _ : Fin 4, Vec) → Multiset (Opt3 × ℕ)) : Prop where
  card : ∀ d ∈ plC E c, (F d).card = (E d.1).count d.2
  sum : ∑ d ∈ plC E c, (F d).map Prod.fst = pcs l c
  rich : c.2 < c.1 → Gen n l c → ∀ d ∈ plC E c, (Rich n l c → Rk (Cln n l) 1 False (F d)) ∧ (¬ Rich n l c → ∀ x ∈ F d, x.2 = 1)
  lonely : c.2 < c.1 → c ≠ steepC n → ¬ Gen n l c → ∀ d ∈ plC E c, (∀ z ∈ l, det (cls (optV z.1 z.2.1 z.2.2)) c = 0 → cls (optV z.1 z.2.1 z.2.2) = c) ∧ ∃ r, Rk (Cln n l) r True (F d)

open Classical in
theorem cnt_pcs (hI : IsInput n (inputM l)) {w : Vec} (h1 : w.2 < w.1) (hs : ∀ α : ℤ, (n : ℤ) = 2 * α → w.2 * (2 * α + 1) < w.1 * (2 * α - 1)) (p : Opt3 → Prop) : cnt l w p = (pcs l w).countP p := by
  unfold cnt pcs
  rw [Multiset.countP_filter, Multiset.coe_countP]
  refine List.countP_congr fun y hy => ?_
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨h3, Prod.ext h2 ?_⟩
    rcases hI.type _ (show tagOf y ∈ inputM l by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem hy) with h6 | ⟨_, h7, h6 | h6⟩
    · exact h6.1
    · exfalso; simp only [tagOf] at h6; rw [h2] at h6; omega
    · exfalso; simp only [tagOf] at h6 h7; rw [h2] at h6 h7; rw [h6] at h7; obtain ⟨m, hm⟩ := h7; simp only at hm
      have := hs m (by omega); rw [h6] at this; simp only at this
      rw [show (n : ℤ) = 2 * m by omega] at this; linarith
  · rintro ⟨h2, h3⟩; exact ⟨congrArg Prod.fst h3, h2⟩

/-- slope of a pure class -/
theorem pure_slope (hn : 50 ≤ n) (hI : IsInput n (inputM l)) {y : Opt3} (hy : y ∈ l) {c : Vec} (hc : tagOf y = (c, 0)) (hp : c.2 < c.1) :
    0 ≤ c.2 ∧ ∀ w : Vec, 0 < w.1 → det w c = 0 → w.2 < w.1 ∧ ∀ α : ℤ, (n : ℤ) = 2 * α → w.2 * (2 * α + 1) < w.1 * (2 * α - 1) := by
  obtain ⟨α, hα, h1, h2, _⟩ := steep_eq hn
  have hm : (c, (0 : ℤ)) ∈ inputM l := by rw [← hc]; unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem hy
  obtain ⟨a1, a2, a3, a4⟩ := hI.shape _ hm
  have hev : Even c.1 ∧ Even c.2 := by
    rcases hI.type _ hm with h | ⟨h, _⟩
    · exact h.2
    · simp at h
  simp only at a1 a2 a3 a4
  have hs := slope_le hα h1 h2 hev.1 hev.2 a1 hp a4
  refine ⟨a1, fun w hw hd => ?_⟩
  simp only [det] at hd
  constructor
  · have h5 : w.2 * c.1 < w.1 * c.1 := by have := mul_lt_mul_of_pos_left hp hw; linarith
    exact lt_of_mul_lt_mul_right h5 a3.le
  · intro β hβ
    obtain rfl : α = β := by omega
    have k1 : c.2 * (2 * α + 1) < c.1 * (2 * α - 1) := by
      have := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2 * α + 1 by omega)
      refine lt_of_mul_lt_mul_right (a := 2 * α) ?_ (by omega)
      nlinarith
    have k2 := mul_lt_mul_of_pos_left k1 hw
    refine lt_of_mul_lt_mul_right (a := c.1) ?_ a3.le
    linear_combination k2 - (2 * α + 1) * hd

theorem distribute (hn : 50 ≤ n) (hG : IsGood n l X) (hC : HasClean n l) (hB : IsBalanced n (inputM l) E K) (c : Vec) : ∃ F, Dst n l E c F := by
  classical
  have hI := input n l X hn hG hC
  have hcard := plC_sum hB c
  have hc8 := plC_card hI hB c
  obtain ⟨T, t1, t2, t3⟩ := triv (plC E c) (fun d => (E d.1).count d.2) _ hcard
  by_cases hp : c.2 < c.1
  swap
  · exact ⟨T, t1, t2, fun h => absurd h hp, fun h => absurd h hp⟩
  by_cases hg : Gen n l c
  · by_cases hr : Rich n l c
    · have h2 : ∀ d ∈ plC E c, 2 ≤ (E d.1).count d.2 := by
        intro d hd
        obtain ⟨m1, m2⟩ := plC_mult hI hB hp hd
        by_cases hs : c = steepC n
        · have := m1 hs; have : 50 ≤ n ^ 2 := by nlinarith
          omega
        · exact (m2 hs).2.2 (by rw [← pcs_card]; exact hr.1)
      obtain ⟨F, f1, f2, f3⟩ := Dist.rich (Cln n l) (plC E c) (fun d => (E d.1).count d.2) _ hcard h2 (by have := hr.2; omega)
      exact ⟨F, f1, f2, fun _ _ d hd => ⟨fun _ => f3 d hd, fun h => absurd hr h⟩, fun _ _ h => absurd hg h⟩
    · exact ⟨T, t1, t2, fun _ _ d _ => ⟨fun h => absurd h hr, fun _ => t3 d⟩, fun _ _ h => absurd hg h⟩
  by_cases hE : (plC E c).Nonempty ∧ c ≠ steepC n
  swap
  · exact ⟨T, t1, t2, fun _ h => absurd h hg, fun _ h3 _ d hd => absurd ⟨⟨d, hd⟩, h3⟩ hE⟩
  obtain ⟨⟨d0, hd0⟩, hst⟩ := hE
  -- a piece of the class
  obtain ⟨y, hy, hty⟩ : ∃ y ∈ l, tagOf y = (c, 0) := by
    have h1 : 0 < (pcs l c).card := by
      rw [hcard]
      have h2 : 0 < (E d0.1).count d0.2 := List.count_pos_iff.mpr (plC_frame (q := d0.1) (v := d0.2) hI hB hd0).1
      exact h2.trans_le (single_le_sum (f := fun d => (E d.1).count d.2) (fun _ _ => Nat.zero_le _) hd0)
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp h1
    obtain ⟨h2, h3⟩ := Multiset.mem_filter.mp hy
    exact ⟨y, h2, h3⟩
  obtain ⟨c0, hsl⟩ := pure_slope hn hI hy hty hp
  have hcy : cls (optV y.1 y.2.1 y.2.2) = c := congrArg Prod.fst hty
  have hcy1 : cA (optV y.1 y.2.1 y.2.2) = c.1 := congrArg Prod.fst hcy
  have hcy2 : cC (optV y.1 y.2.1 y.2.2) = c.2 := congrArg Prod.snd hcy
  have hcc := hsl c (by omega) (det_self c)
  have hsl' := hC.slope y hy (congrArg Prod.snd hty) (by rw [hcy1, hcy2]; exact hp) (by rw [hcy]; exact hst)
  rw [hcy] at hsl'
  rcases hsl' with ⟨w, w1, w2, w3, w4⟩ | ⟨a1, a2⟩
  · exfalso
    have hw : 0 ≤ w.2 ∧ 0 < w.1 := by
      have : 0 < cnt l w (fun _ => True) := by omega
      unfold cnt at this
      obtain ⟨z, hz, h⟩ := List.countP_pos_iff.mp this
      have h : cls (optV z.1 z.2.1 z.2.2) = w := by simpa using h
      have := hI.shape _ (show tagOf z ∈ inputM l by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem hz)
      simp only [tagOf] at this; rw [h] at this; exact ⟨this.1, this.2.2.1⟩
    obtain ⟨k1, k2⟩ := hsl w hw.2 w1
    rw [cnt_pcs hI k1 k2] at w2 w3
    refine hg ⟨w, hw.1, k1, w1, ⟨?_, w3⟩, ?_⟩
    · exact w2.trans (@Multiset.countP_le_card _ _ (_) _)
    · rwa [mu2_par (e := c) (e' := optV y.1 y.2.1 y.2.2) (by rw [show cA c = c.1 by rw [← hcy]; exact congrArg Prod.fst (cls_clsL _)]; omega) (by rw [hcy1]; omega)
        (by rw [← hcy, cls_clsL, det_self])]
  · rw [cnt_pcs hI hcc.1 hcc.2, cnt_pcs hI hcc.1 hcc.2] at a2
    have a2 : (pcs l c).countP (fun z => ¬ Cln n l z) + 16 ≤ (pcs l c).countP (Cln n l) := by convert a2 <;> exact Iff.rfl
    have hsplit : (pcs l c).countP (Cln n l) + (pcs l c).countP (fun z => ¬ Cln n l z) = (pcs l c).card := by
      rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, ← Multiset.card_add, Multiset.filter_add_not]
    have h1 : ∀ d ∈ plC E c, 1 ≤ (E d.1).count d.2 := fun d hd => ((plC_mult hI hB hp hd).2 hst).2.1 (by rw [← pcs_card]; omega)
    obtain ⟨F, f1, f2, f3⟩ := Dist.lonely (Cln n l) (plC E c) (fun d => (E d.1).count d.2) _ hcard h1 (by
      have k1 : ∑ d ∈ plC E c, (E d.1).count d.2 ≤ ∑ d ∈ plC E c, (2 * (((E d.1).count d.2 - 1) / 2) + 2) := sum_le_sum fun d hd => by have := h1 d hd; omega
      rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← hcard] at k1
      omega)
    exact ⟨F, f1, f2, fun _ h => absurd h hg, fun _ _ _ d hd => ⟨a1, f3 d hd⟩⟩
end

end Fences
