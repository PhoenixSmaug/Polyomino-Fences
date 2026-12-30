import Fences.GrC

/-!
# Cutting off the second contacts

`s i`: first contact of the facing part of `P i` with the next piece; `t (i+1)`: the same edge, seen from the next piece.
* `Cut.last`: after `t`, a piece has no contact with the previous piece.
* `Cut.cross`: `t i < s i` (the two loops at one piece do not cross; this replaces a planarity argument).
-/

namespace Fences
open Finset

theorem adj4_rl (d : Dart) : Adj4 (rc d) (lc d) := by
  rw [lc_dest, rc_dest]; have := adj4_quad (dest d) (d.2 + 1); rw [fin_a] at this; exact adj4_symm this

variable {n N : ℕ} {P : ℕ → Finset Cell} {a : ℕ → Dart} {k : ℕ → ℕ}

theorem IsRing.start_succ (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : (It (P i) (a i) (k i + 1)).1 = (a ((i + 1) % N)).1 := by
  rw [It_start, ← h.link i hi]; rfl

theorem sum_cyc (N : ℕ) (g : ℕ → ℤ) : ∑ i ∈ range N, (g ((i + 1) % N) - g i) = 0 := by
  rw [Finset.sum_sub_distrib]
  cases N with
  | zero => simp
  | succ M =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => g i), Nat.mod_self, sub_eq_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi; rw [Nat.mod_eq_of_lt (by omega)]

/-- all facing parts with the attachment edges -/
theorem IsRing.closed_all (h : IsRing n N P a k) : Closed (Ch N P a (fun _ => 0) (fun i => k i + 1)).val := by
  refine h.closed_Ch (fun _ _ => le_rfl) (fun _ _ => Nat.zero_le _) fun f => ?_
  rw [← sum_cyc N fun i => f (a i).1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h.start_succ (mem_range.mp hi)]; rfl

theorem sym_of_const {C : Finset Dart} (hc : Closed C.val) {d : Dart} (h : Wn C.val (lc d) = Wn C.val (rc d)) : d ∈ C ↔ rev d ∈ C := by
  have := Wn_jump hc d
  rw [count_ite C.nodup, count_ite C.nodup, h, sub_self] at this
  simp only [Finset.mem_val] at this
  by_cases h1 : d ∈ C <;> by_cases h2 : rev d ∈ C <;> simp [h1, h2] at this ⊢

theorem IsRing.sym_all (h : IsRing n N P a k) {i j m : ℕ} (hi : i < N) (hm : m < N) (hj : j ≤ k i) (hl : lc (It (P i) (a i) j) ∈ P m) :
    ∃ r ≤ k m, It (P m) (a m) r = rev (It (P i) (a i) j) := by
  have hc := h.closed_all
  obtain ⟨u, hu⟩ := h.const_Ch hc fun i hi => by
    rw [h.mem_Ch (fun _ _ => le_rfl) hi le_rfl, show a ((i + 1) % N) = It (P ((i + 1) % N)) (a ((i + 1) % N)) 0 from rfl,
      h.mem_Ch (fun _ _ => le_rfl) (h.lt i) (Nat.zero_le _)]; omega
  have h1 := (sym_of_const hc (d := It (P i) (a i) j) (by rw [hu m hm _ hl, hu i hi _ (h.bd hi j).1])).mp
    ((h.mem_Ch (fun _ _ => le_rfl) hi hj).mpr (by omega))
  obtain ⟨m', hm', r, _, h2, h3⟩ := Fences.mem_Ch.mp h1
  have h4 := (h.bd hm' r).1; rw [h3, rc_rev] at h4
  obtain rfl := h.eq_of hm' hm h4 hl
  exact ⟨r, by omega, h3⟩

structure Cut (N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k s t : ℕ → ℕ) : Prop where
  s1 : ∀ i < N, 1 ≤ s i
  sk : ∀ i < N, s i ≤ k i
  tk : ∀ i < N, t i < k i
  link : ∀ i < N, rev (It (P i) (a i) (s i)) = It (P ((i + 1) % N)) (a ((i + 1) % N)) (t ((i + 1) % N))
  first : ∀ i < N, ∀ j, 1 ≤ j → j < s i → lc (It (P i) (a i) j) ∉ P ((i + 1) % N)

theorem IsRing.exists_cut (h : IsRing n N P a k) : ∃ s t, Cut N P a k s t := by
  classical
  have key : ∀ i, ∃ s r, i < N → 1 ≤ s ∧ s ≤ k i ∧ r < k ((i + 1) % N) ∧
      rev (It (P i) (a i) s) = It (P ((i + 1) % N)) (a ((i + 1) % N)) r ∧ ∀ j, 1 ≤ j → j < s → lc (It (P i) (a i) j) ∉ P ((i + 1) % N) := by
    intro i
    by_cases hi : i < N
    · have hex : ∃ j, 1 ≤ j ∧ lc (It (P i) (a i) j) ∈ P ((i + 1) % N) := ⟨k i, (h.opt i hi).1.pos, h.lc_out hi⟩
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      have h3 : Nat.find hex ≤ k i := Nat.find_min' hex ⟨(h.opt i hi).1.pos, h.lc_out hi⟩
      obtain ⟨r, hr, e⟩ := h.sym_all hi (h.lt i) h3 h2
      refine ⟨Nat.find hex, r, fun _ => ⟨h1, h3, lt_of_le_of_ne hr ?_, e.symm, fun j hj hj' h' => Nat.find_min hex hj' ⟨hj, h'⟩⟩⟩
      rintro rfl
      have h4 := h.lc_out (h.lt i)
      rw [e, lc_rev] at h4
      exact h.ne2 hi (h.eq_of hi (h.lt _) (h.bd hi _).1 h4)
    · exact ⟨0, 0, fun h' => absurd h' hi⟩
  choose s r hsr using key
  have hN := h.four
  refine ⟨s, fun j => r ((j + N - 1) % N), ?_⟩
  have hp : ∀ i < N, ((i + 1) % N + N - 1) % N = i := by
    intro i hi
    rcases succ_cases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · rw [show i + 1 + N - 1 = i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨fun i hi => (hsr i hi).1, fun i hi => (hsr i hi).2.1, ?_, ?_, fun i hi => (hsr i hi).2.2.2.2⟩
  · intro i hi
    obtain ⟨m, hm, rfl⟩ := h.pred hi
    simp only [hp m hm]; exact (hsr m hm).2.2.1
  · intro i hi
    simp only [hp i hi]; exact (hsr i hi).2.2.2.1

/-- the loop at the junction `i` -/
def loL (s : ℕ → ℕ) (i j : ℕ) : ℕ := if j = i then s j else 0
def hiL (N : ℕ) (k t : ℕ → ℕ) (i j : ℕ) : ℕ := if j = i then k j + 1 else if j = (i + 1) % N then t j + 1 else 0
def Lp (N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k s t : ℕ → ℕ) (i : ℕ) : Finset Dart := Ch N P a (loL s i) (hiL N k t i)

variable {s t : ℕ → ℕ}

theorem Cut.hiL_le (c : Cut N P a k s t) (i : ℕ) : ∀ j < N, hiL N k t i j ≤ k j + 1 := by
  intro j hj; have := c.tk j hj; unfold hiL; split_ifs <;> omega

theorem Cut.closed_Lp (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : Closed (Lp N P a k s t i).val := by
  refine h.closed_Ch (c.hiL_le i) ?_ fun f => ?_
  · intro j hj; have := c.sk j hj; unfold loL hiL; split_ifs <;> omega
  · have hne := h.ne hi
    rw [Finset.sum_eq_add_of_mem i ((i + 1) % N) (mem_range.mpr hi) (mem_range.mpr (h.lt i)) hne]
    · have e1 : dest (It (P ((i + 1) % N)) (a ((i + 1) % N)) (t ((i + 1) % N))) = (It (P i) (a i) (s i)).1 := by
        rw [← c.link i hi, dest_rev]
      simp only [loL, hiL, hne.symm, ite_true, ite_false]
      rw [h.start_succ hi, It_start, e1, It_zero]; ring
    · rintro j _ ⟨h1, h2⟩
      simp [loL, hiL, h1, h2]

theorem Cut.mem_Lp (c : Cut N P a k s t) (h : IsRing n N P a k) {i m j : ℕ} (hm : m < N) (hj : j ≤ k m) :
    It (P m) (a m) j ∈ Lp N P a k s t i ↔ (m = i ∧ s i ≤ j) ∨ (m ≠ i ∧ m = (i + 1) % N ∧ j ≤ t m) := by
  unfold Lp
  rw [h.mem_Ch (c.hiL_le i) hm hj]
  unfold loL hiL
  by_cases h1 : m = i
  · subst h1; simp; omega
  · by_cases h2 : m = (i + 1) % N
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2]
      constructor
      · intro hh; exact .inr ⟨h1, h2, by omega⟩
      · rintro (hh | hh)
        · exact absurd hh.1 h1
        · omega
    · simp [h1, h2]

theorem Cut.const_Lp (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) :
    ∃ u, ∀ m < N, ∀ p ∈ P m, Wn (Lp N P a k s t i).val p = u := by
  refine h.const_Ch (c.closed_Lp h hi) fun m hm => ?_
  show _ ∈ Lp N P a k s t i ↔ It (P ((m + 1) % N)) (a ((m + 1) % N)) 0 ∈ Lp N P a k s t i
  rw [c.mem_Lp h hm le_rfl, c.mem_Lp h (h.lt m) (Nat.zero_le _)]
  have h1 := c.sk m hm; have h2 := c.tk m hm; have h3 := c.s1 i hi
  by_cases e : m = i
  · subst e; have := h.ne hm; simp [h1, this.symm]
  · have : (m + 1) % N ≠ (i + 1) % N := fun e' => e (h.inj hm hi e')
    simp only [e, this, false_and, and_false, or_false, false_or]
    omega

theorem Cut.last (c : Cut N P a k s t) (h : IsRing n N P a k) {i j : ℕ} (hi : i < N) (h1 : t ((i + 1) % N) < j) (h2 : j ≤ k ((i + 1) % N)) :
    lc (It (P ((i + 1) % N)) (a ((i + 1) % N)) j) ∉ P i := by
  intro hl
  obtain ⟨r, hr, e⟩ := h.sym_all (h.lt i) hi h2 hl
  have hlr : lc (It (P i) (a i) r) ∈ P ((i + 1) % N) := by rw [e, lc_rev]; exact (h.bd (h.lt i) j).1
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm, e'⟩ := h.pred hi
    have h3 := h.lc_in hm; rw [e'] at h3
    have h4 := h.eq_of hm (h.lt i) h3 hlr
    exact h.ne2 hi (by rw [← h4, e'])
  have hrs : s i ≤ r := by by_contra hcon; exact c.first i hi r (by omega) (by omega) hlr
  obtain ⟨u, hu⟩ := c.const_Lp h hi
  have := (sym_of_const (c.closed_Lp h hi) (d := It (P ((i + 1) % N)) (a ((i + 1) % N)) j)
    (by rw [hu i hi _ hl, hu _ (h.lt i) _ (h.bd (h.lt i) j).1])).mpr (by rw [← e]; exact (c.mem_Lp h hi hr).mpr (.inl ⟨rfl, hrs⟩))
  rcases (c.mem_Lp h (h.lt i) h2).mp this with h3 | h3
  · exact h.ne hi h3.1.symm
  · omega

/-- **The loops at the two ends of a piece do not cross.** -/
theorem Cut.cross (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : t i < s i := by
  by_contra hcon
  obtain ⟨m, hm, rfl⟩ := h.pred hi
  obtain ⟨u, hu⟩ := c.const_Lp h hm
  have ht := c.tk _ hi
  have h1 : lc (It (P ((m + 1) % N)) (a ((m + 1) % N)) (s ((m + 1) % N))) ∈ P (((m + 1) % N + 1) % N) := by
    rw [← rc_rev, c.link _ hi]; exact (h.bd (h.lt _) _).1
  have := (sym_of_const (c.closed_Lp h hm) (d := It (P ((m + 1) % N)) (a ((m + 1) % N)) (s ((m + 1) % N)))
    (by rw [hu _ (h.lt _) _ h1, hu _ hi _ (h.bd hi _).1])).mp
    ((c.mem_Lp h hi (c.sk _ hi)).mpr (.inr ⟨(h.ne hm).symm, rfl, by omega⟩))
  rw [c.link _ hi, c.mem_Lp h (h.lt _) (c.tk _ (h.lt _)).le] at this
  rcases this with h3 | h3
  · exact h.ne2 hm h3.1.symm
  · exact h.ne hi h3.2.1.symm

/-- the darts between the two loops have a free cell on the left -/
theorem Cut.free (c : Cut N P a k s t) (h : IsRing n N P a k)
    (hadj : ∀ i < N, ∀ j < N, i ≠ j → j ≠ (i + 1) % N → i ≠ (j + 1) % N → ∀ c ∈ P i, ∀ d ∈ P j, ¬ Adj4 c d)
    {i j m : ℕ} (hi : i < N) (hm : m < N) (h1 : t i < j) (h2 : j < s i) : lc (It (P i) (a i) j) ∉ P m := by
  intro hl
  by_cases e1 : i = m
  · subst e1; exact (h.bd hi j).2 hl
  by_cases e2 : m = (i + 1) % N
  · subst e2; exact c.first i hi j (by omega) h2 hl
  by_cases e3 : i = (m + 1) % N
  · subst e3; exact c.last h hm h1 (h2.le.trans (c.sk _ hi)) hl
  exact hadj i hi m hm e1 e2 e3 _ (h.bd hi j).1 _ hl (adj4_rl _)

end Fences
