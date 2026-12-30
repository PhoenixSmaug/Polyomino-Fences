import Fences.Gc4

/-!
# The vectors with `a > c`: complete orbits, greedy rest, closing moves
-/

namespace Fences

/-- long classes `((n+h)/2, (n-h)/2)`, doubled -/
def LongC (n : ℕ) (z : Vec) : Prop := ∃ h : ℕ, 2 ≤ h ∧ 2 * h < n ∧ h % 2 = n % 2 ∧ z = ((n : ℤ) + h, (n : ℤ) - h)

theorem close_arith (n a : ℕ) (hn : 50 ≤ n) (ha : a = (n + 1) / 2) (p : ℤ) (hp : |p| ≤ 3 * n) :
    ∃ f u e : ℤ, p = f * (2 * a - 1) + u + e ∧ |f| ≤ 3 ∧ |u| ≤ 1 ∧ (e = 0 ∨ ∃ h : ℕ, |e| = h ∧ 2 ≤ h ∧ 2 * h < n ∧ h % 2 = n % 2) := by
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  obtain ⟨f, r, h1, h2, h3, h4⟩ : ∃ f r : ℤ, p = f * (2 * a - 1) + r ∧ |f| ≤ 3 ∧ -(a : ℤ) + 1 ≤ r ∧ r ≤ a - 1 := by
    rcases le_or_gt p (-5 * a + 2) with h | h
    · exact ⟨-3, p + 3 * (2 * a - 1), by ring, by norm_num, by omega, by omega⟩
    rcases le_or_gt p (-3 * a + 1) with h | h
    · exact ⟨-2, p + 2 * (2 * a - 1), by ring, by norm_num, by omega, by omega⟩
    rcases le_or_gt p (-a) with h | h
    · exact ⟨-1, p + (2 * a - 1), by ring, by norm_num, by omega, by omega⟩
    rcases le_or_gt p (a - 1) with h | h
    · exact ⟨0, p, by ring, by norm_num, by omega, by omega⟩
    rcases le_or_gt p (3 * a - 2) with h | h
    · exact ⟨1, p - (2 * a - 1), by ring, by norm_num, by omega, by omega⟩
    rcases le_or_gt p (5 * a - 3) with h | h
    · exact ⟨2, p - 2 * (2 * a - 1), by ring, by norm_num, by omega, by omega⟩
    · exact ⟨3, p - 3 * (2 * a - 1), by ring, by norm_num, by omega, by omega⟩
  obtain ⟨u, e, k1, k2, k3⟩ : ∃ u e : ℤ, r = u + e ∧ |u| ≤ 1 ∧ (e = 0 ∨ ∃ h : ℕ, |e| = h ∧ 2 ≤ h ∧ 2 * h < n ∧ h % 2 = n % 2) := by
    have E : ∀ e : ℤ, 2 ≤ |e| → 2 * |e| < n → (e - n) % 2 = 0 → ∃ h : ℕ, |e| = h ∧ 2 ≤ h ∧ 2 * h < n ∧ h % 2 = n % 2 := by
      intro e h1 h2 h3
      refine ⟨e.natAbs, (Int.natCast_natAbs e).symm, ?_⟩
      rcases abs_cases e with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] at h1 h2 <;> omega
    by_cases s : |r| ≤ 1
    · exact ⟨r, 0, by ring, s, .inl rfl⟩
    rw [abs_le] at s
    by_cases hr : (r - n) % 2 = 0
    · refine ⟨0, r, by ring, by norm_num, .inr (E r ?_ ?_ hr)⟩ <;> rcases abs_cases r with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] <;> omega
    · -- |r| = 2: one step outwards to 3, otherwise one step inwards
      by_cases h2' : r = 2
      · exact ⟨-1, 3, by omega, by norm_num, .inr (E 3 (by norm_num) (by norm_num; omega) (by omega))⟩
      by_cases h3' : r = -2
      · exact ⟨1, -3, by omega, by norm_num, .inr (E (-3) (by norm_num) (by norm_num; omega) (by omega))⟩
      by_cases h0 : 0 < r
      · refine ⟨1, r - 1, by ring, by norm_num, .inr (E _ ?_ ?_ (by omega))⟩ <;> rw [abs_of_pos (by omega)] <;> omega
      · refine ⟨-1, r + 1, by ring, by norm_num, .inr (E _ ?_ ?_ (by omega))⟩ <;> rw [abs_of_neg (by omega)] <;> omega
  exact ⟨f, u, e, by rw [h1, k1]; ring, h2, k2, k3⟩

theorem steepC_cl (n : ℕ) (hn : 50 ≤ n) : Cl (steepC n) ∧ (steepC n).1 - (steepC n).2 = 2 ∧ (n : ℤ) ≤ (steepC n).1 ∧ (steepC n).1 ≤ n + 1 ∧ (steepC n).2 ≤ n - 1 := by
  simp only [Cl, steepC]; omega

/-- `|f|` equal exchanges -/
theorem rep_mv {z : Vec} {g : ℤ} (b : Bool) (h : ∀ p : Bool, ∃ s d, Mv z s d ∧ d - s = ((if p then 1 else -1) * g) • dirV b) (f : ℤ) :
    ∃ S : List (Vec × Vec × Vec), (S.length : ℤ) = |f| ∧ (∀ x ∈ S, x.1 = z ∧ Mv x.1 x.2.1 x.2.2) ∧ (S.map fun x => x.2.2 - x.2.1).sum = (f * g) • dirV b := by
  obtain ⟨s, d, h1, h2⟩ := h (decide (0 ≤ f))
  refine ⟨List.replicate f.natAbs (z, s, d), by simp, fun x hx => ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hx]; exact ⟨rfl, h1⟩
  · rw [List.map_replicate, List.sum_replicate, h2, ← natCast_zsmul, smul_smul]
    congr 1
    rcases le_or_gt 0 f with q | q
    · simp only [q, decide_true, ite_true, Int.natCast_natAbs, abs_of_nonneg q]; ring
    · simp only [not_le.mpr q, decide_false, Int.natCast_natAbs, abs_of_neg q]; simp

/-- closing moves in one diagonal direction -/
theorem moves (n : ℕ) (hn : 50 ≤ n) (b : Bool) (p : ℤ) (hp : |p| ≤ 3 * n) :
    ∃ S L : List (Vec × Vec × Vec), S.length ≤ 4 ∧ (∀ x ∈ S, x.1 = steepC n ∧ Mv x.1 x.2.1 x.2.2) ∧
      (L = [] ∨ ∃ z s d, L = [(z, s, d)] ∧ Mv z s d ∧ LongC n z ∧ s.2 * (dirV b).2 < 0) ∧
      (S.map fun x => x.2.2 - x.2.1).sum + (L.map fun x => x.2.2 - x.2.1).sum = (2 * p) • dirV b := by
  obtain ⟨f, u, e, h1, h2, h3, h4⟩ := close_arith n _ hn rfl p hp
  obtain ⟨c1, c2, _⟩ := steepC_cl n hn
  obtain ⟨S1, a1, a2, a3⟩ := rep_mv (z := steepC n) b (big_mv c1 b) f
  obtain ⟨S2, b1, b2, b3⟩ := rep_mv (z := steepC n) (g := (steepC n).1 - (steepC n).2) b
    (fun p => by obtain ⟨s, d, h, h', _⟩ := small_mv c1 b p; exact ⟨s, d, h, h'⟩) u
  have es : (steepC n).1 + (steepC n).2 = 2 * (2 * ((n + 1) / 2 : ℕ) - 1) := by simp only [steepC]; omega
  obtain ⟨L, l1, l2⟩ : ∃ L : List (Vec × Vec × Vec), (L = [] ∨ ∃ z s d, L = [(z, s, d)] ∧ Mv z s d ∧ LongC n z ∧ s.2 * (dirV b).2 < 0) ∧
      (L.map fun x => x.2.2 - x.2.1).sum = (2 * e) • dirV b := by
    rcases h4 with rfl | ⟨h, k1, k2, k3, k4⟩
    · exact ⟨[], .inl rfl, by simp⟩
    · have hz : Cl ((n : ℤ) + h, (n : ℤ) - h) := by simp only [Cl]; omega
      obtain ⟨s, d, m1, m2, _, m4⟩ := small_mv hz b (decide (0 ≤ e))
      refine ⟨[(_, s, d)], .inr ⟨_, s, d, rfl, m1, ⟨h, k2, k3, k4, rfl⟩, m4 (by simp only; omega)⟩, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, m2]
      congr 1
      rcases le_or_gt 0 e with q | q
      · rw [abs_of_nonneg q] at k1; simp only [q, decide_true, ite_true]; linarith
      · rw [abs_of_neg q] at k1; simp only [not_le.mpr q, decide_false]; simp; linarith
  refine ⟨S1 ++ S2, L, ?_, ?_, l1, ?_⟩
  · rw [List.length_append]; omega
  · intro x hx; rcases List.mem_append.mp hx with h | h
    · exact a2 x h
    · exact b2 x h
  · rw [List.map_append, List.sum_append, a3, b3, l2, ← add_smul, ← add_smul, es, c2, h1]; congr 1; ring

/-! ### Lists of orbits -/

theorem Bd_nil (N τ : ℕ) : GcBd N τ [] 0 0 := ⟨by simp [Xs], by simp [Ys]⟩

theorem orbs_facts (Q : List Vec) (h : ∀ z ∈ Q, Cl z) : (∀ N τ, GcBd N τ (Q.flatMap orb) 0 0) ∧ (Q.flatMap orb).sum = 0 ∧ Wsum (Q.flatMap orb) = 0 ∧
    (((Q.flatMap orb : List Vec) : Multiset Vec).map cls = 8 • (Q : Multiset Vec)) := by
  induction Q with
  | nil => exact ⟨fun N τ => Bd_nil N τ, rfl, rfl, rfl⟩
  | cons z Q ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h.2
      rw [List.flatMap_cons]
      refine ⟨fun N τ => by simpa using (Bd_orb h.1 N τ).append (h1 N τ), by rw [List.sum_append, sum_orb, h2, add_zero], by rw [Wsum_append, Wsum_orb h.1, h3, add_zero], ?_⟩
      rw [← Multiset.coe_add, Multiset.map_add, h4, ← Multiset.cons_coe, ← Multiset.singleton_add, smul_add, Multiset.map_coe, orb_cls h.1, Multiset.nsmul_singleton, Multiset.coe_replicate]

theorem orbs_count (Q : List Vec) (v : Vec) (w : ℕ) (hw : w ≤ (orb (cls v)).count v) : w * Q.count (cls v) ≤ (Q.flatMap orb).count v := by
  induction Q with
  | nil => simp
  | cons z Q ih =>
      rw [List.flatMap_cons, List.count_append, List.count_cons]
      by_cases e : z = cls v
      · subst e; simp only [beq_self_eq_true, ite_true, mul_add, mul_one]; omega
      · have : (z == cls v) = false := by simpa using e
        simp only [this]; simp; omega

def mods (ms : List (Vec × Vec × Vec)) : List Vec := ms.flatMap fun x => modo x.1 x.2.1 x.2.2

theorem mods_facts (ms : List (Vec × Vec × Vec)) (h : ∀ x ∈ ms, Mv x.1 x.2.1 x.2.2) :
    (mods ms).sum = (ms.map fun x => x.2.2 - x.2.1).sum ∧ Wsum (mods ms) = 0 ∧ (((mods ms : List Vec) : Multiset Vec).map cls = 8 • ((ms.map Prod.fst : List Vec) : Multiset Vec)) := by
  induction ms with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons z Q ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨h2, h3, h4⟩ := ih h.2
      unfold mods at *
      rw [List.flatMap_cons]
      refine ⟨by rw [List.sum_append, modo_sum h.1, h2, List.map_cons, List.sum_cons], by rw [Wsum_append, modo_Wsum h.1, h3, add_zero], ?_⟩
      rw [← Multiset.coe_add, Multiset.map_add, h4, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, smul_add, Multiset.map_coe,
        Multiset.coe_eq_coe.mpr (modo_cls h.1), Multiset.nsmul_singleton, Multiset.coe_replicate]

theorem mods_Bd (ms : List (Vec × Vec × Vec)) (N τ t : ℕ) (r h : ℤ) (hr : 0 ≤ r) (hh : 0 ≤ h) (ht : ms.length ≤ t)
    (hm : ∀ x ∈ ms, GcBd N τ (modo x.1 x.2.1 x.2.2) r h) : GcBd N τ (mods ms) (t * r) (t * h) := by
  have : GcBd N τ (mods ms) (ms.length * r) (ms.length * h) := by
    clear ht
    induction ms with
    | nil => simpa [mods] using Bd_nil N τ
    | cons z Q ih =>
        rw [List.forall_mem_cons] at hm
        refine GcBd.mono (hm.1.append (ih hm.2)) (le_of_eq ?_) (le_of_eq ?_) <;> · rw [List.length_cons]; push_cast; ring
  have q : (ms.length : ℤ) ≤ t := by exact_mod_cast ht
  exact this.mono (mul_le_mul_of_nonneg_right q hr) (mul_le_mul_of_nonneg_right q hh)

theorem mods_Q (ms : List (Vec × Vec × Vec)) (N τ t : ℕ) (r h : ℚ) (hr : 0 ≤ r) (hh : 0 ≤ h) (ht : ms.length ≤ t)
    (hm : ∀ x ∈ ms, GcQ N τ (modo x.1 x.2.1 x.2.2) r h) : GcQ N τ (mods ms) (t * r) (t * h) := by
  have : GcQ N τ (mods ms) (ms.length * r) (ms.length * h) := by
    clear ht
    induction ms with
    | nil => simpa [mods] using (Bd_nil N τ).toQ0
    | cons z Q ih =>
        rw [List.forall_mem_cons] at hm
        refine GcQ.mono (hm.1.append (ih hm.2)) (le_of_eq ?_) (le_of_eq ?_) <;> · rw [List.length_cons]; push_cast; ring
  have q : (ms.length : ℚ) ≤ t := by exact_mod_cast ht
  exact this.mono (mul_le_mul_of_nonneg_right q hr) (mul_le_mul_of_nonneg_right q hh)

/-! ### Division of the multiplicities by 8 -/

theorem div8 (E : Multiset Vec) : ∃ Q R : Multiset Vec, E = 8 • Q + R ∧ ∀ z, Q.count z = E.count z / 8 := by
  classical
  refine ⟨∑ z ∈ E.toFinset, (E.count z / 8) • {z}, ∑ z ∈ E.toFinset, (E.count z % 8) • {z}, ?_, ?_⟩
  · ext z
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_sum', Multiset.count_singleton, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Multiset.mem_toFinset]
    by_cases h : z ∈ E
    · simp only [h, ite_true]; omega
    · simp [h]
  · intro z
    simp only [Multiset.count_nsmul, Multiset.count_sum', Multiset.count_singleton, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Multiset.mem_toFinset]
    by_cases h : z ∈ E
    · simp [h]
    · simp [h]

theorem exists_sorted {α : Type} (key : α → ℚ) (l : List α) : ∃ l' : List α, l'.Perm l ∧ l'.Pairwise fun a b => key a ≤ key b := by
  induction l with
  | nil => exact ⟨[], .refl _, .nil⟩
  | cons a l ih =>
      obtain ⟨l', p, s⟩ := ih
      refine ⟨(l'.filter fun b => key b ≤ key a) ++ a :: l'.filter fun b => ¬ key b ≤ key a, ?_, ?_⟩
      · refine List.perm_middle.trans (List.Perm.cons a (.trans ?_ p))
        have := List.filter_append_perm (fun b => decide (key b ≤ key a)) l'
        simpa only [decide_not] using this
      · rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨s.filter _, ⟨fun b hb => ?_, s.filter _⟩, fun b hb c hc => ?_⟩
        · simp at hb; exact hb.2.le
        · simp at hb hc
          rcases hc with rfl | ⟨_, hc⟩
          · exact hb.2
          · exact hb.2.trans hc.le

/-- coordinates against the class, modulo 4 -/
theorem cls_mod4 {v : Vec} (h1 : Even (cls v).1) (h2 : Even (cls v).2) : 4 ∣ (v.1 + v.2) - ((cls v).1 + (cls v).2) ∧ 2 ∣ v.2 := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨c, hc⟩ := h2
  simp only [cls] at ha hc ⊢
  have hb := cB_abs v
  rw [hc] at hb ⊢; rw [ha]
  have hb' : cB v = c + c ∨ cB v = -(c + c) := by rcases abs_cases (cB v) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rcases arc_cases v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;>
  · have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    simp only [ha] at e1 e2
    rcases hb' with h | h <;> omega

theorem sum_mod4 (l : List Vec) (h : ∀ v ∈ l, Even (cls v).1 ∧ Even (cls v).2) :
    4 ∣ (l.sum.1 + l.sum.2) - ((l.map cls).map fun z => z.1 + z.2).sum ∧ 2 ∣ l.sum.2 := by
  induction l with
  | nil => simp
  | cons v l ih =>
      rw [List.forall_mem_cons] at h
      have a := cls_mod4 h.1.1 h.1.2; have b := ih h.2
      simp only [List.sum_cons, List.map_cons, Prod.fst_add, Prod.snd_add]; omega

end Fences
