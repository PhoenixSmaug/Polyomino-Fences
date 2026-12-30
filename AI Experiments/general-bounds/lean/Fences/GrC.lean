import Fences.GrB
import Fences.General

/-!
# Chains made of boundary parts of the pieces of a ring

`Ch lo hi`: the darts `It (P i) (a i) j`, `lo i ≤ j < hi i`, of all pieces `i < N`.
-/

namespace Fences
open Finset

theorem succ_cases {N i : ℕ} (h : i < N) : (i + 1 < N ∧ (i + 1) % N = i + 1) ∨ (i + 1 = N ∧ (i + 1) % N = 0) := by
  rcases Nat.lt_or_ge (i + 1) N with h1 | h1
  · exact .inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · have : i + 1 = N := by omega
    exact .inr ⟨this, by rw [this, Nat.mod_self]⟩

theorem It_inj_gr {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt P a k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (e : It P a i = It P a j) : i = j := by
  have key : ∀ x y, x < y → y ≤ k → It P a x ≠ It P a y := by
    intro x y h1 h2 e
    refine h.ne (y - x) (by omega) (by omega) (It_cancel h.bd _ x ?_)
    rw [show y - x + x = y by omega]; exact e.symm
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd e (key i j hl hj)
  · exact hl
  · exact absurd e.symm (key j i hl hi)
where
  It_cancel {P : Finset Cell} {a : Dart} (h : Bd P a) (i j : ℕ) (e : It P a (i + j) = It P a j) : It P a i = a := by
    induction j with
    | zero => exact e
    | succ j ih =>
        rw [← Nat.add_assoc, It_succ, It_succ] at e
        exact ih (nxt_inj (h.It _) (h.It _) e)

/-- the crossing number of a chain is constant on a connected set without darts of the chain inside -/
theorem Wn_const {M : Multiset Dart} (h : Closed M) {Q : Finset Cell} (hQ : Connected Adj4 Q) (hM : ∀ d ∈ M, rc d ∈ Q → lc d ∉ Q) :
    ∀ p ∈ Q, ∀ q ∈ Q, Wn M p = Wn M q := by
  intro p hp q hq
  have := hQ.2 p hp q hq
  clear hq
  induction this with
  | refl => rfl
  | tail _ hs ih =>
      rw [ih]
      obtain ⟨h1, h2, h3⟩ := hs
      obtain ⟨e, rfl, rfl⟩ := exists_dart h3
      have := Wn_jump h e
      rw [Multiset.count_eq_zero_of_notMem (fun h' => hM _ h' h2 h1),
        Multiset.count_eq_zero_of_notMem (fun h' => hM _ h' (by rw [rc_rev]; exact h1) (by rw [lc_rev]; exact h2))] at this
      push_cast at this; omega

section
variable (N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart)

def Ch (lo hi : ℕ → ℕ) : Finset Dart := (range N).biUnion fun i => (Ico (lo i) (hi i)).image (It (P i) (a i))

variable {N P a}
theorem mem_Ch {lo hi : ℕ → ℕ} {d : Dart} : d ∈ Ch N P a lo hi ↔ ∃ i < N, ∃ j, lo i ≤ j ∧ j < hi i ∧ It (P i) (a i) j = d := by
  simp only [Ch, mem_biUnion, mem_range, mem_image, mem_Ico, and_assoc]
end

variable {n N : ℕ} {P : ℕ → Finset Cell} {a : ℕ → Dart} {k : ℕ → ℕ}

theorem IsRing.lt (h : IsRing n N P a k) (i : ℕ) : (i + 1) % N < N := Nat.mod_lt _ (by have := h.four; omega)
theorem IsRing.bd (h : IsRing n N P a k) {i : ℕ} (hi : i < N) (j : ℕ) : Bd (P i) (It (P i) (a i) j) := (h.opt i hi).1.bd.It j
theorem IsRing.ne (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : i ≠ (i + 1) % N := by
  have := h.four; rcases succ_cases hi with h | h <;> omega
theorem IsRing.ne2 (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : i ≠ ((i + 1) % N + 1) % N := by
  have := h.four; rcases succ_cases hi with h1 | h1 <;> rcases succ_cases (h.lt i) with h2 | h2 <;> omega
theorem IsRing.inj (h : IsRing n N P a k) {i j : ℕ} (hi : i < N) (hj : j < N) (e : (i + 1) % N = (j + 1) % N) : i = j := by
  have := h.four; rcases succ_cases hi with h1 | h1 <;> rcases succ_cases hj with h2 | h2 <;> omega
theorem IsRing.pred (_h : IsRing n N P a k) {i : ℕ} (hi : i < N) : ∃ m < N, (m + 1) % N = i := by
  by_cases h0 : i = 0
  · exact ⟨N - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h0]⟩
  · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]⟩
theorem IsRing.eq_of (h : IsRing n N P a k) {i j : ℕ} (hi : i < N) (hj : j < N) {c : Cell} (h1 : c ∈ P i) (h2 : c ∈ P j) : i = j := by
  by_contra hne; exact Finset.disjoint_left.mp (h.disjoint i hi j hj hne) h1 h2
/-- the outgoing edge touches the next piece -/
theorem IsRing.lc_out (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : lc (It (P i) (a i) (k i)) ∈ P ((i + 1) % N) := by
  rw [← rc_rev, h.link i hi]; exact (h.opt _ (h.lt i)).1.bd.1
theorem IsRing.lc_in (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : lc (a ((i + 1) % N)) ∈ P i := by
  rw [← h.link i hi, lc_rev]; exact (h.bd hi _).1

theorem IsRing.sum_Ch (h : IsRing n N P a k) {lo hi : ℕ → ℕ} (hk : ∀ i < N, hi i ≤ k i + 1) (g : Dart → ℤ) :
    ((Ch N P a lo hi).val.map g).sum = ∑ i ∈ range N, ∑ j ∈ Ico (lo i) (hi i), g (It (P i) (a i) j) := by
  classical
  show ∑ d ∈ Ch N P a lo hi, g d = _
  unfold Ch
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i hi' => ?_
    rw [mem_range] at hi'
    rw [Finset.sum_image]
    intro x hx y hy e
    simp only [coe_Ico, Set.mem_Ico] at hx hy
    have := hk i hi'
    exact It_inj_gr (h.opt i hi').1 (by omega) (by omega) e
  · intro i hi' j hj hij
    simp only [coe_range, Set.mem_Iio] at hi' hj
    rw [Function.onFun, Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨x, _, rfl⟩ := mem_image.mp h1
    obtain ⟨y, _, e⟩ := mem_image.mp h2
    have hr := (h.bd hj y).1; rw [e] at hr
    exact hij (h.eq_of hi' hj (h.bd hi' x).1 hr)

theorem tele (Q : Finset Cell) (b : Dart) (f : Cell → ℤ) {x y : ℕ} (hxy : x ≤ y) :
    ∑ j ∈ Ico x y, (f (dest (It Q b j)) - f (It Q b j).1) = f (It Q b y).1 - f (It Q b x).1 := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hy ih => rw [Finset.sum_Ico_succ_top hy, ih, It_start]; ring

theorem IsRing.closed_Ch (h : IsRing n N P a k) {lo hi : ℕ → ℕ} (hk : ∀ i < N, hi i ≤ k i + 1) (hl : ∀ i < N, lo i ≤ hi i)
    (hs : ∀ f : Cell → ℤ, ∑ i ∈ range N, (f (It (P i) (a i) (hi i)).1 - f (It (P i) (a i) (lo i)).1) = 0) : Closed (Ch N P a lo hi).val := by
  intro f
  rw [h.sum_Ch hk fun d => f (dest d) - f d.1, ← hs f]
  exact Finset.sum_congr rfl fun i hi' => tele _ _ f (hl i (mem_range.mp hi'))

theorem IsRing.mem_Ch (h : IsRing n N P a k) {lo hi : ℕ → ℕ} (hk : ∀ i < N, hi i ≤ k i + 1) {i j : ℕ} (hi' : i < N) (hj : j ≤ k i) :
    It (P i) (a i) j ∈ Ch N P a lo hi ↔ lo i ≤ j ∧ j < hi i := by
  rw [Fences.mem_Ch]
  constructor
  · rintro ⟨m, hm, x, h1, h2, e⟩
    have hr := (h.bd hm x).1; rw [e] at hr
    obtain rfl := h.eq_of hm hi' hr (h.bd hi' j).1
    have := hk m hm
    rw [← It_inj_gr (h.opt m hm).1 (by omega) hj e]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨i, hi', j, h1, h2, rfl⟩

/-- a chain that contains each attachment edge in both directions or not at all has a constant crossing number on the ring -/
theorem IsRing.const_Ch (h : IsRing n N P a k) {lo hi : ℕ → ℕ} (hc : Closed (Ch N P a lo hi).val)
    (hb : ∀ i < N, It (P i) (a i) (k i) ∈ Ch N P a lo hi ↔ a ((i + 1) % N) ∈ Ch N P a lo hi) :
    ∃ u, ∀ i < N, ∀ p ∈ P i, Wn (Ch N P a lo hi).val p = u := by
  have h0 : 0 < N := by have := h.four; omega
  have one : ∀ i < N, ∀ p ∈ P i, ∀ q ∈ P i, Wn (Ch N P a lo hi).val p = Wn (Ch N P a lo hi).val q := by
    intro i hi'
    refine Wn_const hc (h.piece i hi').2 fun d hd hr => ?_
    obtain ⟨m, hm, x, _, _, rfl⟩ := Fences.mem_Ch.mp (Finset.mem_val.mp hd)
    obtain rfl := h.eq_of hm hi' (h.bd hm x).1 hr
    exact (h.bd hm x).2
  obtain ⟨p0, hp0⟩ := (h.piece 0 h0).2.1
  refine ⟨Wn (Ch N P a lo hi).val p0, fun i => ?_⟩
  induction i with
  | zero => exact fun hi' p hp => one 0 hi' p hp p0 hp0
  | succ i ih =>
    intro hi' p hp
    have hi2 : i < N := by omega
    have e : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt hi'
    have h1 := h.lc_out hi2
    have := Wn_jump hc (It (P i) (a i) (k i))
    rw [h.link i hi2, count_ite (Finset.nodup _), count_ite (Finset.nodup _)] at this
    simp only [Finset.mem_val, hb i hi2, sub_self] at this
    rw [e] at h1
    rw [one _ hi' p hp _ h1, ← ih hi2 _ (h.bd hi2 (k i)).1]; omega

end Fences
