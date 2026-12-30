import Fences.Reps
import Fences.Enum
import Fences.FourArc

/-!
# The upper bound

`upper_bound`: if the check `upperOK` evaluates to `true` for the target `T`, every region of every `n`-omino fence has fewer
than `T` cells.
-/

namespace Fences
open Finset

/-! ### Decoding the multiset -/

theorem idx_inj {a c a' c' : ℕ} (h : c ≤ a) (h' : c' ≤ a') (e : idx a c = idx a' c') : a = a' ∧ c = c' := by
  unfold idx at e
  have key : ∀ n, n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
    intro n
    have : (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  have mono : ∀ m n, m < n → m * (m + 1) / 2 + (m + 1) ≤ n * (n + 1) / 2 := by
    intro m n hmn
    rw [key]; exact Nat.div_le_div_right (Nat.mul_le_mul hmn (by omega))
  rcases lt_trichotomy a a' with hl | rfl | hl
  · have := mono a a' hl; omega
  · exact ⟨rfl, by omega⟩
  · have := mono a' a hl; omega

theorem digit_small (b : ℕ) (i : ℕ) (l : List ℕ) (hl : l.length < 2 ^ b) (h : ∀ x ∈ l, x < i) : (l.map fun x => 2 ^ (b * x)).sum < 2 ^ (b * i) := by
  induction i generalizing l with
  | zero =>
      have : l = [] := by cases l with
        | nil => rfl
        | cons x l => exact absurd (h x (by simp)) (by omega)
      subst this; simp
  | succ i ih =>
      have split : ∀ l : List ℕ, (l.map fun x => 2 ^ (b * x)).sum =
          ((l.filter (· < i)).map fun x => 2 ^ (b * x)).sum + ((l.filter (¬ · < i)).map fun x => 2 ^ (b * x)).sum := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih => by_cases hx : x < i <;> simp only [hx, List.filter_cons, List.map_cons, List.sum_cons, ih, decide_true, decide_false, not_true, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false] <;> ring
      have len : ∀ l : List ℕ, (l.filter (· < i)).length + (l.filter (¬ · < i)).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih => by_cases hx : x < i <;> simp only [hx, List.filter_cons, List.length_cons, decide_true, decide_false, not_true, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false] <;> omega
      have h1 := ih (l.filter (· < i)) (lt_of_le_of_lt (List.length_filter_le _ _) hl) (by intro x hx; simpa using (List.mem_filter.mp hx).2)
      have h2 : ((l.filter (¬ · < i)).map fun x => 2 ^ (b * x)).sum = (l.filter (¬ · < i)).length * 2 ^ (b * i) := by
        have : ∀ x ∈ l.filter (¬ · < i), x = i := by
          intro x hx; have := h x (List.mem_filter.mp hx).1; have := (List.mem_filter.mp hx).2; simp at this; omega
        rw [List.eq_replicate_iff.mpr ⟨rfl, this⟩]; simp
      rw [split, h2]
      have h3 := len l
      calc _ < 2 ^ (b * i) + (l.filter (¬ · < i)).length * 2 ^ (b * i) := by omega
        _ = ((l.filter (¬ · < i)).length + 1) * 2 ^ (b * i) := by ring
        _ ≤ 2 ^ b * 2 ^ (b * i) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (b * (i + 1)) := by rw [← pow_add]; ring_nf

theorem digit (b : ℕ) (i : ℕ) (l : List ℕ) (hl : l.length < 2 ^ b) :
    ((l.map fun x => 2 ^ (b * x)).sum >>> (b * i)) % 2 ^ b = l.count i := by
  have split : ∀ l : List ℕ, ∃ K, (l.map fun x => 2 ^ (b * x)).sum = ((l.filter (· < i)).map fun x => 2 ^ (b * x)).sum + (l.count i + 2 ^ b * K) * 2 ^ (b * i) := by
    intro l; induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
        obtain ⟨K, hK⟩ := ih
        rcases lt_trichotomy x i with hx | rfl | hx
        · refine ⟨K, ?_⟩
          have : List.count i (x :: l) = l.count i := List.count_cons_of_ne (by omega)
          rw [List.map_cons, List.sum_cons, hK, this]; simp only [hx, List.filter_cons, decide_true, ite_true, List.map_cons, List.sum_cons]; ring
        · refine ⟨K, ?_⟩
          rw [List.map_cons, List.sum_cons, hK, List.count_cons_self]; simp only [lt_irrefl, List.filter_cons, decide_false, Bool.false_eq_true, ite_false]; ring
        · refine ⟨K + 2 ^ (b * (x - i - 1)), ?_⟩
          have : List.count i (x :: l) = l.count i := List.count_cons_of_ne (by omega)
          have e : 2 ^ (b * x) = 2 ^ b * 2 ^ (b * (x - i - 1)) * 2 ^ (b * i) := by
            rw [← pow_add, ← pow_add]; congr 1
            obtain ⟨j, rfl⟩ : ∃ j, x = i + 1 + j := ⟨x - i - 1, by omega⟩
            rw [show i + 1 + j - i - 1 = j by omega]; ring
          have hx' : ¬ x < i := by omega
          rw [List.map_cons, List.sum_cons, hK, this, e]; simp only [hx', List.filter_cons, decide_false, Bool.false_eq_true, ite_false]; ring
  obtain ⟨K, hK⟩ := split l
  have h1 := digit_small b i (l.filter (· < i)) (lt_of_le_of_lt (List.length_filter_le _ _) hl) (by intro x hx; simpa using (List.mem_filter.mp hx).2)
  rw [Nat.shiftRight_eq_div_pow, hK, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_of_le_of_lt List.count_le_length hl)]

/-- classes of the chosen tuples, as pairs -/
def codeSum (bits : ℕ) (cl : List (ℕ × ℕ)) : ℕ := (cl.map fun p => if p.1 = 0 then 0 else 2 ^ (bits * idx p.1 p.2)).sum

theorem decode_sum (bits A : ℕ) (cl : List (ℕ × ℕ)) (hlen : cl.length < 2 ^ bits) (h : ∀ p ∈ cl, p.2 ≤ p.1 ∧ p.1 ≤ A)
    (f : ℕ → ℕ → ℤ) (hf : f 0 0 = 0) :
    (cl.map fun p => f p.1 p.2).sum = ((decodeCode bits A (codeSum bits cl)).map fun z => (z.m : ℤ) * f z.a z.c).sum := by
  -- drop the null classes
  have h0 : ∀ cl : List (ℕ × ℕ), (∀ p ∈ cl, p.2 ≤ p.1 ∧ p.1 ≤ A) →
      (cl.map fun p => f p.1 p.2).sum = ((cl.filter (·.1 ≠ 0)).map fun p => f p.1 p.2).sum ∧
      codeSum bits cl = (((cl.filter (·.1 ≠ 0)).map fun p => idx p.1 p.2).map fun x => 2 ^ (bits * x)).sum := by
    intro cl h
    induction cl with
    | nil => simp [codeSum]
    | cons p cl ih =>
        obtain ⟨i1, i2⟩ := ih fun q hq => h q (by simp [hq])
        by_cases hp : p.1 = 0
        · have hp2 : p.2 = 0 := by have := (h p (by simp)).1; omega
          constructor
          · simp [hp, hp2, hf, i1]
          · unfold codeSum at *; simp [hp] at i2 ⊢; exact i2
        · constructor
          · simp [hp, i1]
          · unfold codeSum at *; simp [hp] at i2 ⊢; exact i2
  obtain ⟨e1, e2⟩ := h0 cl h
  have hlen' : (cl.filter (·.1 ≠ 0)).length < 2 ^ bits := lt_of_le_of_lt (List.length_filter_le _ _) hlen
  have h' : ∀ p ∈ cl.filter (·.1 ≠ 0), p.2 ≤ p.1 ∧ p.1 ≤ A := fun p hp => h p (List.mem_filter.mp hp).1
  rw [e1, e2]
  generalize cl.filter (·.1 ≠ 0) = cl at *
  clear e1 e2 h0 h hlen
  -- the digits are the multiplicities
  have hcnt : ∀ a c, c ≤ a → ((((cl.map fun p => idx p.1 p.2).map fun x => 2 ^ (bits * x)).sum) >>> (bits * idx a c)) % 2 ^ bits = cl.count (a, c) := by
    intro a c hac
    rw [digit bits (idx a c) _ (by simpa using hlen')]
    clear hlen'
    induction cl with
    | nil => rfl
    | cons p cl ih =>
        rw [List.map_cons, List.count_cons, List.count_cons, ih fun q hq => h' q (by simp [hq])]
        congr 1
        have : (idx p.1 p.2 == idx a c) = (p == (a, c)) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          constructor
          · intro e; obtain ⟨x, y⟩ := idx_inj (h' p (by simp)).1 hac e; exact Prod.ext x y
          · rintro rfl; rfl
        rw [this]
  -- both sides as double sums
  have hR : ∀ code, ((decodeCode bits A code).map fun z => (z.m : ℤ) * f z.a z.c).sum =
      ∑ a ∈ range (A + 1), ∑ c ∈ range (a + 1), (((code >>> (bits * idx a c)) % 2 ^ bits : ℕ) : ℤ) * f a c := by
    intro code
    unfold decodeCode
    rw [List.map_flatMap]
    have s1 : ∀ (l : List ℕ) (g : ℕ → List ℤ), (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
      intro l g; induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [s1, sum_list_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_list_range]
    generalize List.range (a + 1) = l
    induction l with
    | nil => rfl
    | cons c l ih =>
        rw [List.filterMap_cons]
        by_cases hm : (code >>> (bits * idx a c)) % 2 ^ bits = 0
        · simp only [hm, ite_true, List.map_cons, List.sum_cons, Nat.cast_zero, zero_mul, zero_add]; exact ih
        · simp only [hm, ite_false, List.map_cons, List.sum_cons]; rw [ih]
  rw [hR, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c hc => by
    rw [hcnt a c (by rw [mem_range] at hc; omega)]]
  clear hcnt hR hlen'
  induction cl with
  | nil => simp
  | cons p cl ih =>
      rw [List.map_cons, List.sum_cons, ih fun q hq => h' q (by simp [hq])]
      obtain ⟨hp1, hp2⟩ := h' p (by simp)
      have : ∀ a c, ((List.count (a, c) (p :: cl) : ℕ) : ℤ) * f a c = (List.count (a, c) cl : ℤ) * f a c + if a = p.1 then (if c = p.2 then f a c else 0) else 0 := by
        intro a c
        rw [List.count_cons]
        by_cases e : p = (a, c)
        · subst e; simp; ring
        · have : ¬ (a = p.1 ∧ c = p.2) := fun ⟨x, y⟩ => e (Prod.ext x.symm y.symm)
          have e' : (p == (a, c)) = false := by simpa using e
          rw [e']; simp only [Bool.false_eq_true, ite_false, add_zero]
          by_cases x : a = p.1 <;> by_cases y : c = p.2 <;> simp [x, y] <;> exact absurd ⟨x, y⟩ this
      simp only [this, Finset.sum_add_distrib]
      rw [add_comm]; congr 1
      have e1 : ∀ a ∈ range (A + 1), (∑ c ∈ range (a + 1), if a = p.1 then (if c = p.2 then f a c else 0) else 0) = if a = p.1 then f p.1 p.2 else 0 := by
        intro a _
        by_cases x : a = p.1
        · subst x; simp only [ite_true]
          rw [Finset.sum_ite_eq' (range (p.1 + 1)) p.2 (fun c => f p.1 c), ite_eq_left (by rw [mem_range]; omega)]
        · simp [x]
      rw [Finset.sum_congr rfl e1, Finset.sum_ite_eq' (range (A + 1)) p.1 (fun _ => f p.1 p.2), ite_eq_left (by rw [mem_range]; omega)]

/-! ### Polyominoes under congruence, and the list without repetitions -/

theorem IsPolyomino.congr {n : ℕ} {P Q : Finset Cell} (h : Congruent P Q) (hP : IsPolyomino n P) : IsPolyomino n Q := by
  obtain ⟨a, b, c, t, rfl⟩ := h
  have hinj : Function.Injective fun p => sym a b c p + t := by
    obtain ⟨b', c', e⟩ := sym_inv a b c
    intro p q h; have := add_right_cancel h; rw [← e p, this, e]
  refine ⟨by rw [card_image_of_injective _ hinj]; exact hP.1, hP.2.1.image _, ?_⟩
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  have := hP.2.2 p hp q hq
  clear hx hy hq
  induction this with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨mem_image_of_mem _ hs.1, mem_image_of_mem _ hs.2.1, (sym_adj _ _ _ _ _ _).mpr hs.2.2⟩

theorem insS_sorted {a : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) : (insS a l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insS]
  | cons b l ih =>
      rw [List.pairwise_cons] at h
      unfold insS; split_ifs with h1 h2
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
        rcases List.mem_cons.mp hx with rfl | hx; exacts [h1, h1.trans (h.1 x hx)]
      · exact List.pairwise_cons.mpr h
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h.2⟩
        rcases insS_mem.mp hx with rfl | hx; exacts [by omega, h.1 x hx]

theorem repsN_nodup : ∀ m, (repsN m).Nodup := by
  have fl : ∀ {α : Type} (f : α → ℕ) (l : List α) (acc : List ℕ), acc.Pairwise (· < ·) → (l.foldl (fun acc c => insS (f c) acc) acc).Pairwise (· < ·) := by
    intro α f l; induction l with
    | nil => intro acc h; exact h
    | cons c l ih => intro acc h; exact ih _ (insS_sorted h)
  have key : ∀ m, (repsN m).Pairwise (· < ·) := by
    intro m
    match m with
    | 0 => simp [repsN]
    | 1 => simp [repsN]
    | m + 2 =>
        show ((repsN (m + 1)).foldl _ []).Pairwise _
        have : ∀ (l : List ℕ) (acc : List ℕ), acc.Pairwise (· < ·) → (l.foldl (fun acc k => (nbrs (decodeN (m + 1) k)).foldl
            (fun acc c => insS (canon (c :: decodeN (m + 1) k)) acc) acc) acc).Pairwise (· < ·) := by
          intro l; induction l with
          | nil => intro acc h; exact h
          | cons k l ih => intro acc h; exact ih _ (fl _ _ _ h)
        exact this _ [] (by simp)
  intro m
  exact (key m).imp fun h => ne_of_lt h

/-! ### The main argument -/

/-- what step 1 has to provide: `ch` = one option for each piece -/
def StepOne (P : Par) (A : ℕ) (os : List (List Tup)) : Prop :=
  ∀ ch : List Tup, List.Forall₂ (fun l t => t ∈ l) os ch → (ch.map (·.D)).sum = 4 → (ch.map (·.B)).sum % 2 = 0 →
    64 * (P.H : ℤ) * P.T ≤ (ch.map fun t => (gOf P.L t.a t.c : ℤ)).sum ^ 2 + 8 * P.H * (ch.map (·.d)).sum →
    ∃ d, (ch.map (·.d)).sum ≤ d ∧ ∃ lam, exclA (decodeCode P.bits A (codeSum P.bits (ch.map fun t => (t.a, t.c)))) d P.T lam = true

theorem mapM_spec {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r := by
  intro l
  induction l with
  | nil => intro r h; simp at h; subst h; exact .nil
  | cons a l ih =>
      intro r h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨b, hb, r', hr', rfl⟩ := h
      exact .cons hb (ih hr')

/-- the list `ts` contains all options of the polyominoes congruent to `L`, and the null option -/
def Complete (L : List Cell) (ts : List Tup) : Prop :=
  (null ∈ ts ∨ CovT ts null) ∧ ∀ Q, Congruent L.toFinset Q → ∀ a k, IsOpt Q a k → CovT ts (tupOf Q a k)

theorem core' {n : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {P : Par} {A : ℕ} {opt : ℕ → List Tup}
    (hoptk : ∀ k ∈ repsN n, Complete (decodeN n k) (opt k)) (hH : 0 < P.H) (hHL : P.H = Phi64 P.L) (hLc : ∀ w ∈ P.L, w.c ≤ w.a)
    (hA : ∀ k ∈ repsN n, ∀ t ∈ opt k, t.a ≤ A) (hbits : (repsN n).length < 2 ^ P.bits) (hT4 : 4 * n ^ 2 < P.T)
    (hone : StepOne P A ((repsN n).map opt)) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) :
    R.card < P.T := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hnd, hopt, hv0, hD, hB, harea⟩ := model (fun Q hQ => (hF.pieces Q hQ).2) hF.disjoint (fun Q hQ => (hF.pieces Q hQ).1) hR (by omega)
  -- the representative of each piece
  have hrep : ∀ Q ∈ F, ∃ k ∈ repsN n, Congruent (decodeN n k).toFinset Q := fun Q hQ => reps_complete n hn hn16 Q (hF.pieces Q hQ)
  choose! ψ hψ1 hψ2 using hrep
  have hψinj : ∀ x ∈ l, ∀ y ∈ l, ψ x.1 = ψ y.1 → x = y := by
    intro x hx y hy e
    have hxF := (hopt x hx).1; have hyF := (hopt y hy).1
    have h1 := hψ2 _ hxF; have h2 := hψ2 _ hyF
    rw [← e] at h2
    have hp : IsPolyomino n (decodeN n (ψ x.1)).toFinset := IsPolyomino.congr h1.symm (hF.pieces _ hxF)
    have : x.1 = y.1 := (hF.each_once _ hp).unique ⟨hxF, h1⟩ ⟨hyF, h2⟩
    exact List.inj_on_of_nodup_map hnd hx hy this
  have hch : ∀ k ∈ repsN n, ∃ t ∈ opt k, (∀ x ∈ l, ψ x.1 = k → t.a = (tupOf x.1 x.2.1 x.2.2).a ∧ t.c = (tupOf x.1 x.2.1 x.2.2).c ∧
      t.D = (tupOf x.1 x.2.1 x.2.2).D ∧ t.B = (tupOf x.1 x.2.1 x.2.2).B ∧ (tupOf x.1 x.2.1 x.2.2).d ≤ t.d) ∧
      ((∀ x ∈ l, ψ x.1 ≠ k) → t.a = 0 ∧ t.c = 0 ∧ t.D = 0 ∧ t.B = 0 ∧ 0 ≤ t.d) := by
    intro k hk
    by_cases hx : ∃ x ∈ l, ψ x.1 = k
    · obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨hxF, hxo⟩ := hopt x hx
      obtain ⟨u, hu, h⟩ := (hoptk _ hk).2 _ (hψ2 _ hxF) _ _ hxo
      refine ⟨u, hu, fun y hy e => ?_, fun h => absurd rfl (h x hx)⟩
      rw [hψinj y hy x hx e]; exact h
    · push Not at hx
      rcases (hoptk _ hk).1 with h | ⟨u, hu, h⟩
      · exact ⟨null, h, fun x hx' e => absurd e (hx x hx'), fun _ => ⟨rfl, rfl, rfl, rfl, le_rfl⟩⟩
      · exact ⟨u, hu, fun x hx' e => absurd e (hx x hx'), fun _ => h⟩
  choose! ch hch1 hch2 hch3 using hch
  let cs := (repsN n).map ch
  -- transfer of sums
  have hsumK : ∀ (h : ℕ → ℤ) (g' : Finset Cell × Dart × ℕ → ℤ), (∀ x ∈ l, h (ψ x.1) = g' x) →
      (∀ k ∈ repsN n, (∀ x ∈ l, ψ x.1 ≠ k) → h k = 0) → ((repsN n).map h).sum = (l.map g').sum := by
    intro h g' h1 h2
    have hnd' : (l.map fun x => ψ x.1).Nodup := List.Nodup.map_on (fun x hx y hy e => hψinj x hx y hy e) (List.Nodup.of_map _ hnd)
    have e1 : ((repsN n).map h).sum = ∑ k ∈ (repsN n).toFinset, h k := (List.sum_toFinset _ (repsN_nodup n)).symm
    have e2 : (l.map g').sum = ∑ k ∈ (l.map fun x => ψ x.1).toFinset, h k := by
      rw [List.sum_toFinset _ hnd', List.map_map]
      exact congrArg List.sum (List.map_congr_left fun x hx => (h1 x hx).symm)
    rw [e1, e2]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro k hk
      rw [List.mem_toFinset, List.mem_map] at hk
      obtain ⟨x, hx, rfl⟩ := hk
      rw [List.mem_toFinset]; exact hψ1 _ (hopt x hx).1
    · intro k hk hk'
      rw [List.mem_toFinset] at hk
      refine h2 k hk fun x hx e => hk' ?_
      rw [List.mem_toFinset, List.mem_map]; exact ⟨x, hx, e⟩
  have hsum : ∀ (g : Tup → ℤ) (g' : Finset Cell × Dart × ℕ → ℤ), (∀ x ∈ l, g (ch (ψ x.1)) = g' x) →
      (∀ k ∈ repsN n, (∀ x ∈ l, ψ x.1 ≠ k) → g (ch k) = 0) → (cs.map g).sum = (l.map g').sum := by
    intro g g' h1 h2
    rw [List.map_map]; exact hsumK _ _ h1 h2
  have hmatch : ∀ x ∈ l, _ := fun x hx => hch2 (ψ x.1) (hψ1 _ (hopt x hx).1) x hx rfl
  -- the four sums
  have sD : (cs.map (·.D)).sum = 4 := by
    rw [hsum _ (fun x => optD x.1 x.2.1 x.2.2) (fun x hx => (hmatch x hx).2.2.1) (fun k hk h => (hch3 k hk h).2.2.1)]; exact hD
  have sB : (cs.map (·.B)).sum % 2 = 0 := by
    have h1 := hsum (fun t => (t.B : ℤ)) (fun x => (((optB x.1 x.2.1 x.2.2).natAbs % 2 : ℕ) : ℤ))
      (fun x hx => by exact_mod_cast (hmatch x hx).2.2.2.1) (fun k hk h => by exact_mod_cast (hch3 k hk h).2.2.2.1)
    have h2 := sum_map_mod l (fun x => (((optB x.1 x.2.1 x.2.2).natAbs % 2 : ℕ) : ℤ)) (fun x => optB x.1 x.2.1 x.2.2) (fun x _ => by omega)
    rw [hB] at h2
    have h3 : (((cs.map (·.B)).sum : ℕ) : ℤ) = (cs.map fun t => (t.B : ℤ)).sum := by rw [Nat.cast_list_sum, List.map_map]; rfl
    omega
  have sd : (l.map fun x => optd x.1 x.2.1 x.2.2).sum ≤ (cs.map (·.d)).sum := by
    have h1 := hsumK (fun k => if ∃ x ∈ l, ψ x.1 = k then (ch k).d else 0) (fun x => (ch (ψ x.1)).d)
      (fun x hx => ite_eq_left ⟨x, hx, rfl⟩)
      (fun k _ h => ite_eq_right fun ⟨x, hx, e⟩ => h x hx e)
    have h2 : ((repsN n).map fun k => if ∃ x ∈ l, ψ x.1 = k then (ch k).d else 0).sum ≤ (cs.map (·.d)).sum := by
      rw [List.map_map]
      refine sum_map_le _ _ _ fun k hk => ?_
      split_ifs with h
      · exact le_rfl
      · push Not at h; exact (hch3 k hk h).2.2.2.2
    rw [h1] at h2
    exact (sum_map_le _ _ _ fun x hx => (hmatch x hx).2.2.2.2).trans h2
  -- the classes
  set vs := l.map fun x => optV x.1 x.2.1 x.2.2 with hvs
  have hfch : List.Forall₂ (fun l t => t ∈ l) ((repsN n).map opt) cs := by
    have : ∀ ks : List ℕ, (∀ k ∈ ks, k ∈ repsN n) → List.Forall₂ (fun l t => t ∈ l) (ks.map opt) (ks.map ch) := by
      intro ks; induction ks with
      | nil => intro _; exact .nil
      | cons k ks ih => intro hk; exact .cons (hch1 k (hk k (by simp))) (ih fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
    exact this _ fun _ h => h
  have hcls : ∀ p ∈ cs.map (fun t => (t.a, t.c)), p.2 ≤ p.1 ∧ p.1 ≤ A := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    constructor
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      by_cases hx : ∃ x ∈ l, ψ x.1 = k
      · obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨h1, h2, _⟩ := hmatch x hx
        simp only; rw [h1, h2]; exact Int.toNat_le_toNat (cC_le_cA _)
      · push Not at hx; obtain ⟨h1, h2, _⟩ := hch3 k hk hx
        simp only; rw [h1, h2]
    · have : ∀ {os : List (List Tup)} {cs : List Tup}, List.Forall₂ (fun l t => t ∈ l) os cs → ∀ t ∈ cs, ∃ l ∈ os, t ∈ l := by
        intro os cs h
        induction h with
        | nil => simp
        | cons h _ ih =>
            intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            · exact ⟨_, by simp, h⟩
            · obtain ⟨l, hl, h⟩ := ih t ht; exact ⟨l, by simp [hl], h⟩
      obtain ⟨l', hl', h⟩ := this hfch t ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl'
      exact hA k hk t h
  have hlen : cs.length < 2 ^ P.bits := by simpa [cs] using hbits
  have hf : ∀ f : ℕ → ℕ → ℤ, f 0 0 = 0 → (cs.map fun t => f t.a t.c).sum = (vs.map fun v => f (kA v) (kC v)).sum := by
    intro f hf0
    have e := hsum (fun t => f t.a t.c) (fun x => f (kA (optV x.1 x.2.1 x.2.2)) (kC (optV x.1 x.2.1 x.2.2))) (fun x hx => ?_) (fun k hk h => ?_)
    · rw [e, hvs, List.map_map]; rfl
    · obtain ⟨h1, h2, _⟩ := hmatch x hx; rw [h1, h2]; rfl
    · obtain ⟨h1, h2, _⟩ := hch3 k hk h; rw [h1, h2]; exact hf0
  have hM : HasClasses vs (decodeCode P.bits A (codeSum P.bits (cs.map fun t => (t.a, t.c)))) := by
    intro f hf0
    rw [← decode_sum P.bits A _ (by simpa using hlen) hcls f hf0,
      show ((cs.map fun t => (t.a, t.c)).map fun p => f p.1 p.2) = cs.map fun t => f t.a t.c by rw [List.map_map]; rfl]
    exact (hf f hf0).symm
  -- the reference shape
  let Lv : List Vec := P.L.flatMap fun w => List.replicate w.m ((w.a : ℤ), (w.c : ℤ))
  have hLv : HasClasses Lv P.L := by
    intro f _
    have : ∀ L : List Cls, (∀ w ∈ L, w.c ≤ w.a) → ((L.flatMap fun w => List.replicate w.m ((w.a : ℤ), (w.c : ℤ))).map fun v => f (kA v) (kC v)).sum =
        (L.map fun z => (z.m : ℤ) * f z.a z.c).sum := by
      intro L hL
      induction L with
      | nil => rfl
      | cons w L ih =>
          have hw := hL w (by simp)
          have e1 : kA ((w.a : ℤ), (w.c : ℤ)) = w.a := by simp only [kA, cA, Int.abs_eq_natAbs]; omega
          have e2 : kC ((w.a : ℤ), (w.c : ℤ)) = w.c := by simp only [kC, cC, Int.abs_eq_natAbs]; omega
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun w' h => hL w' (by simp [h]), List.map_replicate, e1, e2]
          simp
    exact this P.L hLc
  have hG : Gsum vs Lv = (cs.map fun t => (gOf P.L t.a t.c : ℤ)).sum := by
    have h1 : ∀ v : Vec, (Lv.map fun w => phi v w).sum = (gOf P.L (kA v) (kC v) : ℤ) := by
      intro v
      have := hLv (fun a c => (phiC (kA v) (kC v) a c : ℕ)) (by simp [phiC])
      unfold gOf; rw [Nat.cast_list_sum, List.map_map]
      refine Eq.trans (congrArg List.sum (List.map_congr_left fun w _ => phi_nat v w)) (this.trans ?_)
      refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
      simp only [Function.comp]; push_cast; rfl
    unfold Gsum; simp only [h1]
    exact (hf (fun a c => (gOf P.L a c : ℤ)) (by simp [gOf, phiC])).symm
  have hPhiL : Phi Lv = P.H := by rw [Phi64_eq hLv, hHL]
  have h1 := Phi_mul_le vs Lv
  rw [hPhiL, hG] at h1
  have h2 := area2_le_Phi vs hv0
  have hRT : (P.T : ℤ) ≤ R.card := by exact_mod_cast hcon
  have hH' : (0 : ℤ) < P.H := by exact_mod_cast hH
  have h3 : 64 * (P.T : ℤ) ≤ 8 * area2 vs + 8 * (cs.map (·.d)).sum := by linarith
  obtain ⟨d, hd, lam, hex⟩ := hone cs hfch sD sB (by nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left h2 _)) hH'.le])
  have := exclA_sound hex hv0 hM
  linarith

theorem core {n : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {P : Par} {A : ℕ} {os : List (List Tup)} (hos : allOpts n = some os)
    (hpar : parOK P A n os = true) (hone : StepOne P A os) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) :
    R.card < P.T := by
  simp only [parOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpar
  obtain ⟨⟨⟨⟨⟨hH, hHL⟩, hLc⟩, hA⟩, hbits⟩, hT4⟩ := hpar
  let opt : ℕ → List Tup := fun k => (optsFree (decodeN n k)).getD []
  have key : ∀ {ks : List ℕ} {os : List (List Tup)}, List.Forall₂ (fun k b => optsFree (decodeN n k) = some b) ks os →
      os = ks.map opt ∧ ∀ k ∈ ks, optsFree (decodeN n k) = some (opt k) := by
    intro ks os h
    induction h with
    | nil => simp
    | cons h _ ih =>
        refine ⟨by rw [List.map_cons, ← ih.1]; simp [opt, h], fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk; exacts [by simp [opt, h], ih.2 k hk]
  obtain ⟨e, h1⟩ := key (mapM_spec hos)
  rw [e] at hA hbits hone
  exact core' hn hn16 (opt := opt) (fun k hk => ⟨optsFree_complete (h1 k hk), fun Q hQ a j ho => optsFree_cov (h1 k hk) hQ ho⟩) hH hHL hLc
    (fun k hk t ht => hA _ (List.mem_map_of_mem hk) t ht) (by simpa using hbits) hT4 hone hF hR

/-! ### Step 1 without grouping -/

/-- a property holds for all intervals between consecutive break points -/
def RunOK (Pr : ℤ → ℤ → Prop) : List ℤ → Prop
  | l :: u :: br => Pr l u ∧ RunOK Pr (u :: br)
  | _ => True

theorem runOK_of_runAll {P : Par} {A R : ℕ} {cert : List (List Cls × List ℤ)} {tys : List (ℕ × List SO)} : ∀ br : List ℤ,
    runAll P A R cert tys br = true → RunOK (IntervalOK P A tys 0) br
  | [], _ => trivial
  | [_], _ => trivial
  | l :: u :: br, h => by
      simp only [runAll, Bool.and_eq_true] at h
      exact ⟨fun _ => interval_sound h.1, runOK_of_runAll (u :: br) h.2⟩

theorem runOK_mem {Pr : ℤ → ℤ → Prop} : ∀ (br : List ℤ) (b x : ℤ), RunOK Pr (b :: br) → b ≤ x → x < lastI b br →
    ∃ l u, l ≤ x ∧ x ≤ u ∧ Pr l u := by
  intro br
  induction br with
  | nil => intro b x _ h1 h2; simp only [lastI] at h2; omega
  | cons c br ih =>
      intro b x h h1 h2
      by_cases hx : x ≤ c
      · exact ⟨b, c, h1, hx, h.1⟩
      · exact ih c x h.2 (by omega) h2

theorem maxG_ge (l : List SO) : ∀ o ∈ l, o.g ≤ maxG l := by
  have gen : ∀ (l : List SO) (k : ℕ), k ≤ l.foldl (fun k o => max k o.g) k ∧ ∀ o ∈ l, o.g ≤ l.foldl (fun k o => max k o.g) k := by
    intro l; induction l with
    | nil => intro k; simp
    | cons a l ih =>
        intro k; obtain ⟨h1, h2⟩ := ih (max k a.g)
        refine ⟨(le_max_left _ _).trans h1, fun o ho => ?_⟩
        rcases List.mem_cons.mp ho with rfl | ho; exacts [(le_max_right _ _).trans h1, h2 o ho]
  exact (gen l 0).2

/-- a list of types that represents the lists of options up to the total sums -/
def Represents (P : Par) (os : List (List Tup)) (tys : List (ℕ × List SO)) : Prop :=
  ∀ ch : List Tup, List.Forall₂ (fun l t => t ∈ l) os ch → ∃ sel : List (List SO),
    List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ o ∈ l, o ∈ ty.2) tys sel ∧ sel.flatten.Perm (ch.map P.so)

theorem stepOne_of_tys {P : Par} {A : ℕ} {br : List ℤ} {os : List (List Tup)} {tys : List (ℕ × List SO)}
    (hrep : Represents P os tys) (h0 : br.headD 1 ≤ 0) (h1 : ((tys.map fun ty => ty.1 * maxG ty.2).sum : ℤ) < lastI (br.headD 1) br.tail)
    (h2 : RunOK (IntervalOK P A tys 0) br) : StepOne P A os := by
  intro ch hch hD hB hT
  obtain ⟨sel, hsel, hperm⟩ := hrep ch hch
  have sums : ∀ {M : Type} [AddCommMonoid M] (f : SO → M), (sel.flatten.map f).sum = (ch.map fun t => f (P.so t)).sum := by
    intro M _ f; rw [(hperm.map f).sum_eq, List.map_map]; rfl
  set G : ℤ := (ch.map fun t => (gOf P.L t.a t.c : ℤ)).sum with hG
  have eG : (sel.flatten.map fun o => (o.g : ℤ)).sum = G := sums _
  have hG0 : 0 ≤ G := List.sum_nonneg (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hGmax : G ≤ (tys.map fun ty => ty.1 * maxG ty.2).sum := by
    rw [← eG]
    clear hrep h1 h2 hperm sums eG
    induction hsel with
    | nil => simp
    | @cons ty l tys sel h _ ih =>
        simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        push_cast at ih ⊢
        refine add_le_add ?_ ih
        rw [← h.1]
        have h3 := h.2
        clear h ih
        induction l with
        | nil => simp
        | cons o l ihl =>
            have h4 := maxG_ge _ _ (h3 o (by simp))
            have h5 := ihl fun o' ho' => h3 o' (by simp [ho'])
            have h4' : (o.g : ℤ) ≤ maxG ty.2 := by exact_mod_cast h4
            simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith
  cases br with
  | nil => simp at h0
  | cons b br =>
      simp only [List.headD_cons, List.tail_cons] at h0 h1
      obtain ⟨l, u, hl, hu, hi⟩ := runOK_mem br b G h2 (h0.trans hG0) (lt_of_le_of_lt hGmax h1)
      · have ed := sums (·.d)
        have ey : (sel.flatten.map (·.y)).sum = 8 * P.H * (ch.map (·.d)).sum - 32 * P.H * P.mu := by
          rw [sums (·.y)]
          have : ∀ ch : List Tup, (ch.map fun t => (P.so t).y).sum = 8 * P.H * ((ch.map (·.d)).sum - P.mu * (ch.map (·.D)).sum) := by
            intro ch; induction ch with
            | nil => simp
            | cons t ch ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, Par.so]; ring
          rw [this, hD]; ring
        obtain ⟨d, hd, lam, hex⟩ := hi sel hsel (by rw [sums (·.D)]; exact hD) (by rw [sums (·.B)]; exact hB) (by
          rw [eG, ey]
          nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)])
        refine ⟨d, by rw [ed, add_zero] at hd; exact hd, lam, ?_⟩
        rw [sums (·.code)] at hex
        unfold codeSum; rw [List.map_map]; exact hex

theorem represents_single (P : Par) (os : List (List Tup)) : Represents P os (os.map fun l => (1, l.map P.so)) := by
  intro ch h
  refine ⟨ch.map fun t => [P.so t], ?_, ?_⟩
  · induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨rfl, by simpa using List.mem_map_of_mem h⟩ ih
  · have : (ch.map fun t => [P.so t]).flatten = ch.map P.so := by
      clear h; induction ch with
      | nil => rfl
      | cons t ch ih => simp [ih]
    rw [this]

/-- **Upper bound from the check.** -/
theorem upper_bound {n : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {P : Par} {A R : ℕ} {cert : List (List Cls × List ℤ)} {br : List ℤ}
    (h : upperOK P A R n cert br = true) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card < P.T := by
  unfold upperOK at h
  split at h
  · simp at h
  · rename_i os hos
    simp only [Bool.and_eq_true] at h
    refine core hn hn16 hos h.1 ?_ hF hR
    have h2 := h.2
    unfold stepOne at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine stepOne_of_tys (represents_single P os) h2.1.1 ?_ (runOK_of_runAll _ h2.2)
    refine lt_of_le_of_lt (le_of_eq ?_) h2.1.2
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun ty hty => ?_))
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hty; simp

end Fences
