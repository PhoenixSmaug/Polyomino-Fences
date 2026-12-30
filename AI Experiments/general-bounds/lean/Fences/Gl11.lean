import Fences.Gl10

/-!
# RealizeStatement: every assignment of the pieces to the vectors is realised by a layout
-/

namespace Fences
open Finset

abbrev Tag := Vec × Fin 4 × ℤ

/-! ### The directions of the edges along the ring -/

/-- direction of the incoming edge -/
def sI (t : Tag) : Fin 4 := if t.2.2 = -1 then t.2.1 + 2 else t.2.1 + 1
/-- direction of the incoming edge of the next piece -/
def sO (t : Tag) : Fin 4 := if t.2.2 = 1 then t.2.1 + 2 else t.2.1 + 1

def StP : Fin 4 → List Tag → Fin 4 → Prop
  | s, [], e => s = e
  | s, t :: l, e => sI t = s ∧ StP (sO t) l e

theorem StP.append {s m e : Fin 4} {l l' : List Tag} (h : StP s l m) (h' : StP m l' e) : StP s (l ++ l') e := by
  induction l generalizing s with
  | nil => rw [show s = m from h]; exact h'
  | cons t l ih => exact ⟨h.1, ih h.2⟩

theorem StP.get {s e : Fin 4} {l : List Tag} (h : StP s l e) :
    (∀ h0 : 0 < l.length, sI l[0] = s) ∧ (∀ i (hi : i + 1 < l.length), sI l[i + 1] = sO l[i]) ∧ ∀ i (hi : i < l.length), i + 1 = l.length → sO l[i] = e := by
  induction l generalizing s with
  | nil => exact ⟨fun h => absurd h (lt_irrefl _), fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp)⟩
  | cons t l ih =>
    obtain ⟨h1, h2, h3⟩ := ih h.2
    refine ⟨fun _ => h.1, fun i hi => ?_, fun i hi e' => ?_⟩
    · cases i with
      | zero => exact h1 (by simpa using hi)
      | succ i => exact h2 i (by simpa using hi)
    · cases i with
      | zero =>
        have : l = [] := by rw [← List.length_eq_zero_iff]; simpa using e'.symm
        subst this; exact h.2
      | succ i => exact h3 i (by simpa using hi) (by simpa using e')

section
variable {n : ℕ} {M : Multiset (Vec × ℤ)} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

theorem stE (l : List Vec) (q : Fin 4) : StP (q + 1) (l.map fun v => ((v, q, (0 : ℤ)) : Tag)) (q + 1) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    refine ⟨by simp [sI], ?_⟩
    have : sO (v, q, 0) = q + 1 := by simp [sO]
    rw [this]; exact ih
theorem stK (q : Fin 4) (j : ℕ) : ∀ l : List (Vec × ℤ), l.map Prod.snd = 1 :: (List.replicate j [-1, 1]).flatten →
    StP (q + 1) (l.map fun x => ((x.1, q, x.2) : Tag)) (q + 2) := by
  have key : ∀ j, ∀ l : List (Vec × ℤ), l.map Prod.snd = (List.replicate j [-1, 1]).flatten → StP (q + 2) (l.map fun x => ((x.1, q, x.2) : Tag)) (q + 2) := by
    intro j
    induction j with
    | zero => intro l h; rw [show l = [] by simpa using h]; rfl
    | succ j ih =>
      intro l h
      rw [List.replicate_succ, List.flatten_cons] at h
      match l, h with
      | [], h => simp at h
      | [x], h => simp at h
      | x :: y :: l, h =>
        simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        refine ⟨by simp [sI, h.1], ?_, ?_⟩
        · simp [sI, sO, h.1, h.2.1]
        · have : sO (y.1, q, y.2) = q + 2 := by simp [sO, h.2.1]
          rw [this]; exact ih l h.2.2
  intro l h
  match l, h with
  | [], h => simp at h
  | x :: l, h =>
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨by simp [sI, h.1], ?_⟩
    have : sO (x.1, q, x.2) = q + 2 := by simp [sO, h.1]
    rw [this]; exact key j l h.2

theorem st_ring (hB : IsBalanced n M E K) : StP 1 (ringTag E K) 1 := by
  have k : ∀ q, StP (q + 1) ((K q).map fun x => ((x.1, q, x.2) : Tag)) (q + 2) := fun q => by
    obtain ⟨j, hj⟩ := hB.alternating q; exact stK q j _ hj
  have e := fun q => (stE (E q) q).append (k q)
  exact (((e 0).append (e 1)).append (e 2)).append (e 3)

theorem mem_tag {t : Tag} (h : t ∈ ringTag E K) : (t.2.2 = 0 ∧ t.1 ∈ E t.2.1) ∨ ((t.1, t.2.2) ∈ K t.2.1) := by
  simp only [ringTag, List.mem_append, List.mem_map] at h
  rcases h with (((⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) | (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩)) | (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩)) | (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) <;>
    first | exact .inl ⟨rfl, h⟩ | exact .inr h

theorem K_D (hB : IsBalanced n M E K) {q : Fin 4} {x : Vec × ℤ} (hx : x ∈ K q) : x.2 = 1 ∨ x.2 = -1 := by
  obtain ⟨j, hj⟩ := hB.alternating q
  have h5 : x.2 ∈ (K q).map Prod.snd := List.mem_map_of_mem hx
  rw [hj, List.mem_cons, List.mem_flatten] at h5
  rcases h5 with h5 | ⟨l, hl, h5⟩
  · exact .inl h5
  · rw [(List.mem_replicate.mp hl).2] at h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    exact h5.symm

theorem tag_fst (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) : (ringTag E K).map Prod.fst = ringList E K := by
  simp [ringList, ringTag, List.map_append, List.map_map, Function.comp_def]

/-- one place of the ring -/
theorem place (hn : 50 ≤ n) (hB : IsBalanced n M E K) {y : Opt3} {t : Tag} (ht : t ∈ ringTag E K) (hP : IsPolyomino n y.1) (ho : IsOuterOpt y.1 y.2.1 y.2.2)
    (hT : TypeE y.1 y.2.1 y.2.2 ∨ TypeC n y.1 y.2.1 y.2.2) (hy : tagOf y = (cls t.1, t.2.2)) : ∃ z e, Mvd n y z t.1 (sI t) e ∧ e + 2 = sO t ∧
      (t.2.2 = 0 → e = t.2.1 + 3) ∧ (t.2.2 = 1 → e = t.2.1) ∧ (t.2.2 = -1 → e = t.2.1 + 3) := by
  obtain ⟨v, q, D⟩ := t
  have h1 : cls (optV y.1 y.2.1 y.2.2) = cls v := congrArg Prod.fst hy
  have h2 : optD y.1 y.2.1 y.2.2 = D := congrArg Prod.snd hy
  rcases mem_tag ht with ⟨h, h'⟩ | h
  · simp only at h h'; subst h
    obtain ⟨x, z, hz, rfl⟩ := hB.arcs q v h'
    have hE : TypeE y.1 y.2.1 y.2.2 := by
      rcases hT with h | h
      · exact h
      · rcases h.1 with h | h <;> have := h.2 <;> omega
    obtain ⟨w, hw⟩ := hE.can hP ho hz h1.symm
    exact ⟨w, q + 3, by simpa [sI] using hw, by simp [sO]; omega, fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩
  · simp only at h
    have hD := K_D hB h
    simp only at hD
    have hC : TypeC n y.1 y.2.1 y.2.2 := by
      rcases hT with h | h
      · have := h.2.1; omega
      · exact h
    obtain ⟨x, z, hx, hz, rfl⟩ : ∃ x z : ℤ, 0 < x ∧ 0 < z ∧ v = rotV q (x, z) := by
      rcases hB.corner q _ h with ⟨b, hb, h⟩ | h
      · exact ⟨b, b, hb, hb, h⟩
      · exact ⟨_, _, by omega, by omega, h⟩
    obtain ⟨c1, c2⟩ := hC.can hP ho hx hz h1.symm
    rcases hD with rfl | rfl
    · obtain ⟨w, hw⟩ := c1 h2
      exact ⟨w, q, by simpa [sI] using hw, by simp [sO], fun h => by simp at h, fun _ => rfl, fun h => by simp at h⟩
    · obtain ⟨w, hw⟩ := c2 h2
      exact ⟨w, q + 3, by simpa [sI] using hw, by simp [sO]; omega, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩
end

theorem dart_of_mid {d e : Dart} (h : mid d = mid e) (h' : d.2 = e.2) : d = e := by
  obtain ⟨⟨x, y⟩, g⟩ := d; obtain ⟨⟨z, w⟩, g'⟩ := e
  simp only at h'; subst h'
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [mid, dest, Prod.fst_add, Prod.snd_add] at h1 h2
  simp only [Prod.mk.injEq, and_true]; omega

theorem rev_trd (t : Cell) (d : Dart) : rev (trd t d) = trd t (rev d) := by
  refine Prod.ext ?_ rfl
  show dest (trd t d) = dest d + t; exact dest_trd t d

theorem realize : RealizeStatement := by
  intro n l S X E K hn hG hB hF
  obtain ⟨hperm, htag⟩ := hF
  set T := ringTag E K with hT
  have hST : S.length = T.length := by have := congrArg List.length htag; simpa using this
  have hSl : S.length = l.length := hperm.length_eq
  have hty : ∀ i (h : i < S.length), tagOf S[i] = (cls (T[i]'(by omega)).1, (T[i]'(by omega)).2.2) := by
    intro i h
    have := congrArg (fun L => L[i]?) htag
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (show i < T.length by omega), Option.map_some, Option.some.injEq] at this
    exact this
  have pl : ∀ i, ∃ z e, ∀ h : i < S.length, Mvd n S[i] z (T[i]'(by omega)).1 (sI (T[i]'(by omega))) e ∧ e + 2 = sO (T[i]'(by omega)) ∧
      ((T[i]'(by omega)).2.2 = 0 → e = (T[i]'(by omega)).2.1 + 3) ∧ ((T[i]'(by omega)).2.2 = 1 → e = (T[i]'(by omega)).2.1) ∧
      ((T[i]'(by omega)).2.2 = -1 → e = (T[i]'(by omega)).2.1 + 3) := by
    intro i
    by_cases h : i < S.length
    · have hm : S[i] ∈ l := hperm.mem_iff.mp (List.getElem_mem h)
      obtain ⟨z, e, hz⟩ := place hn hB (List.getElem_mem (show i < T.length by omega)) (hG.sel.options _ hm).1 (hG.sel.options _ hm).2 (hG.type _ hm) (hty i h)
      exact ⟨z, e, fun _ => hz⟩
    · exact ⟨(∅, ((0, 0), 0), 0), 0, fun h' => absurd h' h⟩
  choose Z e hZ using pl
  let t : ℕ → Cell := fun i => Nat.rec 0 (fun i t => (rev (It (Z i).1 (Z i).2.1 (Z i).2.2)).1 + t - (Z (i + 1)).2.1.1) i
  have ht : ∀ i, t (i + 1) = (rev (It (Z i).1 (Z i).2.1 (Z i).2.2)).1 + t i - (Z (i + 1)).2.1.1 := fun i => rfl
  have hM : ∀ i (h : i < S.length), Mvd n S[i] (tr (t i) (Z i).1, trd (t i) (Z i).2.1, (Z i).2.2) (T[i]'(by omega)).1 (sI (T[i]'(by omega))) (e i) :=
    fun i h => Mvd.tr (hZ i h).1 (t i)
  obtain ⟨s1, s2, s3⟩ := (st_ring hB).get
  rw [← hT] at s1 s2 s3
  -- the direction and the place of the end of a piece
  have hd : ∀ i (h : i < S.length), (rev (It (tr (t i) (Z i).1) (trd (t i) (Z i).2.1) (Z i).2.2)).2 = sO (T[i]'(by omega)) := by
    intro i h
    show (It _ _ _).2 + 2 = _
    rw [← (hZ i h).2.1]; congr 1; exact (hM i h).2.2.2.2.2
  have hl : ∀ i (h : i + 1 < S.length), rev (It (tr (t i) (Z i).1) (trd (t i) (Z i).2.1) (Z i).2.2) = trd (t (i + 1)) (Z (i + 1)).2.1 := by
    intro i h
    refine Prod.ext ?_ ?_
    · rw [It_trd, rev_trd]
      show (rev _).1 + t i = (Z (i + 1)).2.1.1 + t (i + 1)
      rw [ht]; abel
    · rw [hd i (by omega), ← s2 i (by omega)]; exact (hM (i + 1) h).2.2.2.2.1.symm
  have hmid : ∀ i (h : i < S.length), mid (rev (It (tr (t i) (Z i).1) (trd (t i) (Z i).2.1) (Z i).2.2)) = mid (trd (t i) (Z i).2.1) + (T[i]'(by omega)).1 := by
    intro i h
    have := (hM i h).2.2.2.1
    simp only [optV] at this
    rw [mid_rev, ← this]; abel
  have hsum : ∀ i (h : i < S.length), mid (rev (It (tr (t i) (Z i).1) (trd (t i) (Z i).2.1) (Z i).2.2)) = mid (trd (t 0) (Z 0).2.1) + ((T.take (i + 1)).map Prod.fst).sum := by
    intro i
    induction i with
    | zero =>
      intro h; rw [hmid 0 h]
      rw [List.take_succ_eq_append_getElem (show 0 < T.length by omega)]; simp
    | succ i ih =>
      intro h
      rw [hmid (i + 1) h, ← hl i h, ih (by omega), List.take_succ_eq_append_getElem (show i + 1 < T.length by omega), List.map_append, List.sum_append]
      simp [add_assoc]
  refine ⟨fun i => tr (t i) (Z i).1, fun i => trd (t i) (Z i).2.1, fun i => (Z i).2.2, fun i => (T.getD i (0, 0, 0)).2.1, ?_, fun i h => (hM i h).1⟩
  have gd : ∀ i (h : i < T.length), T.getD i (0, 0, 0) = T[i] := fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have hDD : ∀ i (h : i < S.length), optD (tr (t i) (Z i).1) (trd (t i) (Z i).2.1) (Z i).2.2 = (T[i]'(by omega)).2.2 := by
    intro i h
    have h1 := congrArg Prod.snd (hM i h).1.tag
    have h2 := congrArg Prod.snd (hty i h)
    exact h1.trans h2
  have hE : ∀ i (h : i < S.length), (It (tr (t i) (Z i).1) (trd (t i) (Z i).2.1) (Z i).2.2).2 = e i := fun i h => (hM i h).2.2.2.2.2
  have hA : ∀ i (h : i < S.length), (trd (t i) (Z i).2.1).2 = sI (T[i]'(by omega)) := fun i h => (hM i h).2.2.2.2.1
  refine ⟨?_, fun i hi => (hM i (by omega)).2.1, fun Q hQ => ?_, fun i hi => (hM i (by omega)).2.2.1, fun i hi => ?_, fun i hi h => ?_, fun i hi h => ?_, fun i hi h => ?_⟩
  · refine List.ext_getElem (by rw [List.length_map, List.length_range]; show l.length = T.length; omega) fun i h1 h2 => ?_
    rw [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range]
    refine Prod.ext (hM i (by omega)).2.2.2.1 (Prod.ext ?_ (hDD i (by omega)))
    show (T.getD i (0, 0, 0)).2.1 = _
    rw [gd i h2]
  · obtain ⟨y, hy, hc⟩ := hG.all Q hQ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr hy)
    refine ⟨i, ⟨by omega, hc.trans (hM i hi).1.cong⟩, ?_⟩
    rintro j ⟨hj, hcj⟩
    have hij : Congruent S[j].1 S[i].1 := ((hM j (by omega)).1.cong.trans hcj.symm).trans hc
    have hpw : S.Pairwise fun x y => ¬ Congruent x.1 y.1 := (hperm.pairwise_iff fun h h' => h h'.symm).mpr hG.sel.distinct
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact List.pairwise_iff_getElem.mp hpw j i (by omega) hi h hij
    · exact List.pairwise_iff_getElem.mp hpw i j hi (by omega) h hij.symm
  · rcases Nat.lt_or_ge (i + 1) l.length with h | h
    · rw [Nat.mod_eq_of_lt h]; exact hl i (by omega)
    · have e1 : i + 1 = l.length := by omega
      rw [e1, Nat.mod_self]
      refine dart_of_mid ?_ ?_
      · rw [hsum i (by omega), show i + 1 = T.length by omega, List.take_length, tag_fst, hB.closed, add_zero]
      · rw [hd i (by omega), s3 i (by omega) (by omega), hA 0 (by omega), s1 (by omega)]
  all_goals
    rw [hDD i (by omega)] at h
    rw [gd i (by omega), hA i (by omega), hE i (by omega)]
    unfold sI
  · exact ⟨by rw [h]; simp, (hZ i (by omega)).2.2.1 h⟩
  · exact ⟨by rw [h]; simp, (hZ i (by omega)).2.2.2.1 h⟩
  · exact ⟨by rw [h]; simp, (hZ i (by omega)).2.2.2.2 h⟩

end Fences
