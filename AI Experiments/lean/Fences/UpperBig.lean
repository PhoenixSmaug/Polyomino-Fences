import Fences.Upper
import Fences.ComputeBig

/-!
# Correctness of the check for larger `n`

`upper_bound_big`: if `upperBig B n` evaluates to `true`, every region of every `n`-omino fence has fewer than `B.P.T` cells.
-/

namespace Fences

/-! ### The list of polyominoes -/

theorem dedupR_spec (l : List ℕ) (h : l.Pairwise (· ≤ ·)) : (dedupR l).reverse.Pairwise (· < ·) ∧ ∀ a, a ∈ (dedupR l).reverse ↔ a ∈ l := by
  have gen : ∀ (l acc : List ℕ), l.Pairwise (· ≤ ·) → acc.Pairwise (· > ·) → (∀ x ∈ acc, ∀ y ∈ l, x ≤ y) →
      (l.foldl (fun acc a => match acc with | b :: _ => if a = b then acc else a :: acc | [] => [a]) acc).Pairwise (· > ·) ∧
      ∀ a, a ∈ l.foldl (fun acc a => match acc with | b :: _ => if a = b then acc else a :: acc | [] => [a]) acc ↔ a ∈ acc ∨ a ∈ l := by
    intro l
    induction l with
    | nil => intro acc _ h _; exact ⟨h, by simp⟩
    | cons x l ih =>
        intro acc hl hacc hle
        rw [List.pairwise_cons] at hl
        rw [List.foldl_cons]
        cases acc with
        | nil =>
            obtain ⟨h1, h2⟩ := ih [x] hl.2 (by simp) (by intro y hy z hz; simp at hy; subst hy; exact hl.1 z hz)
            exact ⟨h1, fun a => by rw [h2]; simp⟩
        | cons b acc =>
            by_cases hx : x = b
            · simp only [hx, ite_true]
              obtain ⟨h1, h2⟩ := ih (b :: acc) hl.2 hacc (fun y hy z hz => hle y hy z (List.mem_cons_of_mem _ hz))
              exact ⟨h1, fun a => by rw [h2]; simp; tauto⟩
            · simp only [hx, ite_false]
              have hbx : b < x := lt_of_le_of_ne (hle b (by simp) x (by simp)) (Ne.symm hx)
              obtain ⟨h1, h2⟩ := ih (x :: b :: acc) hl.2 (List.pairwise_cons.mpr ⟨fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy
                  · exact hbx
                  · exact ((List.pairwise_cons.mp hacc).1 y hy).trans hbx, hacc⟩)
                (fun y hy z hz => by
                  rcases List.mem_cons.mp hy with rfl | hy
                  · exact hl.1 z hz
                  · exact hle y hy z (List.mem_cons_of_mem _ hz))
              exact ⟨h1, fun a => by rw [h2]; simp; tauto⟩
  obtain ⟨h1, h2⟩ := gen l [] h (by simp) (by simp)
  exact ⟨by rw [List.pairwise_reverse]; exact h1, fun a => by rw [List.mem_reverse]; exact (h2 a).trans (by simp)⟩

theorem repsN_sorted (m : ℕ) : (repsN m).Pairwise (· < ·) := by
  have fl : ∀ {α : Type} (f : α → ℕ) (l : List α) (acc : List ℕ), acc.Pairwise (· < ·) → (l.foldl (fun acc c => insS (f c) acc) acc).Pairwise (· < ·) := by
    intro α f l; induction l with
    | nil => intro acc h; exact h
    | cons c l ih => intro acc h; exact ih _ (insS_sorted h)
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

theorem repsF_eq : ∀ m, repsF m = repsN m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
      unfold repsF
      rw [repsF_eq (m + 1)]
      simp only
      generalize hl : ((repsN (m + 1)).flatMap fun k => (nbrs (decodeN (m + 1) k)).map fun c => canon (c :: decodeN (m + 1) k)) = l
      have hs : (l.mergeSort).Pairwise (· ≤ ·) := by
        have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by simp; omega) (by simp; omega) l
        exact this.imp fun h => by simpa using h
      obtain ⟨h1, h2⟩ := dedupR_spec _ hs
      refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h (lt_asymm h')) h1 (repsN_sorted _) ?_
      refine (List.perm_ext_iff_of_nodup (h1.imp fun h => ne_of_lt h) (repsN_nodup _)).mpr fun a => ?_
      rw [h2, (List.mergeSort_perm _ _).mem_iff, reps_succ_mem (by omega), ← hl]
      simp only [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨k, hk, c, hc, rfl⟩; exact ⟨k, hk, c, hc, rfl⟩
      · rintro ⟨k, hk, c, hc, rfl⟩; exact ⟨k, hk, c, hc, rfl⟩

/-! ### Options by sorting -/

theorem collapse_cov (l : List KT) (t : Tup) (h : ∃ x ∈ l, x.t = t) : CovT (collapse l) t := by
  have gen : ∀ (l : List KT) (acc : List Tup), CovT acc t ∨ (∃ x ∈ l, x.t = t) →
      CovT (l.foldl (fun acc x => match acc with
        | u :: r => if x.t.a = u.a ∧ x.t.c = u.c ∧ x.t.D = u.D ∧ x.t.B = u.B then (if x.t.d ≤ u.d then u else x.t) :: r else x.t :: acc
        | [] => [x.t]) acc) t := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons x l ih =>
        intro acc h
        rw [List.foldl_cons]
        apply ih
        have h' : CovT acc t ∨ x.t = t ∨ ∃ y ∈ l, y.t = t := by
          rcases h with h | ⟨y, hy, e⟩
          · exact .inl h
          · rcases List.mem_cons.mp hy with rfl | hy; exacts [.inr (.inl e), .inr (.inr ⟨y, hy, e⟩)]
        rcases h' with h | rfl | h
        · left
          cases acc with
          | nil => obtain ⟨_, h, _⟩ := h; simp at h
          | cons u r =>
              simp only
              obtain ⟨w, hw, hh⟩ := h
              split_ifs with h1 h2
              · exact ⟨w, hw, hh⟩
              · rcases List.mem_cons.mp hw with rfl | hw
                · exact ⟨x.t, by simp, h1.1.trans hh.1, h1.2.1.trans hh.2.1, h1.2.2.1.trans hh.2.2.1, h1.2.2.2.trans hh.2.2.2.1, by have := hh.2.2.2.2; omega⟩
                · exact ⟨w, by simp [hw], hh⟩
              · exact ⟨w, List.mem_cons_of_mem _ hw, hh⟩
        · left
          cases acc with
          | nil => exact ⟨x.t, by simp, rfl, rfl, rfl, rfl, le_rfl⟩
          | cons u r =>
              simp only
              split_ifs with h1 h2
              · exact ⟨u, by simp, h1.1.symm, h1.2.1.symm, h1.2.2.1.symm, h1.2.2.2.symm, h2⟩
              · exact ⟨x.t, by simp, rfl, rfl, rfl, rfl, le_rfl⟩
              · exact ⟨x.t, by simp, rfl, rfl, rfl, rfl, le_rfl⟩
        · exact .inr h
  exact gen l [] (.inr h)

theorem optsFast_complete {L : List Cell} {ts : List Tup} (h : optsFast L = some ts) : Complete L ts := by
  unfold optsFast at h
  simp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  rw [Bool.and_eq_true] at hc
  have key : ∀ t : Tup, (t = null ∨ ∃ o ∈ allOrbits L ++ allOrbits (mirror L), ∃ l ∈ rots [] o, t ∈ l) → CovT ts t := by
    intro t ht
    rw [← h]
    refine collapse_cov _ _ ⟨t.kt, ?_, rfl⟩
    rw [(List.mergeSort_perm _ _).mem_iff]
    rcases ht with rfl | ⟨o, ho, l, hl, ht⟩
    · simp
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l, List.mem_flatMap.mpr ⟨o, ho, hl⟩, List.mem_map_of_mem ht⟩)
  refine ⟨.inr (key _ (.inl rfl)), fun Q hQ a k ho => ?_⟩
  obtain ⟨P', hP', a', ho', e⟩ := isOpt_congruent hQ ho
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
  rcases hP' with rfl | rfl
  · obtain ⟨o, ho, h⟩ := opts_complete hc.1 ho'
    exact key _ (.inr ⟨o, List.mem_append_left _ ho, h⟩)
  · have e2 : (L.toFinset.image fun c => (c.2, c.1)) = (mirror L).toFinset := by ext c; simp [mirror]
    rw [e2] at ho' ⊢
    obtain ⟨o, ho, h⟩ := opts_complete hc.2 ho'
    exact key _ (.inr ⟨o, List.mem_append_right _ ho, h⟩)

/-! ### Scores -/

/-- score of a tuple for `lam` -/
def scT (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (lam : ℤ) (t : Tup) : ℤ := lam * g t.a t.c + h8 * (t.d - mu * t.D)

theorem between {l1 l2 lam x y : ℤ} {c : ℤ} (h1 : l1 ≤ lam) (h2 : lam ≤ l2) (e1 : c < l1 * x + y) (e2 : c < l2 * x + y) : c < lam * x + y := by
  rcases le_total 0 x with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h1 h]
  · nlinarith [mul_le_mul_of_nonpos_right h2 h]

theorem maxS_ge (lam : ℤ) : ∀ (l : List Sc) (b : ℤ), b ≤ maxS lam l b ∧ ∀ o ∈ l, lam * o.g + o.y ≤ maxS lam l b := by
  intro l; induction l with
  | nil => intro b; simp [maxS]
  | cons o l ih =>
      intro b; unfold maxS; simp only
      obtain ⟨h1, h2⟩ := ih (if b < lam * o.g + o.y then lam * o.g + o.y else b)
      have h3 : b ≤ (if b < lam * o.g + o.y then lam * o.g + o.y else b) ∧ lam * o.g + o.y ≤ (if b < lam * o.g + o.y then lam * o.g + o.y else b) := by
        split_ifs <;> constructor <;> omega
      refine ⟨h3.1.trans h1, fun o' ho' => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | ho'; exacts [h3.2.trans h1, h2 o' ho']

theorem maxGS_ge : ∀ (l : List Sc) (b : ℤ), b ≤ maxGS l b ∧ ∀ o ∈ l, o.g ≤ maxGS l b := by
  intro l; induction l with
  | nil => intro b; simp [maxGS]
  | cons o l ih =>
      intro b; unfold maxGS
      obtain ⟨h1, h2⟩ := ih (if b < o.g then o.g else b)
      have h3 : b ≤ (if b < o.g then o.g else b) ∧ o.g ≤ (if b < o.g then o.g else b) := by split_ifs <;> constructor <;> omega
      refine ⟨h3.1.trans h1, fun o' ho' => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | ho'; exacts [h3.2.trans h1, h2 o' ho']

theorem best1_spec : ∀ (l : List Sc) (b : Sc), best1 b l ∈ b :: l ∧ ∀ o ∈ b :: l, o.s1 ≤ (best1 b l).s1 := by
  intro l; induction l with
  | nil => intro b; simp [best1]
  | cons o l ih =>
      intro b; unfold best1
      obtain ⟨h1, h2⟩ := ih (if b.s1 < o.s1 then o else b)
      refine ⟨?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp h1 with h | h
        · rw [h]; split_ifs <;> simp
        · simp [h]
      · have h3 := h2 _ (List.mem_cons_self)
        rcases List.mem_cons.mp hx with rfl | hx
        · refine le_trans ?_ h3; split_ifs <;> omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · refine le_trans ?_ h3; split_ifs <;> omega
          · exact h2 x (List.mem_cons_of_mem _ hx)

theorem best2_spec : ∀ (l : List Sc) (b : Sc), best2 b l ∈ b :: l ∧ ∀ o ∈ b :: l, o.s2 ≤ (best2 b l).s2 := by
  intro l; induction l with
  | nil => intro b; simp [best2]
  | cons o l ih =>
      intro b; unfold best2
      obtain ⟨h1, h2⟩ := ih (if b.s2 < o.s2 then o else b)
      refine ⟨?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp h1 with h | h
        · rw [h]; split_ifs <;> simp
        · simp [h]
      · have h3 := h2 _ (List.mem_cons_self)
        rcases List.mem_cons.mp hx with rfl | hx
        · refine le_trans ?_ h3; split_ifs <;> omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · refine le_trans ?_ h3; split_ifs <;> omega
          · exact h2 x (List.mem_cons_of_mem _ hx)

/-! ### The invariant of the pass over the pieces -/

section
variable (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (K : Core)

/-- upper bound for the scores of one type -/
def IsTop (lam : ℤ) (L : List Tup) (b : ℤ) : Prop := ∀ t ∈ L, scT h8 mu g lam t ≤ b

def total (tys : List (ℕ × List Tup)) (tops : List ℤ) : ℤ := (List.zipWith (fun ty b => (ty.1 : ℤ) * b) tys tops).sum

/-- the options `ch` can be chosen from the types; the shifts have the sum `dd` -/
def Fine (tys : List (ℕ × List Tup)) (dd : ℤ) (ch : List Tup) : Prop :=
  ∃ sel : List (List Tup), List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ t ∈ l, t ∈ ty.2) tys sel ∧
    ∃ sh : List ℤ, sh.length = ch.length ∧ sel.flatten.Perm (List.zipWith (fun t b => t.shift b) ch sh) ∧ sh.sum = dd

/-- the invariant: `ch` = options chosen for the pieces treated so far -/
structure Inv (A : ℕ) (a : Acc) (ch : List Tup) : Prop where
  good : ∀ ty ∈ a.tys, ∀ t ∈ ty.2, t.a ≤ A ∧ t.c ≤ t.a
  gmax : (ch.map fun t => (g t.a t.c : ℤ)).sum ≤ a.gmax
  outer : List.Forall₂ (fun s lam => (ch.map (scT h8 mu g lam)).sum ≤ s) a.outer K.outer
  core : ∀ lam, K.lam1 ≤ lam → lam ≤ K.lam2 → ∀ tops : List ℤ, List.Forall₂ (fun ty b => IsTop h8 mu g lam ty.2 b) a.tys tops →
    (ch.map (scT h8 mu g lam)).sum ≤ total a.tys tops + h8 * a.dd ∧
    (Fine a.tys a.dd ch ∨ (ch.map (scT h8 mu g lam)).sum + K.drop < total a.tys tops + h8 * a.dd)
end

theorem bump_tops {R : List Tup → ℤ → Prop} (L : List Tup) : ∀ (tys : List (ℕ × List Tup)) (tops' : List ℤ),
    List.Forall₂ (fun ty b => R ty.2 b) (bump L tys) tops' →
    ∃ tops b, List.Forall₂ (fun ty b => R ty.2 b) tys tops ∧ R L b ∧ total (bump L tys) tops' = total tys tops + b := by
  intro tys; induction tys with
  | nil =>
      intro tops' h
      cases h with
      | cons h h2 => cases h2; exact ⟨[], _, .nil, h, by simp [total, bump]⟩
  | cons ty r ih =>
      intro tops' h
      obtain ⟨c, M⟩ := ty
      unfold bump at h ⊢
      split_ifs at h ⊢ with e
      · cases h with
        | @cons _ b _ tl h h2 =>
            subst e
            exact ⟨b :: tl, b, .cons h h2, h, by simp only [total, List.zipWith_cons_cons, List.sum_cons]; push_cast; ring⟩
      · cases h with
        | @cons _ b _ tl h h2 =>
            obtain ⟨tops, b', h3, h4, h5⟩ := ih tl h2
            refine ⟨b :: tops, b', .cons h h3, h4, ?_⟩
            simp only [total, List.zipWith_cons_cons, List.sum_cons] at h5 ⊢; rw [h5]; ring

theorem bump_sel (L : List Tup) {t : Tup} (ht : t ∈ L) : ∀ (tys : List (ℕ × List Tup)) (sel : List (List Tup)),
    List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ t ∈ l, t ∈ ty.2) tys sel →
    ∃ sel', List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ t ∈ l, t ∈ ty.2) (bump L tys) sel' ∧ sel'.flatten.Perm (t :: sel.flatten) := by
  intro tys; induction tys with
  | nil => intro sel h; cases h; exact ⟨[[t]], .cons ⟨rfl, by simpa using ht⟩ .nil, by simp⟩
  | cons ty r ih =>
      intro sel h
      obtain ⟨c, M⟩ := ty
      cases h with
      | @cons _ l _ sel h h2 =>
        unfold bump
        split_ifs with e
        · subst e
          refine ⟨(t :: l) :: sel, .cons ⟨by simp [h.1], fun x hx => ?_⟩ h2, by simp⟩
          rcases List.mem_cons.mp hx with rfl | hx; exacts [ht, h.2 x hx]
        · obtain ⟨sel', h3, h4⟩ := ih sel h2
          refine ⟨l :: sel', .cons h h3, ?_⟩
          simp only [List.flatten_cons]
          exact (h4.append_left l).trans List.perm_middle

theorem bump_mem (L : List Tup) : ∀ (tys : List (ℕ × List Tup)) ty, ty ∈ bump L tys → ty.2 = L ∨ ∃ ty' ∈ tys, ty'.2 = ty.2 := by
  intro tys; induction tys with
  | nil => intro ty h; simp [bump] at h; left; rw [h]
  | cons ty r ih =>
      intro ty' h
      obtain ⟨c, M⟩ := ty
      unfold bump at h
      split_ifs at h with e
      · rcases List.mem_cons.mp h with rfl | h; exacts [.inl e.symm, .inr ⟨ty', by simp [h], rfl⟩]
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨_, List.mem_cons_self, rfl⟩
        · rcases ih ty' h with h | ⟨x, hx, h⟩; exacts [.inl h, .inr ⟨x, by simp [hx], h⟩]

theorem scT_shift (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (lam : ℤ) (t : Tup) (b : ℤ) : scT h8 mu g lam (t.shift b) = scT h8 mu g lam t - h8 * b := by
  simp only [scT, Tup.shift]; ring

theorem add_inv {h8 mu : ℤ} {g : ℕ → ℕ → ℕ} {K : Core} {A : ℕ} (hdrop : 0 ≤ K.drop) {a : Acc} {ch : List Tup} (hinv : Inv h8 mu g K A a ch)
    {t0 : Tup} {os : List Tup} (hgood : ∀ t ∈ t0 :: os, t.a ≤ A ∧ t.c ≤ t.a) {t : Tup} (ht : t ∈ t0 :: os) :
    Inv h8 mu g K A (a.add h8 mu g K t0 os) (t :: ch) := by
  -- the scored options
  set o0 := mkSc h8 mu g K t0 with ho0
  set l := os.map (mkSc h8 mu g K) with hl
  have hall : o0 :: l = (t0 :: os).map (mkSc h8 mu g K) := rfl
  obtain ⟨m1, x1⟩ := best1_spec l o0
  obtain ⟨m2, x2⟩ := best2_spec l o0
  set b1 := best1 o0 l with hb1
  set b2 := best2 o0 l with hb2
  set kept := ((o0 :: l).filter fun o => !(beats K.drop b1 o || beats K.drop b2 o)).map (·.t) with hkept
  set base := (kept.headD default).d with hbase
  have hacc : a.add h8 mu g K t0 os = ⟨bump (kept.map (·.shift base)) a.tys, a.dd + base,
      List.zipWith (fun s lam => s + maxS lam l (lam * o0.g + o0.y)) a.outer K.outer, a.gmax + maxGS l o0.g⟩ := rfl
  have hscore : ∀ o ∈ o0 :: l, o = mkSc h8 mu g K o.t := by
    intro o ho; rw [hall] at ho; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ho; rfl
  have hin : ∀ o ∈ o0 :: l, o.t ∈ t0 :: os := by
    intro o ho; rw [hall] at ho; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho; exact hu
  have htl : mkSc h8 mu g K t ∈ o0 :: l := by rw [hall]; exact List.mem_map_of_mem ht
  have hkeptsub : ∀ u ∈ kept, u ∈ t0 :: os := by
    intro u hu; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hu; exact hin o (List.mem_filter.mp ho).1
  -- the best options are kept
  have nb : ∀ (b o : Sc), beats K.drop b o = true → K.drop < b.s1 - o.s1 ∧ K.drop < b.s2 - o.s2 := by
    intro b o h; simpa [beats] using h
  have k1 : b1.t ∈ kept := by
    refine List.mem_map_of_mem (List.mem_filter.mpr ⟨m1, ?_⟩)
    have h1 : beats K.drop b1 b1 = false := by by_contra h; have := nb b1 b1 (by simpa using h); omega
    have h2 : beats K.drop b2 b1 = false := by by_contra h; have := nb b2 b1 (by simpa using h); have := x1 b2 m2; omega
    simp [h1, h2]
  have k2 : b2.t ∈ kept := by
    refine List.mem_map_of_mem (List.mem_filter.mpr ⟨m2, ?_⟩)
    have h1 : beats K.drop b1 b2 = false := by by_contra h; have := nb b1 b2 (by simpa using h); have := x2 b1 m1; omega
    have h2 : beats K.drop b2 b2 = false := by by_contra h; have := nb b2 b2 (by simpa using h); omega
    simp [h1, h2]
  rw [hacc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ty hty u hu
    rcases bump_mem _ _ _ hty with h | ⟨ty', h1, h2⟩
    · rw [h] at hu; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu; exact hgood w (hkeptsub w hw)
    · rw [← h2] at hu; exact hinv.good ty' h1 u hu
  · obtain ⟨h1, h2⟩ := maxGS_ge l o0.g
    have : (g t.a t.c : ℤ) ≤ maxGS l o0.g := by
      rcases List.mem_cons.mp htl with h | h
      · have : (mkSc h8 mu g K t).g ≤ maxGS l o0.g := by rw [h]; exact h1
        exact this
      · exact h2 _ h
    simp only [List.map_cons, List.sum_cons]; linarith [hinv.gmax]
  · have hz : ∀ (xs ys : List ℤ), List.Forall₂ (fun s lam => (ch.map (scT h8 mu g lam)).sum ≤ s) xs ys →
        List.Forall₂ (fun s lam => ((t :: ch).map (scT h8 mu g lam)).sum ≤ s) (List.zipWith (fun s lam => s + maxS lam l (lam * o0.g + o0.y)) xs ys) ys := by
      intro xs ys h
      induction h with
      | nil => exact .nil
      | @cons s lam _ _ h _ ih =>
          refine .cons ?_ ih
          obtain ⟨h1, h2⟩ := maxS_ge lam l (lam * o0.g + o0.y)
          have : scT h8 mu g lam t ≤ maxS lam l (lam * o0.g + o0.y) := by
            rcases List.mem_cons.mp htl with h | h
            · have : lam * (mkSc h8 mu g K t).g + (mkSc h8 mu g K t).y ≤ maxS lam l (lam * o0.g + o0.y) := by rw [h]; exact h1
              exact this
            · exact h2 _ h
          simp only [List.map_cons, List.sum_cons]; linarith
    exact hz _ _ hinv.outer
  · intro lam hl1 hl2 tops' htops'
    obtain ⟨tops, b, h1, h2, h3⟩ := bump_tops (R := IsTop h8 mu g lam) _ _ _ htops'
    obtain ⟨i1, i2⟩ := hinv.core lam hl1 hl2 tops h1
    simp only
    rw [h3]
    have hb : ∀ u ∈ kept, scT h8 mu g lam u ≤ b + h8 * base := by
      intro u hu
      have := h2 _ (List.mem_map_of_mem (f := fun t : Tup => t.shift base) hu)
      rw [scT_shift] at this; linarith
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : t ∈ kept
    · have h4 := hb t hk
      refine ⟨by linarith, ?_⟩
      rcases i2 with ⟨sel, s1, sh, s2, s3, s4⟩ | i2
      · left
        obtain ⟨sel', t1, t2⟩ := bump_sel _ (List.mem_map_of_mem (f := fun t : Tup => t.shift base) hk) _ _ s1
        refine ⟨sel', t1, base :: sh, by simp [s2], ?_, by simp [s4]; ring⟩
        exact t2.trans (List.Perm.cons _ s3)
      · right; linarith
    · -- `t` was dropped: it is more expensive than `b1` or `b2` by more than `drop`
      have : ∃ o ∈ o0 :: l, o.t ∈ kept ∧ beats K.drop o (mkSc h8 mu g K t) = true := by
        by_contra hcon; push Not at hcon
        refine hk (List.mem_map.mpr ⟨mkSc h8 mu g K t, List.mem_filter.mpr ⟨htl, ?_⟩, rfl⟩)
        have h1 := hcon b1 m1 k1; have h2 := hcon b2 m2 k2
        simp only [Bool.not_eq_true] at h1 h2
        simp [h1, h2]
      obtain ⟨o, ho, hok, hbt⟩ := this
      obtain ⟨c1, c2⟩ := nb _ _ hbt
      rw [hscore o ho] at c1 c2
      simp only [mkSc] at c1 c2
      have c3 := between (x := (g o.t.a o.t.c : ℤ) - g t.a t.c) (y := h8 * (o.t.d - mu * o.t.D) - h8 * (t.d - mu * t.D)) hl1 hl2
        (lt_of_lt_of_eq c1 (by ring)) (lt_of_lt_of_eq c2 (by ring))
      have c4 : scT h8 mu g lam t + K.drop < scT h8 mu g lam o.t := by unfold scT; linarith
      have c5 := hb _ hok
      exact ⟨by linarith, .inr (by linarith)⟩

theorem foldAcc_inv {P : Par} {A n : ℕ} {tab : Array ℕ} {K : Core} (hdrop : 0 ≤ K.drop) : ∀ (ks : List ℕ) (a a' : Acc),
    foldAcc P A n tab K ks a = some a' →
    (∀ k ∈ ks, ∃ os, optsFast (decodeN n k) = some os ∧ ∀ t ∈ os, t.a ≤ A ∧ t.c ≤ t.a) ∧
    ∀ (ch : List Tup) (chk : List Tup), List.Forall₂ (fun k t => ∃ os, optsFast (decodeN n k) = some os ∧ t ∈ os) ks chk →
      Inv (8 * P.H) P.mu (fun a c => tab.getD (idx a c) 0) K A a ch → Inv (8 * P.H) P.mu (fun a c => tab.getD (idx a c) 0) K A a' (chk.reverse ++ ch) := by
  intro ks; induction ks with
  | nil =>
      intro a a' h
      simp only [foldAcc, Option.some.injEq] at h
      subst h
      refine ⟨by simp, fun ch chk hc hi => ?_⟩
      cases hc; simpa using hi
  | cons k ks ih =>
      intro a a' h
      unfold foldAcc at h
      split at h
      · simp at h
      · simp at h
      · rename_i t0 os hos
        split_ifs at h with hc
        obtain ⟨h1, h2⟩ := ih _ _ h
        have hgood : ∀ t ∈ t0 :: os, t.a ≤ A ∧ t.c ≤ t.a := by
          simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hc
          intro t ht; rcases List.mem_cons.mp ht with rfl | ht; exacts [hc.1, hc.2 t ht]
        refine ⟨fun k' hk' => ?_, fun ch chk hch hi => ?_⟩
        · rcases List.mem_cons.mp hk' with rfl | hk'; exacts [⟨_, hos, hgood⟩, h1 k' hk']
        · cases hch with
          | @cons _ t _ chk ht hch =>
            obtain ⟨os', ho', ht⟩ := ht
            rw [hos, Option.some.injEq] at ho'; subst ho'
            have := h2 (t :: ch) chk hch (add_inv hdrop hi hgood ht)
            simpa using this

/-! ### Break points -/

theorem pairs_cover : ∀ (br : List ℤ) (b x : ℤ), b ≤ x → x < lastI b br → ∃ e ∈ pairs (b :: br), e.1 ≤ x ∧ x ≤ e.2 := by
  intro br; induction br with
  | nil => intro b x h1 h2; simp only [lastI] at h2; omega
  | cons c br ih =>
      intro b x h1 h2
      by_cases h : x ≤ c
      · exact ⟨(b, c), by simp [pairs], h1, h⟩
      · obtain ⟨e, he, h3⟩ := ih c x (by omega) h2
        exact ⟨e, by simp only [pairs, List.tail_cons, List.zip_cons_cons] at he ⊢; exact List.mem_cons_of_mem _ he, h3⟩

theorem ascending_pairs : ∀ (br : List ℤ) (b : ℤ), ascending (b :: br) = true → b ≤ lastI b br ∧ ∀ e ∈ pairs (b :: br), b ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ lastI b br := by
  intro br; induction br with
  | nil => intro b _; simp [pairs, lastI]
  | cons c br ih =>
      intro b h
      simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := ih c h.2
      refine ⟨h.1.trans h1, fun e he => ?_⟩
      simp only [pairs, List.tail_cons, List.zip_cons_cons] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨le_rfl, h.1, h1⟩
      · obtain ⟨a1, a2, a3⟩ := h2 e he; exact ⟨h.1.trans a1, a2, a3⟩

/-! ### The theorem -/

theorem perm_sel {α β : Type} {R : α → List β → Prop} {l l' : List α} (h : l.Perm l') : ∀ sel, List.Forall₂ R l sel →
    ∃ sel', List.Forall₂ R l' sel' ∧ sel'.flatten.Perm sel.flatten := by
  induction h with
  | nil => intro sel h; exact ⟨sel, h, .refl _⟩
  | cons a _ ih =>
      intro sel h; cases h with
      | cons h1 h2 => obtain ⟨s, h3, h4⟩ := ih _ h2; exact ⟨_ :: s, .cons h1 h3, by simpa using h4.append_left _⟩
  | swap a b l =>
      intro sel h; cases h with
      | cons h1 h2 => cases h2 with
        | @cons _ x _ sel h2 h3 =>
          refine ⟨_ :: _ :: sel, .cons h2 (.cons h1 h3), ?_⟩
          simp only [List.flatten_cons, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 =>
      intro sel h; obtain ⟨s, h1, h2⟩ := ih1 sel h; obtain ⟨s', h3, h4⟩ := ih2 s h1; exact ⟨s', h3, h4.trans h2⟩

theorem gTab_eq {L : List Cls} {A : ℕ} {tab : Array ℕ} (h : gTabOK L A tab = true) {a c : ℕ} (ha : a ≤ A) (hc : c ≤ a) :
    tab.getD (idx a c) 0 = gOf L a c := by
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 c (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h2

theorem zip_all {α β : Type} {Pp : α → β → Prop} {Q : α × β → Prop} : ∀ {xs : List α} {es : List β}, List.Forall₂ Pp xs es →
    (∀ z ∈ xs.zip es, Q z) → ∀ e ∈ es, ∃ s, Pp s e ∧ Q (s, e) := by
  intro xs es h
  induction h with
  | nil => intro _ e he; simp at he
  | @cons x e xs es h1 _ ih =>
      intro hq e' he
      rw [List.zip_cons_cons] at hq
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨x, h1, hq _ (by simp)⟩
      · exact ih (fun z hz => hq z (List.mem_cons_of_mem _ hz)) e' he

theorem shift_sum {M : Type} [AddCommMonoid M] (f : Tup → M) (hf : ∀ t b, f (Tup.shift t b) = f t) : ∀ (ch : List Tup) (sh : List ℤ), sh.length = ch.length →
    ((List.zipWith (fun t b => t.shift b) ch sh).map f).sum = (ch.map f).sum := by
  intro ch; induction ch with
  | nil => intro sh _; simp
  | cons t ch ih =>
      intro sh h
      cases sh with
      | nil => simp at h
      | cons b sh => simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, hf]; rw [ih sh (by simpa using h)]

theorem shift_sum_d : ∀ (ch : List Tup) (sh : List ℤ), sh.length = ch.length →
    ((List.zipWith (fun t b => t.shift b) ch sh).map (·.d)).sum = (ch.map (·.d)).sum - sh.sum := by
  intro ch; induction ch with
  | nil => intro sh h; have : sh = [] := List.eq_nil_of_length_eq_zero (by simpa using h); subst this; simp
  | cons t ch ih =>
      intro sh h
      cases sh with
      | nil => simp at h
      | cons b sh =>
          simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]; rw [ih sh (by simpa using h)]; simp only [Tup.shift]; ring

/-- the upper bound from the result `a` of the pass over the pieces `ks`, in any order -/
theorem upper_bound_acc {n : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {B : BigData} {ks : List ℕ} (hks : ks.Perm (repsN n)) {a : Acc}
    (hrun : foldAcc B.P B.A n (gTab B.P.L B.A) B.K ks ⟨[], 0, (pairs B.low ++ pairs B.high).map fun _ => 0, 0⟩ = some a)
    (hH : 0 < B.P.H) (hHL : B.P.H = Phi64 B.P.L) (hLc : ∀ w ∈ B.P.L, w.c ≤ w.a) (hT4 : 4 * n ^ 2 < B.P.T)
    (htab : gTabOK B.P.L B.A (gTab B.P.L B.A) = true) (hlen : ks.length < 2 ^ B.P.bits)
    (hlow : B.low.headD 1 ≤ 0) (hjoin1 : lastI (B.low.headD 1) B.low.tail = B.core.headD 0)
    (hjoin2 : lastI (B.core.headD 0) B.core.tail = B.high.headD 0) (hgmax : a.gmax < lastI (B.high.headD 0) B.high.tail)
    (hasc : ascending B.core = true) (hdrop : 0 ≤ B.drop)
    (houter : ∀ e ∈ a.outer.zip (pairs B.low ++ pairs B.high), e.1 - e.2.1 * e.2.2 + 32 * B.P.H * B.P.mu < 64 * B.P.H * B.P.T)
    (hcore : ∀ e ∈ pairs B.core, budOf B.P (finalTys B.P a) a.dd e.1 e.2 ≤ B.drop ∧ (interval B.P B.A B.R B.cert (finalTys B.P a) a.dd e.1 e.2).1 = true)
    {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card < B.P.T := by
  rw [hks.length_eq] at hlen
  have hmem : ∀ {k}, k ∈ repsN n ↔ k ∈ ks := fun {k} => (hks.mem_iff).symm
  obtain ⟨hopts, hfold⟩ := foldAcc_inv (K := B.K) hdrop _ _ _ hrun
  let opt : ℕ → List Tup := fun k => (optsFast (decodeN n k)).getD []
  have hopt : ∀ k ∈ ks, optsFast (decodeN n k) = some (opt k) := by
    intro k hk; obtain ⟨os, h1, _⟩ := hopts k hk; simp [opt, h1]
  have hgood : ∀ k ∈ ks, ∀ t ∈ opt k, t.a ≤ B.A ∧ t.c ≤ t.a := by
    intro k hk; obtain ⟨os, h1, h2⟩ := hopts k hk; simpa [opt, h1] using h2
  refine core' hn hn16 (P := B.P) (A := B.A) (opt := opt) (fun k hk => optsFast_complete (hopt k (hmem.mp hk))) hH hHL hLc (fun k hk t ht => (hgood k (hmem.mp hk) t ht).1) hlen hT4 ?_ hF hR
  intro ch0 hch0 hD0 hB0 hT0
  obtain ⟨ch, hch, hperm⟩ : ∃ ch, List.Forall₂ (fun l t => t ∈ l) (ks.map opt) ch ∧ ch.Perm ch0 :=
    List.perm_comp_forall₂ (hks.map opt) hch0
  have hD : (ch.map (·.D)).sum = 4 := by rw [(hperm.map _).sum_eq]; exact hD0
  have hB : (ch.map (·.B)).sum % 2 = 0 := by rw [(hperm.map _).sum_eq]; exact hB0
  have hT : 64 * (B.P.H : ℤ) * B.P.T ≤ (ch.map fun t => (gOf B.P.L t.a t.c : ℤ)).sum ^ 2 + 8 * B.P.H * (ch.map (·.d)).sum := by
    rw [(hperm.map _).sum_eq, (hperm.map (·.d)).sum_eq]; exact hT0
  have hcs : codeSum B.P.bits (ch0.map fun t => (t.a, t.c)) = codeSum B.P.bits (ch.map fun t => (t.a, t.c)) :=
    ((hperm.symm.map _).map _).sum_eq
  rw [hcs, ← (hperm.map (·.d)).sum_eq]
  set g : ℕ → ℕ → ℕ := fun a c => (gTab B.P.L B.A).getD (idx a c) 0 with hg
  have hchg : ∀ t ∈ ch, t.a ≤ B.A ∧ t.c ≤ t.a := by
    have : ∀ {ks' : List ℕ} {ch : List Tup}, List.Forall₂ (fun l t => t ∈ l) (ks'.map opt) ch → (∀ k ∈ ks', k ∈ ks) → ∀ t ∈ ch, t.a ≤ B.A ∧ t.c ≤ t.a := by
      intro ks'; induction ks' with
      | nil => intro ch h _; cases h; simp
      | cons k ks ih =>
          intro ch h hk; cases h with
          | cons h1 h2 =>
            intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            exacts [hgood k (hk k (by simp)) _ h1, ih h2 (fun k' h => hk k' (by simp [h])) t ht]
    exact this hch fun _ h => h
  have hch' : List.Forall₂ (fun k t => ∃ os, optsFast (decodeN n k) = some os ∧ t ∈ os) ks ch := by
    have : ∀ {ks' : List ℕ} {ch : List Tup}, List.Forall₂ (fun l t => t ∈ l) (ks'.map opt) ch → (∀ k ∈ ks', k ∈ ks) →
        List.Forall₂ (fun k t => ∃ os, optsFast (decodeN n k) = some os ∧ t ∈ os) ks' ch := by
      intro ks'; induction ks' with
      | nil => intro ch h _; cases h; exact .nil
      | cons k ks ih =>
          intro ch h hk; cases h with
          | cons h1 h2 => exact .cons ⟨_, hopt k (hk k (by simp)), h1⟩ (ih h2 fun k' h => hk k' (by simp [h]))
    exact this hch fun _ h => h
  have hinit : Inv (8 * B.P.H) B.P.mu g B.K B.A ⟨[], 0, (pairs B.low ++ pairs B.high).map fun _ => 0, 0⟩ [] := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · have z : ∀ es : List (ℤ × ℤ), List.Forall₂ (fun s lam => (([] : List Tup).map (scT (8 * B.P.H) B.P.mu g lam)).sum ≤ s)
          (es.map fun _ => 0) (es.map fun e => e.1 + e.2) := by
        intro es; induction es with
        | nil => exact .nil
        | cons e es ih => exact .cons (by simp) ih
      exact z _
    · intro lam _ _ tops h; cases h
      exact ⟨by simp [total], .inl ⟨[], .nil, [], rfl, by simp, rfl⟩⟩
  have hinv := hfold [] ch hch' hinit
  rw [List.append_nil] at hinv
  have hrev : ch.reverse.Perm ch := List.reverse_perm ch
  have hgg : ∀ t ∈ ch, g t.a t.c = gOf B.P.L t.a t.c := fun t ht => gTab_eq htab (hchg t ht).1 (hchg t ht).2
  set G : ℤ := (ch.map fun t => (gOf B.P.L t.a t.c : ℤ)).sum with hG
  have eG : (ch.reverse.map fun t => (g t.a t.c : ℤ)).sum = G := by
    rw [(hrev.map _).sum_eq]; exact congrArg List.sum (List.map_congr_left fun t ht => by rw [hgg t ht])
  have hG0 : 0 ≤ G := List.sum_nonneg (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hGm : G ≤ a.gmax := eG ▸ hinv.gmax
  have hS : ∀ lam, (ch.reverse.map (scT (8 * B.P.H) B.P.mu g lam)).sum = lam * G + 8 * B.P.H * (ch.map (·.d)).sum - 32 * B.P.H * B.P.mu := by
    intro lam
    have : ∀ l : List Tup, (l.map (scT (8 * B.P.H) B.P.mu g lam)).sum = lam * (l.map fun t => (g t.a t.c : ℤ)).sum +
        8 * B.P.H * ((l.map (·.d)).sum - B.P.mu * (l.map (·.D)).sum) := by
      intro l; induction l with
      | nil => simp
      | cons t l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; simp only [scT]; ring
    rw [this, eG, (hrev.map _).sum_eq, (hrev.map _).sum_eq, hD]; ring
  have hchord : ∀ l u : ℤ, l ≤ G → G ≤ u → 64 * (B.P.H : ℤ) * B.P.T ≤ (ch.reverse.map (scT (8 * B.P.H) B.P.mu g (l + u))).sum - l * u + 32 * B.P.H * B.P.mu := by
    intro l u h1 h2; rw [hS]; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  -- values of `G` outside of the core
  have hout : ∀ e ∈ pairs B.low ++ pairs B.high, e.1 ≤ G → G ≤ e.2 → False := by
    intro e he h1 h2
    have h3 : List.Forall₂ (fun s (e : ℤ × ℤ) => (ch.reverse.map (scT (8 * B.P.H) B.P.mu g (e.1 + e.2))).sum ≤ s) a.outer (pairs B.low ++ pairs B.high) := by
      have h4 := hinv.outer
      have : B.K.outer = (pairs B.low ++ pairs B.high).map fun e => e.1 + e.2 := rfl
      rw [this] at h4
      exact List.forall₂_map_right_iff.mp h4
    obtain ⟨s, h5, h6⟩ := zip_all (Q := fun z : ℤ × (ℤ × ℤ) => z.1 - z.2.1 * z.2.2 + 32 * B.P.H * B.P.mu < 64 * B.P.H * B.P.T) h3 houter e he
    have := hchord _ _ h1 h2
    simp only at h6; linarith
  have headD_cons : ∀ (br : List ℤ) (d x : ℤ), br.headD d ≤ x → x < lastI (br.headD d) br.tail → ∃ e ∈ pairs br, e.1 ≤ x ∧ x ≤ e.2 := by
    intro br d x h1 h2
    cases br with
    | nil => simp only [List.headD_nil, List.tail_nil, lastI] at h1 h2; omega
    | cons b br => exact pairs_cover br b x h1 h2
  by_cases c1 : G < B.core.headD 0
  · exfalso
    obtain ⟨e, he, h1, h2⟩ := headD_cons B.low 1 G (hlow.trans hG0) (by rw [hjoin1]; exact c1)
    exact hout e (List.mem_append_left _ he) h1 h2
  by_cases c2 : lastI (B.core.headD 0) B.core.tail ≤ G
  · exfalso
    obtain ⟨e, he, h1, h2⟩ := headD_cons B.high 0 G (by rw [← hjoin2]; exact c2) (lt_of_le_of_lt hGm hgmax)
    exact hout e (List.mem_append_right _ he) h1 h2
  push Not at c1 c2
  obtain ⟨e, he, h1, h2⟩ := headD_cons B.core 0 G c1 c2
  obtain ⟨hbud, hint⟩ := hcore e he
  have hrange : B.core.headD 0 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ lastI (B.core.headD 0) B.core.tail := by
    cases hc : B.core with
    | nil => rw [hc] at he; simp [pairs] at he
    | cons b br => rw [hc] at he hasc; exact (ascending_pairs br b hasc).2 e he
  let bs : ℕ × List Tup → ℤ := fun ty => (bestO (e.1 + e.2) ((ty.2.map B.P.so).headD default) (ty.2.map B.P.so)).score (e.1 + e.2)
  have htops : List.Forall₂ (fun ty b => IsTop (8 * B.P.H) B.P.mu g (e.1 + e.2) ty.2 b) a.tys (a.tys.map bs) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro ty hty t ht
    have h3 := (bestO_ge (e.1 + e.2) (ty.2.map B.P.so) ((ty.2.map B.P.so).headD default)).2 _ (List.mem_map_of_mem ht)
    refine le_trans (le_of_eq ?_) h3
    obtain ⟨g1, g2⟩ := hinv.good ty hty t ht
    have : g t.a t.c = gOf B.P.L t.a t.c := gTab_eq htab g1 g2
    unfold scT SO.score Par.so; rw [this]
  have hl1 : B.K.lam1 ≤ e.1 + e.2 := by show 2 * B.core.headD 0 ≤ _; linarith [hrange.1, hrange.2.1]
  have hl2 : e.1 + e.2 ≤ B.K.lam2 := by show _ ≤ 2 * lastI (B.core.headD 0) B.core.tail; linarith [hrange.2.2, hrange.2.1]
  obtain ⟨_, hfine⟩ := hinv.core _ hl1 hl2 _ htops
  set srt := a.tys.mergeSort fun x y => Nat.ble x.2.length y.2.length with hsrt
  have hsp : a.tys.Perm srt := (List.mergeSort_perm _ _).symm
  have hbudeq : budOf B.P (finalTys B.P a) a.dd e.1 e.2 = total a.tys (a.tys.map bs) + 8 * B.P.H * a.dd + 32 * B.P.H * B.P.mu - e.1 * e.2 - 64 * B.P.H * B.P.T := by
    unfold budOf finalTys
    rw [← hsrt, List.map_map]
    have e1 : ((srt.map ((fun ty : ℕ × List SO => (ty.1 : ℤ) * (bestO (e.1 + e.2) (ty.2.headD default) ty.2).score (e.1 + e.2)) ∘ fun ty : ℕ × List Tup => (ty.1, ty.2.map B.P.so))).sum) =
        (a.tys.map fun ty => (ty.1 : ℤ) * bs ty).sum := (hsp.symm.map _).sum_eq
    have e2 : ∀ tys : List (ℕ × List Tup), (tys.map fun ty => (ty.1 : ℤ) * bs ty).sum = total tys (tys.map bs) := by
      intro tys; induction tys with
      | nil => rfl
      | cons ty tys ih => simp only [total, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; rw [ih]
    rw [e1, e2]
  have hch0 := hchord _ _ h1 h2
  rcases hfine with ⟨sel, s1, sh, s2, s3, s4⟩ | hbad
  swap
  · exfalso
    have : B.K.drop = B.drop := rfl
    rw [hbudeq] at hbud; rw [this] at hbad; linarith
  obtain ⟨sel', t1, t2⟩ := perm_sel hsp sel s1
  have hsel : List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ o ∈ l, o ∈ ty.2) (finalTys B.P a) (sel'.map fun l => l.map B.P.so) := by
    unfold finalTys
    rw [← hsrt, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact t1.imp fun ty l h => ⟨by simpa using h.1, fun o ho => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho; exact List.mem_map_of_mem (h.2 t ht)⟩
  have hflat : (sel'.map fun l => l.map B.P.so).flatten.Perm ((List.zipWith (fun t b => t.shift b) ch.reverse sh).map B.P.so) := by
    rw [← List.map_flatten]; exact (t2.trans s3).map _
  have sums : ∀ {M : Type} [AddCommMonoid M] (f : SO → M), ((sel'.map fun l => l.map B.P.so).flatten.map f).sum =
      ((List.zipWith (fun t b => t.shift b) ch.reverse sh).map fun t => f (B.P.so t)).sum := by
    intro M _ f; rw [(hflat.map f).sum_eq, List.map_map]; rfl
  have q1 : ((sel'.map fun l => l.map B.P.so).flatten.map (·.D)).sum = 4 := by
    rw [sums, shift_sum _ (fun _ _ => rfl) _ _ s2, (hrev.map _).sum_eq]; exact hD
  have q2 : ((sel'.map fun l => l.map B.P.so).flatten.map (·.B)).sum % 2 = 0 := by
    rw [sums, shift_sum _ (fun _ _ => rfl) _ _ s2, (hrev.map _).sum_eq]; exact hB
  have q3 : ((sel'.map fun l => l.map B.P.so).flatten.map fun o => (o.g : ℤ)).sum = G := by
    rw [sums, shift_sum _ (fun _ _ => rfl) _ _ s2, (hrev.map _).sum_eq]; rfl
  have q4 : ((sel'.map fun l => l.map B.P.so).flatten.map (·.d)).sum = (ch.map (·.d)).sum - a.dd := by
    rw [sums]
    have := shift_sum_d ch.reverse sh s2
    rw [(hrev.map _).sum_eq, s4] at this; exact this
  have q5 : ((sel'.map fun l => l.map B.P.so).flatten.map (·.code)).sum = codeSum B.P.bits (ch.map fun t => (t.a, t.c)) := by
    rw [sums, shift_sum _ (fun _ _ => rfl) _ _ s2, (hrev.map _).sum_eq]
    unfold codeSum; rw [List.map_map]; rfl
  have q6 : ((sel'.map fun l => l.map B.P.so).flatten.map (·.y)).sum = 8 * B.P.H * ((ch.map (·.d)).sum - a.dd) - 32 * B.P.H * B.P.mu := by
    rw [sums]
    have : ∀ l : List Tup, (l.map fun t => (B.P.so t).y).sum = 8 * B.P.H * ((l.map (·.d)).sum - B.P.mu * (l.map (·.D)).sum) := by
      intro l; induction l with
      | nil => simp
      | cons t l ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, Par.so]; ring
    rw [this]
    have h3 := shift_sum_d ch.reverse sh s2
    have h4 := shift_sum (fun t => t.D) (fun _ _ => rfl) ch.reverse sh s2
    rw [(hrev.map _).sum_eq, s4] at h3
    rw [(hrev.map _).sum_eq, hD] at h4
    rw [h3, h4]; ring
  obtain ⟨d, hd, lam, hex⟩ := interval_sound hint hsel q1 q2 (by
    rw [q3, q6]; rw [hS] at hch0; linarith)
  refine ⟨d, by rw [q4] at hd; linarith, lam, ?_⟩
  rw [q5] at hex; exact hex

/-- **Upper bound from the check for larger `n`.** -/
theorem upper_bound_big {n : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {B : BigData} (h : upperBig B n = true)
    {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card < B.P.T := by
  unfold upperBig at h
  split at h
  · simp at h
  rename_i a hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hH, hHL⟩, hLc⟩, hT4⟩, htab⟩, hlen⟩, hlow⟩, hjoin1⟩, hjoin2⟩, hgmax⟩, hasc⟩, hdrop⟩, houter⟩, hcore⟩ := h
  unfold BigData.run at hrun
  rw [repsF_eq] at hrun hlen
  exact upper_bound_acc hn hn16 (.refl _) hrun hH hHL hLc hT4 htab hlen hlow hjoin1 hjoin2 hgmax hasc hdrop houter hcore hF hR

end Fences
