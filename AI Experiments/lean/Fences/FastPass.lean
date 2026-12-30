import Fences.FastCand
import Fences.FastKey
import Fences.UpperBig

/-!
# The upper bound from the fast pass

`upper_bound_fast`: if all parts of the pass (`partF`), the scores of the types (`finF`) and the core intervals (`coreOK`) are checked,
every region of every `n`-omino fence has fewer than `B.P.T` cells (`n ≤ 31`).
-/

namespace Fences.Fast
open Finset

/-! ### Counting types -/

def base (C : List Tup) : ℤ := (C.headD default).d
def norm (C : List Tup) : List Tup := C.map (·.shift (base C))
def expand (T : List (List Tup × ℕ)) : List (List Tup) := T.flatMap fun e => List.replicate e.2 e.1

/-- `r` = number of pieces for each list of options -/
structure Counts (Cs : List (List Tup)) (T : List (List Tup × ℕ)) (dd : ℤ) : Prop where
  perm : (Cs.map norm).Perm (expand T)
  dd : (Cs.map base).sum = dd

theorem expand_perm {T T' : List (List Tup × ℕ)} (h : T.Perm T') : (expand T).Perm (expand T') := h.flatMap_right _

theorem filter_self {T : List (List Tup × ℕ)} {k : List Tup} (h : ∀ e ∈ T, e.1 ≠ k) : T.filter (fun p => !(k == p.1)) = T := by
  rw [List.filter_eq_self]; intro e he; simpa using fun e' => h e he e'.symm

theorem add_counts {s : TSt} {Cs : List (List Tup)} (h : Counts Cs s.m.toList s.dd) (C : List Tup) :
    Counts (C :: Cs) (s.add C).m.toList (s.add C).dd := by
  have hadd : s.add C = ⟨s.m.insert (norm C) (s.m.getD (norm C) 0 + 1), s.dd + base C, s.ok⟩ := rfl
  rw [hadd]
  refine ⟨?_, by simp only [List.map_cons, List.sum_cons, h.dd]; ring⟩
  simp only
  refine List.Perm.trans ?_ (expand_perm (Std.HashMap.toList_insert_perm (m := s.m) (k := norm C) (v := s.m.getD (norm C) 0 + 1)).symm)
  have e1 : ∀ (k : List Tup) (v : ℕ) (T : List (List Tup × ℕ)), expand ((k, v) :: T) = List.replicate v k ++ expand T := fun _ _ _ => rfl
  rw [e1, List.replicate_succ, List.map_cons, List.cons_append]
  refine List.Perm.cons _ (h.perm.trans ?_)
  have hdis := Std.HashMap.distinct_keys_toList (m := s.m)
  have hmem : ∀ k v, (k, v) ∈ s.m.toList ↔ s.m[k]? = some v := fun k v => Std.HashMap.mem_toList_iff_getElem?_eq_some
  have hgd : ∀ v, (norm C, v) ∈ s.m.toList → s.m.getD (norm C) 0 = v := by
    intro v hv; rw [Std.HashMap.getD_eq_getD_getElem?, (hmem _ _).mp hv]; rfl
  have hno : (∀ v, (norm C, v) ∉ s.m.toList) → s.m.getD (norm C) 0 = 0 := by
    intro hv; rw [Std.HashMap.getD_eq_getD_getElem?]
    cases h' : s.m[norm C]? with
    | none => rfl
    | some v => exact absurd ((hmem _ _).mpr h') (hv v)
  generalize s.m.getD (norm C) 0 = v0 at *
  generalize s.m.toList = T at *
  clear hmem hadd h
  generalize norm C = k at *
  induction T with
  | nil => rw [hno (by simp)]; exact List.Perm.refl _
  | cons e T ih =>
      rw [List.pairwise_cons] at hdis
      obtain ⟨k', v'⟩ := e
      by_cases hk : k' = k
      · subst hk
        rw [hgd v' (by simp)]
        have : ((k', v') :: T).filter (fun p => !(k' == p.1)) = T := by
          rw [List.filter_cons]; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
          refine filter_self fun e he e' => ?_
          have := hdis.1 e he; simp [e'] at this
        simp only [decide_not, Bool.decide_eq_true] at this ⊢
        rw [this, e1]
      · have : ((k', v') :: T).filter (fun p => !(k == p.1)) = (k', v') :: T.filter (fun p => !(k == p.1)) := by
          rw [List.filter_cons]; simp [Ne.symm hk]
        simp only [decide_not, Bool.decide_eq_true] at this ih ⊢
        rw [this, e1, e1]
        have h2 := ih hdis.2 (fun v hv => hgd v (List.mem_cons_of_mem _ hv)) (fun hv => hno fun v hv' => by
          rcases List.mem_cons.mp hv' with h | h
          · exact hk (by simp only [Prod.mk.injEq] at h; exact h.1.symm)
          · exact hv v h)
        refine (h2.append_left _).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _

/-- one step of the pass -/
def stepP (w : Array ℕ) (A δ n : ℕ) (a : TSt) (L : List Cell) : TSt :=
  if accept n L then (match candL w A δ L with | none => ⟨a.m, a.dd, false⟩ | some C => a.add C) else a

/-- the polyominoes visited from the states `T` -/
def vis (k : ℕ) (T : List GSt) : List (List Cell) := T.flatMap fun s => genL k s.un s.B s.cur

theorem pass_eq (w : Array ℕ) (A δ n k : ℕ) (T : List GSt) : pass w A δ n k T = (vis k T).foldl (stepP w A δ n) ⟨{}, 0, true⟩ := by
  unfold pass vis
  generalize (⟨{}, 0, true⟩ : TSt) = a
  induction T generalizing a with
  | nil => rfl
  | cons s T ih =>
      rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih, genF_eq]; rfl

theorem pass_counts {w : Array ℕ} {A δ n : ℕ} : ∀ (V : List (List Cell)) (a : TSt) (Cs : List (List Tup)), Counts Cs a.m.toList a.dd →
    (V.foldl (stepP w A δ n) a).ok = true → a.ok = true ∧ ∃ Cs', List.Forall₂ (fun L C => candL w A δ L = some C) (V.filter (accept n)) Cs' ∧
      Counts (Cs'.reverse ++ Cs) (V.foldl (stepP w A δ n) a).m.toList (V.foldl (stepP w A δ n) a).dd := by
  intro V; induction V with
  | nil => intro a Cs h hok; exact ⟨hok, [], .nil, by simpa using h⟩
  | cons L V ih =>
      intro a Cs h hok
      rw [List.foldl_cons] at hok ⊢
      by_cases hac : accept n L = true
      · rw [List.filter_cons, ite_eq_left hac]
        cases hC : candL w A δ L with
        | none =>
            have e : stepP w A δ n a L = ⟨a.m, a.dd, false⟩ := by unfold stepP; rw [ite_eq_left hac, hC]
            rw [e] at hok
            exact absurd (ih ⟨a.m, a.dd, false⟩ Cs h hok).1 (by simp)
        | some C =>
            have e : stepP w A δ n a L = a.add C := by unfold stepP; rw [ite_eq_left hac, hC]
            rw [e] at hok ⊢
            obtain ⟨h1, Cs', h2, h3⟩ := ih _ _ (add_counts h C) hok
            exact ⟨h1, C :: Cs', .cons hC h2, by simpa using h3⟩
      · have e : stepP w A δ n a L = a := by unfold stepP; rw [ite_eq_right hac]
        rw [e] at hok ⊢
        rw [List.filter_cons, ite_eq_right hac]
        exact ih _ _ h hok

/-- meaning of one checked part -/
theorem partF_spec {Lr : List Cls} {A δ n k0 p q : ℕ} {r : Res} (h : partF Lr A δ n k0 p q r = true) :
    ∃ Cs, List.Forall₂ (fun L C => candL (wTab Lr) A δ L = some C) ((vis (n - k0) (((genS k0 start).take q).drop p)).filter (accept n)) Cs ∧ Counts Cs r.1 r.2 := by
  unfold partF sameRes at h
  rw [pass_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hok, hnd⟩, hdd⟩, hsz⟩, hall⟩ := h
  obtain ⟨_, Cs, h1, h2⟩ := pass_counts _ ⟨{}, 0, true⟩ [] ⟨by simp [expand], rfl⟩ hok
  generalize (vis (n - k0) (((genS k0 start).take q).drop p)).foldl (stepP (wTab Lr) A δ n) ⟨{}, 0, true⟩ = s at *
  refine ⟨Cs, h1, ?_⟩
  rw [List.append_nil] at h2
  have hp : r.1.Perm s.m.toList := by
    have hsub : r.1 ⊆ s.m.toList := by
      intro e he; exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (hall e he)
    have hnd' : r.1.Nodup := List.Nodup.of_map _ hnd
    exact (hnd'.subperm hsub).perm_of_length_le (by rw [Std.HashMap.length_toList, hsz])
  refine ⟨?_, ?_⟩
  · exact (((List.reverse_perm Cs).symm.map _).trans h2.perm).trans (expand_perm hp.symm)
  · rw [← hdd, ← h2.dd, ((List.reverse_perm Cs).map _).sum_eq]

/-! ### `m` equal pieces -/

/-- `Acc.add` for a list that may be empty -/
def addKey (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (K : Core) (a : Acc) : List Tup → Acc
  | [] => a
  | t0 :: os => a.add h8 mu g K t0 os

theorem bumpM_one (L : List Tup) : ∀ tys, bumpM 1 L tys = bump L tys := by
  intro tys; induction tys with
  | nil => rfl
  | cons e r ih => obtain ⟨c, M⟩ := e; unfold bumpM bump; rw [ih]

theorem bump_bumpM (m : ℕ) (L : List Tup) : ∀ tys, bump L (bumpM m L tys) = bumpM (m + 1) L tys := by
  intro tys; induction tys with
  | nil => simp [bumpM, bump]
  | cons e r ih =>
      obtain ⟨c, M⟩ := e
      by_cases h : L = M
      · simp only [bumpM, h, ite_true, bump]; rw [add_assoc]
      · simp only [bumpM, h, ite_false, bump]; rw [ih]

theorem zip_add (f : ℤ → ℤ) (m : ℕ) : ∀ xs ys : List ℤ, List.zipWith (fun s lam => s + f lam) (List.zipWith (fun s lam => s + (m : ℤ) * f lam) xs ys) ys =
    List.zipWith (fun s lam => s + ((m + 1 : ℕ) : ℤ) * f lam) xs ys := by
  intro xs; induction xs with
  | nil => intro ys; simp
  | cons x xs ih =>
      intro ys; cases ys with
      | nil => simp
      | cons y ys => simp only [List.zipWith_cons_cons, ih]; congr 1; push_cast; ring

theorem addM_one (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (K : Core) (a : Acc) (t0 : Tup) (os : List Tup) : addM h8 mu g K a t0 os 1 = a.add h8 mu g K t0 os := by
  unfold addM Acc.add; simp only [bumpM_one, Nat.cast_one, one_mul]

theorem addM_succ (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (K : Core) (a : Acc) (t0 : Tup) (os : List Tup) (m : ℕ) :
    (addM h8 mu g K a t0 os m).add h8 mu g K t0 os = addM h8 mu g K a t0 os (m + 1) := by
  unfold addM Acc.add
  simp only [bump_bumpM, Acc.mk.injEq, true_and]
  refine ⟨by push_cast; ring, zip_add _ _ _ _, by push_cast; ring⟩

theorem accT_eq (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (K : Core) : ∀ (T : List (List Tup × ℕ)) (a : Acc), (∀ e ∈ T, e.2 ≠ 0) →
    accT h8 mu g K T a = (expand T).foldl (addKey h8 mu g K) a := by
  intro T; induction T with
  | nil => intro a _; rfl
  | cons e T ih =>
      intro a h
      have h1 : expand (e :: T) = List.replicate e.2 e.1 ++ expand T := rfl
      rw [h1, List.foldl_append, ← ih _ fun e he => h e (List.mem_cons_of_mem _ he)]
      show accT h8 mu g K T _ = _
      congr 1
      obtain ⟨L, m⟩ := e
      have hm : m ≠ 0 := h (L, m) (by simp)
      cases L with
      | nil =>
          simp only
          clear * -
          induction m with
          | zero => rfl
          | succ m ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
      | cons t0 os =>
          simp only
          obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          clear hm h h1
          induction m with
          | zero => rw [addM_one]; rfl
          | succ m ih => rw [← addM_succ, ih, List.replicate_succ' (n := m + 1), List.foldl_append]; rfl

/-! ### The invariant for omitted options -/

section
variable (h8 mu : ℤ) (g : ℕ → ℕ → ℕ) (K : Core)

/-- `t` is worse than `c` for all `λ`, in the core by more than `drop` -/
structure Weak (c t : Tup) : Prop where
  wg : g t.a t.c ≤ g c.a c.c
  outer : ∀ lam ∈ K.outer, scT h8 mu g lam t ≤ scT h8 mu g lam c
  core : ∀ lam, K.lam1 ≤ lam → lam ≤ K.lam2 → scT h8 mu g lam t + K.drop < scT h8 mu g lam c

def DomS (C : List Tup) (t : Tup) : Prop := t ∈ C ∨ ∃ c ∈ C, Weak h8 mu g K c t
end

theorem inv_replace {h8 mu : ℤ} {g : ℕ → ℕ → ℕ} {K : Core} {A : ℕ} (hdrop : 0 ≤ K.drop) {a : Acc} {ch : List Tup} {c t : Tup}
    (h : Inv h8 mu g K A a (c :: ch)) (hw : Weak h8 mu g K c t) : Inv h8 mu g K A a (t :: ch) := by
  refine ⟨h.good, ?_, ?_, ?_⟩
  · have := h.gmax; have h1 : (g t.a t.c : ℤ) ≤ g c.a c.c := by exact_mod_cast hw.wg
    simp only [List.map_cons, List.sum_cons] at this ⊢; linarith
  · have hz : ∀ (xs ys : List ℤ), (∀ lam ∈ ys, scT h8 mu g lam t ≤ scT h8 mu g lam c) → List.Forall₂ (fun s lam => ((c :: ch).map (scT h8 mu g lam)).sum ≤ s) xs ys →
        List.Forall₂ (fun s lam => ((t :: ch).map (scT h8 mu g lam)).sum ≤ s) xs ys := by
      intro xs ys hl h
      induction h with
      | nil => exact .nil
      | cons h1 _ ih =>
          refine .cons ?_ (ih fun lam hlam => hl lam (List.mem_cons_of_mem _ hlam))
          have := hl _ List.mem_cons_self
          simp only [List.map_cons, List.sum_cons] at h1 ⊢; linarith
    exact hz _ _ hw.outer h.outer
  · intro lam h1 h2 tops ht
    obtain ⟨h3, _⟩ := h.core lam h1 h2 tops ht
    have h4 := hw.core lam h1 h2
    simp only [List.map_cons, List.sum_cons] at h3 ⊢
    exact ⟨by linarith, .inr (by linarith)⟩

theorem foldK_inv {h8 mu : ℤ} {g : ℕ → ℕ → ℕ} {K : Core} {A : ℕ} (hdrop : 0 ≤ K.drop) : ∀ (Z : List (List Tup × Tup)) (a : Acc) (ch : List Tup),
    (∀ z ∈ Z, (∀ t ∈ z.1, t.a ≤ A ∧ t.c ≤ t.a) ∧ DomS h8 mu g K z.1 z.2) → Inv h8 mu g K A a ch →
    Inv h8 mu g K A ((Z.map (·.1)).foldl (addKey h8 mu g K) a) ((Z.map (·.2)).reverse ++ ch) := by
  intro Z; induction Z with
  | nil => intro a ch _ h; exact h
  | cons z Z ih =>
      intro a ch hz h
      obtain ⟨h1, h2⟩ := hz z (by simp)
      have key : Inv h8 mu g K A (addKey h8 mu g K a z.1) (z.2 :: ch) := by
        obtain ⟨C, t⟩ := z
        cases C with
        | nil => rcases h2 with h2 | ⟨c, hc, _⟩ <;> simp at *
        | cons t0 os =>
            rcases h2 with h2 | ⟨c, hc, hw⟩
            · exact add_inv hdrop h h1 h2
            · exact inv_replace hdrop (add_inv hdrop h h1 hc) hw
      have := ih _ _ (fun z hz' => hz z (List.mem_cons_of_mem _ hz')) key
      simpa using this

theorem shift_shift (t : Tup) (b c : ℤ) : (t.shift b).shift c = t.shift (b + c) := by simp only [Tup.shift, Tup.mk.injEq, true_and]; ring

theorem zip_shift : ∀ (ch : List Tup) (bs sh : List ℤ), bs.length = ch.length → sh.length = ch.length →
    List.zipWith (fun t b => t.shift b) (List.zipWith (fun t b => t.shift b) ch bs) sh = List.zipWith (fun t b => t.shift b) ch (List.zipWith (· + ·) bs sh)
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | t :: ch, b :: bs, c :: sh, h1, h2 => by
      simp only [List.zipWith_cons_cons, shift_shift]
      rw [zip_shift ch bs sh (by simpa using h1) (by simpa using h2)]

/-- the choices were shifted by `bs`: add the shifts -/
theorem inv_shift {h8 mu : ℤ} {g : ℕ → ℕ → ℕ} {K : Core} {A : ℕ} {a : Acc} {ch : List Tup} {bs : List ℤ} (hl : bs.length = ch.length)
    (h : Inv h8 mu g K A a (List.zipWith (fun t b => t.shift b) ch bs)) :
    Inv h8 mu g K A ⟨a.tys, a.dd + bs.sum, a.outer.map (· + h8 * bs.sum), a.gmax⟩ ch := by
  have hs : ∀ (lam : ℤ) (ch : List Tup) (bs : List ℤ), bs.length = ch.length →
      ((List.zipWith (fun t b => t.shift b) ch bs).map (scT h8 mu g lam)).sum = (ch.map (scT h8 mu g lam)).sum - h8 * bs.sum := by
    intro lam ch; induction ch with
    | nil => intro bs h; have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h); subst this; simp
    | cons t ch ih =>
        intro bs h; cases bs with
        | nil => simp at h
        | cons b bs => simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]; rw [ih bs (by simpa using h), scT_shift]; ring
  refine ⟨h.good, ?_, ?_, ?_⟩
  · have := h.gmax; rwa [shift_sum (fun t => (g t.a t.c : ℤ)) (fun _ _ => rfl) ch bs hl] at this
  · rw [List.forall₂_map_left_iff]
    refine h.outer.imp fun s lam h1 => ?_
    rw [hs lam ch bs hl] at h1; linarith
  · intro lam h1 h2 tops ht
    obtain ⟨h3, h4⟩ := h.core lam h1 h2 tops ht
    rw [hs lam ch bs hl] at h3 h4
    refine ⟨by simp only; linarith, ?_⟩
    rcases h4 with ⟨sel, s1, sh, s2, s3, s4⟩ | h4
    · left
      refine ⟨sel, s1, List.zipWith (· + ·) bs sh, by simp [hl] at s2 ⊢; omega, ?_, ?_⟩
      · refine s3.trans (List.Perm.of_eq ?_)
        exact zip_shift ch bs sh hl (by simpa [hl] using s2)
      · have : ∀ (bs sh : List ℤ), sh.length = bs.length → (List.zipWith (· + ·) bs sh).sum = sh.sum + bs.sum := by
          intro bs; induction bs with
          | nil => intro sh h; have : sh = [] := List.eq_nil_of_length_eq_zero (by simpa using h); subst this; simp
          | cons b bs ih => intro sh h; cases sh with
            | nil => simp at h
            | cons c sh => simp only [List.zipWith_cons_cons, List.sum_cons]; rw [ih sh (by simpa using h)]; ring
        rw [this bs sh (by simp [hl] at s2 ⊢; omega), s4]
    · right; simp only; linarith

/-! ### From the invariant to an excluded multiset -/

/-- last part of the proof of `upper_bound_acc` -/
theorem finish {B : BigData} {a : Acc} {ch : List Tup} {g : ℕ → ℕ → ℕ} (hg : g = fun a c => (gTab B.P.L B.A).getD (idx a c) 0)
    (hinv : Inv (8 * B.P.H) B.P.mu g B.K B.A a ch.reverse) (hchg : ∀ t ∈ ch, t.a ≤ B.A ∧ t.c ≤ t.a)
    (hD : (ch.map (·.D)).sum = 4) (hB : (ch.map (·.B)).sum % 2 = 0)
    (hT : 64 * (B.P.H : ℤ) * B.P.T ≤ (ch.map fun t => (gOf B.P.L t.a t.c : ℤ)).sum ^ 2 + 8 * B.P.H * (ch.map (·.d)).sum)
    (htab : gTabOK B.P.L B.A (gTab B.P.L B.A) = true)
    (hlow : B.low.headD 1 ≤ 0) (hjoin1 : lastI (B.low.headD 1) B.low.tail = B.core.headD 0)
    (hjoin2 : lastI (B.core.headD 0) B.core.tail = B.high.headD 0) (hgmax : a.gmax < lastI (B.high.headD 0) B.high.tail)
    (hasc : ascending B.core = true)
    (houter : ∀ e ∈ a.outer.zip (pairs B.low ++ pairs B.high), e.1 - e.2.1 * e.2.2 + 32 * B.P.H * B.P.mu < 64 * B.P.H * B.P.T)
    (hcore : ∀ e ∈ pairs B.core, ∃ srt : List (ℕ × List Tup), a.tys.Perm srt ∧ budOf B.P (srt.map fun ty => (ty.1, ty.2.map B.P.so)) a.dd e.1 e.2 ≤ B.drop ∧
      (interval B.P B.A B.R B.cert (srt.map fun ty => (ty.1, ty.2.map B.P.so)) a.dd e.1 e.2).1 = true) :
    ∃ d, (ch.map (·.d)).sum ≤ d ∧ ∃ lam, exclA (decodeCode B.P.bits B.A (codeSum B.P.bits (ch.map fun t => (t.a, t.c)))) d B.P.T lam = true := by
  have hrev : ch.reverse.Perm ch := List.reverse_perm ch
  have hgg : ∀ t ∈ ch, g t.a t.c = gOf B.P.L t.a t.c := fun t ht => by rw [hg]; exact gTab_eq htab (hchg t ht).1 (hchg t ht).2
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
  obtain ⟨srt, hsp, hbud, hint⟩ := hcore e he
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
    have : g t.a t.c = gOf B.P.L t.a t.c := by rw [hg]; exact gTab_eq htab g1 g2
    unfold scT SO.score Par.so; rw [this]
  have hl1 : B.K.lam1 ≤ e.1 + e.2 := by show 2 * B.core.headD 0 ≤ _; linarith [hrange.1, hrange.2.1]
  have hl2 : e.1 + e.2 ≤ B.K.lam2 := by show _ ≤ 2 * lastI (B.core.headD 0) B.core.tail; linarith [hrange.2.2, hrange.2.1]
  obtain ⟨_, hfine⟩ := hinv.core _ hl1 hl2 _ htops
  have hbudeq : budOf B.P (srt.map fun ty => (ty.1, ty.2.map B.P.so)) a.dd e.1 e.2 = total a.tys (a.tys.map bs) + 8 * B.P.H * a.dd + 32 * B.P.H * B.P.mu - e.1 * e.2 - 64 * B.P.H * B.P.T := by
    unfold budOf
    rw [List.map_map]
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
  have hsel : List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ o ∈ l, o ∈ ty.2) (srt.map fun ty => (ty.1, ty.2.map B.P.so)) (sel'.map fun l => l.map B.P.so) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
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

end Fences.Fast
