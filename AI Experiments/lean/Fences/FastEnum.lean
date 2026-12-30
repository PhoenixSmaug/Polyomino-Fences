import Fences.Lower
import Fences.ComputeFast

/-!
# Completeness of the enumeration

`gen_complete`: every `n`-omino is congruent to a polyomino that `genF` visits and `accept` accepts.
-/

namespace Fences.Fast
open Finset

/-! ### The mask -/

/-- cells with a number in the mask -/
def Rg (c : Cell) : Prop := 0 ≤ c.2 ∧ -32 ≤ c.1 ∧ c.1 < 32

theorem bitOf_inj {c d : Cell} (hc : Rg c) (hd : Rg d) (h : bitOf c = bitOf d) : c = d := by
  obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := d
  unfold Rg at hc hd; unfold bitOf at h; simp only at hc hd h
  ext <;> simp only <;> omega

/-- untried cells and mask belong together -/
structure Sane (s : List Cell × ℕ) : Prop where
  nd : s.1.Nodup
  bit : ∀ c ∈ s.1, s.2.testBit (bitOf c) = true
  rg : ∀ c ∈ s.1, Rg c

theorem push1_spec {c : Cell} (hc : after c = true → Rg c) {s : List Cell × ℕ} (hs : Sane s) : Sane (push1 c s) ∧
    (∀ d ∈ s.1, d ∈ (push1 c s).1) ∧ (∀ i, s.2.testBit i = true → (push1 c s).2.testBit i = true) ∧
    (after c = true → (push1 c s).2.testBit (bitOf c) = true) ∧
    (∀ d, Rg d → (push1 c s).2.testBit (bitOf d) = true → s.2.testBit (bitOf d) = true ∨ d ∈ (push1 c s).1) ∧
    (∀ d ∈ (push1 c s).1, d ∈ s.1 ∨ s.2.testBit (bitOf d) = false) := by
  unfold push1
  by_cases h : (after c && !s.2.testBit (bitOf c)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hb : ∀ i, (s.2 ||| 1 <<< bitOf c).testBit i = (s.2.testBit i || decide (bitOf c = i)) := by
      intro i; rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    refine ⟨⟨?_, ?_, ?_⟩, fun d hd => List.mem_cons_of_mem _ hd, fun i hi => by rw [hb, hi]; rfl, fun _ => by rw [hb]; simp, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hs.nd⟩
      have := hs.bit c hm; rw [h.2] at this; exact absurd this (by simp)
    · intro d hd; rw [hb]
      rcases List.mem_cons.mp hd with rfl | hd
      · simp
      · rw [hs.bit d hd]; rfl
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd; exacts [hc h.1, hs.rg d hd]
    · intro d hd hdb
      rw [hb, Bool.or_eq_true, decide_eq_true_eq] at hdb
      rcases hdb with hdb | hdb
      · exact .inl hdb
      · right; rw [← bitOf_inj (hc h.1) hd hdb]; simp
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd; exacts [.inr h.2, .inl hd]
  · rw [ite_eq_right h]
    refine ⟨hs, fun d hd => hd, fun i hi => hi, fun ha => ?_, fun d _ hd => .inl hd, fun d hd => .inl hd⟩
    rw [ha] at h; simpa using h

/-- what `pushN` does -/
structure PushOK (c : Cell) (s r : List Cell × ℕ) : Prop where
  sane : Sane r
  sub : ∀ d ∈ s.1, d ∈ r.1
  mono : ∀ i, s.2.testBit i = true → r.2.testBit i = true
  nb : ∀ d, Adj4 c d → after d = true → r.2.testBit (bitOf d) = true
  new : ∀ d, Rg d → r.2.testBit (bitOf d) = true → s.2.testBit (bitOf d) = true ∨ d ∈ r.1
  old : ∀ d ∈ r.1, d ∈ s.1 ∨ s.2.testBit (bitOf d) = false

theorem pushN_spec {c : Cell} (h1 : -31 ≤ c.1) (h2 : c.1 < 31) {s : List Cell × ℕ} (hs : Sane s) : PushOK c s (pushN c s) := by
  have hr : ∀ d : Cell, Adj4 c d → after d = true → Rg d := by
    intro d hd ha
    simp only [after, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases adj4_iff.mp hd with rfl | rfl | rfl | rfl <;> simp only [Rg] at * <;> omega
  have a1 : Adj4 c (c.1, c.2 - 1) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  have a2 : Adj4 c (c.1, c.2 + 1) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  have a3 : Adj4 c (c.1 - 1, c.2) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  have a4 : Adj4 c (c.1 + 1, c.2) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  obtain ⟨s1, p1, q1, r1, t1, u1⟩ := push1_spec (hr _ a1) hs
  obtain ⟨s2, p2, q2, r2, t2, u2⟩ := push1_spec (hr _ a2) s1
  obtain ⟨s3, p3, q3, r3, t3, u3⟩ := push1_spec (hr _ a3) s2
  obtain ⟨s4, p4, q4, r4, t4, u4⟩ := push1_spec (hr _ a4) s3
  have nf : ∀ {m m' : ℕ} {i : ℕ}, (∀ i, m.testBit i = true → m'.testBit i = true) → m'.testBit i = false → m.testBit i = false := by
    intro m m' i h h'
    by_contra hc; rw [Bool.not_eq_false] at hc; rw [h i hc] at h'; exact absurd h' (by simp)
  refine ⟨s4, fun d hd => p4 _ (p3 _ (p2 _ (p1 _ hd))), fun i hi => q4 _ (q3 _ (q2 _ (q1 _ hi))), ?_, ?_, ?_⟩
  · intro d hd ha
    have e : d = (c.1 + 1, c.2) ∨ d = (c.1 - 1, c.2) ∨ d = (c.1, c.2 + 1) ∨ d = (c.1, c.2 - 1) := by
      have := adj4_iff.mp hd
      obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := d
      simp only [Prod.mk.injEq] at this ⊢; omega
    rcases e with e | e | e | e <;> rw [e] at ha ⊢
    · exact r4 ha
    · exact q4 _ (r3 ha)
    · exact q4 _ (q3 _ (r2 ha))
    · exact q4 _ (q3 _ (q2 _ (r1 ha)))
  · intro d hd hb
    rcases t4 d hd hb with hb | hb
    · rcases t3 d hd hb with hb | hb
      · rcases t2 d hd hb with hb | hb
        · rcases t1 d hd hb with hb | hb
          · exact .inl hb
          · exact .inr (p4 _ (p3 _ (p2 _ hb)))
        · exact .inr (p4 _ (p3 _ hb))
      · exact .inr (p4 _ hb)
    · exact .inr hb
  · intro d hd
    rcases u4 d hd with hd | hd
    · rcases u3 d hd with hd | hd
      · rcases u2 d hd with hd | hd
        · exact u1 d hd
        · exact .inr (nf q1 hd)
      · exact .inr (nf q1 (nf q2 hd))
    · exact .inr (nf q1 (nf q2 (nf q3 hd)))

/-! ### The list of all visited polyominoes -/

def genL : ℕ → List Cell → ℕ → List Cell → List (List Cell)
  | 0, _, _, cur => [cur]
  | k + 1, un, B, cur => goL k (genL k) B cur un
where
  goL (k : ℕ) (rec : List Cell → ℕ → List Cell → List (List Cell)) (B : ℕ) (cur : List Cell) : List Cell → List (List Cell)
    | [] => []
    | c :: rest => (match k with
        | 0 => rec [] 0 (c :: cur)
        | _ + 1 => let s := pushN c (rest, B); rec s.1 s.2 (c :: cur)) ++ goL k rec B cur rest

theorem genF_eq {α : Type} (f : α → List Cell → α) : ∀ (k : ℕ) (un : List Cell) (B : ℕ) (cur : List Cell) (a : α),
    genF f k un B cur a = (genL k un B cur).foldl f a := by
  intro k; induction k with
  | zero => intro un B cur a; rfl
  | succ k ih =>
      intro un B cur a
      show genF.go k (genF f k) B cur un a = (genL.goL k (genL k) B cur un).foldl f a
      induction un generalizing a with
      | nil => rfl
      | cons c rest ihr =>
          unfold genF.go genL.goL
          rw [List.foldl_append, ihr]
          cases k with
          | zero => simp only [ih]
          | succ k => simp only [ih]

/-- the state can still be completed to `S` by `k` cells -/
structure Ext (S : Finset Cell) (k : ℕ) (un : List Cell) (B : ℕ) (cur : List Cell) : Prop where
  sane : Sane (un, B)
  nd : cur.Nodup
  sub : ∀ c ∈ cur, c ∈ S
  card : S.card = cur.length + k
  cbit : ∀ c ∈ cur, B.testBit (bitOf c) = true
  dis : ∀ c ∈ un, c ∉ cur
  seen : ∀ c ∈ S, c ∉ cur → B.testBit (bitOf c) = true → c ∈ un
  nb : ∀ c ∈ cur, ∀ d ∈ S, Adj4 c d → B.testBit (bitOf d) = true
  st : cur = [] → (0, 0) ∈ un

/-- conditions on the set `S` -/
structure Nrm (S : Finset Cell) : Prop where
  conn : Connected Adj4 S
  z : (0, 0) ∈ S
  aft : ∀ c ∈ S, after c = true
  rg : ∀ c ∈ S, -31 ≤ c.1 ∧ c.1 < 31

theorem Nrm.Rg {S : Finset Cell} (h : Nrm S) {c : Cell} (hc : c ∈ S) : Rg c := by
  have h1 := h.aft c hc; have h2 := h.rg c hc
  simp only [after, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  unfold Fast.Rg; omega

theorem ext_step {S : Finset Cell} (hS : Nrm S) {k : ℕ} {un : List Cell} {B : ℕ} {cur : List Cell} (h : Ext S (k + 1) un B cur) :
    ∃ l1 c rest, un = l1 ++ c :: rest ∧ Ext S k (pushN c (rest, B)).1 (pushN c (rest, B)).2 (c :: cur) := by
  classical
  -- an untried cell of `S`
  have hex : ∃ c ∈ un, c ∈ S := by
    by_cases hc : cur = []
    · exact ⟨_, h.st hc, hS.z⟩
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil cur hc
      obtain ⟨y, hyS, hyc⟩ : ∃ y ∈ S, y ∉ cur := by
        by_contra hcon; push Not at hcon
        have : S.card ≤ cur.toFinset.card := Finset.card_le_card fun y hy => List.mem_toFinset.mpr (hcon y hy)
        have h2 := List.toFinset_card_le cur
        have h3 := h.card; omega
      by_contra hcon; push Not at hcon
      have hin : ∀ z, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj4 a b) p z → z ∈ cur := by
        intro z hz; induction hz with
        | refl => exact hp
        | tail _ hs ih =>
            by_contra hb
            exact hcon _ (h.seen _ hs.2.1 hb (h.nb _ ih _ hs.2.1 hs.2.2)) hs.2.1
      exact hyc (hin y (hS.conn.2 p (h.sub p hp) y hyS))
  -- the first one
  have hfirst : ∀ un : List Cell, (∃ c ∈ un, c ∈ S) → ∃ l1 c rest, un = l1 ++ c :: rest ∧ c ∈ S ∧ ∀ x ∈ l1, x ∉ S := by
    intro un; induction un with
    | nil => rintro ⟨c, hc, _⟩; simp at hc
    | cons x un ih =>
        intro hx
        by_cases hxS : x ∈ S
        · exact ⟨[], x, un, rfl, hxS, by simp⟩
        · obtain ⟨l1, c, rest, e, h1, h2⟩ := ih (by
            obtain ⟨c, hc, h⟩ := hx
            rcases List.mem_cons.mp hc with rfl | hc
            · exact absurd h hxS
            · exact ⟨c, hc, h⟩)
          exact ⟨x :: l1, c, rest, by rw [e]; rfl, h1, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy; exacts [hxS, h2 y hy]⟩
  obtain ⟨l1, c, rest, e, hcS, hl1⟩ := hfirst un hex
  refine ⟨l1, c, rest, e, ?_⟩
  have hnd := h.sane.nd
  simp only [e] at hnd
  have hnd2 := (List.nodup_append.mp hnd).2.1
  have hsr : Sane (rest, B) := ⟨(List.nodup_cons.mp hnd2).2, fun d hd => h.sane.bit d (by simp only [e]; simp [hd]), fun d hd => h.sane.rg d (by simp only [e]; simp [hd])⟩
  have hp := pushN_spec (hS.rg c hcS).1 (hS.rg c hcS).2 hsr
  have hcB : B.testBit (bitOf c) = true := h.sane.bit c (by simp only [e]; simp)
  have hcc : c ∉ cur := h.dis c (by rw [e]; simp)
  refine ⟨hp.sane, List.nodup_cons.mpr ⟨hcc, h.nd⟩, ?_, by rw [h.card, List.length_cons]; ring, ?_, ?_, ?_, ?_, by simp⟩
  · intro d hd; rcases List.mem_cons.mp hd with rfl | hd; exacts [hcS, h.sub d hd]
  · intro d hd; rcases List.mem_cons.mp hd with rfl | hd; exacts [hp.mono _ hcB, hp.mono _ (h.cbit d hd)]
  · intro d hd hd'
    rcases hp.old d hd with h1 | h1
    · rcases List.mem_cons.mp hd' with rfl | hd'
      · exact (List.nodup_cons.mp hnd2).1 h1
      · exact h.dis d (by rw [e]; simp only at h1; simp [h1]) hd'
    · simp only at h1
      rcases List.mem_cons.mp hd' with rfl | hd'
      · rw [hcB] at h1; exact absurd h1 (by simp)
      · rw [h.cbit d hd'] at h1; exact absurd h1 (by simp)
  · intro d hd hdc hdb
    rw [List.mem_cons, not_or] at hdc
    rcases hp.new d (hS.Rg hd) hdb with h1 | h1
    · have := h.seen d hd hdc.2 h1
      rw [e, List.mem_append, List.mem_cons] at this
      rcases this with h2 | h2 | h2
      · exact absurd hd (hl1 d h2)
      · exact absurd h2 hdc.1
      · exact hp.sub d h2
    · exact h1
  · intro d hd x hx ha
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hp.nb x ha (hS.aft x hx)
    · exact hp.mono _ (h.nb d hd x hx ha)

theorem genL_complete {S : Finset Cell} (hS : Nrm S) : ∀ (k : ℕ) (un : List Cell) (B : ℕ) (cur : List Cell), Ext S k un B cur →
    ∃ L ∈ genL k un B cur, L.toFinset = S ∧ L.Nodup := by
  intro k; induction k with
  | zero =>
      intro un B cur h
      refine ⟨cur, by simp [genL], Finset.eq_of_subset_of_card_le (fun c hc => h.sub c (List.mem_toFinset.mp hc)) ?_, h.nd⟩
      rw [List.toFinset_card_of_nodup h.nd, h.card]; rfl
  | succ k ih =>
      intro un B cur h
      obtain ⟨l1, c, rest, e, h1⟩ := ext_step hS h
      obtain ⟨L, hL, h2⟩ := ih _ _ _ h1
      refine ⟨L, ?_, h2⟩
      show L ∈ genL.goL k (genL k) B cur un
      rw [e]; clear e h h1
      induction l1 with
      | nil =>
          show L ∈ genL.goL k (genL k) B cur (c :: rest)
          unfold genL.goL
          refine List.mem_append_left _ ?_
          cases k with
          | zero => exact hL
          | succ k => exact hL
      | cons x l1 ih1 =>
          rw [List.cons_append]; unfold genL.goL
          exact List.mem_append_right _ ih1

theorem genS_complete {S : Finset Cell} (hS : Nrm S) : ∀ (j k : ℕ) (s : GSt), Ext S (j + k) s.un s.B s.cur →
    ∃ t ∈ genS j s, Ext S k t.un t.B t.cur := by
  intro j; induction j with
  | zero => intro k s h; exact ⟨s, by simp [genS], by simpa using h⟩
  | succ j ih =>
      intro k s h
      obtain ⟨l1, c, rest, e, h1⟩ := ext_step hS (k := j + k) (by rw [show j + k + 1 = j + 1 + k by ring]; exact h)
      obtain ⟨t, ht, h2⟩ := ih k ⟨_, _, c :: s.cur⟩ h1
      refine ⟨t, ?_, h2⟩
      show t ∈ genS.go s.B s.cur s.un (genS j)
      rw [e]; clear e
      induction l1 with
      | nil =>
          show t ∈ genS.go s.B s.cur (c :: rest) (genS j)
          unfold genS.go; exact List.mem_append_left _ ht
      | cons x l1 ih1 =>
          rw [List.cons_append]; unfold genS.go
          exact List.mem_append_right _ ih1

/-- all visited polyominoes: first `j`, then `k` cells -/
def visited (j k : ℕ) : List (List Cell) := (genS j start).flatMap fun s => genL k s.un s.B s.cur

theorem visited_complete {S : Finset Cell} (hS : Nrm S) {j k : ℕ} (hc : S.card = j + k) : ∃ L ∈ visited j k, L.toFinset = S ∧ L.Nodup := by
  have h0 : Ext S (j + k) start.un start.B start.cur := by
    refine ⟨⟨by simp [start], by decide, ?_⟩, by simp [start], by simp [start], by simpa [start] using hc, by simp [start], by simp [start], ?_, by simp [start], by simp [start]⟩
    · intro c hc; simp only [start, List.mem_singleton] at hc; subst hc; unfold Rg; decide
    · intro c hc _ hb
      simp only [start, List.mem_singleton]
      have : start.B = 2 ^ bitOf (0, 0) := by simp [start, Nat.one_shiftLeft]
      rw [this, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      exact (bitOf_inj (hS.Rg hS.z) (hS.Rg hc) hb).symm
  obtain ⟨t, ht, h1⟩ := genS_complete hS j k _ h0
  obtain ⟨L, hL, h2⟩ := genL_complete hS k _ _ _ h1
  exact ⟨L, List.mem_flatMap.mpr ⟨t, ht, hL⟩, h2⟩

end Fences.Fast
