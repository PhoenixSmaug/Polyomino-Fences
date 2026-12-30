import Fences.Upper
import Fences.Lower

/-!
# Evaluation in small steps

The same checks as in `upper_bound` and `lower_bound`, split into many small statements with literal intermediate results, each of
which the kernel can evaluate (`decide +kernel`, no `native_decide`).
-/

namespace Fences

theorem fold_step {α β : Type} {f : α → β → α} {b : β} {l : List β} {a a' c : α} (h : f a b = a') (h2 : l.foldl f a' = c) :
    (b :: l).foldl f a = c := by rw [List.foldl_cons, h, h2]

/-- a table of numbers `< 2^w`, packed into one number (the kernel computes with large numbers directly) -/
def phiN (w R T : ℕ) (D : ℤ) (B : ℕ) : ℤ := ((T >>> (w * ixT R D B) % 2 ^ w : ℕ) : ℤ)

/-- the check of one step of an item -/
def stepOKN (w R T : ℕ) (e : ℤ × ℕ × ℤ) : Bool :=
  decide (-38 ≤ e.1) && decide (e.1 ≤ 38) && rangeB R fun D B => decide (phiN w R T (D + e.1) ((B + e.2.1) % 2) ≤ phiN w R T D B + e.2.2)

/-- `T` is at most `T'` -/
def leN (w R T T' : ℕ) : Bool := rangeB R fun D B => decide (phiN w R T D B ≤ phiN w R T' D B)

theorem phiN_cons {lam : ℤ} {w R T T' : ℕ} {i : Item} {items : List Item} {r : List (Item × Bound)}
    (h1 : ((i.steps lam).all fun e => stepOKN w R T e) = true) (h2 : leN w R T T' = true) (h : Chain lam items r (phiN w R T')) :
    Chain lam (i :: items) ((i, phiN w R T) :: r) (phiN w R T) := by
  refine Chain.cons ?_ ?_ h
  · intro o ho hp
    refine ⟨hp, fun D B hB => ?_⟩
    have h4 := List.all_eq_true.mp h1 (o.D - i.b.D, (o.B + i.b.B) % 2, price lam i.b o) (List.mem_map.mpr ⟨o, ho, rfl⟩)
    simp only [stepOKN, Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨⟨e1, e2⟩, h4⟩ := h4
    obtain ⟨D', d1, d2, d3⟩ := ixT_reduce R D
    have h5 := rangeB_spec h4 hB d1 d2
    rw [decide_eq_true_eq] at h5
    simp only [Nat.add_mod_mod] at h5
    have d4 := d3 0 (by norm_num) (by norm_num) B
    rw [add_zero, add_zero] at d4
    unfold phiN at h5 ⊢
    rw [d3 _ e1 e2, d4]; exact h5
  · intro D B hB
    obtain ⟨D', d1, d2, d3⟩ := ixT_reduce R D
    have d4 := d3 0 (by norm_num) (by norm_num) B
    rw [add_zero, add_zero] at d4
    have h5 := rangeB_spec h2 hB d1 d2
    rw [decide_eq_true_eq] at h5
    unfold phiN at h5 ⊢; rw [d4]; exact h5

theorem mkItem_eq {lam bud : ℤ} {m : ℕ} {l : List SO} {b : SO} {devs : List SO} (hb : bestO lam (l.headD default) l = b)
    (hd : (l.filter fun o => decide (b.score lam - o.score lam ≤ bud) && decide (o ≠ b)) = devs) : mkItem lam bud (m, l) = ⟨m, b, devs⟩ := by
  subst hb; subst hd; rfl

/-- an interval without budget -/
theorem interval_empty {P : Par} {A : ℕ} {tys : List (ℕ × List SO)} {dd l u : ℤ} (h : budget P tys dd l u < 0) : IntervalOK P A tys dd l u :=
  interval_core (r := []) (S := []) fun h' => absurd h h'

/-- an interval, from the pieces of the evaluation -/
theorem interval_steps {P : Par} {A : ℕ} {tys : List (ℕ × List SO)} {dd l u : ℤ} (bud : ℤ) (items : List Item) (s0 : St) (S : List St)
    {r : List (Item × Bound)} {phi : Bound}
    (h1 : budget P tys dd l u = bud) (h2 : tys.map (mkItem (l + u) bud) = items) (h3 : Chain (l + u) items r phi) (h4 : startS items = s0)
    (h5 : r.foldl (fun S i => iterS (stepS (l + u) bud i.2 i.1.b i.1.devs) i.1.m S) [s0] = S)
    (h6 : ∀ s ∈ S, s.D = 4 → s.B = 0 → ∃ lam, excl (decodeCode P.bits A s.code) (s.d + dd) P.T lam = true) : IntervalOK P A tys dd l u := by
  subst h1; subst h2; subst h4
  refine interval_core (r := r) (S := S) fun _ => ⟨⟨_, h3⟩, h5, fun s hs hD hB => ?_⟩
  obtain ⟨lam, h⟩ := h6 s hs hD hB
  exact ⟨lam, by simp [exclA, h]⟩

theorem upper_steps {n : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {P : Par} {A : ℕ} {ks : List ℕ} {os : List (List Tup)} {tys : List (ℕ × List SO)} {br : List ℤ}
    (hks : repsN n = ks) (hos : List.Forall₂ (fun k o => optsFree (decodeN n k) = some o) ks os) (hpar : parOK P A n os = true)
    (htys : (os.map fun l => (1, l.map P.so)) = tys) (h0 : br.headD 1 ≤ 0) (h1 : ((tys.map fun ty => ty.1 * maxG ty.2).sum : ℤ) < lastI (br.headD 1) br.tail)
    (h2 : RunOK (IntervalOK P A tys 0) br) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card < P.T := by
  have hall : allOpts n = some os := by
    unfold allOpts; rw [hks]
    clear hpar htys hks
    induction hos with
    | nil => rfl
    | cons h _ ih => rw [List.mapM_cons, h, ih]; rfl
  subst htys
  exact core hn hn16 hall hpar (stepOne_of_tys (represents_single P os) h0 h1 h2) hF hR

end Fences
