import Fences.Tree
import Fences.UpperBig

/-!
# The upper bound from a pass in parts

`Reached B n d q a`: the pass over the descendants of the first `q` ancestors gives `a`. Every part is one evaluation (`partOK`).
-/

namespace Fences

theorem foldAcc_append {P : Par} {A n : ℕ} {tab : Array ℕ} {K : Core} : ∀ (l l' : List ℕ) (a : Acc),
    foldAcc P A n tab K (l ++ l') a = (foldAcc P A n tab K l a).bind (foldAcc P A n tab K l') := by
  intro l l'; induction l with
  | nil => intro a; rfl
  | cons k l ih =>
      intro a
      simp only [List.cons_append, foldAcc]
      split
      · rfl
      · rfl
      · split_ifs
        · exact ih _
        · rfl

theorem foldlM_leaves {P : Par} {A n : ℕ} {tab : Array ℕ} {K : Core} {f : Acc → ℕ → Option Acc} {g : ℕ → List ℕ}
    (h : ∀ k a, f a k = foldAcc P A n tab K (g k) a) : ∀ (l : List ℕ) (a : Acc), l.foldlM f a = foldAcc P A n tab K (l.flatMap g) a := by
  intro l; induction l with
  | nil => intro a; rfl
  | cons k l ih =>
      intro a
      rw [List.foldlM_cons, List.flatMap_cons, foldAcc_append, h]
      congr 1; funext b; exact ih b

theorem foldTree_eq {P : Par} {A n : ℕ} {tab : Array ℕ} {K : Core} : ∀ (d m k : ℕ) (a : Acc),
    foldTree P A n tab K d m k a = foldAcc P A n tab K (leavesN d m k) a := by
  intro d; induction d with
  | zero => intro m k a; rfl
  | succ d ih => intro m k a; exact foldlM_leaves (fun k' a => ih (m + 1) k' a) _ a

/-- the pass over the descendants of the first `q` ancestors gives `a` -/
def Reached (B : BigData) (n d q : ℕ) (a : Acc) : Prop :=
  foldAcc B.P B.A n (gTab B.P.L B.A) B.K (((repsF (n - d)).take q).flatMap (leavesN d (n - d))) B.init = some a

theorem reached_zero (B : BigData) (n d : ℕ) : Reached B n d 0 B.init := by simp [Reached, foldAcc]

theorem Reached.step {B : BigData} {n d p q : ℕ} {a a' : Acc} (h : Reached B n d p a) (hpq : p ≤ q) (hs : partOK B n d p q a a' = true) :
    Reached B n d q a' := by
  unfold partOK at hs
  split at hs
  · simp at hs
  rename_i b hb
  have e : b = a' := by
    simp only [Acc.eqb, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
    cases b; cases a'; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
  subst e
  unfold BigData.part at hb
  simp only at hb
  rw [foldlM_leaves (fun k a => foldTree_eq _ _ k a)] at hb
  unfold Reached at h ⊢
  have e : (repsF (n - d)).take q = (repsF (n - d)).take p ++ ((repsF (n - d)).take q).drop p := by
    conv_lhs => rw [← List.take_append_drop p ((repsF (n - d)).take q)]
    rw [List.take_take, min_eq_left hpq]
  rw [e, List.flatMap_append, foldAcc_append, h]
  exact hb

/-- the result of the pass does not depend on the inner break points of the core -/
theorem Reached.congr {B B' : BigData} {n d q : ℕ} {a : Acc} (h : Reached B n d q a) (hP : B'.P = B.P) (hA : B'.A = B.A) (hK : B'.K = B.K)
    (hi : B'.init = B.init) : Reached B' n d q a := by
  unfold Reached; rw [hP, hA, hK, hi]; exact h

theorem bump_count (L : List Tup) : ∀ tys : List (ℕ × List Tup), ((bump L tys).map (·.1)).sum = (tys.map (·.1)).sum + 1 := by
  intro tys; induction tys with
  | nil => rfl
  | cons ty r ih =>
      obtain ⟨c, M⟩ := ty
      unfold bump; split_ifs
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.sum_cons]; rw [ih]; omega

theorem foldAcc_count {P : Par} {A n : ℕ} {tab : Array ℕ} {K : Core} : ∀ (l : List ℕ) (a a' : Acc),
    foldAcc P A n tab K l a = some a' → (a'.tys.map (·.1)).sum = (a.tys.map (·.1)).sum + l.length := by
  intro l; induction l with
  | nil => intro a a' h; simp only [foldAcc, Option.some.injEq] at h; subst h; rfl
  | cons k l ih =>
      intro a a' h
      unfold foldAcc at h
      split at h
      · simp at h
      · simp at h
      · split_ifs at h
        have := ih _ _ h
        rw [this]; simp only [Acc.add, bump_count, List.length_cons]; omega

/-- **Upper bound from the parts.** -/
theorem upper_bound_parts {n d q : ℕ} (hd : d < n) (hn16 : n ≤ 32) {B : BigData} {a : Acc} (h : Reached B n d q a)
    (hq : (repsF (n - d)).length ≤ q) (hf : finOK B n a = true) (hc : coreOK B a = true)
    {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card < B.P.T := by
  unfold Reached at h
  rw [List.take_of_length_le hq, repsF_eq] at h
  have hp := leaves_perm d (n - d) (by omega) (by omega)
  rw [Nat.sub_add_cancel hd.le] at hp
  have hcount := foldAcc_count _ _ _ h
  simp only [BigData.init, List.map_nil, List.sum_nil, Nat.zero_add] at hcount
  simp only [finOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hH, hHL⟩, hLc⟩, hT4⟩, htab⟩, hlen⟩, hlow⟩, hjoin1⟩, hjoin2⟩, hgmax⟩, hasc⟩, hdrop⟩, houter⟩ := hf
  simp only [coreOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact upper_bound_acc (by omega) hn16 hp h hH hHL hLc hT4 htab (hcount ▸ hlen) hlow hjoin1 hjoin2 hgmax hasc hdrop houter hc hF hR

end Fences
