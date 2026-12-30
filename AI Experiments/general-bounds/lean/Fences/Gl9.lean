import Fences.Gl00
import Fences.Gl7
import Fences.Gl8


/-!
# Assembly of the gap theorem
-/

namespace Fences
open Finset Win

section
variable {n : ℕ} {l : List Opt3} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

theorem cls_clsL (v : Vec) : cls (cls v) = cls v := by
  obtain ⟨a, b⟩ := cls_of (a := cA v) (c := cC v) (cC_nonneg v) (cC_le_cA v); exact Prod.ext a b

/-- sums that depend only on the classes agree for the ring and for the selection -/
theorem ring_sum (hB : IsBalanced n (inputM l) E K) (f : Vec → ℤ) (hf : ∀ v, f (cls v) = f v) : ((ringList E K).map f).sum = ((vecs l).map f).sum := by
  have h := sum_M hB f
  simp only [hf] at h
  rw [h]; unfold inputM vecs
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map, List.map_map]
  congr 1; exact List.map_congr_left fun y _ => hf _

theorem phi_clsL (x v : Vec) : phi x (cls v) = phi x v := by
  have h1 := congrArg Prod.fst (cls_clsL v); have h2 := congrArg Prod.snd (cls_clsL v)
  simp only [cls] at h1 h2; unfold phi; simp only [cls]; rw [h1, h2]

theorem ring_GG (hB : IsBalanced n (inputM l) E K) (x : Vec) : GG (ringList E K) x = GG (vecs l) x := ring_sum hB (fun v => phi x v) fun v => phi_clsL x v
theorem ring_T2 (hB : IsBalanced n (inputM l) E K) : T2 (ringList E K) = T2 (vecs l) := ring_sum hB cA fun v => congrArg Prod.fst (cls_clsL v)
theorem filter_sum (L : List Vec) (p : Vec → Prop) [DecidablePred p] : ((L.filter fun v => p v).map cA).sum = (L.map fun v => if p v then cA v else 0).sum := by
  induction L with
  | nil => rfl
  | cons v L ih => by_cases h : p v <;> simp [h, ih]
theorem ring_diag (hB : IsBalanced n (inputM l) E K) : diag2 (ringList E K) = diag2 (vecs l) := by
  unfold diag2; rw [filter_sum, filter_sum]
  refine ring_sum hB _ fun v => ?_
  have h1 := congrArg Prod.fst (cls_clsL v); have h2 := congrArg Prod.snd (cls_clsL v)
  simp only [cls] at h1 h2 ⊢; simp only [h1, h2]
theorem ring_mu (hB : IsBalanced n (inputM l) E K) (e : Vec) : mu2 (ringList E K) e = mu2 (vecs l) e := by
  unfold mu2; rw [filter_sum, filter_sum]
  refine ring_sum hB _ fun v => ?_
  rw [cls_clsL, show cA (cls v) = cA v from congrArg Prod.fst (cls_clsL v)]
theorem ring_Phi (hB : IsBalanced n (inputM l) E K) : Phi (ringList E K) = Phi (vecs l) := by
  have e : ∀ L, Phi L = (L.map fun v => GG L v).sum := fun L => rfl
  rw [e, e]; simp only [ring_GG hB]
  exact ring_sum hB _ fun v => GG_congrL (cls_clsL v) _

theorem ring_Def (hB : IsBalanced n (inputM l) E K) {P : Finset Cell} {a : Dart} {k : ℕ} {d : ℤ} (h : DefLe (vecs l) P a k d) : DefLe (ringList E K) P a k d := by
  intro a' k' ho; rw [ring_GG hB, ring_GG hB]; exact h a' k' ho
end

theorem gap_of (h0 : BalancedStatement) (h1 : StructureStatement) (h2 : CleanStatement) (h3 : InputStatement) (h4 : RealizeStatement) (h5 : OrderStatement) (h6 : PocketSumStatement) : GapStatement := by
  intro n X hn hX
  obtain ⟨⟨l, hl, hv⟩, _⟩ := id hX
  obtain ⟨x, hG⟩ := h1 n X l hn hX hl hv
  have hC := h2 n l x hn hG
  have hI := h3 n l x hn hG hC
  obtain ⟨E0, K, hB0⟩ := h0 n _ hn hI
  obtain ⟨E, S, hB, hF, hO⟩ := h5 n l x E0 K hn hG hC hB0
  obtain ⟨P, a, k, q, hL, hS⟩ := h4 n l S x E K hn hG hB hF
  have hlen : S.length = l.length := hF.1.length_eq
  have hmem : ∀ i (h : i < l.length), S[i]'(by omega) ∈ l := fun i h => hF.1.mem_iff.mp (List.getElem_mem _)
  have hn4 : (n : ℤ) ^ 2 = n * n := by ring
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  have hdg : diag2 (ringList E K) ≤ 128 * (n : ℤ) ^ 4 := by
    rw [ring_diag hB]; refine hG.diag.trans ?_
    have : (n : ℤ) ≤ (n : ℤ) ^ 4 := by
      calc (n : ℤ) = n * 1 := by ring
        _ ≤ n * n ^ 3 := by gcongr; exact one_le_pow₀ (by linarith)
        _ = (n : ℤ) ^ 4 := by ring
    linarith
  -- the exceptional index
  obtain ⟨j, hj⟩ : ∃ j, ∀ i (h : i < l.length), i ≠ j → (S[i]'(by omega)).1 ≠ x := by
    by_cases h : ∃ j, ∃ h : j < l.length, (S[j]'(by omega)).1 = x
    · obtain ⟨j, hj, e⟩ := h
      refine ⟨j, fun i hi hij e' => ?_⟩
      obtain ⟨m, _, hm⟩ := hL.once x (by rw [← e]; exact (hl.options _ (hmem j hj)).1)
      have a1 := hm i ⟨hi, by have := (hS i (by omega)).cong; rwa [e'] at this⟩
      have a2 := hm j ⟨hj, by have := (hS j (by omega)).cong; rwa [e] at this⟩
      exact hij (a1.trans a2.symm)
    · push Not at h; exact ⟨l.length, fun i hi _ => h i hi⟩
  obtain ⟨Dx, hD1, hD2⟩ := hG.large
  have hD : Deficits n l.length (ringList E K) P a k j Dx :=
    ⟨fun i hi hij => ring_Def hB ((hS i (by omega)).defi _ _ (hG.small _ (hmem i hi) (hj i hi hij))),
      fun i hi => ring_Def hB ((hS i (by omega)).defi _ _ (hD1 _ (hmem i hi))), by rw [ring_T2 hB]; exact hD2⟩
  obtain ⟨c1, c2⟩ := disjoint_layout n _ _ E K P a k q j Dx hn hI hB hdg hL hD
  have hp := h6 n l S x E K P a k q hn hG hC hB hF hO hL hS c1
  obtain ⟨F, R, r1, r2, r3⟩ := conclusion n _ _ E K P a k q _ hn hI hB hL c1 c2 (by rw [ring_Phi hB]; exact hG.big) hp
  refine ⟨F, R, r1, r2, ?_⟩
  have hd : ∑ i ∈ range l.length, optd (P i) (a i) (k i) = (l.map fun y => optd y.1 y.2.1 y.2.2).sum := by
    rw [← (hF.1.map fun y : Opt3 => optd y.1 y.2.1 y.2.2).sum_eq, ← sum_range_getD S (∅, ((0, 0), 0), 0) (fun y : Opt3 => optd y.1 y.2.1 y.2.2), hlen]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [(hS i (by omega)).corr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [ring_Phi hB, hd] at r3
  have hX' : X = Phi (vecs l) + 8 * (l.map fun y => optd y.1 y.2.1 y.2.2).sum := hv.symm
  rw [hX']
  nlinarith

end Fences
