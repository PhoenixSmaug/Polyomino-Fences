import Fences.Gl1
import Fences.Gl6
import Fences.GrL2
import Fences.GbL1

/-!
# Conclusion: the ring lemma for the layout
-/

namespace Fences
open Finset Win

theorem conclusion : ConclusionStatement := by
  intro n N M E K P a k q S hn hI hB hL hdis hadj hbig hS
  set L := ringList E K with hLdef
  have hv : (List.range N).map (fun i => optV (P i) (a i) (k i)) = L := by
    have := congrArg (List.map Prod.fst) hL.vec
    rw [List.map_map] at this
    rw [show L = (ringTag E K).map Prod.fst by simp [hLdef, ringList, ringTag, List.map_append, List.map_map, Function.comp_def], ← this]; rfl
  have hN : 100 * n ^ 2 ≤ N := by
    have h1 : N = L.length := by rw [← hv]; simp
    have h2 : (L.length : ℤ) = M.card := by
      have := sum_M hB fun _ => 1
      simp only [List.map_const', List.sum_replicate, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at this
      exact this
    have h3 := hI.steep.trans (Multiset.count_le_card _ _)
    have h4 : L.length = M.card := by exact_mod_cast h2
    omega
  have hn2 : 50 * n ≤ n ^ 2 := by nlinarith
  have hpos : 0 < N := by omega
  have hsum : ∑ i ∈ range N, det (mid (a i)) (mid (a ((i + 1) % N))) = area2 L := by
    rw [← polygon N (fun i => mid (a i)) hpos, ← hv]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have := hL.link i (List.mem_range.mp hi)
    simp only [optV]; rw [← this, mid_rev]
  have hA := hB.area
  rw [← hLdef] at hA
  have hR : IsRing n N P a k := ⟨by omega, hL.piece, hL.opt, hL.link, hdis⟩
  obtain ⟨hF, R, hR1, hR2⟩ := ring_statement_of_correction correction_statement n N P a k hR (by omega) hL.once hadj (by rw [hsum]; linarith)
  refine ⟨_, R, hF, hR1, ?_⟩
  unfold ringArea8 at hR2
  rw [sum_add_distrib, hsum] at hR2
  linarith

end Fences
