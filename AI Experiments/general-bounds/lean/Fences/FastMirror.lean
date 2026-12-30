import Fences.Options

/-!
# Options in closed form, and options of the mirror image

`optd_eq`: `d` of an option from sums along the walk. `isOpt_mirror`: every option of the mirror image of a piece is also an option
of the piece (walk in the other direction), with the same class, `D`, `B` and `d`.
-/

namespace Fences
open Finset

/-- determinant of start and end -/
def dd2 (d : Dart) : ℤ := det d.1 (dest d)

theorem optd_eq (P : Finset Cell) (a : Dart) : ∀ k, optd P a (k + 1) =
    2 * dd2 a + 4 * (∑ j ∈ range k, dd2 (It P a (j + 1))) + 2 * dd2 (It P a (k + 1)) + det (mid (It P a (k + 1))) (mid a) := by
  intro k
  induction k with
  | zero =>
      unfold optd
      simp only [Nat.zero_add, Nat.sub_self, range_zero, sum_empty, zero_add, mul_zero, add_zero]
      have h : (It P a 1).1 = dest a := It_start P a 0
      simp only [rel, optV, dd2, mid, det, It_zero, h, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
  | succ k ih =>
      have h1 : (It P a (k + 1)).1 = dest (It P a k) := It_start P a k
      have h2 : (It P a (k + 1 + 1)).1 = dest (It P a (k + 1)) := It_start P a (k + 1)
      have e : optd P a (k + 1 + 1) = optd P a (k + 1) - det (rel P a k) (optV P a (k + 1)) + det (rel P a k) (rel P a (k + 1)) + det (rel P a (k + 1)) (optV P a (k + 1 + 1)) := by
        unfold optd; simp only [Nat.add_sub_cancel, sum_range_succ]; ring
      rw [e, ih, sum_range_succ]
      simp only [rel, optV, dd2, mid, det, h1, h2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring

/-! ### Mirror image -/

def sv (v : Cell) : Cell := (v.2, v.1)
def sw (P : Finset Cell) : Finset Cell := P.image sv

theorem mem_sw {P : Finset Cell} {c : Cell} : sv c ∈ sw P ↔ c ∈ P := by
  unfold sw; rw [mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = c := by simp only [sv, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    exact this ▸ ha
  · exact fun h => ⟨c, h, rfl⟩

theorem sv_sv (v : Cell) : sv (sv v) = v := rfl

/-- the mirrored edge in the other direction -/
def md (d : Dart) : Dart := (sv (dest d), 3 - d.2)

theorem dest_md (d : Dart) : dest (md d) = sv d.1 := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [md, dest, dir, sv]

theorem md_md (d : Dart) : md (md d) = d := by
  refine Prod.ext ?_ ?_
  · show sv (dest (md d)) = d.1; rw [dest_md]; rfl
  · show 3 - (3 - d.2) = d.2; generalize d.2 = h; revert h; decide

theorem md_inj {d e : Dart} (h : md d = md e) : d = e := by rw [← md_md d, h, md_md]

theorem quad_sv (v : Cell) (k : Fin 4) : quad (sv v) k = sv (quad v (4 - k)) := by
  obtain ⟨x, y⟩ := v; fin_cases k <;> rfl

theorem mid_md (d : Dart) : mid (md d) = sv (mid d) := by
  unfold mid; rw [dest_md]; unfold md; ext <;> simp [sv, add_comm]

theorem dd2_md (d : Dart) : dd2 (md d) = dd2 d := by
  unfold dd2; rw [dest_md]; unfold md; simp only [sv, det]; ring

theorem Bd_md {P : Finset Cell} {d : Dart} (h : Bd P d) : Bd (sw P) (md d) := by
  obtain ⟨h1, h2⟩ := h
  rw [rc_dest] at h1; rw [lc_dest] at h2
  unfold Bd rc lc md
  simp only
  rw [quad_sv, quad_sv, mem_sw, mem_sw]
  have e1 : ∀ h : Fin 4, 4 - (3 - h + 3) = h + 2 := by decide
  have e2 : ∀ h : Fin 4, 4 - (3 - h) = h + 1 := by decide
  rw [e1, e2]; exact ⟨h1, h2⟩

/-- the step in the mirror image goes back; the turn is the same -/
theorem nxt_md {P : Finset Cell} {d : Dart} (h : Bd P d) : nxt (sw P) (md (nxt P d)) = md d ∧ tn (sw P) (md (nxt P d)) = tn P d := by
  obtain ⟨h1, h2⟩ := h
  rw [rc_dest] at h1; rw [lc_dest] at h2
  have e0 : dest (md (nxt P d)) = sv (dest d) := by rw [dest_md]; rfl
  have e2 : (md (nxt P d)).2 = 3 - nd P (dest d) d.2 := rfl
  have q : ∀ k, quad (sv (dest d)) k ∈ sw P ↔ quad (dest d) (4 - k) ∈ P := fun k => by rw [quad_sv, mem_sw]
  have key : ∀ (g : Fin 4 → Bool) (h : Fin 4), g (h + 2) = true → g (h + 1) = false →
      (let n := if g (h + 3) = false then h + 3 else if g h = false then h else h + 1
       (if g (4 - (3 - n + 3)) = false then 3 - n + 3 else if g (4 - (3 - n)) = false then 3 - n else 3 - n + 1) = 3 - h ∧
       (if g (4 - (3 - n + 3)) = false then (-1 : ℤ) else if g (4 - (3 - n)) = false then 0 else 1) =
        (if g (h + 3) = false then (-1 : ℤ) else if g h = false then 0 else 1)) := by decide
  have k1 := key (fun k => decide (quad (dest d) k ∈ P)) d.2 (by simpa using h1) (by simpa using h2)
  simp only [decide_eq_false_iff_not] at k1
  constructor
  · unfold nxt at e0 ⊢
    refine Prod.ext e0 ?_
    show nd (sw P) (dest (md (dest d, nd P (dest d) d.2))) (md (dest d, nd P (dest d) d.2)).2 = (md d).2
    rw [e0]; unfold nd; simp only [q]; exact k1.1
  · unfold tn; rw [e0, e2]; unfold nd; simp only [q]; exact k1.2

theorem sw_sw (P : Finset Cell) : sw (sw P) = P := by
  ext c
  show sv (sv c) ∈ sw (sw P) ↔ _
  rw [mem_sw, mem_sw]

/-- the option in the other direction on the mirror image -/
theorem mirror_spec {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt (sw P) a k) : IsOpt P (md (It (sw P) a k)) k ∧
    tupOf (sw P) a k = tupOf P (md (It (sw P) a k)) k ∧ ∀ j, j ≤ k → It P (md (It (sw P) a k)) j = md (It (sw P) a (k - j)) := by
  have hP : sw (sw P) = P := by
    ext c
    show sv (sv c) ∈ sw (sw P) ↔ _
    rw [mem_sw, mem_sw]
  have hbd := fun j => h.bd.It j
  -- the walk back
  have back : ∀ j, j ≤ k → It P (md (It (sw P) a k)) j = md (It (sw P) a (k - j)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        rw [It_succ, ih (by omega)]
        have := (nxt_md (hbd (k - (j + 1)))).1
        rw [hP, ← It_succ, show k - (j + 1) + 1 = k - j by omega] at this
        exact this
  have hinj : ∀ i j, It (sw P) a (i + j) = It (sw P) a j → It (sw P) a i = a := by
    intro i j
    induction j with
    | zero => exact id
    | succ j ih =>
        intro e
        rw [← Nat.add_assoc, It_succ, It_succ] at e
        exact ih (nxt_inj (hbd _) (hbd _) e)
  refine ⟨⟨?_, h.pos, ?_⟩, ?_, back⟩
  · have := Bd_md (hbd k); rwa [hP] at this
  · intro j h1 h2 e
    rw [back j h2] at e
    have e' := md_inj e
    refine h.ne j h1 h2 (hinj j (k - j) ?_)
    rw [show j + (k - j) = k by omega]; exact e'.symm
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := h.pos; omega⟩
    have b1 := back (m + 1) le_rfl
    rw [Nat.sub_self, It_zero] at b1
    have hV : optV P (md (It (sw P) a (m + 1))) (m + 1) = -sv (optV (sw P) a (m + 1)) := by
      unfold optV; rw [b1, mid_md, mid_md]; ext <;> simp [sv]
    have hA : ∀ v : Vec, kA (-sv v) = kA v := by intro v; simp [kA, cA, sv, max_comm]
    have hC : ∀ v : Vec, kC (-sv v) = kC v := by intro v; simp [kC, cC, sv, min_comm]
    have hD : optD P (md (It (sw P) a (m + 1))) (m + 1) = optD (sw P) a (m + 1) := by
      unfold optD
      congr 1
      rw [← sum_range_reflect (fun j => tn (sw P) (It (sw P) a j))]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [back j (by omega)]
      have := (nxt_md (hbd (m + 1 - 1 - j))).2
      rw [hP, ← It_succ, show m + 1 - 1 - j + 1 = m + 1 - j by omega] at this
      exact this
    have hB : (optB P (md (It (sw P) a (m + 1))) (m + 1)).natAbs % 2 = (optB (sw P) a (m + 1)).natAbs % 2 := by
      unfold optB
      rw [Nat.add_sub_cancel, back m (by omega), show m + 1 - m = 1 by omega, dest_md, dest_md, It_start, It_start, It_zero]
      simp only [sv]; omega
    have hd : optd P (md (It (sw P) a (m + 1))) (m + 1) = optd (sw P) a (m + 1) := by
      rw [optd_eq, optd_eq, b1, dd2_md, dd2_md, mid_md, mid_md]
      have : ∑ j ∈ range m, dd2 (It P (md (It (sw P) a (m + 1))) (j + 1)) = ∑ j ∈ range m, dd2 (It (sw P) a (j + 1)) := by
        rw [← sum_range_reflect (fun j => dd2 (It (sw P) a (j + 1)))]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [back (j + 1) (by omega), dd2_md, show m + 1 - (j + 1) = m - 1 - j + 1 by omega]
      rw [this]
      simp only [sv, det]; ring
    unfold tupOf; rw [hV, hA, hC, hD, hB, hd]

theorem isOpt_mirror {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt (sw P) a k) : ∃ a', IsOpt P a' k ∧ tupOf (sw P) a k = tupOf P a' k :=
  ⟨_, (mirror_spec h).1, (mirror_spec h).2.1⟩

/-- every option of a congruent piece is an option of the piece itself -/
theorem isOpt_congruent' {P Q : Finset Cell} (h : Congruent P Q) {a : Dart} {k : ℕ} (ho : IsOpt Q a k) :
    ∃ a', IsOpt P a' k ∧ tupOf Q a k = tupOf P a' k := by
  obtain ⟨P', hP', a', h1, e1⟩ := isOpt_congruent h ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
  rcases hP' with rfl | rfl
  · exact ⟨a', h1, e1⟩
  · obtain ⟨a'', h2, e2⟩ := isOpt_mirror (P := P) h1
    exact ⟨a'', h2, e1.trans e2⟩

end Fences
