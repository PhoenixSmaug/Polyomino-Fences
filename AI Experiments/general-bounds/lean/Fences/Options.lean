import Fences.Model
import Fences.Compute
import Fences.OneArc

/-!
# Completeness of the lists of options

`optsFree_complete`: every option of a piece that is congruent to the polyomino `L` is covered by the list `optsFree L`.
-/

namespace Fences

/-- the data of an option -/
def tupOf (P : Finset Cell) (a : Dart) (k : ℕ) : Tup :=
  ⟨kA (optV P a k), kC (optV P a k), optD P a k, (optB P a k).natAbs % 2, optd P a k⟩

/-- `l` contains an option with the same data and at least the same `d` -/
def CovT (l : List Tup) (t : Tup) : Prop := ∃ u ∈ l, u.a = t.a ∧ u.c = t.c ∧ u.D = t.D ∧ u.B = t.B ∧ t.d ≤ u.d

/-! ### Translations and rotations -/

section
variable (t : Cell)

theorem quad_add (v : Cell) (k : Fin 4) : quad (v + t) k = quad v k + t := by
  obtain ⟨x, y⟩ := v; obtain ⟨a, b⟩ := t
  fin_cases k <;> simp [quad] <;> omega

def tr (P : Finset Cell) : Finset Cell := P.image (· + t)
def trd (d : Dart) : Dart := (d.1 + t, d.2)

theorem mem_tr {P : Finset Cell} {c : Cell} : c + t ∈ tr t P ↔ c ∈ P := by simp [tr]
theorem dest_trd (d : Dart) : dest (trd t d) = dest d + t := by unfold dest trd; simp only; abel
theorem nxt_trd (P : Finset Cell) (d : Dart) : nxt (tr t P) (trd t d) = trd t (nxt P d) := by
  unfold nxt nd; rw [dest_trd]; simp only [quad_add, mem_tr]; rfl
theorem It_trd (P : Finset Cell) (a : Dart) (j : ℕ) : It (tr t P) (trd t a) j = trd t (It P a j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [It_succ, It_succ, ih, nxt_trd]
theorem mid_trd (d : Dart) : mid (trd t d) = mid d + (t + t) := by unfold mid; rw [dest_trd]; unfold trd; simp only; abel
theorem tn_trd (P : Finset Cell) (d : Dart) : tn (tr t P) (trd t d) = tn P d := by
  unfold tn; rw [dest_trd]; simp only [quad_add, mem_tr]; rfl
theorem rel_trd (P : Finset Cell) (a : Dart) (j : ℕ) : rel (tr t P) (trd t a) j = rel P a j := by
  unfold rel; rw [It_trd, dest_trd, mid_trd]; abel
theorem optV_trd (P : Finset Cell) (a : Dart) (k : ℕ) : optV (tr t P) (trd t a) k = optV P a k := by
  unfold optV; rw [It_trd, mid_trd, mid_trd]; abel

theorem tupOf_trd (P : Finset Cell) (a : Dart) (k : ℕ) : tupOf (tr t P) (trd t a) k = tupOf P a k := by
  have h1 : optD (tr t P) (trd t a) k = optD P a k := by unfold optD; simp only [It_trd, tn_trd]
  have h2 : optd (tr t P) (trd t a) k = optd P a k := by unfold optd; simp only [rel_trd, optV_trd]
  have h3 : optB (tr t P) (trd t a) k = optB P a k := by
    unfold optB; rw [It_trd, dest_trd, dest_trd]; simp only [Prod.fst_add, Prod.snd_add]; ring
  unfold tupOf; rw [optV_trd, h1, h2, h3]

theorem isOpt_tr {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt (tr t P) a k) : ∃ a', IsOpt P a' k ∧ tupOf (tr t P) a k = tupOf P a' k := by
  obtain ⟨a', rfl⟩ : ∃ a', trd t a' = a := ⟨(a.1 - t, a.2), by simp [trd]⟩
  refine ⟨a', ⟨?_, h.pos, fun j h1 h2 e => h.ne j h1 h2 (by rw [It_trd, e])⟩, tupOf_trd t P a' k⟩
  have := h.bd
  unfold Bd rc lc trd at *; simp only [quad_add, mem_tr] at this; exact this
end

/-- rotation by 90 degrees of vertices and vectors, of cells, and of darts -/
def rv (v : Cell) : Cell := (-v.2, v.1)
def rcell (c : Cell) : Cell := (-c.2 - 1, c.1)
def rd (d : Dart) : Dart := (rv d.1, d.2 + 1)
def ro (P : Finset Cell) : Finset Cell := P.image rcell

theorem rcell_inj : Function.Injective rcell := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [rcell, Prod.mk.injEq] at h ⊢; omega
theorem quad_rv (v : Cell) (k : Fin 4) : quad (rv v) (k + 1) = rcell (quad v k) := by
  obtain ⟨x, y⟩ := v; fin_cases k <;> simp [quad, rv, rcell]
theorem mem_ro {P : Finset Cell} {c : Cell} : rcell c ∈ ro P ↔ c ∈ P := by
  unfold ro; rw [Finset.mem_image]; exact ⟨fun ⟨a, ha, h⟩ => rcell_inj h ▸ ha, fun h => ⟨c, h, rfl⟩⟩
theorem rv_add (v w : Cell) : rv (v + w) = rv v + rv w := by ext <;> simp [rv]; ring
theorem rv_sub (v w : Cell) : rv (v - w) = rv v - rv w := by ext <;> simp [rv]; ring
theorem dir_succ (h : Fin 4) : dir (h + 1) = rv (dir h) := by fin_cases h <;> simp [dir, rv]
theorem dest_rd (d : Dart) : dest (rd d) = rv (dest d) := by unfold dest rd; simp only; rw [dir_succ, rv_add]
theorem fin_g : ∀ h : Fin 4, h + 1 + 3 = h + 3 + 1 := by decide
theorem nd_rd (P : Finset Cell) (v : Cell) (h : Fin 4) : nd (ro P) (rv v) (h + 1) = nd P v h + 1 := by
  unfold nd; rw [fin_g]; simp only [quad_rv, mem_ro]; split_ifs <;> rfl
theorem nxt_rd (P : Finset Cell) (d : Dart) : nxt (ro P) (rd d) = rd (nxt P d) := by
  unfold nxt; rw [dest_rd]; unfold rd; simp only; rw [nd_rd]
theorem It_rd (P : Finset Cell) (a : Dart) (j : ℕ) : It (ro P) (rd a) j = rd (It P a j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [It_succ, It_succ, ih, nxt_rd]
theorem mid_rd (d : Dart) : mid (rd d) = rv (mid d) := by unfold mid; rw [dest_rd, rv_add]; rfl
theorem tn_rd (P : Finset Cell) (d : Dart) : tn (ro P) (rd d) = tn P d := by
  unfold tn; rw [dest_rd]; simp only [show (rd d).2 = d.2 + 1 from rfl, fin_g, quad_rv, mem_ro]
theorem rel_rd (P : Finset Cell) (a : Dart) (j : ℕ) : rel (ro P) (rd a) j = rv (rel P a j) := by
  unfold rel; rw [It_rd, dest_rd, mid_rd, rv_sub, rv_add]
theorem optV_rd (P : Finset Cell) (a : Dart) (k : ℕ) : optV (ro P) (rd a) k = rv (optV P a k) := by
  unfold optV; rw [It_rd, mid_rd, mid_rd, rv_sub]
theorem det_rv (v w : Vec) : det (rv v) (rv w) = det v w := by simp [det, rv]; ring

theorem tupOf_rd (P : Finset Cell) (a : Dart) (k : ℕ) : tupOf (ro P) (rd a) k = tupOf P a k := by
  have h1 : optD (ro P) (rd a) k = optD P a k := by unfold optD; simp only [It_rd, tn_rd]
  have h2 : optd (ro P) (rd a) k = optd P a k := by unfold optd; simp only [rel_rd, optV_rd, det_rv]
  have h3 : (optB (ro P) (rd a) k).natAbs % 2 = (optB P a k).natAbs % 2 := by
    unfold optB; rw [It_rd, dest_rd, dest_rd]; simp only [rv]; omega
  have h4 : kA (rv (optV P a k)) = kA (optV P a k) := by simp [kA, cA, rv, max_comm]
  have h5 : kC (rv (optV P a k)) = kC (optV P a k) := by simp [kC, cC, rv, min_comm]
  unfold tupOf; rw [optV_rd, h1, h2, h3, h4, h5]

theorem isOpt_ro {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt (ro P) a k) : ∃ a', IsOpt P a' k ∧ tupOf (ro P) a k = tupOf P a' k := by
  obtain ⟨a', rfl⟩ : ∃ a', rd a' = a := by
    refine ⟨((a.1.2, -a.1.1), a.2 + 3), ?_⟩
    unfold rd rv; simp only [neg_neg]; rw [fin_c]
  refine ⟨a', ⟨?_, h.pos, fun j h1 h2 e => h.ne j h1 h2 (by rw [It_rd, e])⟩, tupOf_rd P a' k⟩
  have := h.bd
  unfold Bd rc lc rd at *; simp only at this
  rw [fin_g] at this; simp only [quad_rv, mem_ro] at this; exact this

/-- a congruent piece is a rotated and translated copy of the piece or of its mirror image -/
theorem congruent_cases {P Q : Finset Cell} (h : Congruent P Q) : ∃ t, ∃ P' ∈ [P, P.image fun c => (c.2, c.1)],
    Q = tr t P' ∨ Q = tr t (ro P') ∨ Q = tr t (ro (ro P')) ∨ Q = tr t (ro (ro (ro P'))) := by
  obtain ⟨sw, nx, ny, t, rfl⟩ := h
  have key : ∀ (P' : Finset Cell) (f : Cell → Cell), tr t (P'.image f) = P'.image fun c => f c + t := by
    intro P' f; unfold tr; rw [Finset.image_image]; rfl
  cases sw <;> cases nx <;> cases ny
  · refine ⟨t, P, by simp, .inl ?_⟩; simp [tr, sym]
  · refine ⟨t + (0, 1), _, .tail _ (.head _), .inr (.inr (.inr ?_))⟩
    simp only [tr, ro, Finset.image_image]; refine Finset.image_congr fun c _ => ?_
    ext <;> simp [sym, rcell] <;> ring
  · refine ⟨t + (1, 0), _, .tail _ (.head _), .inr (.inl ?_)⟩
    simp only [tr, ro, Finset.image_image]; refine Finset.image_congr fun c _ => ?_
    ext <;> simp [sym, rcell] <;> ring
  · refine ⟨t + (1, 1), P, by simp, .inr (.inr (.inl ?_))⟩
    simp only [tr, ro, Finset.image_image]; refine Finset.image_congr fun c _ => ?_
    ext <;> simp [sym, rcell] <;> ring
  · refine ⟨t, _, .tail _ (.head _), .inl ?_⟩
    simp only [tr, Finset.image_image]; refine Finset.image_congr fun c _ => ?_
    ext <;> simp [sym]
  · refine ⟨t + (0, 1), P, by simp, .inr (.inr (.inr ?_))⟩
    simp only [tr, ro, Finset.image_image]; refine Finset.image_congr fun c _ => ?_
    ext <;> simp [sym, rcell] <;> ring
  · refine ⟨t + (1, 0), P, by simp, .inr (.inl ?_)⟩
    simp only [tr, ro, Finset.image_image]; refine Finset.image_congr fun c _ => ?_
    ext <;> simp [sym, rcell] <;> ring
  · refine ⟨t + (1, 1), _, .tail _ (.head _), .inr (.inr (.inl ?_))⟩
    simp only [tr, ro, Finset.image_image]; refine Finset.image_congr fun c _ => ?_
    ext <;> simp [sym, rcell] <;> ring

theorem isOpt_congruent {P Q : Finset Cell} (h : Congruent P Q) {a : Dart} {k : ℕ} (ho : IsOpt Q a k) :
    ∃ P' ∈ [P, P.image fun c => (c.2, c.1)], ∃ a', IsOpt P' a' k ∧ tupOf Q a k = tupOf P' a' k := by
  obtain ⟨t, P', hP', h⟩ := congruent_cases h
  refine ⟨P', hP', ?_⟩
  rcases h with rfl | rfl | rfl | rfl
  · exact isOpt_tr t ho
  · obtain ⟨a1, h1, e1⟩ := isOpt_tr t ho
    obtain ⟨a2, h2, e2⟩ := isOpt_ro h1
    exact ⟨a2, h2, e1.trans e2⟩
  · obtain ⟨a1, h1, e1⟩ := isOpt_tr t ho
    obtain ⟨a2, h2, e2⟩ := isOpt_ro h1
    obtain ⟨a3, h3, e3⟩ := isOpt_ro h2
    exact ⟨a3, h3, e1.trans (e2.trans e3)⟩
  · obtain ⟨a1, h1, e1⟩ := isOpt_tr t ho
    obtain ⟨a2, h2, e2⟩ := isOpt_ro h1
    obtain ⟨a3, h3, e3⟩ := isOpt_ro h2
    obtain ⟨a4, h4, e4⟩ := isOpt_ro h3
    exact ⟨a4, h4, e1.trans (e2.trans (e3.trans e4))⟩

/-! ### The computed lists -/

theorem memL_iff (L : List Cell) (c : Cell) : memL L c = true ↔ c ∈ L := by
  induction L with
  | nil => simp [memL]
  | cons e L ih =>
      simp only [memL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ih, List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | h); exacts [.inl (Prod.ext h1.symm h2.symm), .inr h]
      · rintro (h | h); exacts [.inl ⟨by rw [h], by rw [h]⟩, .inr h]

theorem cdest_eq (d : Dart) : cdest d = dest d := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [cdest, dest, dir] <;> rfl
theorem cquad_eq (v : Cell) (k : Fin 4) : cquad v k = quad v k := by fin_cases k <;> rfl
theorem cmid_eq (d : Dart) : cmid d = mid d := by unfold cmid mid; rw [cdest_eq]; rfl
theorem cdet_eq (v w : Vec) : cdet v w = det v w := rfl

theorem nxtL_eq (L : List Cell) (d : Dart) : nxtL L d = nxt L.toFinset d := by
  unfold nxtL nxt nd
  simp only [cdest_eq, cquad_eq, memL_iff, List.mem_toFinset]
  split_ifs <;> simp_all

theorem turnH_eq (P : Finset Cell) (d : Dart) : turnH d.2 (nxt P d).2 = tn P d := by
  have h1 : ∀ h : Fin 4, turnH h (h + 3) = -1 := by decide
  have h2 : ∀ h : Fin 4, turnH h h = 0 := by decide
  have h3 : ∀ h : Fin 4, turnH h (h + 1) = 1 := by decide
  unfold nxt nd tn; simp only
  by_cases a : quad (dest d) (d.2 + 3) ∈ P
  · by_cases b : quad (dest d) d.2 ∈ P
    · simp only [a, b, not_true_eq_false, ite_false, h3]
    · simp only [a, b, not_true_eq_false, not_false_eq_true, ite_false, ite_true, h2]
  · simp only [a, not_false_eq_true, ite_true, h1]

theorem mkTup_eq (v : Vec) (D s d : ℤ) : mkTup v D s d = ⟨kA v, kC v, D, s.natAbs % 2, d⟩ := by
  obtain ⟨x, y⟩ := v
  have h1 : kA (x, y) = max x.natAbs y.natAbs := by simp only [kA, cA, Int.abs_eq_natAbs]; omega
  have h2 : kC (x, y) = min x.natAbs y.natAbs := by simp only [kC, cC, Int.abs_eq_natAbs]; omega
  rw [h1, h2]; unfold mkTup; simp only
  split_ifs with h
  · rw [max_eq_left h, min_eq_right h]
  · rw [max_eq_right (by omega), min_eq_left (by omega)]

theorem optsGo_mem (P : Finset Cell) (a : Dart) : ∀ (bs : List Dart) (j : ℕ), (∀ i (hi : i < bs.length), bs[i] = It P a (j + 1 + i)) →
    ∀ i, i < bs.length → tupOf P a (j + 1 + i) ∈ optsGo (mid a) ((dest a).1 + (dest a).2) bs (It P a j)
      (2 + ∑ i ∈ Finset.range j, tn P (It P a i)) (rel P a j) (∑ i ∈ Finset.range j, det (rel P a i) (rel P a (i + 1))) := by
  intro bs
  induction bs with
  | nil => intro j _ i hi; simp at hi
  | cons b bs ih =>
      intro j hb i hi
      have hb0 : b = It P a (j + 1) := hb 0 (by simp)
      unfold optsGo
      simp only
      have eD : (2 + ∑ i ∈ Finset.range j, tn P (It P a i)) + turnH (It P a j).2 b.2 = 2 + ∑ i ∈ Finset.range (j + 1), tn P (It P a i) := by
        rw [Finset.sum_range_succ, hb0, It_succ, turnH_eq]; ring
      have er : ((cdest b).1 + (cdest b).1 - (mid a).1, (cdest b).2 + (cdest b).2 - (mid a).2) = rel P a (j + 1) := by
        rw [cdest_eq, hb0]; rfl
      have ev : ((cmid b).1 - (mid a).1, (cmid b).2 - (mid a).2) = optV P a (j + 1) := by rw [cmid_eq, hb0]; rfl
      rw [eD, er, ev]
      cases i with
      | zero =>
          refine List.mem_cons.mpr (.inl ?_)
          rw [mkTup_eq]
          unfold tupOf
          have e1 : optB P a (j + 1) = b.1.1 + b.1.2 - ((dest a).1 + (dest a).2) := by
            unfold optB; rw [hb0, It_start]; rfl
          rw [add_zero, e1]
          rfl
      | succ i =>
          refine List.mem_cons_of_mem _ ?_
          have := ih (j + 1) (fun i hi => by
            have := hb (i + 1) (by simpa using hi)
            simp only [List.getElem_cons_succ] at this
            rw [this]; congr 1; ring) i (by simpa using hi)
          rw [Finset.sum_range_succ (n := j) (f := fun i => det (rel P a i) (rel P a (i + 1)))] at this
          rw [hb0]
          rw [show j + 1 + (i + 1) = j + 1 + 1 + i by ring]
          exact this

theorem optsFrom_mem {P : Finset Cell} {a : Dart} {bs : List Dart} (h : ∀ i (hi : i < bs.length), bs[i] = It P a (1 + i))
    {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ bs.length) : tupOf P a k ∈ optsFrom a bs := by
  have := optsGo_mem P a bs 0 (by simpa using h) (k - 1) (by omega)
  unfold optsFrom
  simp only [cdest_eq, cmid_eq]
  rw [show 0 + 1 + (k - 1) = k by omega] at this
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, It_zero] at this
  exact this

theorem chainL_iff (L : List Cell) : ∀ (l : List Dart) (z : Dart), chainL L l z = true → List.IsChain (fun x y => nxt L.toFinset x = y) (l ++ [z]) := by
  intro l
  induction l with
  | nil => intro z _; simp
  | cons x l ih =>
      intro z h
      simp only [chainL, Bool.and_eq_true, decide_eq_true_eq] at h
      cases l with
      | nil => simpa [nxtL_eq] using h.1
      | cons y l =>
          have := ih z h.2
          simp only [List.cons_append] at this ⊢
          exact List.isChain_cons_cons.mpr ⟨by simpa [nxtL_eq] using h.1, this⟩

theorem chain_It {P : Finset Cell} : ∀ (l : List Dart) (a : Dart), List.IsChain (fun x y => nxt P x = y) (a :: l) →
    ∀ i (hi : i < l.length), l[i] = It P a (1 + i) := by
  intro l
  induction l with
  | nil => intro a _ i hi; simp at hi
  | cons b l ih =>
      intro a h i hi
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp h
      cases i with
      | zero => exact h1.symm
      | succ i =>
          have := ih b h2 i (by simpa using hi)
          simp only [List.getElem_cons_succ]
          rw [this, show 1 + (i + 1) = (1 + i) + 1 by ring, It_succ', h1]

theorem rots_mem : ∀ (post pre : List Dart) (a : Dart) (l r : List Dart), post = l ++ a :: r →
    optsFrom a (r ++ (pre ++ l)) ∈ rots pre post := by
  intro post
  induction post with
  | nil => intro pre a l r h; simp at h
  | cons b post ih =>
      intro pre a l r h
      cases l with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [rots]
      | cons c l =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          have := ih (pre ++ [b]) a l r h
          rw [rots]
          exact List.mem_cons_of_mem _ (by simpa using this)

theorem ins_cov {t u : Tup} {l : List Tup} (h : CovT (u :: l) t) : CovT (u.ins l) t := by
  induction l with
  | nil => exact h
  | cons w l ih =>
      have h' : CovT (u :: l) t ∨ CovT [w] t := by
        obtain ⟨x, hx, h⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl ⟨x, by simp, h⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inr ⟨x, by simp, h⟩
          · exact .inl ⟨x, by simp [hx], h⟩
      unfold Tup.ins
      split_ifs with h1 h2 h3 h4
      · exact h
      · rcases h' with h' | ⟨x, hx, h'⟩
        · obtain ⟨x, hx, h'⟩ := ih h'; exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩
        · exact ⟨x, by simp at hx; simp [hx], h'⟩
      · obtain ⟨x, hx, h⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨w, by simp, by obtain ⟨a, b, c, d⟩ := h3; exact ⟨a ▸ h.1, b ▸ h.2.1, c ▸ h.2.2.1, d ▸ h.2.2.2.1, h.2.2.2.2.trans h4⟩⟩
        · exact ⟨x, hx, h⟩
      · obtain ⟨x, hx, h⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, by simp, h⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨u, by simp, by obtain ⟨a, b, c, d⟩ := h3; exact ⟨a.trans h.1, b.trans h.2.1, c.trans h.2.2.1, d.trans h.2.2.2.1, by have := h.2.2.2.2; omega⟩⟩
          · exact ⟨x, by simp [hx], h⟩
      · obtain ⟨x, hx, h⟩ := h
        exact ⟨x, by simp only [List.mem_cons] at hx ⊢; tauto, h⟩

theorem foldl_ins_cov {t : Tup} : ∀ (o acc : List Tup), CovT acc t ∨ t ∈ o → CovT (o.foldl (fun acc t => t.ins acc) acc) t := by
  intro o
  induction o with
  | nil => intro acc h; simpa using h
  | cons u o ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      rcases h with ⟨x, hx, h⟩ | h
      · exact .inl (ins_cov ⟨x, List.mem_cons_of_mem _ hx, h⟩)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (ins_cov ⟨t, by simp, rfl, rfl, rfl, rfl, le_rfl⟩)
        · exact .inr h

theorem insAll_cov {t : Tup} {os : List (List Dart)} {acc : List Tup}
    (h : CovT acc t ∨ ∃ o ∈ os, ∃ l ∈ rots [] o, t ∈ l) : CovT (insAll os acc) t := by
  unfold insAll
  have h' : CovT acc t ∨ ∃ l ∈ os.flatMap fun o => rots [] o, t ∈ l := by
    rcases h with h | ⟨o, ho, l, hl, ht⟩
    · exact .inl h
    · exact .inr ⟨l, List.mem_flatMap.mpr ⟨o, ho, hl⟩, ht⟩
  clear h
  generalize (os.flatMap fun o => rots [] o) = ls at h'
  induction ls generalizing acc with
  | nil => simpa using h'
  | cons l ls ih =>
      rw [List.foldl_cons]
      apply ih
      rcases h' with h | ⟨l', hl', ht⟩
      · exact .inl (foldl_ins_cov _ _ (.inl h))
      · rcases List.mem_cons.mp hl' with rfl | hl'
        · exact .inl (foldl_ins_cov _ _ (.inr ht))
        · exact .inr ⟨l', hl', ht⟩

theorem bdL_mem {L : List Cell} {d : Dart} (h : Bd L.toFinset d) : d ∈ bdL L := by
  obtain ⟨h1, h2⟩ := h
  rw [List.mem_toFinset] at h1 h2
  refine List.mem_flatMap.mpr ⟨rc d, h1, ?_⟩
  rw [List.mem_filter]
  constructor
  · obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [rc, quad]
  · rw [cquad_eq]
    have : ¬ memL L (quad d.1 d.2) = true := fun h => h2 ((memL_iff _ _).mp h)
    simpa using this

theorem opts_complete {L : List Cell} {os : List (List Dart)} (h : orbOK L os = true) {a : Dart} {k : ℕ}
    (ho : IsOpt L.toFinset a k) : ∃ o ∈ os, ∃ l ∈ rots [] o, tupOf L.toFinset a k ∈ l := by
  unfold orbOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨hc, hall⟩ := h
  obtain ⟨o, hoo, hao⟩ := hall a (bdL_mem ho.bd)
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hao
  have hch := chainL_iff L _ _ (hc _ hoo)
  -- the rotated walk
  have hrot : List.IsChain (fun x y => nxt L.toFinset x = y) (a :: (post ++ pre ++ [a])) := by
    cases pre with
    | nil => simpa using hch
    | cons p pre =>
        simp only [List.cons_append, List.headD_cons, List.append_assoc] at hch
        have h1 : List.IsChain (fun x y => nxt L.toFinset x = y) ((p :: pre) ++ ([a] ++ (post ++ [p]))) := by simpa using hch
        have h2 := (List.isChain_append.mp h1).2.1
        have h3 : List.IsChain (fun x y => nxt L.toFinset x = y) (((p :: pre) ++ [a]) ++ (post ++ [p])) := by simpa using hch
        have h4 := (List.isChain_append.mp h3).1
        have h5 : List.IsChain (fun x y => nxt L.toFinset x = y) ((a :: post) ++ ([p] ++ (pre ++ [a]))) := by
          rw [← List.append_assoc]
          refine List.IsChain.append_overlap (by simpa using h2) (by simpa using h4) (by simp)
        simpa using h5
  have hIt := chain_It _ _ hrot
  refine ⟨_, hoo, _, rots_mem _ [] a pre post rfl, ?_⟩
  refine optsFrom_mem ?_ ho.pos ?_
  · intro i hi
    simp only [List.nil_append] at hi ⊢
    have := hIt i (by rw [List.length_append]; omega)
    rw [← this, List.getElem_append_left hi]
  · by_contra hk
    push Not at hk
    have := hIt (post ++ pre).length (by simp)
    rw [List.getElem_append_right (le_refl _)] at this
    simp only [Nat.sub_self, List.getElem_cons_zero] at this
    exact ho.ne (1 + (post ++ pre).length) (by omega) (by simp at hk ⊢; omega) this.symm

theorem optsFree_complete {L : List Cell} {ts : List Tup} (h : optsFree L = some ts) :
    null ∈ ts ∨ CovT ts null := by
  unfold optsFree at h
  simp only at h
  split_ifs at h
  right
  simp only [Option.some.injEq] at h
  rw [← h]
  exact insAll_cov (.inl (insAll_cov (.inl ⟨null, by simp, rfl, rfl, rfl, rfl, le_rfl⟩)))

theorem optsFree_cov {L : List Cell} {ts : List Tup} (h : optsFree L = some ts) {Q : Finset Cell} (hQ : Congruent L.toFinset Q)
    {a : Dart} {k : ℕ} (ho : IsOpt Q a k) : CovT ts (tupOf Q a k) := by
  unfold optsFree at h
  simp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  rw [Bool.and_eq_true] at hc
  rw [← h]
  obtain ⟨P', hP', a', ho', e⟩ := isOpt_congruent hQ ho
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
  rcases hP' with rfl | rfl
  · exact insAll_cov (.inl (insAll_cov (.inr (opts_complete hc.1 ho'))))
  · have e2 : (L.toFinset.image fun c => (c.2, c.1)) = (mirror L).toFinset := by
      ext c; simp [mirror]
    rw [e2] at ho' ⊢
    exact insAll_cov (.inr (opts_complete hc.2 ho'))

end Fences
