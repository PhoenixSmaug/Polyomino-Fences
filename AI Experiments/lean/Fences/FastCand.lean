import Fences.FastWalk
import Fences.FourArc

/-!
# Correctness of `candL`

`candL_spec`: every option of every piece congruent to `L` is covered by the list `candL w A δ L`, or its weight `g` is smaller than
the weight of a member of the list by more than `δ`.
-/

namespace Fences.Fast
open Finset

/-! ### Closed walks -/

def Walk (P : Finset Cell) (o : List Dart) : Prop := ∃ (z : Dart) (l : ℕ), 0 < l ∧ o = (List.range l).map (It P z) ∧ It P z l = z

theorem walk_of_chain {L : List Cell} {a : Dart} {r : List Dart} (h : chainL L (a :: r) a = true) : Walk L.toFinset (a :: r) := by
  have h1 := chain_It (r ++ [a]) a (by simpa using chainL_iff L _ _ h)
  refine ⟨a, r.length + 1, by omega, ?_, ?_⟩
  · refine List.ext_getElem (by simp) fun i hi hi' => ?_
    rw [List.getElem_map, List.getElem_range]
    cases i with
    | zero => rfl
    | succ i =>
        have hi2 : i < r.length := by simpa using hi
        have := h1 i (by simp; omega)
        rw [List.getElem_append_left hi2] at this
        rw [List.getElem_cons_succ, this, add_comm]
  · have := h1 r.length (by simp)
    rw [List.getElem_append_right le_rfl] at this
    simp only [Nat.sub_self, List.getElem_cons_zero] at this
    rw [add_comm]; exact this.symm

theorem orbC_spec (L : List Cell) (a : Dart) : ∀ (f j : ℕ) (l : List Dart), orbC L a f (It L.toFinset a (j + 1)) = some l →
    ∃ m, l = (List.range' (j + 1) m).map (It L.toFinset a) ∧ It L.toFinset a (j + 1 + m) = a ∧ ∀ i, j < i → i < j + 1 + m → It L.toFinset a i ≠ a := by
  intro f; induction f with
  | zero => intro j l h; simp [orbC] at h
  | succ f ih =>
      intro j l h
      unfold orbC at h
      by_cases hc : It L.toFinset a (j + 1) = a
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq] at h
        exact ⟨0, by simp [← h], hc, fun i h1 h2 => by omega⟩
      · rw [ite_eq_right hc, nxtL_eq, ← It_succ] at h
        split at h
        · simp at h
        · next l' hl' =>
            simp only [Option.some.injEq] at h
            obtain ⟨m, h1, h2, h3⟩ := ih (j + 1) l' hl'
            refine ⟨m + 1, by rw [← h, h1, List.range'_succ, List.map_cons], by rw [show j + 1 + (m + 1) = j + 1 + 1 + m by ring]; exact h2, fun i hi1 hi2 => ?_⟩
            by_cases hi : i = j + 1
            · rw [hi]; exact hc
            · exact h3 i (by omega) (by omega)

theorem It_cancel {P : Finset Cell} {a : Dart} (h : Bd P a) (i j : ℕ) (e : It P a (i + j) = It P a j) : It P a i = a := by
  induction j with
  | zero => exact e
  | succ j ih =>
      rw [← Nat.add_assoc, It_succ, It_succ] at e
      exact ih (nxt_inj (h.It _) (h.It _) e)

theorem orbsF_spec {L : List Cell} {os : List (List Dart)} (h : orbsF L = some os) :
    (∀ a, Bd L.toFinset a → ∃ o ∈ os, a ∈ o) ∧ ∀ o ∈ os, o = [] ∨ Walk L.toFinset o := by
  have slow : ∀ os', slowOrb L = some os' →
      (∀ a, Bd L.toFinset a → ∃ o ∈ os', a ∈ o) ∧ ∀ o ∈ os', o = [] ∨ Walk L.toFinset o := by
    intro os' h
    unfold slowOrb at h
    simp only at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h; subst h
    unfold orbOK at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at hc
    refine ⟨fun a ha => hc.2 a (bdL_mem ha), fun o ho => ?_⟩
    cases o with
    | nil => exact .inl rfl
    | cons b r => exact .inr (walk_of_chain (hc.1 _ ho))
  unfold orbsF at h
  simp only at h
  split_ifs at h with h0
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
    have hb : Bd L.toFinset ((0, 0), 1) := by
      refine ⟨List.mem_toFinset.mpr ((memL_iff _ _).mp h0.1), fun hm => ?_⟩
      have := (memL_iff _ _).mpr (List.mem_toFinset.mp hm)
      rw [show lc ((0, 0), 1) = ((-1, 0) : Cell) from rfl, h0.2] at this
      exact absurd this (by simp)
    split at h
    · exact slow _ h
    · next o ho =>
      split_ifs at h with hl
      · simp only [Option.some.injEq] at h; subst h
        rw [nxtL_eq] at ho
        obtain ⟨m, h1, h2, h3⟩ := orbC_spec L _ _ 0 o ho
        have e : (((0, 0), 1) : Dart) :: o = (List.range (m + 1)).map (It L.toFinset ((0, 0), 1)) := by
          rw [List.range_eq_range', List.range'_succ, List.map_cons, h1]; rfl
        refine ⟨fun a ha => ⟨_, List.mem_singleton.mpr rfl, ?_⟩, fun x hx => ?_⟩
        · have hnd : ((((0, 0), 1) : Dart) :: o).Nodup := by
            rw [e]
            refine List.Nodup.map_on ?_ List.nodup_range
            have key : ∀ i j, i < j → j < m + 1 → It L.toFinset ((0, 0), 1) i ≠ It L.toFinset ((0, 0), 1) j := by
              intro i j hij hj he
              refine h3 (j - i) (by omega) (by omega) (It_cancel hb _ i ?_)
              rw [show j - i + i = j by omega]; exact he.symm
            intro i hi j hj he
            rw [List.mem_range] at hi hj
            rcases lt_trichotomy i j with h | h | h
            · exact absurd he (key i j h hj)
            · exact h
            · exact absurd he.symm (key j i h hi)
          have hsub : ((((0, 0), 1) : Dart) :: o).toFinset ⊆ (bdL L).toFinset := by
            intro x hx
            rw [List.mem_toFinset, e, List.mem_map] at hx
            obtain ⟨i, _, rfl⟩ := hx
            exact List.mem_toFinset.mpr (bdL_mem (hb.It i))
          have hcard : (bdL L).toFinset.card ≤ ((((0, 0), 1) : Dart) :: o).toFinset.card := by
            rw [List.toFinset_card_of_nodup hnd, List.length_cons, hl]; exact List.toFinset_card_le _
          have := Finset.eq_of_subset_of_card_le hsub hcard
          rw [← List.mem_toFinset, this]; exact List.mem_toFinset.mpr (bdL_mem ha)
        · rw [List.mem_singleton.mp hx, e]
          exact .inr ⟨_, m + 1, by omega, rfl, by rw [show m + 1 = 0 + 1 + m by ring]; exact h2⟩
      · exact slow _ h
  · exact slow _ h

/-! ### Bounds -/

/-- bounds for a tuple and its weight -/
structure Tb (Lr : List Cls) (A : ℕ) (t : Tup) : Prop where
  c : t.c ≤ t.a
  a : t.a ≤ A
  D : |t.D| ≤ 302
  d : |t.d| ≤ 110000

theorem wTab_get (Lr : List Cls) {dx dy : ℤ} (h1 : dx.natAbs < 256) (h2 : dy.natAbs < 256) :
    wAt (wTab Lr) dx dy = gOf Lr (max dx.natAbs dy.natAbs) (min dx.natAbs dy.natAbs) := by
  unfold wAt wTab
  generalize dx.natAbs = a at *; generalize dy.natAbs = c at *
  have h : a * 256 + c < 65536 := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h]
  simp only [Option.getD_some]
  rw [show (a * 256 + c) / 256 = a by omega, show (a * 256 + c) % 256 = c by omega]

attribute [local irreducible] wTab

theorem bndW_spec {A : ℕ} (hA : A < 256) {r : List WD × ℤ × ℤ} (h : bndW A r = true) {u v : WD} (hu : u ∈ r.1) (hv : v ∈ r.1) (Lr : List Cls) :
    wAt (wTab Lr) (v.x - u.x) (v.y - u.y) = gOf Lr (pairT r.2.1 r.2.2 u v).1.a (pairT r.2.1 r.2.2 u v).1.c ∧
    wAt (wTab Lr) (v.x - u.x) (v.y - u.y) = gOf Lr (pairT r.2.1 r.2.2 u v).2.a (pairT r.2.1 r.2.2 u v).2.c ∧
    Tb Lr A (pairT r.2.1 r.2.2 u v).1 ∧ Tb Lr A (pairT r.2.1 r.2.2 u v).2 := by
  unfold bndW at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have a1 := h1 u hu; have a2 := h1 v hv
  generalize loW (fun x => x.x) r.1 1000 = lx at *
  generalize loW (fun x => x.y) r.1 1000 = ly at *
  obtain ⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩ := a1
  obtain ⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩ := a2
  have m1 : |v.x * u.y| ≤ 10000 := by rw [abs_mul]; nlinarith [abs_nonneg v.x, abs_nonneg u.y, show |v.x| ≤ 100 by rw [Int.abs_eq_natAbs]; omega, show |u.y| ≤ 100 by rw [Int.abs_eq_natAbs]; omega]
  have m2 : |v.y * u.x| ≤ 10000 := by rw [abs_mul]; nlinarith [abs_nonneg v.y, abs_nonneg u.x, show |v.y| ≤ 100 by rw [Int.abs_eq_natAbs]; omega, show |u.x| ≤ 100 by rw [Int.abs_eq_natAbs]; omega]
  rw [abs_le] at m1 m2
  rw [pairT_eq]
  generalize v.x * u.y = M1 at *
  generalize v.y * u.x = M2 at *
  refine ⟨wTab_get Lr (by omega) (by omega), wTab_get Lr (by omega) (by omega), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only
  · omega
  · omega
  · rw [abs_le]; omega
  · clear p1 p2 q1 q2 p5 p6 p7 p8 q5 q6 q7 q8; rw [abs_le]; constructor <;> omega
  · omega
  · omega
  · rw [abs_le]; omega
  · clear p1 p2 q1 q2 p5 p6 p7 p8 q5 q6 q7 q8; rw [abs_le]; constructor <;> omega

/-! ### The list -/

theorem insT_cov {t u : Tup} {l : List Tup} (h : CovT (u :: l) t) : CovT (insT u l) t := by
  induction l with
  | nil => exact h
  | cons w l ih =>
      obtain ⟨x, hx, h⟩ := h
      unfold insT
      split_ifs with h1 h2 h3
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨w, by simp, h1.1 ▸ h.1, h1.2.1 ▸ h.2.1, h1.2.2.1 ▸ h.2.2.1, h1.2.2.2 ▸ h.2.2.2.1, h.2.2.2.2.trans h2⟩
        · exact ⟨x, hx, h⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, by simp, h⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨u, by simp, h1.1.trans h.1, h1.2.1.trans h.2.1, h1.2.2.1.trans h.2.2.1, h1.2.2.2.trans h.2.2.2.1, by have := h.2.2.2.2; omega⟩
          · exact ⟨x, by simp [hx], h⟩
      · exact ⟨x, hx, h⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨y, hy, h'⟩ := ih ⟨x, by simp, h⟩; exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨x, by simp, h⟩
          · obtain ⟨y, hy, h'⟩ := ih ⟨x, by simp [hx], h⟩; exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

theorem insT_mem {t x : Tup} : ∀ {l : List Tup}, x ∈ insT t l → x = t ∨ x ∈ l := by
  intro l; induction l with
  | nil => intro h; exact .inl (by simpa [insT] using h)
  | cons w l ih =>
      intro h
      unfold insT at h
      split_ifs at h with h1 h2 h3
      · exact .inr h
      · rcases List.mem_cons.mp h with h | h; exacts [.inl h, .inr (List.mem_cons_of_mem _ h)]
      · rcases List.mem_cons.mp h with h | h; exacts [.inl h, .inr h]
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (by simp [h])
        · rcases ih h with h | h; exacts [.inl h, .inr (List.mem_cons_of_mem _ h)]

/-- `t` is covered by `C`, or a member of `C` has a weight that is larger by more than `δ` -/
def Dom (Lr : List Cls) (δ : ℕ) (C : List Tup) (t : Tup) : Prop := CovT C t ∨ ∃ c ∈ C, gOf Lr t.a t.c + δ < gOf Lr c.a c.c

theorem CovT_self {C : List Tup} {t : Tup} (h : t ∈ C) : CovT C t := ⟨t, h, rfl, rfl, rfl, rfl, le_rfl⟩

theorem candL_spec {Lr : List Cls} {A δ : ℕ} (hA : A < 256) {L : List Cell} {C : List Tup} (h : candL (wTab Lr) A δ L = some C) :
    (∀ Q, Congruent L.toFinset Q → ∀ a k, IsOpt Q a k → Dom Lr δ C (tupOf Q a k) ∧ Tb Lr A (tupOf Q a k)) ∧
    (∃ c ∈ C, δ < gOf Lr c.a c.c) ∧ ∀ c ∈ C, Tb Lr A c := by
  unfold candL at h
  split at h
  · simp at h
  next os hos =>
  obtain ⟨hcov, hwalk⟩ := orbsF_spec hos
  simp only at h
  split_ifs at h with hb hg
  simp only [Option.some.injEq] at h
  set ds := os.map fun o => walkD (o.headD ((0, 0), 0)) o 0 0 with hds
  set w := wTab Lr with hw
  set s := ds.foldl (fun s r => loopU w δ r.2.1 r.2.2 r.1 s) ⟨0, []⟩ with hs
  rw [List.all_eq_true] at hb
  let Pp : ℕ × Tup × Tup → Prop := fun e => (e.1 = gOf Lr e.2.1.a e.2.1.c ∧ e.1 = gOf Lr e.2.2.a e.2.2.c) ∧ Tb Lr A e.2.1 ∧ Tb Lr A e.2.2
  have hJ : Jv Pp s := by
    have gen : ∀ (l : List (List WD × ℤ × ℤ)) (s : CSt), (∀ r ∈ l, bndW A r = true) → Jv Pp s → Jv Pp (l.foldl (fun s r => loopU w δ r.2.1 r.2.2 r.1 s) s) := by
      intro l; induction l with
      | nil => intro s _ h; exact h
      | cons r l ih =>
          intro s hl h
          refine ih _ (fun r hr => hl r (List.mem_cons_of_mem _ hr)) (loopU_J _ _ h fun u hu v hv => ?_)
          obtain ⟨b1, b2, b3, b4⟩ := bndW_spec hA (hl r (by simp)) hu hv Lr
          exact ⟨⟨b1, b2⟩, b3, b4⟩
    exact gen ds _ hb ⟨by simp, .inl rfl⟩
  -- the final list
  have hmem : ∀ (l : List (ℕ × Tup × Tup)) (acc : List Tup) (x : Tup), x ∈ l.foldl (fun acc e => if s.g ≤ e.1 + δ then insT e.2.1 (insT e.2.2 acc) else acc) acc →
      x ∈ acc ∨ ∃ e ∈ l, x = e.2.1 ∨ x = e.2.2 := by
    intro l; induction l with
    | nil => intro acc x h; exact .inl h
    | cons e l ih =>
        intro acc x h
        rcases ih _ x h with h | ⟨e', he', h⟩
        · beta_reduce at h
          split_ifs at h
          · rcases insT_mem h with h | h
            · exact .inr ⟨e, by simp, .inl h⟩
            · rcases insT_mem h with h | h
              · exact .inr ⟨e, by simp, .inr h⟩
              · exact .inl h
          · exact .inl h
        · exact .inr ⟨e', List.mem_cons_of_mem _ he', h⟩
  have hcovC : ∀ e ∈ s.l, s.g ≤ e.1 + δ → CovT C e.2.1 ∧ CovT C e.2.2 := by
    intro e he hle
    have mono : ∀ (t : Tup) (b : List Tup) (e' : ℕ × Tup × Tup), CovT b t → CovT (if s.g ≤ e'.1 + δ then insT e'.2.1 (insT e'.2.2 b) else b) t := by
      intro t b e' h
      have up : ∀ {l : List Tup} {u : Tup}, CovT l t → CovT (u :: l) t := fun ⟨x, hx, h⟩ => ⟨x, List.mem_cons_of_mem _ hx, h⟩
      split_ifs
      · exact insT_cov (up (insT_cov (up h)))
      · exact h
    rw [← h]
    refine ⟨Four.foldl_hit (fun l => CovT l e.2.1) _ (mono _) (a := e) (fun b => ?_) _ _ he, Four.foldl_hit (fun l => CovT l e.2.2) _ (mono _) (a := e) (fun b => ?_) _ _ he⟩
    · rw [ite_eq_left hle]; exact insT_cov (CovT_self (C := e.2.1 :: insT e.2.2 b) (by simp))
    · rw [ite_eq_left hle]
      obtain ⟨x, hx, h⟩ := insT_cov (l := b) (CovT_self (C := e.2.2 :: b) (t := e.2.2) (by simp))
      exact insT_cov ⟨x, List.mem_cons_of_mem _ hx, h⟩
  have hCb : ∀ c ∈ C, Tb Lr A c := by
    intro c hc
    rw [← h] at hc
    rcases hmem _ _ _ hc with hc | ⟨e, he, hc | hc⟩
    · simp at hc
    · rw [hc]; exact (hJ.all e he).2.1
    · rw [hc]; exact (hJ.all e he).2.2
  have htop : ∃ c ∈ C, gOf Lr c.a c.c = s.g := by
    rcases hJ.top with h0 | ⟨tt, h0⟩
    · omega
    · obtain ⟨⟨x, hx, h1, h2, _⟩, _⟩ := hcovC _ h0 (by simp)
      exact ⟨x, hx, by rw [h1, h2]; exact (hJ.all _ h0).1.1.symm⟩
  refine ⟨fun Q hQ a k ho => ?_, ?_, hCb⟩
  swap
  · obtain ⟨c, hc, e⟩ := htop; exact ⟨c, hc, by omega⟩
  obtain ⟨a', ho', e⟩ := isOpt_congruent' hQ ho
  rw [e]
  obtain ⟨o, hoo, hao⟩ := hcov a' ho'.bd
  rcases hwalk o hoo with rfl | ⟨z, l, hl, ho1, hz⟩
  · simp at hao
  rw [ho1, List.mem_map] at hao
  obtain ⟨i, hi, rfl⟩ := hao
  rw [List.mem_range] at hi
  obtain ⟨p, q, hpq, hql, hpair⟩ := opt_pair hz hi ho'
  -- the data of this walk
  have hdata : walkD (o.headD ((0, 0), 0)) o 0 0 = ((List.range l).map (data L.toFinset z), KK L.toFinset z l, SS L.toFinset z l) := by
    have hh : o.headD ((0, 0), 0) = z := by
      rw [ho1]; obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [List.range_succ_eq_map]; rfl
    have := walkD_spec L.toFinset z z l 0 (by rw [Nat.zero_add, hz])
    rw [Nat.zero_add] at this
    rw [hh, ho1, List.range_eq_range']
    simpa [KK, SS] using this
  have hr : ((List.range l).map (data L.toFinset z), KK L.toFinset z l, SS L.toFinset z l) ∈ ds := by
    rw [← hdata]; exact List.mem_map_of_mem hoo
  have hsub := pair_sub (data L.toFinset z) hpq l hql
  have hcv : Cv δ s (wAt w ((data L.toFinset z q).x - (data L.toFinset z p).x) ((data L.toFinset z q).y - (data L.toFinset z p).y))
      (pairT (KK L.toFinset z l) (SS L.toFinset z l) (data L.toFinset z p) (data L.toFinset z q)) := by
    refine Four.foldl_hit (fun s => Cv δ s _ _) _ (fun b r hb => loopU_mono _ _ hb) (a := _) (fun b => ?_) _ _ hr
    exact loopU_new _ _ hsub
  obtain ⟨b1, b2, b3, b4⟩ := bndW_spec hA (hb _ hr) (List.mem_map_of_mem (List.mem_range.mpr (hpq.trans hql))) (List.mem_map_of_mem (List.mem_range.mpr hql)) Lr
  simp only at b1 b2 b3 b4
  obtain ⟨c1, c2⟩ := hcv
  obtain ⟨c, hc, htc⟩ := htop
  by_cases hfar : wAt w ((data L.toFinset z q).x - (data L.toFinset z p).x) ((data L.toFinset z q).y - (data L.toFinset z p).y) + δ < s.g
  · rcases hpair with hp | hp <;> rw [hp]
    · exact ⟨.inr ⟨c, hc, by rw [htc, ← b1]; exact hfar⟩, b3⟩
    · exact ⟨.inr ⟨c, hc, by rw [htc, ← b2]; exact hfar⟩, b4⟩
  · obtain ⟨d1, d2⟩ := hcovC _ (c2.resolve_right hfar) (by simp only; omega)
    rcases hpair with hp | hp <;> rw [hp]
    · exact ⟨.inl d1, b3⟩
    · exact ⟨.inl d2, b4⟩

end Fences.Fast
