import Fences.Gl17

/-!
# OrderStatement, part 3: the vectors of one arc with their pieces and ranks
-/

namespace Fences
open Finset Win Fences.Dist

theorem sum_filter_eq {α γ : Type} [DecidableEq γ] (C : Finset γ) (g : α → γ) (M : Multiset α) (h : ∀ x ∈ M, g x ∈ C) : ∑ c ∈ C, M.filter (fun x => g x = c) = M := by
  classical
  ext a
  rw [Multiset.count_sum']
  by_cases ha : a ∈ M
  · rw [sum_eq_single (g a)]
    · exact Multiset.count_filter_of_pos (p := fun x => g x = g a) rfl
    · intro c _ hc; exact Multiset.count_filter_of_neg (p := fun x => g x = c) fun e => hc e.symm
    · intro hc; exact absurd (h a ha) hc
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact sum_eq_zero fun c _ => Multiset.count_eq_zero_of_notMem fun h' => ha (Multiset.mem_of_mem_filter h')

theorem mmap_sum {α β γ : Type} (f : α → β) (s : Finset γ) (g : γ → Multiset α) : (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) g s

abbrev Itm := Vec × Opt3 × ℕ

section
variable {n : ℕ} {l : List Opt3} {X : Finset Cell} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)} {F : Vec → (Σ _ : Fin 4, Vec) → Multiset (Opt3 × ℕ)}

/-- the vectors of arc `q` with their pieces and ranks -/
def Wq (E : Fin 4 → List Vec) (F : Vec → (Σ _ : Fin 4, Vec) → Multiset (Opt3 × ℕ)) (q : Fin 4) : Multiset Itm :=
  ∑ v ∈ (E q).toFinset, (F (cls v) ⟨q, v⟩).map fun x => (v, x)

theorem mem_Wq {q : Fin 4} {x : Itm} : x ∈ Wq E F q ↔ x.1 ∈ E q ∧ x.2 ∈ F (cls x.1) ⟨q, x.1⟩ := by
  unfold Wq; rw [Multiset.mem_sum]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨List.mem_toFinset.mp hv, hy⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, List.mem_toFinset.mpr h1, Multiset.mem_map.mpr ⟨x.2, h2, rfl⟩⟩

theorem plC_mem {q : Fin 4} {v : Vec} (h : v ∈ E q) : (⟨q, v⟩ : Σ _ : Fin 4, Vec) ∈ plC E (cls v) := mem_filter.mpr ⟨mem_plc.mpr h, rfl⟩

theorem Wq_fst (hF : ∀ c, Dst n l E c (F c)) (q : Fin 4) : (Wq E F q).map Prod.fst = E q := by
  unfold Wq
  rw [mmap_sum]
  have : ∀ v ∈ (E q).toFinset, ((F (cls v) ⟨q, v⟩).map fun x => (v, x)).map Prod.fst = (E q).count v • {v} := by
    intro v hv
    rw [Multiset.map_map]
    simp only [Function.comp_def, Multiset.map_const']
    rw [(hF (cls v)).card _ (plC_mem (List.mem_toFinset.mp hv)), Multiset.nsmul_singleton]
  rw [sum_congr rfl this]
  have := Multiset.toFinset_sum_count_nsmul_eq ((E q : List Vec) : Multiset Vec)
  simpa using this

theorem Wq_tag (hF : ∀ c, Dst n l E c (F c)) {q : Fin 4} {x : Itm} (h : x ∈ Wq E F q) : x.2.1 ∈ l ∧ tagOf x.2.1 = (cls x.1, 0) := by
  obtain ⟨h1, h2⟩ := mem_Wq.mp h
  have h3 : x.2.1 ∈ pcs l (cls x.1) := by
    rw [← (hF (cls x.1)).sum, Multiset.mem_sum]
    exact ⟨_, plC_mem h1, Multiset.mem_map_of_mem _ h2⟩
  exact Multiset.mem_filter.mp h3

theorem Wq_pieces (hB : IsBalanced n (inputM l) E K) (hF : ∀ c, Dst n l E c (F c)) :
    ∑ q : Fin 4, (Wq E F q).map (fun x => x.2.1) = (l : Multiset Opt3).filter fun y => (tagOf y).2 = 0 := by
  have h1 : ∑ q : Fin 4, (Wq E F q).map (fun x => x.2.1) = ∑ d ∈ plc E, (F (cls d.2) d).map Prod.fst := by
    unfold plc; rw [sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    unfold Wq; rw [mmap_sum]
    exact sum_congr rfl fun v _ => by rw [Multiset.map_map]; rfl
  rw [h1, ← sum_fiberwise_of_maps_to (t := (plc E).image fun d => cls d.2) (g := fun d => cls d.2) fun d hd => mem_image_of_mem _ hd]
  have h2 : ∀ c ∈ (plc E).image (fun d => cls d.2), ∑ d ∈ plc E with cls d.2 = c, (F (cls d.2) d).map Prod.fst =
      ((l : Multiset Opt3).filter fun y => (tagOf y).2 = 0).filter fun y => (tagOf y).1 = c := by
    intro c _
    have e : ∑ d ∈ plc E with cls d.2 = c, (F (cls d.2) d).map Prod.fst = ∑ d ∈ plC E c, (F c d).map Prod.fst :=
      sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]
    rw [e, (hF c).sum, Multiset.filter_filter]; unfold pcs
    exact Multiset.filter_congr fun y _ => Prod.ext_iff
  rw [sum_congr rfl h2]
  refine sum_filter_eq _ (fun y => (tagOf y).1) _ fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.mp hy
  have h3 : 0 < (pcs l (tagOf y).1).card := Multiset.card_pos_iff_exists_mem.mpr ⟨y, Multiset.mem_filter.mpr ⟨hy1, Prod.ext rfl hy2⟩⟩
  rw [plC_sum hB] at h3
  obtain ⟨d, hd, _⟩ := exists_ne_zero_of_sum_ne_zero h3.ne'
  obtain ⟨d1, d2⟩ := mem_filter.mp hd
  exact mem_image.mpr ⟨d, d1, d2⟩

theorem rank_arc (hn : 50 ≤ n) (hG : IsGood n l X) (hC : HasClean n l) (hB : IsBalanced n (inputM l) E K) (hF : ∀ c, Dst n l E c (F c)) {q : Fin 4} {x : Itm}
    (hx : x ∈ Wq E F q) (hp : cC x.1 < cA x.1) (hs : cls x.1 ≠ steepC n) : ∃ r,
      (∀ x' ∈ Wq E F q, cC x'.1 < cA x'.1 → det x.1 x'.1 = 0 → x'.2.2 ≤ 2 * r ∧ (x'.2.2 % 2 = 0 → Cln n l x'.2.1)) ∧
      (∀ s ≤ r, ∃ x' ∈ Wq E F q, det x.1 x'.1 = 0 ∧ x'.2.2 = 2 * s) ∧
      (72 * (n : ℤ) ^ 2 < mu2 (vecs l) x.1 ∨ ∀ p, p % 2 = 1 → (Wq E F q).countP (fun x' => det x.1 x'.1 = 0 ∧ x'.2.2 = p) ≤ 1) := by
  have hI := input n l X hn hG hC
  obtain ⟨m1, m2⟩ := mem_Wq.mp hx
  obtain ⟨_, _, z, ez, hz, c1, c0, _⟩ := plC_frame hI hB (plC_mem m1)
  have hp' : (cls x.1).2 < (cls x.1).1 := hp
  have a1 : cA x.1 = (cls x.1).1 := rfl
  -- parallel vectors of the arc have parallel classes
  have par : ∀ x' ∈ Wq E F q, det x.1 x'.1 = 0 → ∃ z', x'.1 = rotV q ((cls x'.1).1, z') ∧ |z'| = (cls x'.1).2 ∧ 0 < (cls x'.1).1 ∧
      (cls x.1).1 * z' = z * (cls x'.1).1 ∧ det (cls x.1) (cls x'.1) = 0 := by
    intro x' hx' hd
    obtain ⟨m3, _⟩ := mem_Wq.mp hx'
    obtain ⟨_, _, z', ez', hz', c1', _⟩ := plC_frame hI hB (plC_mem m3)
    rw [ez, ez', rot_det] at hd
    simp only [det] at hd
    refine ⟨z', ez', hz', c1', by linarith, ?_⟩
    simp only [det]; rw [← hz, ← hz']
    have h1 : (cls x.1).1 * z' = z * (cls x'.1).1 := by linarith
    have h2 := congrArg abs h1
    rw [abs_mul, abs_mul, abs_of_pos c1, abs_of_pos c1'] at h2; linarith
  by_cases hg : Gen n l (cls x.1)
  · obtain ⟨w, w0, w1, w2, w3, w4⟩ := id hg
    have cc : ∀ v : Vec, cA (cls v) = cA v := fun v => congrArg Prod.fst (cls_clsL v)
    have mu : 72 * (n : ℤ) ^ 2 < mu2 (vecs l) x.1 := by
      rwa [mu2_par (e := cls x.1) (e' := x.1) (by rw [cc]; exact c1) c1 (by rw [cls_clsL, det_self])] at w4
    refine ⟨1, fun x' hx' hpx hd => ?_, fun s hs1 => ?_, .inl mu⟩
    · obtain ⟨z', _, _, c1', _, hcd⟩ := par x' hx' hd
      have hg' : Gen n l (cls x'.1) := by
        refine ⟨w, w0, w1, par_trans c1 w2 hcd, w3, ?_⟩
        rwa [mu2_par (e := cls x'.1) (e' := cls x.1) (by rw [cc]; exact c1') (by rw [cc]; exact c1) (by rw [cls_clsL, cls_clsL]; exact par_symm hcd)]
      obtain ⟨m3, m4⟩ := mem_Wq.mp hx'
      obtain ⟨k1, k2⟩ := (hF (cls x'.1)).rich hpx hg' _ (plC_mem m3)
      by_cases hr : Rich n l (cls x'.1)
      · exact ⟨(k1 hr).le _ m4, (k1 hr).even _ m4⟩
      · have := k2 hr _ m4; omega
    · obtain ⟨z', hz', hzz⟩ : ∃ z', |z'| = w.2 ∧ (cls x.1).1 * z' = z * w.1 := by
        simp only [det] at w2
        rcases abs_cases z with ⟨h6, _⟩ | ⟨h6, _⟩
        · exact ⟨w.2, abs_of_nonneg w0, by rw [show z = (cls x.1).2 by omega]; linarith⟩
        · exact ⟨-w.2, by rw [abs_neg, abs_of_nonneg w0], by rw [show z = -(cls x.1).2 by omega]; linarith⟩
      have hin := present hB w0 w1 (.inl (by rw [← pcs_card]; have := w3.1; omega)) q hz'
      obtain ⟨b1, b2⟩ := cls_wide (x := w.1) (y := z') (by omega)
      have hcw : cls (rotV q (w.1, z')) = w := by rw [rot_cls]; exact Prod.ext b1 (b2.trans hz')
      have hgw : Gen n l w := by
        refine ⟨w, w0, w1, det_self w, w3, ?_⟩
        have e1 : cA w = w.1 := by rw [← hcw, cc]; rfl
        have e2 : cls w = w := by rw [← hcw, cls_clsL]
        rwa [mu2_par (e := w) (e' := cls x.1) (by rw [e1]; omega) (by rw [cc]; exact c1) (by rw [cls_clsL, e2]; exact w2)]
      have hmem := plC_mem hin
      rw [hcw] at hmem
      obtain ⟨y, y1, y2⟩ := (((hF w).rich w1 hgw _ hmem).1 w3).all s hs1
      refine ⟨(rotV q (w.1, z'), y), mem_Wq.mpr ⟨hin, by simp only; rw [hcw]; exact y1⟩, ?_, y2⟩
      rw [ez, rot_det]; simp only [det]; linarith
  · obtain ⟨al, r, hr⟩ := (hF (cls x.1)).lonely hp' hs hg _ (plC_mem m1)
    -- only one vector
    have one : ∀ x' ∈ Wq E F q, det x.1 x'.1 = 0 → x'.1 = x.1 := by
      intro x' hx' hd
      obtain ⟨z', ez', _, _, h5, hcd⟩ := par x' hx' hd
      obtain ⟨t1, t2⟩ := Wq_tag hF hx'
      have t3 : cls (optV x'.2.1.1 x'.2.1.2.1 x'.2.1.2.2) = cls x'.1 := congrArg Prod.fst t2
      have hc := al _ t1 (by rw [t3]; exact par_symm hcd)
      rw [t3] at hc
      rw [hc] at h5 ez'
      have : z' = z := by
        have : (cls x.1).1 * (z' - z) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left (by omega); omega
      rw [ez', this]; exact ez.symm
    have mem' : ∀ x' ∈ Wq E F q, det x.1 x'.1 = 0 → x'.2 ∈ F (cls x.1) ⟨q, x.1⟩ := by
      intro x' hx' hd; have := (mem_Wq.mp hx').2; rwa [one x' hx' hd] at this
    refine ⟨r, fun x' hx' _ hd => ⟨hr.le _ (mem' x' hx' hd), hr.even _ (mem' x' hx' hd)⟩, fun s hs1 => ?_, .inr fun p hp1 => ?_⟩
    · obtain ⟨y, y1, y2⟩ := hr.all s hs1
      exact ⟨(x.1, y), mem_Wq.mpr ⟨m1, y1⟩, det_self _, y2⟩
    · refine le_trans (le_of_eq ?_) (hr.uniq trivial p hp1)
      have e : (Wq E F q).countP (fun x' => det x.1 x'.1 = 0 ∧ x'.2.2 = p) = (Wq E F q).countP (fun x' => x'.1 = x.1 ∧ x'.2.2 = p) :=
        Multiset.countP_congr rfl fun x' hx' => by
          refine propext ⟨fun h => ⟨one x' hx' h.1, h.2⟩, fun h => ⟨by rw [h.1, det_self], h.2⟩⟩
      rw [e]; unfold Wq
      rw [← Multiset.coe_countPAddMonoidHom, map_sum, sum_eq_single x.1]
      · rw [Multiset.coe_countPAddMonoidHom, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
        exact Multiset.countP_congr rfl fun y _ => by simp
      · intro v _ hv
        rw [Multiset.coe_countPAddMonoidHom, Multiset.countP_eq_zero]
        intro y hy h; obtain ⟨y', _, rfl⟩ := Multiset.mem_map.mp hy; exact hv h.1
      · intro h; exact absurd (List.mem_toFinset.mpr m1) h
end

end Fences
