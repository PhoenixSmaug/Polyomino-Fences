import Fences.GdAll
import Fences.GbSym
import Fences.FastMirror
import Fences.Gl0
import Fences.GbBox
import Fences.Upper

/-!
# Tools: options of concrete pieces, monotone paths, counting of classes

* `opt_congr`: a congruent piece has an (outer) option with the same data `tupOf`.
* `opt_right`, `opt_corner`, `opt_corner'`: the outer option between two cells whose rays are free, with vector and rotation.
* `pathP o S N`: the monotone path of `N + 1` cells from `o`; step `i` goes up iff `i ∈ S`.
* `card_le_classes`, `card_normal`: number of classes in a family of pieces.
-/

namespace Fences
open Finset

/-! ### Congruent pieces -/

theorem outer_tr' (t : Cell) {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOuterOpt (tr t P) a k) : ∃ a', IsOuterOpt P a' k ∧ tupOf (tr t P) a k = tupOf P a' k := by
  obtain ⟨a', rfl⟩ : ∃ a', trd t a' = a := ⟨(a.1 - t, a.2), by simp [trd]⟩
  have hb := outer_trd t h.2
  exact ⟨a', ⟨⟨hb.1, h.1.pos, fun j h1 h2 e => h.1.ne j h1 h2 (by rw [It_trd, e])⟩, hb⟩, tupOf_trd t P a' k⟩

theorem outer_ro' {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOuterOpt (ro P) a k) : ∃ a', IsOuterOpt P a' k ∧ tupOf (ro P) a k = tupOf P a' k := by
  obtain ⟨a', rfl⟩ : ∃ a', rd a' = a := by
    refine ⟨((a.1.2, -a.1.1), a.2 + 3), ?_⟩
    unfold rd rv; simp only [neg_neg]; rw [fin_c]
  have hb := outer_rd h.2
  exact ⟨a', ⟨⟨hb.1, h.1.pos, fun j h1 h2 e => h.1.ne j h1 h2 (by rw [It_rd, e])⟩, hb⟩, tupOf_rd P a' k⟩

theorem outer_sw' {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOuterOpt (sw P) a k) : ∃ a', IsOuterOpt P a' k ∧ tupOf (sw P) a k = tupOf P a' k := by
  have hb := outer_md (outer_It h.2 k)
  rw [sw_sw] at hb
  exact ⟨_, ⟨(mirror_spec h.1).1, hb⟩, (mirror_spec h.1).2.1⟩

/-- every outer option of a congruent piece has a counterpart with the same data (class, `D`, parity, `d`) -/
theorem opt_congr {P Q : Finset Cell} (h : Congruent P Q) {a : Dart} {k : ℕ} (ho : IsOuterOpt Q a k) :
    ∃ a', IsOuterOpt P a' k ∧ tupOf Q a k = tupOf P a' k := by
  obtain ⟨t, P', hP', h⟩ := congruent_cases h
  have main : ∃ a', IsOuterOpt P' a' k ∧ tupOf Q a k = tupOf P' a' k := by
    rcases h with rfl | rfl | rfl | rfl
    · exact outer_tr' t ho
    · obtain ⟨a1, h1, e1⟩ := outer_tr' t ho
      obtain ⟨a2, h2, e2⟩ := outer_ro' h1
      exact ⟨a2, h2, e1.trans e2⟩
    · obtain ⟨a1, h1, e1⟩ := outer_tr' t ho
      obtain ⟨a2, h2, e2⟩ := outer_ro' h1
      obtain ⟨a3, h3, e3⟩ := outer_ro' h2
      exact ⟨a3, h3, e1.trans (e2.trans e3)⟩
    · obtain ⟨a1, h1, e1⟩ := outer_tr' t ho
      obtain ⟨a2, h2, e2⟩ := outer_ro' h1
      obtain ⟨a3, h3, e3⟩ := outer_ro' h2
      obtain ⟨a4, h4, e4⟩ := outer_ro' h3
      exact ⟨a4, h4, e1.trans (e2.trans (e3.trans e4))⟩
  obtain ⟨a', h1, e1⟩ := main
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
  rcases hP' with rfl | rfl
  · exact ⟨a', h1, e1⟩
  · obtain ⟨a'', h2, e2⟩ := outer_sw' (P := P) h1
    exact ⟨a'', h2, e1.trans e2⟩

/-! ### Edges with free rays -/

theorem nrm_rdart (c : Cell) (h : Fin 4) : nrm (rdart c h) = dir (h + 1) := by unfold nrm; rw [rdart_dir]
theorem mid_rdart (c : Cell) (h : Fin 4) : mid (rdart c h) = ce c + dir (h + 1) := by rw [mid_eq, rc_rdart, nrm_rdart]

/-- `rdart c 1`: left edge of `c`, `rdart c 0`: upper edge, `rdart c 3`: right edge, `rdart c 2`: lower edge -/
theorem ray_left {P : Finset Cell} {c : Cell} (h : ∀ q ∈ P, q.2 = c.2 → c.1 ≤ q.1) : RayFree P (rdart c 1) := by
  intro i hi; rw [rayC_rc, rc_rdart, nrm_rdart] at hi
  have := h _ hi (by simp [dir]); simp [dir] at this; omega
theorem ray_right {P : Finset Cell} {c : Cell} (h : ∀ q ∈ P, q.2 = c.2 → q.1 ≤ c.1) : RayFree P (rdart c 3) := by
  intro i hi; rw [rayC_rc, rc_rdart, nrm_rdart] at hi
  have := h _ hi (by simp [dir]); simp [dir] at this; omega
theorem ray_up {P : Finset Cell} {c : Cell} (h : ∀ q ∈ P, q.1 = c.1 → q.2 ≤ c.2) : RayFree P (rdart c 0) := by
  intro i hi; rw [rayC_rc, rc_rdart, nrm_rdart] at hi
  have := h _ hi (by simp [dir]); simp [dir] at this; omega
theorem ray_down {P : Finset Cell} {c : Cell} (h : ∀ q ∈ P, q.1 = c.1 → c.2 ≤ q.2) : RayFree P (rdart c 2) := by
  intro i hi; rw [rayC_rc, rc_rdart, nrm_rdart] at hi
  have := h _ hi (by simp [dir]); simp [dir] at this; omega

theorem rdart_ne {c d : Cell} {h g : Fin 4} (hg : h ≠ g) : rdart c h ≠ rdart d g := fun e => hg (by rw [← rdart_dir c h, e, rdart_dir])

/-- from the left edge of `c` (first in its row) to the right edge of `d` (last in its row) -/
theorem opt_right {P : Finset Cell} (hP : Connected Adj4 P) {c d : Cell} (hc : c ∈ P) (hd : d ∈ P)
    (h1 : ∀ q ∈ P, q.2 = c.2 → c.1 ≤ q.1) (h2 : ∀ q ∈ P, q.2 = d.2 → q.1 ≤ d.1) :
    ∃ k, IsOuterOpt P (rdart c 1) k ∧ It P (rdart c 1) k = rdart d 3 ∧ optV P (rdart c 1) k = (2 * (d.1 - c.1) + 2, 2 * (d.2 - c.2)) ∧ optD P (rdart c 1) k = 0 := by
  have r1 := ray_left h1; have r2 := ray_right h2
  obtain ⟨k, ho, e⟩ := outer_opt_exists hP (r1.outer (by rw [rc_rdart]; exact hc)) (r2.outer (by rw [rc_rdart]; exact hd)) (rdart_ne (by decide))
  refine ⟨k, ho, e, ?_, rays_opposite P _ k hP ho.1 r1 (by rw [e]; exact r2) (by rw [e, rdart_dir, rdart_dir]; rfl)⟩
  unfold optV; rw [e, mid_rdart, mid_rdart]; ext <;> simp [ce, dir] <;> ring

/-- from the left edge of `c` to the upper edge of `d`, `D = 1` -/
theorem opt_corner {P : Finset Cell} (hP : Connected Adj4 P) {c d : Cell} (hc : c ∈ P) (hd : d ∈ P)
    (h1 : ∀ q ∈ P, q.2 = c.2 → c.1 ≤ q.1) (h2 : ∀ q ∈ P, q.1 = d.1 → q.2 ≤ d.2) (h3 : c.1 ≤ d.1 ∨ c.2 ≤ d.2) :
    ∃ k, IsOuterOpt P (rdart c 1) k ∧ It P (rdart c 1) k = rdart d 0 ∧ optV P (rdart c 1) k = (2 * (d.1 - c.1) + 1, 2 * (d.2 - c.2) + 1) ∧ optD P (rdart c 1) k = 1 := by
  have r1 := ray_left h1; have r2 := ray_up h2
  obtain ⟨k, ho, e⟩ := outer_opt_exists hP (r1.outer (by rw [rc_rdart]; exact hc)) (r2.outer (by rw [rc_rdart]; exact hd)) (rdart_ne (by decide))
  refine ⟨k, ho, e, ?_, (rays_corner P _ k hP ho.1 r1 (by rw [e]; exact r2) ?_).1 (by rw [e, rdart_dir, rdart_dir]; rfl)⟩
  · unfold optV; rw [e, mid_rdart, mid_rdart]; ext <;> simp [ce, dir] <;> ring
  · intro i j; rw [e, rayC_rc, rayC_rc, rc_rdart, rc_rdart, nrm_rdart, nrm_rdart]; intro h
    have a := congrArg Prod.fst h; have b := congrArg Prod.snd h; simp [dir] at a b; omega

/-- from the lower edge of `c` to the right edge of `d`, `D = -1` -/
theorem opt_corner' {P : Finset Cell} (hP : Connected Adj4 P) {c d : Cell} (hc : c ∈ P) (hd : d ∈ P)
    (h1 : ∀ q ∈ P, q.1 = c.1 → c.2 ≤ q.2) (h2 : ∀ q ∈ P, q.2 = d.2 → q.1 ≤ d.1) (h3 : c.1 ≤ d.1 ∨ c.2 ≤ d.2) :
    ∃ k, IsOuterOpt P (rdart c 2) k ∧ It P (rdart c 2) k = rdart d 3 ∧ optV P (rdart c 2) k = (2 * (d.1 - c.1) + 1, 2 * (d.2 - c.2) + 1) ∧ optD P (rdart c 2) k = -1 := by
  have r1 := ray_down h1; have r2 := ray_right h2
  obtain ⟨k, ho, e⟩ := outer_opt_exists hP (r1.outer (by rw [rc_rdart]; exact hc)) (r2.outer (by rw [rc_rdart]; exact hd)) (rdart_ne (by decide))
  refine ⟨k, ho, e, ?_, (rays_corner P _ k hP ho.1 r1 (by rw [e]; exact r2) ?_).2 (by rw [e, rdart_dir, rdart_dir]; rfl)⟩
  · unfold optV; rw [e, mid_rdart, mid_rdart]; ext <;> simp [ce, dir] <;> ring
  · intro i j; rw [e, rayC_rc, rayC_rc, rc_rdart, rc_rdart, nrm_rdart, nrm_rdart]; intro h
    have a := congrArg Prod.fst h; have b := congrArg Prod.snd h; simp [dir] at a b; omega

/-- the vector of any option in terms of the two cells -/
theorem optV_cells (P : Finset Cell) (a : Dart) (k : ℕ) :
    optV P a k = (2 * ((rc (It P a k)).1 - (rc a).1) + (nrm (It P a k)).1 - (nrm a).1, 2 * ((rc (It P a k)).2 - (rc a).2) + (nrm (It P a k)).2 - (nrm a).2) := by
  unfold optV; rw [mid_eq, mid_eq]; ext <;> simp [ce] <;> ring

/-! ### Monotone paths -/

theorem connected_chain (f : ℕ → Cell) (N : ℕ) (h : ∀ i < N, Adj4 (f i) (f (i + 1))) : Connected Adj4 ((range (N + 1)).image f) := by
  induction N with
  | zero =>
      refine ⟨⟨f 0, by simp⟩, fun p hp q hq => ?_⟩
      simp at hp hq; subst hp; subst hq; exact .refl
  | succ N ih =>
      rw [range_add_one, image_insert]
      exact connected_insert (ih fun i hi => h i (by omega)) (p := f N) (mem_image_of_mem f (by simp)) (h N (by omega))

/-- number of steps up before step `i` -/
def hgt (S : Finset ℕ) (i : ℕ) : ℕ := (S.filter (· < i)).card
/-- cell number `i` of the path -/
def pc4 (o : Cell) (S : Finset ℕ) (i : ℕ) : Cell := (o.1 + (i - hgt S i), o.2 + hgt S i)
/-- the monotone path of `N + 1` cells that starts in `o` -/
def pathP (o : Cell) (S : Finset ℕ) (N : ℕ) : Finset Cell := (range (N + 1)).image (pc4 o S)

theorem hgt_succ (S : Finset ℕ) (i : ℕ) : hgt S (i + 1) = hgt S i + if i ∈ S then 1 else 0 := by
  unfold hgt
  split_ifs with h
  · have e : S.filter (· < i + 1) = insert i (S.filter (· < i)) := by
      ext x; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨a, b⟩; by_cases e : x = i
        · exact .inl e
        · exact .inr ⟨a, by omega⟩
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨a, by omega⟩
    rw [e, card_insert_of_notMem (by simp)]
  · rw [add_zero]; congr 1; ext x; simp only [mem_filter]; constructor
    · rintro ⟨a, b⟩; exact ⟨a, by have : x ≠ i := fun e => h (e ▸ a); omega⟩
    · rintro ⟨a, b⟩; exact ⟨a, by omega⟩

theorem hgt_zero (S : Finset ℕ) : hgt S 0 = 0 := by simp [hgt]
theorem hgt_mono (S : Finset ℕ) {i j : ℕ} (h : i ≤ j) : hgt S i ≤ hgt S j ∧ hgt S j ≤ hgt S i + (j - i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [hgt_succ]; split_ifs <;> omega
theorem hgt_le (S : Finset ℕ) (i : ℕ) : hgt S i ≤ i := by have := (hgt_mono S (Nat.zero_le i)).2; rw [hgt_zero] at this; omega
theorem hgt_last {S : Finset ℕ} {N : ℕ} (h : S ⊆ range N) : hgt S N = S.card := by
  unfold hgt; rw [filter_true_of_mem fun x hx => mem_range.mp (h hx)]

theorem pc4_step (o : Cell) (S : Finset ℕ) (i : ℕ) : Adj4 (pc4 o S i) (pc4 o S (i + 1)) := by
  rw [adj4_iff]; simp only [pc4, hgt_succ, Prod.mk.injEq]
  split_ifs
  · right; right; left; push_cast; omega
  · left; push_cast; omega

theorem pathP_connected (o : Cell) (S : Finset ℕ) (N : ℕ) : Connected Adj4 (pathP o S N) := connected_chain _ N fun i _ => pc4_step o S i

theorem mem_pathP {o : Cell} {S : Finset ℕ} {N : ℕ} {c : Cell} : c ∈ pathP o S N ↔ ∃ i, i ≤ N ∧ pc4 o S i = c := by
  simp only [pathP, mem_image, mem_range]; exact exists_congr fun i => by rw [Nat.lt_succ_iff]

theorem pathP_card (o : Cell) (S : Finset ℕ) (N : ℕ) : (pathP o S N).card = N + 1 := by
  unfold pathP; rw [card_image_of_injOn, card_range]
  intro i _ j _ h; simp only [pc4, Prod.mk.injEq] at h; omega

/-- the path determines the steps -/
theorem pathP_inj {o : Cell} {S S' : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) (hS' : S' ⊆ range N) (h : pathP o S N ⊆ pathP o S' N) : S = S' := by
  have key : ∀ i ≤ N, hgt S i = hgt S' i := by
    intro i hi
    obtain ⟨j, _, e⟩ := mem_pathP.mp (h (mem_pathP.mpr ⟨i, hi, rfl⟩))
    simp only [pc4, Prod.mk.injEq] at e
    have : j = i := by omega
    subst this; omega
  ext i
  by_cases hi : i < N
  · have a := key i hi.le; have b := key (i + 1) hi
    rw [hgt_succ, hgt_succ, a] at b
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp [h1, h2] at b ⊢
  · exact ⟨fun h => absurd (mem_range.mp (hS h)) hi, fun h => absurd (mem_range.mp (hS' h)) hi⟩

/-- cells of a path are ordered -/
theorem pc4_mono (o : Cell) (S : Finset ℕ) {i j : ℕ} (h : i ≤ j) : (pc4 o S i).1 ≤ (pc4 o S j).1 ∧ (pc4 o S i).2 ≤ (pc4 o S j).2 := by
  have := hgt_mono S h; simp only [pc4]; omega
theorem pc4_zero (o : Cell) (S : Finset ℕ) : pc4 o S 0 = o := by simp [pc4, hgt_zero]
theorem pc4_last (o : Cell) {S : Finset ℕ} {N : ℕ} (h : S ⊆ range N) : pc4 o S N = (o.1 + (N - S.card), o.2 + S.card) := by simp only [pc4, hgt_last h]

/-- the path lies in the box between its end cells -/
theorem pathP_box {o : Cell} {S : Finset ℕ} {N : ℕ} (h : S ⊆ range N) {c : Cell} (hc : c ∈ pathP o S N) :
    o.1 ≤ c.1 ∧ c.1 ≤ o.1 + (N - S.card) ∧ o.2 ≤ c.2 ∧ c.2 ≤ o.2 + S.card := by
  obtain ⟨i, hi, rfl⟩ := mem_pathP.mp hc
  have a := pc4_mono o S (Nat.zero_le i); have b := pc4_mono o S hi
  rw [pc4_zero] at a; rw [pc4_last o h] at b; exact ⟨a.1, b.1, a.2, b.2⟩

/-! ### Counting classes -/

open Classical in
/-- if at most `k` members of the family `F` belong to the same class, then at least `|F| / k` classes of `I` occur in `F` -/
theorem card_le_classes {F I : Finset (Finset Cell)} {k : ℕ} (hI : ∀ Q ∈ F, ∃ P ∈ I, Congruent P Q) (hk : ∀ P ∈ I, (F.filter fun Q => Congruent P Q).card ≤ k) :
    F.card ≤ k * (I.filter fun P => ∃ Q ∈ F, Congruent P Q).card := by
  choose! r h1 h2 using hI
  refine card_le_mul_card_image_of_maps_to (f := r) (fun Q hQ => mem_filter.mpr ⟨h1 Q hQ, Q, hQ, h2 Q hQ⟩) k fun P hP => ?_
  refine (card_le_card fun Q hQ => ?_).trans (hk P (mem_filter.mp hP).1)
  obtain ⟨a, b⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨a, b ▸ h2 Q a⟩

/-- the piece touches both axes from inside the first quadrant -/
def Normal (Q : Finset Cell) : Prop := (∀ q ∈ Q, 0 ≤ q.1 ∧ 0 ≤ q.2) ∧ (∃ q ∈ Q, q.1 = 0) ∧ ∃ q ∈ Q, q.2 = 0

theorem Normal.shift {P : Finset Cell} {f : Cell → Cell} {t t' : Cell} (h : Normal (P.image fun p => f p + t)) (h' : Normal (P.image fun p => f p + t')) : t = t' := by
  obtain ⟨a, ⟨b, hb, b0⟩, ⟨c, hc, c0⟩⟩ := h
  obtain ⟨a', ⟨b', hb', b0'⟩, ⟨c', hc', c0'⟩⟩ := h'
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hb; obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
  obtain ⟨p', hp', rfl⟩ := mem_image.mp hb'; obtain ⟨q', hq', rfl⟩ := mem_image.mp hc'
  have x1 := (a _ (mem_image_of_mem _ hp')).1; have x2 := (a' _ (mem_image_of_mem _ hp)).1
  have y1 := (a _ (mem_image_of_mem _ hq')).2; have y2 := (a' _ (mem_image_of_mem _ hq)).2
  simp only [Prod.fst_add, Prod.snd_add] at *
  ext <;> omega

open Classical in
/-- at most 8 normalised sets belong to one class; fewer, if only certain symmetries `σ` are possible -/
theorem card_normal {F : Finset (Finset Cell)} (hF : ∀ Q ∈ F, Normal Q) (P : Finset Cell) (σ : Finset (Bool × Bool × Bool))
    (hσ : ∀ Q ∈ F, ∀ s t, Q = P.image (fun p => sym s.1 s.2.1 s.2.2 p + t) → s ∈ σ) : (F.filter fun Q => Congruent P Q).card ≤ σ.card := by
  have hc : ∀ Q ∈ F.filter (fun Q => Congruent P Q), ∃ s : Bool × Bool × Bool, ∃ t, Q = P.image fun p => sym s.1 s.2.1 s.2.2 p + t := by
    intro Q hQ; obtain ⟨a, b, c, t, e⟩ := (mem_filter.mp hQ).2; exact ⟨(a, b, c), t, e⟩
  choose! s t e using hc
  refine card_le_card_of_injOn s (fun Q hQ => hσ Q (mem_filter.mp hQ).1 _ _ (e Q hQ)) fun Q hQ Q' hQ' h => ?_
  have h1 := e Q hQ; have h2 := e Q' hQ'
  rw [← h] at h2
  have n1 := hF Q (mem_filter.mp hQ).1; have n2 := hF Q' (mem_filter.mp hQ').1
  rw [h1] at n1; rw [h2] at n2
  rw [h1, h2, n1.shift n2]

open Classical in
theorem card_normal8 {F : Finset (Finset Cell)} (hF : ∀ Q ∈ F, Normal Q) (P : Finset Cell) : (F.filter fun Q => Congruent P Q).card ≤ 8 :=
  (card_normal hF P univ fun _ _ _ _ _ => mem_univ _).trans (by simp)

/-! ### One representative of each class -/

/-- a finite set of pairwise incongruent `n`-ominoes that contains one of each class -/
structure IsReps (n : ℕ) (I : Finset (Finset Cell)) : Prop where
  poly : ∀ P ∈ I, IsPolyomino n P
  ex : ∀ Q, IsPolyomino n Q → ∃ P ∈ I, Congruent P Q
  uniq : ∀ P ∈ I, ∀ Q ∈ I, Congruent P Q → P = Q

theorem congruent_tr (t : Cell) (P : Finset Cell) : Congruent P (tr t P) := ⟨false, false, false, t, by unfold tr; refine Finset.image_congr fun c _ => ?_; simp [sym]⟩

theorem Congruent.refl (P : Finset Cell) : Congruent P P := ⟨false, false, false, 0, by simp [sym]⟩

/-- pairwise incongruent pieces can be completed to such a set -/
theorem exists_reps (n : ℕ) (J : Finset (Finset Cell)) (h1 : ∀ P ∈ J, IsPolyomino n P) (h2 : ∀ P ∈ J, ∀ Q ∈ J, Congruent P Q → P = Q) :
    ∃ I, J ⊆ I ∧ IsReps n I := by
  classical
  set B := (Ico (0 : ℤ) (n + 1) ×ˢ Ico (0 : ℤ) (n + 1)).powerset with hB
  -- a largest incongruent set between `J` and `J ∪ B`
  set C := (J ∪ B).powerset.filter fun I => J ⊆ I ∧ (∀ P ∈ I, IsPolyomino n P) ∧ ∀ P ∈ I, ∀ Q ∈ I, Congruent P Q → P = Q with hC
  obtain ⟨I, hI, hmax⟩ := exists_max_image C card ⟨J, mem_filter.mpr ⟨mem_powerset.mpr subset_union_left, Subset.refl _, h1, h2⟩⟩
  obtain ⟨i0, i1, i2, i3⟩ := mem_filter.mp hI
  refine ⟨I, i1, i2, fun Q hQ => ?_, i3⟩
  by_contra hcon; push Not at hcon
  obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox n Q hQ
  have hc := congruent_tr (-X0, -Y0) Q
  have hQ' := hQ.congr hc
  set Q' := tr (-X0, -Y0) Q with hQ'def
  have hB' : Q' ∈ B := mem_powerset.mpr fun c hc => by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
    have := hbox d hd
    simp only [mem_product, mem_Ico, Prod.fst_add, Prod.snd_add]; omega
  have hn : ∀ P ∈ I, ¬ Congruent P Q' := fun P hP h => hcon P hP (h.trans hc.symm)
  have hni : Q' ∉ I := fun h => hn _ h (Congruent.refl _)
  have := hmax (insert Q' I) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_union_right _ hB') (mem_powerset.mp i0)), i1.trans (subset_insert _ _),
    fun P hP => (mem_insert.mp hP).elim (fun h => h ▸ hQ') (i2 P), fun P hP S hS h => by
      rcases mem_insert.mp hP with rfl | hP <;> rcases mem_insert.mp hS with rfl | hS
      · rfl
      · exact absurd h.symm (hn S hS)
      · exact absurd h (hn P hP)
      · exact i3 P hP S hS h⟩)
  rw [card_insert_of_notMem hni] at this; omega

end Fences
