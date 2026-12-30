import Fences.Gu4
import Fences.Gu7

/-! # Shortest paths (`PathStatement`) -/

namespace Fences.GU
open Finset

/-- the cells of the path with the steps `w` from `c` -/
def tra : Cell → List (Fin 4) → List Cell
  | c, [] => [c]
  | c, h :: w => c :: tra (c + dir h) w
/-- the last cell -/
def fin : Cell → List (Fin 4) → Cell
  | c, [] => c
  | c, h :: w => fin (c + dir h) w

theorem self_tra (c : Cell) (w : List (Fin 4)) : c ∈ tra c w := by cases w <;> simp [tra]
theorem fin_tra (w : List (Fin 4)) : ∀ c, fin c w ∈ tra c w := by
  induction w with
  | nil => intro c; simp [tra, fin]
  | cons h w ih => intro c; exact List.mem_cons_of_mem _ (ih _)
theorem tra_length (w : List (Fin 4)) : ∀ c, (tra c w).length = w.length + 1 := by
  induction w with
  | nil => intro c; rfl
  | cons h w ih => intro c; simp [tra, ih]
theorem tra_suffix (w : List (Fin 4)) : ∀ c, ∀ x ∈ tra c w, ∃ w', w'.length ≤ w.length ∧ (∀ y ∈ tra x w', y ∈ tra c w) ∧ fin x w' = fin c w := by
  induction w with
  | nil => intro c x hx; rw [List.mem_singleton.mp hx]; exact ⟨[], le_rfl, fun y hy => hy, rfl⟩
  | cons h w ih =>
      intro c x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h :: w, le_rfl, fun y hy => hy, rfl⟩
      · obtain ⟨w', h1, h2, h3⟩ := ih _ x hx
        exact ⟨w', h1.trans (Nat.le_succ _), fun y hy => List.mem_cons_of_mem _ (h2 y hy), h3⟩

theorem adj4_dir {c d : Cell} : Adj4 c d ↔ ∃ h : Fin 4, d = c + dir h := by
  obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := d
  rw [adj4_iff]
  constructor
  · rintro (h | h | h | h) <;> simp only [Prod.mk.injEq] at h
    · exact ⟨0, by simp [dir]; omega⟩
    · exact ⟨2, by simp [dir]; omega⟩
    · exact ⟨1, by simp [dir]; omega⟩
    · exact ⟨3, by simp [dir]; omega⟩
  · rintro ⟨h, e⟩; fin_cases h <;> simp [dir] at e <;> simp only [Prod.mk.injEq] <;> omega

/-- `w` leads inside `P` from `c` to `e` -/
def Way (P : Finset Cell) (c e : Cell) (w : List (Fin 4)) : Prop := (∀ x ∈ tra c w, x ∈ P) ∧ fin c w = e

theorem way_exists {P : Finset Cell} {c e : Cell} (h : Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ Adj4 a b) c e) (he : e ∈ P) : ∃ w, Way P c e w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], fun x hx => by rw [List.mem_singleton.mp hx]; exact he, rfl⟩
  | head h _ ih =>
      obtain ⟨w, h1, h2⟩ := ih
      obtain ⟨s, rfl⟩ := adj4_dir.mp h.2.2
      refine ⟨s :: w, fun x hx => ?_, h2⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h.1, h1 x hx]

/-- a shortest way -/
def Short (P : Finset Cell) (c e : Cell) (w : List (Fin 4)) : Prop := Way P c e w ∧ ∀ w', Way P c e w' → w.length ≤ w'.length

theorem short_exists {P : Finset Cell} (hP : Connected Adj4 P) {c e : Cell} (hc : c ∈ P) (he : e ∈ P) : ∃ w, Short P c e w := by
  classical
  obtain ⟨w, hw⟩ := way_exists (hP.2 c hc e he) he
  have hex : ∃ k, ∃ w, Way P c e w ∧ w.length = k := ⟨_, w, hw, rfl⟩
  obtain ⟨w0, h1, h2⟩ := Nat.find_spec hex
  exact ⟨w0, h1, fun w' hw' => h2 ▸ Nat.find_min' hex ⟨w', hw', rfl⟩⟩

theorem Short.tail {P : Finset Cell} {c e : Cell} {h : Fin 4} {w : List (Fin 4)} (hs : Short P c e (h :: w)) : Short P (c + dir h) e w := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  refine ⟨⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), h2⟩, fun w' hw' => ?_⟩
  have := h3 (h :: w') ⟨fun x hx => ?_, hw'.2⟩
  · simpa using this
  · rcases List.mem_cons.mp hx with rfl | hx
    exacts [h1 _ (self_tra _ _), hw'.1 x hx]

/-- from a cell of the path there is no shorter way than the rest of the path -/
theorem Short.no_return {P : Finset Cell} {c e : Cell} {h : Fin 4} {w : List (Fin 4)} (hs : Short P c e (h :: w)) : c ∉ tra (c + dir h) w := by
  intro hc
  obtain ⟨w', h1, h2, h3⟩ := tra_suffix w _ c hc
  have := hs.2 w' ⟨fun x hx => hs.1.1 x (List.mem_cons_of_mem _ (h2 x hx)), h3.trans hs.1.2⟩
  simp only [List.length_cons] at this; omega

theorem Short.nodup {P : Finset Cell} {e : Cell} : ∀ {w : List (Fin 4)} {c : Cell}, Short P c e w → (tra c w).Nodup
  | [], c, _ => by simp [tra]
  | _ :: _, _, hs => List.nodup_cons.mpr ⟨hs.no_return, hs.tail.nodup⟩

theorem dir_opp (h : Fin 4) : dir (h + 2) = -dir h := by fin_cases h <;> simp [dir]

theorem Short.good {P : Finset Cell} {e : Cell} : ∀ {w : List (Fin 4)} {c : Cell}, Short P c e w → Good w
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [x, y], c, hs => by
      rintro rfl
      refine hs.no_return ?_
      refine List.mem_cons_of_mem _ ?_
      rw [dir_opp, add_neg_cancel_right]; exact self_tra _ _
  | x :: y :: z :: w, c, hs => by
      refine ⟨?_, ?_, hs.tail.good⟩
      · rintro rfl
        refine hs.no_return (List.mem_cons_of_mem _ ?_)
        rw [dir_opp, add_neg_cancel_right]; exact self_tra _ _
      · rintro rfl
        exfalso
        have e1 : c + dir x + dir y + dir (x + 2) = c + dir y := by rw [dir_opp]; abel
        -- the way through `c + dir y` is shorter
        have := hs.2 (y :: w) ⟨fun u hu => ?_, ?_⟩
        · simp only [List.length_cons] at this; omega
        · refine hs.1.1 u ?_
          rcases List.mem_cons.mp hu with rfl | hu
          · exact self_tra _ _
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
            rw [e1]; exact hu
        · have := hs.1.2; simp only [fin] at this ⊢; rwa [e1] at this

theorem fin_ends (w : List (Fin 4)) : ∀ c : Cell, 2 * (fin c w).1 + (fin c w).2 = 2 * c.1 + c.2 + ends w := by
  induction w with
  | nil => intro c; simp [fin, ends]
  | cons h w ih =>
      intro c
      have : ends (h :: w) = 2 * (dir h).1 + (dir h).2 + ends w := by simp [ends]
      rw [fin, ih, this, Prod.fst_add, Prod.snd_add]; ring

/-- the cells of a path are connected -/
theorem tra_conn (w : List (Fin 4)) : ∀ c, Connected Adj4 (tra c w).toFinset := by
  induction w with
  | nil => intro c; refine ⟨⟨c, by simp [tra]⟩, fun p hp q hq => ?_⟩
           simp only [tra, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_singleton] at hp hq; rw [hp, hq]
  | cons h w ih =>
      intro c
      simp only [tra, List.toFinset_cons]
      exact (ih _).insert_cell (List.mem_toFinset.mpr (self_tra _ _)) (adj4_symm (adj4_dir.mpr ⟨h, rfl⟩))

/-- every piece can be moved so that it contains the origin and a cell `(x,y)` with `2x + y = stat P` -/
theorem stat_place {P : Finset Cell} (hP : P.Nonempty) : ∃ Q, Congruent P Q ∧ (0, 0) ∈ Q ∧ ∃ e ∈ Q, 2 * e.1 + e.2 = (stat P : ℤ) := by
  obtain ⟨c, hc, h1⟩ := exists_mem_eq_sup P hP fun c => P.sup fun d => 2 * max (c.1 - d.1).natAbs (c.2 - d.2).natAbs + min (c.1 - d.1).natAbs (c.2 - d.2).natAbs
  obtain ⟨d, hd, h2⟩ := exists_mem_eq_sup P hP fun d => 2 * max (c.1 - d.1).natAbs (c.2 - d.2).natAbs + min (c.1 - d.1).natAbs (c.2 - d.2).natAbs
  have h3 : stat P = 2 * max (c.1 - d.1).natAbs (c.2 - d.2).natAbs + min (c.1 - d.1).natAbs (c.2 - d.2).natAbs := h1.trans h2
  have key : ∃ g : G, (sg g (c - d)).1 = max (c.1 - d.1).natAbs (c.2 - d.2).natAbs ∧ (sg g (c - d)).2 = min (c.1 - d.1).natAbs (c.2 - d.2).natAbs := by
    refine ⟨(decide ((c.1 - d.1).natAbs < (c.2 - d.2).natAbs), if (c.1 - d.1).natAbs < (c.2 - d.2).natAbs then decide (c.2 - d.2 < 0) else decide (c.1 - d.1 < 0),
      if (c.1 - d.1).natAbs < (c.2 - d.2).natAbs then decide (c.1 - d.1 < 0) else decide (c.2 - d.2 < 0)), ?_⟩
    by_cases h : (c.1 - d.1).natAbs < (c.2 - d.2).natAbs <;> by_cases h5 : c.1 - d.1 < 0 <;> by_cases h6 : c.2 - d.2 < 0 <;>
      simp only [sg, sym, h, h5, h6, decide_true, decide_false, ite_true, ite_false, Prod.fst_sub, Prod.snd_sub, Bool.false_eq_true] <;> omega
  obtain ⟨g, g1, g2⟩ := key
  refine ⟨tr (-sg g d) (im g P), congruent_iff.mpr ⟨g, _, rfl⟩, ?_, sg g c + -sg g d, (mem_tr _).mpr (mem_image_of_mem _ hc), ?_⟩
  · have := (mem_tr (-sg g d)).mpr (mem_image_of_mem (sg g) hd); rw [add_neg_cancel] at this; exact this
  · have : sg g c + -sg g d = sg g (c - d) := by
      have := sym_add g.1 g.2.1 g.2.2 (c - d) d
      rw [sub_add_cancel] at this
      unfold sg; rw [this]; abel
    rw [this, g1, g2, h3]; push_cast; ring

theorem paths_finite (ℓ : ℕ) : (paths ℓ).Finite := by
  refine (Set.finite_range (List.ofFn : (Fin ℓ → Fin 4) → List (Fin 4))).subset fun w h => ?_
  obtain ⟨rfl, _⟩ := h
  exact ⟨w.get, List.ofFn_get w⟩
noncomputable def pth (ℓ : ℕ) : Finset (List (Fin 4)) := (paths_finite ℓ).toFinset
theorem mem_pth {ℓ : ℕ} {w : List (Fin 4)} : w ∈ pth ℓ ↔ w.length = ℓ ∧ Good w := by simp [pth, paths]

theorem path_statement : PathStatement := by
  classical
  intro n t F hn hF
  have key : ∀ P ∈ F, ∃ x : Finset Cell × List (Fin 4), Congruent P x.1 ∧ (∀ c ∈ tra (0, 0) x.2, c ∈ x.1) ∧ (tra (0, 0) x.2).Nodup ∧ Good x.2 ∧ ends x.2 = stat P := by
    intro P hP
    have hp := hF.pieces P hP
    obtain ⟨Q, h1, h2, e, he, h3⟩ := stat_place hp.2.1
    have hQ := hp.congr h1
    obtain ⟨w, hw⟩ := short_exists hQ.2 h2 he
    refine ⟨(Q, w), h1, hw.1.1, hw.nodup, hw.good, ?_⟩
    have := fin_ends w (0, 0)
    rw [hw.1.2, h3] at this; simpa using this.symm
  choose! f h1 h2 h3 h4 h5 using key
  have hpoly : ∀ P ∈ F, IsPolyomino n (f P).1 := fun P hP => (hF.pieces P hP).congr (h1 P hP)
  have hI : ∀ P ∈ F, IsPolyomino ((f P).2.length + 1) (tra (0, 0) (f P).2).toFinset := fun P hP =>
    ⟨by rw [List.toFinset_card_of_nodup (h3 P hP), tra_length], tra_conn _ _⟩
  have hlen : ∀ P ∈ F, (f P).2.length + 1 ∈ Icc 1 n := fun P hP => by
    have : (tra (0, 0) (f P).2).toFinset ⊆ (f P).1 := fun c hc => h2 P hP c (List.mem_toFinset.mp hc)
    have := card_le_card this
    rw [(hI P hP).1, (hpoly P hP).1] at this
    rw [mem_Icc]; omega
  -- `stat P > 0`, so the path has at least two cells
  have hlen2 : ∀ P ∈ F, (f P).2.length + 1 ∈ Icc 2 n := fun P hP => by
    have h6 := mem_Icc.mp (hlen P hP)
    refine mem_Icc.mpr ⟨?_, h6.2⟩
    by_contra hcon
    have h7 : (f P).2 = [] := List.length_eq_zero_iff.mp (by omega)
    have h8 := h5 P hP
    rw [h7] at h8
    have h9 : stat P = 0 := by have : ends [] = 0 := rfl; rw [this] at h8; exact_mod_cast h8.symm
    have h10 := (hF.pieces P hP).1
    obtain ⟨c, hc, d, hd, hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
    have h11 := stat_ge hc hd
    refine hne (Prod.ext ?_ ?_) <;> omega
  rw [← sum_fiberwise_of_maps_to (s := F) (t := Icc 2 n) (g := fun P => (f P).2.length + 1) hlen2]
  refine sum_le_sum fun ℓ hℓ => ?_
  have hℓ' := mem_Icc.mp hℓ
  rw [finsum_mem_eq_finite_toFinset_sum _ (paths_finite (ℓ - 1)), sum_mul]
  set B := F.filter fun P => (f P).2.length + 1 = ℓ with hB
  have hBm : ∀ P ∈ B, P ∈ F ∧ (f P).2.length + 1 = ℓ := fun P hP => mem_filter.mp hP
  rw [← sum_fiberwise_of_maps_to (s := B) (t := pth (ℓ - 1)) (g := fun P => (f P).2) fun P hP => mem_pth.mpr ⟨by have := (hBm P hP).2; omega, h4 P (hBm P hP).1⟩]
  refine sum_le_sum fun w _ => ?_
  set C := B.filter fun P => (f P).2 = w with hC
  have hCm : ∀ P ∈ C, P ∈ F ∧ (f P).2.length + 1 = ℓ ∧ (f P).2 = w := fun P hP => by
    obtain ⟨a1, a2⟩ := mem_filter.mp hP; exact ⟨(hBm P a1).1, (hBm P a1).2, a2⟩
  have e1 : ∀ P ∈ C, stat P + 2 - t = (ends w + 2 - t).toNat := fun P hP => by
    obtain ⟨a1, _, a3⟩ := hCm P hP
    have := h5 P a1; rw [a3] at this; omega
  rw [sum_congr rfl e1, sum_const, smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  rcases C.eq_empty_or_nonempty with h | ⟨P0, hP0⟩
  · rw [h]; simp
  have hinj : (C.image fun P => (f P).1).card = C.card := by
    refine card_image_of_injOn fun P hP P' hP' e => ?_
    have a1 := (hCm P hP).1; have a1' := (hCm P' hP').1
    have := (h1 P a1).trans ((e ▸ h1 P' a1' : Congruent P' (f P).1).symm)
    exact fence_incongruent hF a1 a1' this
  rw [← hinj]
  obtain ⟨b1, b2, b3⟩ := hCm P0 hP0
  have hI0 := hI P0 b1; rw [b2, b3] at hI0
  refine contain_card hI0 _ fun X hX => ?_
  obtain ⟨P, hP, rfl⟩ := mem_image.mp hX
  obtain ⟨a1, _, a3⟩ := hCm P hP
  refine ⟨by rw [Nat.add_sub_cancel' hℓ'.2]; exact hpoly P a1, fun c hc => h2 P a1 c ?_⟩
  rw [a3]; exact List.mem_toFinset.mp hc

end Fences.GU
