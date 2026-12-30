import Fences.Minimal
import Fences.Sorting

/-!
# The walk around the region

Darts are directed edges. `nxt P` follows the boundary of `P` with `P` on the right ("turn right if the cell ahead on
the right is not in the piece"). `sg` follows the boundary of the region through all pieces: when `nxt P` leaves the
region, it changes to the neighbouring piece by reversing the attachment edge.
-/

namespace Fences
open Finset

def dir (h : Fin 4) : Cell := match h with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- a directed edge: start vertex and direction (0 = E, 1 = N, 2 = W, 3 = S) -/
abbrev Dart := Cell × Fin 4
def dest (d : Dart) : Cell := d.1 + dir d.2
def lc (d : Dart) : Cell := quad d.1 d.2
def rc (d : Dart) : Cell := quad d.1 (d.2 + 3)
def rev (d : Dart) : Dart := (dest d, d.2 + 2)
/-- twice the midpoint -/
def mid (d : Dart) : Cell := d.1 + dest d

theorem lc_dest (d : Dart) : lc d = quad (dest d) (d.2 + 1) := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [lc, dest, dir, quad] <;> omega
theorem rc_dest (d : Dart) : rc d = quad (dest d) (d.2 + 2) := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [rc, dest, dir, quad] <;> omega
theorem dest_rev (d : Dart) : dest (rev d) = d.1 := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [rev, dest, dir]
theorem rev_rev (d : Dart) : rev (rev d) = d := by
  refine Prod.ext (dest_rev d) ?_
  show d.2 + 2 + 2 = d.2
  generalize d.2 = h; revert h; decide
theorem lc_rev (d : Dart) : lc (rev d) = rc d := by rw [rc_dest]; rfl
theorem rc_rev (d : Dart) : rc (rev d) = lc d := by rw [← lc_rev, rev_rev]
theorem mid_rev (d : Dart) : mid (rev d) = mid d := by unfold mid; rw [dest_rev, add_comm]; rfl
theorem dart_ext {d e : Dart} (h : dest d = dest e) (h' : d.2 = e.2) : d = e := by
  refine Prod.ext ?_ h'; unfold dest at h; rw [h'] at h; exact add_right_cancel h

/-- new direction and turn, arriving at `v` with direction `h` -/
def nd (P : Finset Cell) (v : Cell) (h : Fin 4) : Fin 4 :=
  if quad v (h + 3) ∉ P then h + 3 else if quad v h ∉ P then h else h + 1
def tn (P : Finset Cell) (d : Dart) : ℤ :=
  if quad (dest d) (d.2 + 3) ∉ P then -1 else if quad (dest d) d.2 ∉ P then 0 else 1
def nxt (P : Finset Cell) (d : Dart) : Dart := (dest d, nd P (dest d) d.2)

/-- boundary darts of `P`: `P` on the right, not on the left -/
def Bd (P : Finset Cell) (d : Dart) : Prop := rc d ∈ P ∧ lc d ∉ P

theorem fin_33 : ∀ h : Fin 4, h + 3 + 3 = h + 2 := by decide
theorem fin_13 : ∀ h : Fin 4, h + 1 + 3 = h := by decide

theorem Bd.nxt {P : Finset Cell} {d : Dart} (h : Bd P d) : Bd P (nxt P d) := by
  obtain ⟨h1, h2⟩ := h
  rw [rc_dest] at h1; rw [lc_dest] at h2
  unfold Bd rc lc Fences.nxt nd
  by_cases a : quad (dest d) (d.2 + 3) ∈ P
  · by_cases b : quad (dest d) d.2 ∈ P
    · simp only [a, b, not_true_eq_false, ite_false]; rw [fin_13]; exact ⟨b, h2⟩
    · simp only [a, b, not_true_eq_false, not_false_eq_true, ite_false, ite_true]; exact ⟨trivial, trivial⟩
  · simp only [a, not_false_eq_true, ite_true]; rw [fin_33]; exact ⟨h1, trivial⟩

theorem nd_inj : ∀ (g : Fin 4 → Bool) (h h' : Fin 4), g (h + 2) = true → g (h + 1) = false → g (h' + 2) = true →
    g (h' + 1) = false →
    (if g (h + 3) = false then h + 3 else if g h = false then h else h + 1) =
      (if g (h' + 3) = false then h' + 3 else if g h' = false then h' else h' + 1) → h = h' := by decide

theorem nxt_inj {P : Finset Cell} {d e : Dart} (hd : Bd P d) (he : Bd P e) (h : nxt P d = nxt P e) : d = e := by
  have h1 : dest d = dest e := congrArg Prod.fst h
  have h2 : nd P (dest d) d.2 = nd P (dest e) e.2 := congrArg Prod.snd h
  refine dart_ext h1 ?_
  obtain ⟨a1, a2⟩ := hd; obtain ⟨b1, b2⟩ := he
  rw [rc_dest] at a1 b1; rw [lc_dest] at a2 b2
  rw [← h1] at b1 b2 h2
  refine nd_inj (fun k => decide (quad (dest d) k ∈ P)) d.2 e.2 (by simpa) (by simpa) (by simpa) (by simpa) ?_
  simpa [nd] using h2

/-- the piece that covers a cell -/
noncomputable def pc (S : Finset (Finset Cell)) (c : Cell) : Finset Cell :=
  open Classical in if h : ∃ Q ∈ S, c ∈ Q then h.choose else ∅

variable {S : Finset (Finset Cell)} {r0 : Cell} {R : Finset Cell}

theorem MinEncl.pc_eq (m : MinEncl S r0 R) {Q : Finset Cell} (hQ : Q ∈ S) {c : Cell} (hc : c ∈ Q) : pc S c = Q := by
  have h : ∃ Q ∈ S, c ∈ Q := ⟨Q, hQ, hc⟩
  unfold pc; rw [dite_eq_left h]
  by_contra hne
  exact disjoint_left.mp (m.disj _ h.choose_spec.1 _ hQ hne) h.choose_spec.2 hc

/-- a cell around a vertex of the region is in the region or covered -/
theorem MinEncl.covered (m : MinEncl S r0 R) {v : Cell} (hv : v ∈ verts R) {k : Fin 4} (hk : quad v k ∉ R) :
    ∃ Q ∈ S, quad v k ∈ Q := by
  obtain ⟨j, hj⟩ := mem_verts.mp hv
  have hne : j ≠ k := by rintro rfl; exact hk hj
  refine m.nbr hj ?_ hk
  rcases fin_f j k hne with rfl | rfl | rfl
  · exact adj8_of_adj4 (adj4_quad v j)
  · exact adj8_diag v j
  · exact adj8_symm (adj8_of_adj4 (adj4_quad v k))

theorem MinEncl.pc_mem (m : MinEncl S r0 R) {v : Cell} (hv : v ∈ verts R) {k : Fin 4} (hk : quad v k ∉ R) :
    pc S (quad v k) ∈ S ∧ quad v k ∈ pc S (quad v k) := by
  obtain ⟨Q, hQ, h⟩ := m.covered hv hk
  rw [m.pc_eq hQ h]; exact ⟨hQ, h⟩

/-- darts of the walk: boundary darts of the region (region on the left), and attachment edges, directed towards the region -/
structure InOm (S : Finset (Finset Cell)) (R : Finset Cell) (d : Dart) : Prop where
  dv : dest d ∈ verts R
  r : rc d ∉ R
  l : lc d ∈ R ∨ lc d ∉ pc S (rc d)

/-- the step of the walk -/
noncomputable def sg (S : Finset (Finset Cell)) (R : Finset Cell) (d : Dart) : Dart :=
  if lc (nxt (pc S (rc d)) d) ∈ R then nxt (pc S (rc d)) d else rev (nxt (pc S (rc d)) d)

theorem MinEncl.bd (m : MinEncl S r0 R) {d : Dart} (h : InOm S R d) : pc S (rc d) ∈ S ∧ Bd (pc S (rc d)) d := by
  have h1 := m.pc_mem h.dv (k := d.2 + 2) (by rw [← rc_dest]; exact h.r)
  rw [← rc_dest] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  rcases h.l with h2 | h2
  · exact fun h3 => m.not_mem_R h1.1 h3 h2
  · exact h2

theorem InOm.dest_sg (d : Dart) : (sg S R d).1 = dest d ∧ lc (sg S R d) ∈ R ∨ dest (sg S R d) = dest d ∧ lc (sg S R d) ∉ R ∨ lc (sg S R d) = rc (nxt (pc S (rc d)) d) := by
  unfold sg; split_ifs with h
  · exact .inl ⟨rfl, h⟩
  · exact .inr (.inr (lc_rev _))

theorem MinEncl.sg_mem (m : MinEncl S r0 R) {d : Dart} (h : InOm S R d) : InOm S R (sg S R d) := by
  obtain ⟨hP, hb⟩ := m.bd h
  have hb' := hb.nxt
  have hr : rc (nxt (pc S (rc d)) d) ∉ R := m.not_mem_R hP hb'.1
  unfold sg; split_ifs with h1
  · exact ⟨mem_verts.mpr ⟨(nxt (pc S (rc d)) d).2 + 1, by rw [← lc_dest]; exact h1⟩, hr, .inl h1⟩
  · have hv : dest (rev (nxt (pc S (rc d)) d)) = dest d := by rw [dest_rev]; rfl
    refine ⟨by rw [hv]; exact h.dv, by rw [rc_rev]; exact h1, .inr ?_⟩
    rw [lc_rev, rc_rev]
    obtain ⟨hQ, hlQ⟩ := m.pc_mem h.dv (k := (nxt (pc S (rc d)) d).2) h1
    change pc S (lc (nxt (pc S (rc d)) d)) ∈ S at hQ
    change lc (nxt (pc S (rc d)) d) ∈ pc S (lc (nxt (pc S (rc d)) d)) at hlQ
    intro h2
    have := m.pc_eq hQ h2
    rw [m.pc_eq hP hb'.1] at this
    rw [← this] at hlQ; exact hb'.2 hlQ

theorem MinEncl.sg_inj (m : MinEncl S r0 R) {d e : Dart} (hd : InOm S R d) (he : InOm S R e)
    (h : sg S R d = sg S R e) : d = e := by
  obtain ⟨hP, hb⟩ := m.bd hd
  obtain ⟨hQ, hc⟩ := m.bd he
  have key : nxt (pc S (rc d)) d = nxt (pc S (rc e)) e := by
    unfold sg at h
    split_ifs at h with h1 h2 h2
    · exact h
    · rw [h, lc_rev] at h1; exact absurd h1 (m.not_mem_R hQ hc.nxt.1)
    · rw [← h, lc_rev] at h2; exact absurd h2 (m.not_mem_R hP hb.nxt.1)
    · rw [← rev_rev (nxt _ d), h, rev_rev]
  have e1 := m.pc_eq hP hb.nxt.1
  rw [key, m.pc_eq hQ hc.nxt.1] at e1
  rw [← e1] at key hb
  exact nxt_inj hb hc key

/-! ### The walk is a single orbit -/

/-- the darts of the walk as a finite set -/
noncomputable def Om (S : Finset (Finset Cell)) (R : Finset Cell) : Finset Dart :=
  open Classical in ((verts R ×ˢ univ).image fun e : Cell × Fin 4 => ((e.1 - dir e.2, e.2) : Dart)).filter (InOm S R)

theorem mem_Om {d : Dart} : d ∈ Om S R ↔ InOm S R d := by
  classical
  simp only [Om, mem_filter, mem_image, mem_product, mem_univ, and_true, and_iff_right_iff_imp]
  intro h
  exact ⟨(dest d, d.2), h.dv, by simp [dest]⟩

/-- signed crossing of the dart `d` with the ray from the cell `c` to the right -/
def cr (d : Dart) (c : Cell) : ℤ :=
  if d.2 = 1 then (if d.1.2 = c.2 ∧ c.1 < d.1.1 then 1 else 0)
  else if d.2 = 3 then (if d.1.2 = c.2 + 1 ∧ c.1 < d.1.1 then -1 else 0) else 0

theorem cr_right (d : Dart) (x y : ℤ) : cr d (x, y) - cr d (x + 1, y) =
    (if d = ((x + 1, y), 1) then 1 else 0) - (if d = ((x + 1, y + 1), 3) then 1 else 0) := by
  obtain ⟨⟨a, b⟩, h⟩ := d
  fin_cases h <;> simp [cr] <;> split_ifs <;> omega

theorem cr_up (d : Dart) (x y : ℤ) : cr d (x, y) - cr d (x, y + 1) =
    ((if (dest d).2 = y + 1 ∧ x < (dest d).1 then 1 else 0) - (if d.1.2 = y + 1 ∧ x < d.1.1 then 1 else 0))
    - (if d = ((x, y + 1), 0) then 1 else 0) + (if d = ((x + 1, y + 1), 2) then 1 else 0) := by
  obtain ⟨⟨a, b⟩, h⟩ := d
  fin_cases h <;> simp [cr, dest, dir] <;> split_ifs <;> omega

/-- the "virtual start" of a dart of the walk -/
def pst (R : Finset Cell) (d : Dart) : Cell := if lc d ∈ R then d.1 else dest d

theorem pst_sg (d : Dart) (h : ¬ lc (nxt (pc S (rc d)) d) ∈ R → rc (nxt (pc S (rc d)) d) ∉ R) :
    pst R (sg S R d) = dest d := by
  unfold sg; split_ifs with h1
  · unfold pst; rw [ite_eq_left h1]; rfl
  · unfold pst; rw [lc_rev, ite_eq_right (h h1), dest_rev]; rfl

/-- every step sequence reaches a boundary dart of the region -/
theorem MinEncl.no_stall (m : MinEncl S r0 R) (O : Finset Dart) (hO : O ⊆ Om S R) (hcl : ∀ d ∈ O, sg S R d ∈ O)
    (hne : O.Nonempty) : ∃ d ∈ O, lc d ∈ R := by
  by_contra hcon
  push Not at hcon
  -- `t` = distance from the current cell to the next cell of the region around the vertex
  have key : ∀ t : ℕ, t < 4 → ∀ d ∈ O, quad (dest d) (d.2 + 2 + Fin.ofNat 4 t) ∉ R := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht d hd
      have hd' := mem_Om.mp (hO hd)
      have hs := hcl d hd
      have hn := hcon _ hs
      have hs' : sg S R d = rev (nxt (pc S (rc d)) d) := by
        unfold sg at hn ⊢; split_ifs with h1
        · rw [ite_eq_left h1] at hn; exact absurd h1 hn
        · rfl
      obtain ⟨hP, hb⟩ := m.bd hd'
      have inP : ∀ k, quad (dest d) k ∈ pc S (rc d) → quad (dest d) k ∉ R := fun k h => m.not_mem_R hP h
      have hd1 : dest (rev (nxt (pc S (rc d)) d)) = dest d := by rw [dest_rev]; rfl
      have hd2 : (rev (nxt (pc S (rc d)) d)).2 = nd (pc S (rc d)) (dest d) d.2 + 2 := rfl
      have hlc : quad (dest d) (d.2 + 1) ∉ R := by rw [← lc_dest]; exact hcon d hd
      have hrc : quad (dest d) (d.2 + 2) ∉ R := by rw [← rc_dest]; exact hd'.r
      have ih' : ∀ s < t, quad (dest d) (nd (pc S (rc d)) (dest d) d.2 + 2 + 2 + Fin.ofNat 4 s) ∉ R := by
        intro s hs1
        have := ih s hs1 (by omega) _ hs
        rw [hs', hd1, hd2] at this; exact this
      generalize hh : d.2 = h at *
      generalize dest d = v at *
      by_cases a : quad v (h + 3) ∈ pc S (rc d)
      · by_cases b : quad v h ∈ pc S (rc d)
        · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · simpa using hrc
          · have e : h + 2 + Fin.ofNat 4 1 = h + 3 := by clear * -; revert h; decide
            rw [e]; exact inP _ a
          · have e : h + 2 + Fin.ofNat 4 2 = h := by clear * -; revert h; decide
            rw [e]; exact inP _ b
          · have e : h + 2 + Fin.ofNat 4 3 = h + 1 := by clear * -; revert h; decide
            rw [e]; exact hlc
        · have hnd : nd (pc S (rc d)) v h = h := by simp [nd, a, b]
          rw [hnd] at ih'
          have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · simpa using hrc
          · have e : h + 2 + Fin.ofNat 4 1 = h + 3 := by clear * -; revert h; decide
            rw [e]; exact inP _ a
          · have e : h + 2 + Fin.ofNat 4 2 = h + 2 + 2 + Fin.ofNat 4 0 := by clear * -; revert h; decide
            rw [e]; exact ih' 0 (by omega)
          · have e : h + 2 + Fin.ofNat 4 3 = h + 1 := by clear * -; revert h; decide
            rw [e]; exact hlc
      · have hnd : nd (pc S (rc d)) v h = h + 3 := by simp [nd, a]
        rw [hnd] at ih'
        have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · simpa using hrc
        · have e : h + 2 + Fin.ofNat 4 1 = h + 3 + 2 + 2 + Fin.ofNat 4 0 := by clear * -; revert h; decide
          rw [e]; exact ih' 0 (by omega)
        · have e : h + 2 + Fin.ofNat 4 2 = h + 3 + 2 + 2 + Fin.ofNat 4 1 := by clear * -; revert h; decide
          rw [e]; exact ih' 1 (by omega)
        · have e : h + 2 + Fin.ofNat 4 3 = h + 1 := by clear * -; revert h; decide
          rw [e]; exact hlc
  obtain ⟨d, hd⟩ := hne
  obtain ⟨j, hj⟩ := mem_verts.mp (mem_Om.mp (hO hd)).dv
  have : ∃ t : ℕ, t < 4 ∧ d.2 + 2 + Fin.ofNat 4 t = j := by
    generalize d.2 = h; clear hj; revert h j; decide
  obtain ⟨t, ht, e⟩ := this
  exact key t ht d hd (by rw [e]; exact hj)

/-- a closed set of darts of the walk that contains one boundary dart of the region contains all of them -/
theorem MinEncl.closed_all (m : MinEncl S r0 R) (O : Finset Dart) (hO : O ⊆ Om S R) (hcl : ∀ d ∈ O, sg S R d ∈ O)
    {d0 : Dart} (h0 : d0 ∈ O) (h0R : lc d0 ∈ R) : ∀ d ∈ Om S R, lc d ∈ R → d ∈ O := by
  classical
  have hinj : Set.InjOn (sg S R) O := fun a ha b hb h => m.sg_inj (mem_Om.mp (hO ha)) (mem_Om.mp (hO hb)) h
  have himg : O.image (sg S R) = O :=
    Finset.eq_of_subset_of_card_le (by intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact hcl a ha)
      (by rw [card_image_of_injOn hinj])
  have hback : ∀ d, InOm S R d → sg S R d ∈ O → d ∈ O := by
    intro d hd h
    rw [← himg] at h
    obtain ⟨a, ha, e⟩ := mem_image.mp h
    rwa [← m.sg_inj (mem_Om.mp (hO ha)) hd e]
  let A := O.filter fun d => lc d ∈ R
  let w : Cell → ℤ := fun c => ∑ d ∈ A, cr d c
  -- conservation at the vertices
  have cons : ∀ f : Cell → ℤ, ∑ d ∈ A, (f (dest d) - f d.1) = 0 := by
    intro f
    have h1 : ∑ d ∈ O, f (pst R (sg S R d)) = ∑ d ∈ O, f (pst R d) := by
      conv_rhs => rw [← himg]
      rw [Finset.sum_image hinj]
    have h2 : ∑ d ∈ O, f (pst R (sg S R d)) = ∑ d ∈ O, f (dest d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hP, hb⟩ := m.bd (mem_Om.mp (hO hd))
      rw [pst_sg d fun _ => m.not_mem_R hP hb.nxt.1]
    have h3 : ∑ d ∈ O, (f (dest d) - f (pst R d)) = 0 := by rw [Finset.sum_sub_distrib, ← h2, h1, sub_self]
    rw [Finset.sum_filter]
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold pst; split_ifs <;> simp
  have memA : ∀ d, d ∈ A → lc d ∈ R ∧ rc d ∉ R := fun d hd =>
    ⟨(mem_filter.mp hd).2, (mem_Om.mp (hO (mem_filter.mp hd).1)).r⟩
  -- the jump across an edge
  have jr : ∀ x y, w (x, y) - w (x + 1, y) = (if ((x + 1, y), 1) ∈ A then 1 else 0) - (if ((x + 1, y + 1), 3) ∈ A then 1 else 0) := by
    intro x y
    simp only [w, ← Finset.sum_sub_distrib, cr_right]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have ju : ∀ x y, w (x, y) - w (x, y + 1) = - (if ((x, y + 1), 0) ∈ A then 1 else 0) + (if ((x + 1, y + 1), 2) ∈ A then 1 else 0) := by
    intro x y
    have := cons fun p => if p.2 = y + 1 ∧ x < p.1 then 1 else 0
    simp only [w, ← Finset.sum_sub_distrib, cr_up]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.sum_ite_eq']; ring
  have jump : ∀ d : Dart, w (lc d) - w (rc d) = (if d ∈ A then 1 else 0) - (if rev d ∈ A then 1 else 0) := by
    rintro ⟨⟨x, y⟩, h⟩
    clear hcl hback cons memA himg hinj h0R
    fin_cases h
    · have := ju x (y - 1); simp only [sub_add_cancel] at this
      simp only [lc, rc, quad, rev, dest, dir] at *; simp [sub_eq_add_neg] at *; linarith
    · have := jr (x - 1) y; simp only [sub_add_cancel] at this
      simp only [lc, rc, quad, rev, dest, dir] at *; simp [sub_eq_add_neg] at *; linarith
    · have := ju (x - 1) (y - 1); simp only [sub_add_cancel] at this
      simp only [lc, rc, quad, rev, dest, dir] at *; simp [sub_eq_add_neg] at *; linarith
    · have := jr (x - 1) (y - 1); simp only [sub_add_cancel] at this
      simp only [lc, rc, quad, rev, dest, dir] at *; simp [sub_eq_add_neg] at *; linarith
  have dart_of : ∀ a b, Adj4 a b → ∃ d : Dart, lc d = a ∧ rc d = b := by
    intro a b h
    rcases adj4_iff.mp h with rfl | rfl | rfl | rfl
    · exact ⟨((a.1 + 1, a.2), 1), by simp [lc, quad], by simp [rc, quad]⟩
    · exact ⟨((b.1 + 1, b.2 + 1), 3), by simp [lc, quad], by simp [rc, quad]⟩
    · exact ⟨((a.1 + 1, a.2 + 1), 2), by simp [lc, quad], by simp [rc, quad]⟩
    · exact ⟨((b.1, b.2 + 1), 0), by simp [lc, quad], by simp [rc, quad]⟩
  have same : ∀ a b, Adj4 a b → (a ∈ R ↔ b ∈ R) → w a = w b := by
    intro a b h hab
    obtain ⟨d, rfl, rfl⟩ := dart_of a b h
    have := jump d
    have h1 : d ∉ A := fun h => (memA d h).2 (hab.mp (memA d h).1)
    have h2 : rev d ∉ A := fun h => by
      have := memA _ h; rw [lc_rev, rc_rev] at this; exact this.2 (hab.mpr this.1)
    simp [h1, h2] at this; linarith
  -- constant outside
  have outC : ∀ p, p ∉ R → ∀ q, q ∉ R → w p = w q := by
    intro p hp q hq
    have := m.compl_connected p hp q hq
    clear hq
    induction this with
    | refl => rfl
    | tail _ hs ih =>
        rw [ih]
        obtain ⟨h1, h2, h3 | ⟨_, _, h, _⟩⟩ := hs
        · exact same _ _ h3 (by simp [h1, h2])
        · simp [neg] at h
  have omR : ∀ d : Dart, lc d ∈ R → rc d ∉ R → InOm S R d := fun d h1 h2 =>
    ⟨mem_verts.mpr ⟨_, by rw [← lc_dest]; exact h1⟩, h2, .inl h1⟩
  have value : ∀ d : Dart, lc d ∈ R → rc d ∉ R → w (lc d) - w (rc d) = if d ∈ O then 1 else 0 := by
    intro d h1 h2
    have h3 : rev d ∉ A := fun h => by have := (memA _ h).1; rw [lc_rev] at this; exact h2 this
    have h4 : d ∈ A ↔ d ∈ O := by simp [A, h1]
    rw [jump]; simp [h3, h4]
  -- constant on the region
  have inC : ∀ p ∈ R, ∀ q ∈ R, w p = w q := by
    intro p hp q hq
    have := connectedJ_R m.region p hp q hq
    clear hq
    induction this with
    | refl => rfl
    | tail _ hs ih =>
        rw [ih]
        obtain ⟨h1, h2, h3 | ⟨v, k, _, rfl, rfl⟩⟩ := hs
        · exact same _ _ h3 (by simp [h1, h2])
        · -- diagonal cells: the walk turns right around the cell between them
          have a1 := adj4_quad v k
          have a2 := adj4_quad v (k + 1); rw [fin_a] at a2
          by_cases hx : quad v (k + 1) ∈ R
          · rw [same _ _ a1 (by simp [h1, hx]), same _ _ a2 (by simp [h2, hx])]
          -- the dart arriving at `v` with `quad v k` on the left
          let d : Dart := (v - dir (k + 3), k + 3)
          have hdv : dest d = v := by simp [d, dest]
          have hl : lc d = quad v k := by rw [lc_dest, hdv]; exact congrArg _ (fin_c k)
          have hr : rc d = quad v (k + 1) := by
            rw [rc_dest, hdv]; congr 1; show k + 3 + 2 = k + 1; clear * -; revert k; decide
          have hdO := omR d (by rw [hl]; exact h1) (by rw [hr]; exact hx)
          have hq2 : quad v (d.2 + 3) = quad v (k + 2) := by congr 1; show k + 3 + 3 = k + 2; clear * -; revert k; decide
          have hn : nxt (pc S (rc d)) d = (v, d.2 + 3) := by
            unfold nxt nd; rw [hdv, ite_eq_left]
            rw [hq2]; exact fun h => m.not_mem_R (m.bd hdO).1 h h2
          have hln : lc (nxt (pc S (rc d)) d) = quad v (k + 2) := by rw [hn, ← hq2]; rfl
          have hs : sg S R d = nxt (pc S (rc d)) d := by unfold sg; rw [ite_eq_left]; rw [hln]; exact h2
          have hrn : rc (nxt (pc S (rc d)) d) = quad v (k + 1) := by
            rw [hn]; unfold rc; congr 1; show k + 3 + 3 + 3 = k + 1; clear * -; revert k; decide
          have v1 := value d (by rw [hl]; exact h1) (by rw [hr]; exact hx)
          have v2 := value (sg S R d) (by rw [hs, hln]; exact h2) (by rw [hs, hrn]; exact hx)
          have : d ∈ O ↔ sg S R d ∈ O := ⟨hcl d, hback d hdO⟩
          rw [hl, hr] at v1
          rw [← ite_congr (propext this) (fun _ => rfl) (fun _ => rfl), hs, hln, hrn] at v2
          linarith
  intro d hd hl
  have hr := (mem_Om.mp hd).r
  have v0 := value d0 h0R (mem_Om.mp (hO h0)).r
  have v1 := value d hl hr
  rw [inC _ hl _ h0R, outC _ hr _ (mem_Om.mp (hO h0)).r, v0] at v1
  by_contra h
  simp [h0, h] at v1

/-- **The walk is a single orbit.** -/
theorem MinEncl.single_orbit (m : MinEncl S r0 R) (O : Finset Dart) (hO : O ⊆ Om S R) (hcl : ∀ d ∈ O, sg S R d ∈ O)
    (hne : O.Nonempty) : O = Om S R := by
  classical
  obtain ⟨d0, h0, h0R⟩ := m.no_stall O hO hcl hne
  by_contra hcon
  have hinj : Set.InjOn (sg S R) O := fun a ha b hb h => m.sg_inj (mem_Om.mp (hO ha)) (mem_Om.mp (hO hb)) h
  have himg : O.image (sg S R) = O :=
    Finset.eq_of_subset_of_card_le (by intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact hcl a ha)
      (by rw [card_image_of_injOn hinj])
  obtain ⟨d, hd, hdR⟩ := m.no_stall (Om S R \ O) sdiff_subset (by
    intro d hd
    rw [mem_sdiff] at *
    refine ⟨mem_Om.mpr (m.sg_mem (mem_Om.mp hd.1)), fun h => hd.2 ?_⟩
    rw [← himg] at h
    obtain ⟨a, ha, e⟩ := mem_image.mp h
    rwa [← m.sg_inj (mem_Om.mp (hO ha)) (mem_Om.mp hd.1) e]) (by
    rw [Finset.sdiff_nonempty]; exact fun h => hcon (Finset.Subset.antisymm hO h))
  exact (mem_sdiff.mp hd).2 (m.closed_all O hO hcl h0 h0R d (mem_sdiff.mp hd).1 hdR)

end Fences
