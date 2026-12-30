import Fences.Gl0
import Fences.GdAll

/-!
# Support vectors, separating lines, same direction, area of the polygon
-/

namespace Fences
open Finset

theorem GG_nil (w : Vec) : GG [] w = 0 := rfl
theorem GG_cons (v : Vec) (L : List Vec) (w : Vec) : GG (v :: L) w = phi w v + GG L w := by simp [GG]
theorem phi_congr {x y : Vec} (h : cls x = cls y) (w : Vec) : phi x w = phi y w := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [cls] at h1 h2; unfold phi; rw [h1, h2]
theorem GG_congrL {x y : Vec} (h : cls x = cls y) (L : List Vec) : GG L x = GG L y := by
  unfold GG; congr 1; exact List.map_congr_left fun v _ => phi_congr h v
theorem GG_nonneg (L : List Vec) (w : Vec) : 0 ≤ GG L w := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  exact le_max_of_le_left (mul_nonneg (cA_nonneg _) (add_nonneg (cA_nonneg _) (cC_nonneg _)))

theorem GG_lower (L : List Vec) (w : Vec) : (cA w + cC w) * T2 L ≤ GG L w := by
  induction L with
  | nil => simp [T2, GG]
  | cons v L ih =>
    rw [GG_cons]; simp only [T2, List.map_cons, List.sum_cons] at *
    have : (cA w + cC w) * cA v ≤ phi w v := le_max_right _ _
    rw [mul_add]; linarith

theorem mul_abs_pos {p : ℤ} (h : 0 < p) (x : ℤ) : |p * x| = p * |x| := by rw [abs_mul, abs_of_pos h]

theorem dot_addL (u v x : Vec) : dot (u + v) x = dot u x + dot v x := by simp [dot]; ring

/-- symmetry with signs `s`, `t` and optional exchange; `symg` is its inverse -/
def symf (s t : ℤ) (sw : Bool) (x : Vec) : Vec := if sw then (s * x.2, t * x.1) else (s * x.1, t * x.2)
def symg (s t : ℤ) (sw : Bool) (x : Vec) : Vec := if sw then (t * x.2, s * x.1) else (s * x.1, t * x.2)

theorem sym_spec {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (sw : Bool) :
    (∀ x y, dot (symf s t sw x) y = dot x (symg s t sw y)) ∧ (∀ y, cls (symg s t sw y) = cls y) ∧ (∀ x, cls (symf s t sw x) = cls x) ∧
    (∀ x y, |det (symf s t sw x) (symf s t sw y)| = |det x y|) ∧ ∀ x, symg s t sw (symf s t sw x) = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y; cases sw <;> simp [dot, symf, symg] <;> ring
  · intro y; rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases sw <;> simp [symg, cls, cA, cC, max_comm, min_comm]
  · intro y; rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases sw <;> simp [symf, cls, cA, cC, max_comm, min_comm]
  · intro x y; rw [abs_eq_abs]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases sw <;> simp only [symf, det, ite_true, Bool.false_eq_true, ite_false] <;>
      first | (left; ring1) | (right; ring1)
  · intro x; rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases sw <;> simp [symf, symg]

/-- the class is reached by a symmetry of the grid -/
theorem exists_sym (e : Vec) : ∃ s t sw, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ symf s t sw (cls e) = e := by
  have sg : ∀ x : ℤ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * |x| = x := fun x => by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, .inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
  obtain ⟨s, hs, h1⟩ := sg e.1; obtain ⟨t, ht, h2⟩ := sg e.2
  rcases le_total |e.2| |e.1| with h | h
  · refine ⟨s, t, false, hs, ht, ?_⟩
    simp only [symf, Bool.false_eq_true, ite_false, cls, cA, cC]; rw [max_eq_left h, min_eq_right h, h1, h2]
  · refine ⟨s, t, true, hs, ht, ?_⟩
    simp only [symf, ite_true, cls, cA, cC]; rw [max_eq_right h, min_eq_left h, h1, h2]

/-- the gradients of `phi · w` at the direction `(a, c)`, `0 ≤ c ≤ a`; `s1` and `s2` differ if `w` is parallel -/
def s1 (e w : Vec) : Vec := if cC w * e.1 ≤ cA w * e.2 then (cA w, cA w) else (cA w + cC w, 0)
def s2 (e w : Vec) : Vec := if cC w * e.1 < cA w * e.2 then (cA w, cA w) else (cA w + cC w, 0)

theorem grad_le (w x : Vec) : dot (cA w, cA w) x ≤ phi x w ∧ dot (cA w + cC w, 0) x ≤ phi x w := by
  have ha := cA_nonneg w; have hc := cC_nonneg w; have hs := cA_add_cC x
  have h1 : x.1 ≤ cA x := (le_abs_self _).trans (le_max_left _ _)
  have h2 : x.1 + x.2 ≤ cA x + cC x := by rw [hs]; exact add_le_add (le_abs_self _) (le_abs_self _)
  constructor
  · refine le_trans ?_ (le_max_right _ _); simp only [dot]; nlinarith
  · refine le_trans ?_ (le_max_left _ _); simp only [dot]; nlinarith

theorem cls_of {a c : ℤ} (h0 : 0 ≤ c) (h1 : c ≤ a) : cA (a, c) = a ∧ cC (a, c) = c := by
  simp only [cA, cC, abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact ⟨max_eq_left h1, min_eq_right h1⟩

theorem s_spec {e : Vec} (h0 : 0 ≤ e.2) (h1 : e.2 ≤ e.1) (w : Vec) :
    (∀ x, dot (s1 e w) x ≤ phi x w) ∧ (∀ x, dot (s2 e w) x ≤ phi x w) ∧ dot (s1 e w) e = phi e w ∧ dot (s2 e w) e = phi e w ∧
    e.1 * ((s1 e w).1 - (s2 e w).1) = (if det (cls w) (cls e) = 0 then cA w else 0) * -e.2 ∧
    e.1 * ((s1 e w).2 - (s2 e w).2) = (if det (cls w) (cls e) = 0 then cA w else 0) * e.1 := by
  obtain ⟨a, c⟩ := e; simp only at h0 h1
  obtain ⟨ea, ec⟩ := cls_of h0 h1
  have hd : det (cls w) (cls (a, c)) = cA w * c - cC w * a := by simp only [det, cls, ea, ec]
  have hp : phi (a, c) w = max (a * (cA w + cC w)) ((a + c) * cA w) := by unfold phi; rw [ea, ec]
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · unfold s1; split_ifs; exacts [(grad_le w x).1, (grad_le w x).2]
  · unfold s2; split_ifs; exacts [(grad_le w x).1, (grad_le w x).2]
  · rw [hp]; unfold s1; simp only; split_ifs with h
    · rw [max_eq_right (by linarith)]; simp only [dot]; ring
    · rw [max_eq_left (by linarith)]; simp only [dot]; ring
  · rw [hp]; unfold s2; simp only; split_ifs with h
    · rw [max_eq_right (by linarith)]; simp only [dot]; ring
    · rw [max_eq_left (by linarith)]; simp only [dot]; ring
  all_goals
    rw [hd]; unfold s1 s2; simp only
    split_ifs <;> first | (exfalso; omega) | (simp only; linarith)

theorem mu2_nonneg (L : List Vec) (e : Vec) : 0 ≤ mu2 L e := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact cA_nonneg v
theorem mu2_cons (w : Vec) (L : List Vec) (e : Vec) : mu2 (w :: L) e = (if det (cls w) (cls e) = 0 then cA w else 0) + mu2 L e := by
  unfold mu2; by_cases h : det (cls w) (cls e) = 0 <;> simp [List.filter_cons, h]
theorem phi10 (v : Vec) : phi (1, 0) v = cA v + cC v := by
  obtain ⟨p1, p2⟩ := cls_of (a := 1) (c := 0) le_rfl (by norm_num)
  unfold phi; rw [p1, p2, one_mul, add_zero, one_mul]; exact max_eq_left (by linarith [cC_nonneg v])

theorem support : SupportStatement := by
  intro L e he
  refine ⟨GG_lower L, ?_⟩
  obtain ⟨s, t, sw, hs, ht, hf⟩ := exists_sym e
  obtain ⟨hfg, hg, _, hdet, hgf⟩ := sym_spec hs ht sw
  set c := cls e with hc
  have h0 : 0 ≤ c.2 := cC_nonneg e
  have h1 : c.2 ≤ c.1 := cC_le_cA e
  have hpos : 0 < c.1 := by
    by_contra h
    have h2 : cA e = 0 := le_antisymm (not_lt.mp h) (cA_nonneg e)
    refine he (Prod.ext ?_ ?_)
    · exact abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h2.le) (abs_nonneg _))
    · exact abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h2.le) (abs_nonneg _))
  have hcc : cls c = c := by obtain ⟨h3, h4⟩ := cls_of h0 h1; exact Prod.ext h3 h4
  -- sums over the list
  have key : ∀ L : List Vec, ∃ u u' : Vec, (∀ x, dot u x ≤ GG L x) ∧ (∀ x, dot u' x ≤ GG L x) ∧ dot u c = GG L c ∧ dot u' c = GG L c ∧
      c.1 * (u.1 - u'.1) = mu2 L c * -c.2 ∧ c.1 * (u.2 - u'.2) = mu2 L c * c.1 := by
    intro L
    induction L with
    | nil => exact ⟨0, 0, by simp [dot, GG], by simp [dot, GG], by simp [dot, GG], by simp [dot, GG], by simp [mu2], by simp [mu2]⟩
    | cons w L ih =>
      obtain ⟨u, u', i1, i2, i3, i4, i5, i6⟩ := ih
      obtain ⟨j1, j2, j3, j4, j5, j6⟩ := s_spec h0 h1 w
      refine ⟨s1 c w + u, s2 c w + u', fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_⟩
      · rw [dot_addL, GG_cons]; exact add_le_add (j1 x) (i1 x)
      · rw [dot_addL, GG_cons]; exact add_le_add (j2 x) (i2 x)
      · rw [dot_addL, GG_cons, j3, i3]
      · rw [dot_addL, GG_cons, j4, i4]
      · rw [mu2_cons]; simp only [Prod.fst_add]; linarith
      · rw [mu2_cons]; simp only [Prod.snd_add]; linarith
  obtain ⟨u, u', i1, i2, i3, i4, i5, i6⟩ := key L
  have hge : GG L c = GG L e := GG_congrL hcc L
  have hgc : symg s t sw e = c := by conv_lhs => rw [← hf]
                                     exact hgf c
  have back : ∀ v, (∀ x, dot v x ≤ GG L x) → Supp L (symf s t sw v) := fun v hv x => by
    rw [hfg]; exact (hv _).trans (GG_congrL (hg x) L).le
  refine ⟨_, _, back u i1, back u' i2, by rw [hfg, hgc, i3, hge], by rw [hfg, hgc, i4, hge], ?_⟩
  have hmu : mu2 L e = mu2 L c := by unfold mu2; rw [hcc]
  rw [hmu, hdet]
  have hm0 := mu2_nonneg L c
  have hdu : c.1 * det u u' = -(mu2 L c * GG L c) := by
    rw [← i4]; simp only [det, dot]; linear_combination u'.2 * i5 - u'.1 * i6
  have hG : c.1 * GG L (1, 0) ≤ GG L c := by
    clear * - h0 h1 hpos
    obtain ⟨a, b⟩ := c; simp only at *
    obtain ⟨ea, eb⟩ := cls_of h0 h1
    induction L with
    | nil => simp [GG]
    | cons v L ih =>
      rw [GG_cons, GG_cons, mul_add]
      refine add_le_add ?_ ih
      rw [phi10]; unfold phi; rw [ea]; exact le_max_left _ _
  have : c.1 * (mu2 L c * GG L (1, 0)) ≤ c.1 * |det u u'| := by
    have h3 : c.1 * |det u u'| = mu2 L c * GG L c := by
      rw [← mul_abs_pos hpos, hdu, abs_neg, abs_of_nonneg (mul_nonneg hm0 (GG_nonneg L c))]
    rw [h3]; nlinarith
  exact le_of_mul_le_mul_left this hpos

/-! ### The area of the polygon -/

theorem polygon : PolygonStatement := by
  intro N m hN
  let f : ℕ → Vec := fun i => m (i % N)
  have key : ∀ n, ((List.range n).map fun i => f (i + 1) - f i).sum = f n - f 0 ∧
      area2 ((List.range n).map fun i => f (i + 1) - f i) = ∑ i ∈ range n, det (f i) (f (i + 1)) + det (f n) (f 0) := by
    intro n
    induction n with
    | zero => simp [area2]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      constructor
      · rw [List.sum_append, ih.1]; simp
      · rw [area2_append, ih.1, ih.2, sum_range_succ]
        simp only [area2, List.sum_cons, List.sum_nil, det, Prod.fst_sub, Prod.snd_sub, add_zero, Prod.fst_zero, Prod.snd_zero]; ring
  have e1 : (List.range N).map (fun i => m ((i + 1) % N) - m i) = (List.range N).map fun i => f (i + 1) - f i := by
    refine List.map_congr_left fun i hi => ?_
    simp only [f]; rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  have e2 : ∑ i ∈ range N, det (m i) (m ((i + 1) % N)) = ∑ i ∈ range N, det (f i) (f (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [f]; rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [e1, e2, (key N).2]
  have : f N = f 0 := by simp [f]
  rw [this, det_self, add_zero]

/-! ### Separating lines -/

theorem dot_neg' (u x : Vec) : dot (-u) x = - dot u x := by simp [dot]; ring
theorem dot_sub' (u x y : Vec) : dot u (x - y) = dot u x - dot u y := by simp [dot]; ring
theorem cls_negL (x : Vec) : cls (-x) = cls x := by simp [cls, cA, cC]

theorem separation : SeparationStatement := by
  intro L P a k u d l hP ho hd hd0 hu hl e he
  have hV : optV P a k = mid (It P a k) - mid a := rfl
  have hb := outer_It ho.2 k
  have g0 := GG_nonneg L (optV P a k)
  constructor
  · obtain ⟨x, hx, hle⟩ := exists_outer_max u he
    have : dot u (mid x - mid a) ≤ GG L (optV P a k) + d := by
      by_cases hxa : a = x
      · rw [← hxa, sub_self]; simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]; linarith
      · obtain ⟨k', h1, h2⟩ := outer_opt_exists hP ho.2 hx hxa
        have := hd a k' h1
        unfold optV at this; rw [h2] at this
        exact (hu _).trans this
    rw [hV] at this hl
    rw [dot_sub'] at *; linarith
  · obtain ⟨x, hx, hle⟩ := exists_outer_max (-u) he
    rw [dot_neg', dot_neg'] at hle
    have : dot u (mid (It P a k) - mid x) ≤ GG L (optV P a k) + d := by
      by_cases hxa : x = It P a k
      · rw [← hxa, sub_self]; simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]; linarith
      · obtain ⟨k', h1, h2⟩ := outer_opt_exists hP hx hb hxa
        have := hd x k' h1
        unfold optV at this; rw [h2] at this
        exact (hu _).trans this
    rw [hV] at this hl
    rw [dot_sub'] at *; linarith

/-! ### Same direction -/

theorem mid_eq_cases {d e : Dart} (h : mid d = mid e) : d = e ∨ d = rev e := by
  obtain ⟨⟨x, y⟩, g⟩ := d; obtain ⟨⟨u, v⟩, g'⟩ := e
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [mid, dest, rev, Prod.fst_add, Prod.snd_add, Prod.mk.injEq] at *
  fin_cases g <;> fin_cases g' <;> simp [dir] at * <;> omega

theorem T2_le_10 (L : List Vec) : T2 L ≤ GG L (1, 0) := by
  have := GG_lower L (1, 0)
  obtain ⟨p1, p2⟩ := cls_of (a := 1) (c := 0) le_rfl (by norm_num)
  rwa [p1, p2, add_zero, one_mul] at this
theorem mu2_le (L : List Vec) (e : Vec) : mu2 L e ≤ T2 L := by
  induction L with
  | nil => simp [mu2, T2]
  | cons w L ih =>
    rw [mu2_cons]; simp only [T2, List.map_cons, List.sum_cons] at *
    have := cA_nonneg w
    split_ifs <;> linarith

theorem Supp.le {L : List Vec} {u : Vec} (h : Supp L u) : |u.1| ≤ GG L (1, 0) ∧ |u.2| ≤ GG L (1, 0) := by
  have h1 := h (1, 0); have h2 := h (-1, 0); have h3 := h (0, 1); have h4 := h (0, -1)
  rw [GG_congrL (y := (1, 0)) (by simp [cls, cA, cC])] at h2 h3 h4
  simp only [dot] at h1 h2 h3 h4
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem same_direction : SameDirectionStatement := by
  intro L P Q a a' k k' d hP hQ hdis ho ho' hlink hd0 hd hd' hdet hdot hmu e he1 he2
  set v := optV P a k with hv
  set v' := optV Q a' k' with hv'
  have hv0 : v ≠ 0 := by rintro h; rw [h] at hdot; simp [dot] at hdot
  obtain ⟨_, u, u', hu, hu', e1, e2, hD⟩ := support L v hv0
  -- `v'` is a positive multiple of `v`
  have par : ∀ w, Supp L w → dot w v = GG L v → GG L v' ≤ dot w v' + 0 := by
    intro w _ hw
    have hm : 0 < v.1 * v.1 + v.2 * v.2 := by
      by_contra h
      have h1 : v.1 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
      have h2 : v.2 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
      exact hv0 (Prod.ext h1 h2)
    set p := v.1 * v.1 + v.2 * v.2 with hp
    set r := dot v v' with hr
    have q1 : p * v'.1 = r * v.1 := by simp only [hp, hr, dot, det] at *; linear_combination (-v.2) * hdet
    have q2 : p * v'.2 = r * v.2 := by simp only [hp, hr, dot, det] at *; linear_combination v.1 * hdet
    have g : p * GG L v' = r * GG L v := by
      have a1 : p * cA v' = r * cA v := by
        unfold cA; rw [mul_max_of_nonneg _ _ hm.le, mul_max_of_nonneg _ _ hdot.le,
          ← mul_abs_pos hm, ← mul_abs_pos hm, ← mul_abs_pos hdot, ← mul_abs_pos hdot, q1, q2]
      have a2 : p * cC v' = r * cC v := by
        unfold cC; rw [mul_min_of_nonneg _ _ hm.le, mul_min_of_nonneg _ _ hdot.le,
          ← mul_abs_pos hm, ← mul_abs_pos hm, ← mul_abs_pos hdot, ← mul_abs_pos hdot, q1, q2]
      clear * - a1 a2 hm hdot
      induction L with
      | nil => simp [GG]
      | cons z L ih =>
        rw [GG_cons, GG_cons, mul_add, mul_add, ih]; congr 1
        unfold phi; rw [mul_max_of_nonneg _ _ hm.le, mul_max_of_nonneg _ _ hdot.le]
        congr 1
        · linear_combination (cA z + cC z) * a1
        · linear_combination cA z * a1 + cA z * a2
    refine le_of_mul_le_mul_left ?_ hm
    rw [g, ← hw, add_zero]; simp only [dot]; refine le_of_eq ?_
    linear_combination (-w.1) * q1 - w.2 * q2
  have hma : mid a' = mid (It P a k) := by rw [← hlink, mid_rev]
  set y := mid e - mid (It P a k) with hy
  have b1 := (separation L P a k u d 0 hP ho hd hd0 hu (by rw [← hv, e1, add_zero]) e (.inl he1)).1
  have b2 := (separation L P a k u' d 0 hP ho hd hd0 hu' (by rw [← hv, e2, add_zero]) e (.inl he1)).1
  have b3 := (separation L Q a' k' u d 0 hQ ho' hd' hd0 hu (par u hu e1) e (.inr he2)).2
  have b4 := (separation L Q a' k' u' d 0 hQ ho' hd' hd0 hu' (par u' hu' e2) e (.inr he2)).2
  rw [hma, ← hy] at b3 b4; rw [← hy] at b1 b2
  have hg : 0 < GG L (1, 0) := by have := mu2_le L v; have := T2_le_10 L; omega
  obtain ⟨l1, l2⟩ := hu.le; obtain ⟨l3, l4⟩ := hu'.le
  -- Cramer
  have small : ∀ t p q : ℤ, det u u' * t = dot u y * p - dot u' y * q → |p| ≤ GG L (1, 0) → |q| ≤ GG L (1, 0) → t = 0 := by
    intro t p q h hp hq
    by_contra ht
    have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht
    have h2 : |det u u'| * |t| ≤ 2 * d * GG L (1, 0) := by
      rw [← abs_mul, h]
      have c1 : |dot u y| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
      have c2 : |dot u' y| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
      have c3 : |dot u y * p| ≤ d * GG L (1, 0) := by rw [abs_mul]; exact mul_le_mul c1 hp (abs_nonneg _) hd0
      have c4 : |dot u' y * q| ≤ d * GG L (1, 0) := by rw [abs_mul]; exact mul_le_mul c2 hq (abs_nonneg _) hd0
      have := abs_sub (dot u y * p) (dot u' y * q); linarith
    have h3 : |det u u'| ≤ |det u u'| * |t| := le_mul_of_one_le_right (abs_nonneg _) h1
    have h4 : 2 * d * GG L (1, 0) < mu2 L v * GG L (1, 0) := mul_lt_mul_of_pos_right hmu hg
    linarith
  have y1 := small y.1 u'.2 u.2 (by simp only [det, dot]; ring) l4 l2
  have y2 := small y.2 (-u'.1) (-u.1) (by simp only [det, dot]; ring) (by rwa [abs_neg]) (by rwa [abs_neg])
  have hm : mid e = mid (It P a k) := sub_eq_zero.mp (Prod.ext y1 y2)
  rcases mid_eq_cases hm with h | h
  · exact h
  · exfalso
    rw [h, rc_rev] at he1
    have := ho'.1.bd.1; rw [← hlink, rc_rev] at this
    exact disjoint_left.mp hdis he1 this

end Fences
