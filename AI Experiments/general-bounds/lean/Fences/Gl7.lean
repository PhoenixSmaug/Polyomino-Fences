import Fences.Gl7c
import Fences.GbBox
import Fences.GbFopt
import Fences.Ring

/-!
# Lemma 11.4: the pieces of the layout are disjoint, and only consecutive pieces have common edges
-/

namespace Fences
open Finset Win

/-- `e` is an edge of a cell of `P` -/
def Edg (P : Finset Cell) (e : Dart) : Prop := rc e ∈ P ∨ lc e ∈ P

theorem exists_rc (c : Cell) (g : Fin 4) : ∃ e : Dart, rc e = c ∧ mid e = (2 * c.1 + 1, 2 * c.2 + 1) + dir g := by
  obtain ⟨x, y⟩ := c
  fin_cases g
  · exact ⟨((x + 1, y + 1), 3), by simp [rc, quad], by simp [mid, dest, dir]; constructor <;> ring⟩
  · exact ⟨((x, y + 1), 0), by simp [rc, quad], by simp [mid, dest, dir]; constructor <;> ring⟩
  · exact ⟨((x, y), 1), by simp [rc, quad], by simp [mid, dest, dir]; constructor <;> ring⟩
  · exact ⟨((x + 1, y), 2), by simp [rc, quad], by simp [mid, dest, dir]; constructor <;> ring⟩

theorem exists_between {c d : Cell} (h : Adj4 c d) : ∃ e : Dart, rc e = c ∧ lc e = d := by
  obtain ⟨e, e1, e2⟩ := exists_dart h
  exact ⟨rev e, by rw [rc_rev, e1], by rw [lc_rev, e2]⟩

theorem edg_near {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {d e : Dart} (hd : Edg P d) (he : Edg P e) :
    |(mid d - mid e).1| ≤ 2 * n ∧ |(mid d - mid e).2| ≤ 2 * n := by
  obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox n P hP
  have key : ∀ d, Edg P d → 2 * X0 ≤ (mid d).1 ∧ (mid d).1 ≤ 2 * X1 ∧ 2 * Y0 ≤ (mid d).2 ∧ (mid d).2 ≤ 2 * Y1 := by
    intro d h
    rcases h with h | h
    · have := mid_near d; have := hbox _ h; omega
    · have := mid_near (rev d); rw [mid_rev, rc_rev] at this; have := hbox _ h; omega
  have := key d hd; have := key e he
  rw [Prod.fst_sub, Prod.snd_sub, abs_le, abs_le]; omega

/-- two pieces that see the same window -/
theorem near_edge {L : List Vec} {P Q : Finset Cell} {a a' : Dart} {k k' : ℕ} {u : Vec} {d d' W : ℤ} (hP : Connected Adj4 P) (hQ : Connected Adj4 Q)
    (ho : IsOuterOpt P a k) (ho' : IsOuterOpt Q a' k') (hd : DefLe L P a k d) (hd' : DefLe L Q a' k' d') (h0 : 0 ≤ d) (h0' : 0 ≤ d') (hu : Supp L u)
    (h1 : GG L (optV P a k) ≤ dot u (optV P a k) + W) (h2 : GG L (optV Q a' k') ≤ dot u (optV Q a' k') + W) {e : Dart} (he : Edg P e) (he' : Edg Q e) :
    dot u (mid e - mid (It P a k)) ≤ d + W ∧ -(d' + W) ≤ dot u (mid e - mid a') :=
  ⟨(separation L P a k u d W hP ho hd h0 hu h1 e he).1, (separation L Q a' k' u d' W hQ ho' hd' h0' hu h2 e he').2⟩

theorem disjoint_layout : DisjointStatement := by
  intro n N M E K P a k q x Dx hn hI hB hdg hL hD
  obtain ⟨hpos, α, τ, hα, U⟩ := unrolled hn hI hB
  have win := window n M E K hn hI hB hdg
  set L := ringList E K with hLdef
  have hv : (List.range N).map (fun i => optV (P i) (a i) (k i)) = L := by
    have := congrArg (List.map Prod.fst) hL.vec
    rw [List.map_map] at this
    rw [show L = (ringTag E K).map Prod.fst by simp [hLdef, ringList, ringTag, List.map_append, List.map_map, Function.comp_def], ← this]; rfl
  have hN : L.length = N := by rw [← hv]; simp
  rw [hN] at U hpos
  have ml := fun l => Nat.mod_lt l hpos
  have hV : ∀ l, cyc L l = optV (P (l % N)) (a (l % N)) (k (l % N)) := by
    intro l
    unfold cyc; rw [hN, List.getD_eq_getElem?_getD, ← hv, List.getElem?_map, List.getElem?_range (ml l)]; rfl
  -- the places of the edges, unrolled
  have hz : ∀ l, mid (It (P (l % N)) (a (l % N)) (k (l % N))) = mid (a ((l + 1) % N)) := by
    intro l
    have := hL.link _ (ml l)
    rw [Nat.mod_add_mod] at this
    rw [← this, mid_rev]
  have step : ∀ l, cyc L l = mid (a ((l + 1) % N)) - mid (a (l % N)) := fun l => by rw [hV, ← hz]; rfl
  have chain : ∀ p m, ∑ l ∈ Ico p (p + m), cyc L l = mid (a ((p + m) % N)) - mid (a (p % N)) := by
    intro p m
    induction m with
    | zero => simp
    | succ m ih => rw [← add_assoc, sum_Ico_succ_top (by omega), ih, step]; abel
  have hDx : 0 ≤ Dx := by
    have := hD.large 0 hpos (a 0) (k 0) (hL.opt 0 hpos); linarith
  set W := 260 * (n : ℤ) ^ 4 with hW
  have hW0 : 0 ≤ W := by positivity
  have hgap := hD.gap
  rw [← hW] at hgap
  have hs0 : 0 ≤ 36 * (n : ℤ) ^ 2 := by positivity
  have defs : ∀ i < N, ∀ j < N, i ≠ j → ∃ d d', 0 ≤ d ∧ 0 ≤ d' ∧ DefLe L (P i) (a i) (k i) d ∧ DefLe L (P j) (a j) (k j) d' ∧ d + d' + 3 * W < 2 * T2 L := by
    intro i hi j hj hij
    by_cases h : i = x
    · exact ⟨_, _, hDx, hs0, hD.large i hi, hD.small j hj (by omega), by linarith⟩
    · exact ⟨_, _, hs0, hDx, hD.small i hi h, hD.large j hj, by linarith⟩
  have two : ∀ l, 2 ≤ |(cyc L l).1| + |(cyc L l).2| := by
    intro l
    have hm : cyc L l ∈ L := by
      unfold cyc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), Option.getD_some]; exact List.getElem_mem _
    obtain ⟨D, hD⟩ := mem_ring hB hm
    obtain ⟨s1, s2, s3, s4⟩ := hI.shape _ hD
    rw [← cA_add_cC]
    rcases hI.type _ hD with ⟨_, ⟨c, hc⟩, _⟩ | ⟨_, _, h | h⟩ <;> simp only [cls] at *
    · omega
    · omega
    · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp only at h1 h2; omega
  have GG2 : ∀ l, (|(cyc L l).1| + |(cyc L l).2|) * T2 L ≤ GG L (cyc L l) := fun l => by rw [← cA_add_cC]; exact GG_lower L _
  -- pieces in the same window
  have near : ∀ i m, 1 ≤ m → m ≤ 10 * n ^ 2 → m < N → (∃ e, Edg (P (i % N)) e ∧ Edg (P ((i + m) % N)) e) →
      m = 1 ∧ Disjoint (P (i % N)) (P ((i + m) % N)) := by
    rintro i m hm1 hm2 hmN ⟨e, he, he'⟩
    have hij : i % N ≠ (i + m) % N := by
      intro h
      have := (Nat.ModEq.add_left_cancel' i (show i + m ≡ i + 0 [MOD N] from h.symm))
      unfold Nat.ModEq at this; rw [Nat.mod_eq_of_lt hmN, Nat.zero_mod] at this; omega
    obtain ⟨d, d', h0, h0', hd, hd', hg⟩ := defs _ (ml i) _ (ml (i + m)) hij
    obtain ⟨u, hu, hw⟩ := win i
    have w0 := hw 0 (Nat.zero_le _); have wm := hw m hm2
    rw [Nat.add_zero, hV] at w0; rw [hV] at wm
    have both := fun e he he' => near_edge (e := e) (hL.piece _ (ml i)).2 (hL.piece _ (ml (i + m))).2 (hL.opt _ (ml i)) (hL.opt _ (ml (i + m))) hd hd' h0 h0' hu w0 wm he he'
    have m1 : m = 1 := by
      by_contra hne
      obtain ⟨b1, b2⟩ := both e he he'
      rw [hz] at b1; rw [dot_sub'] at b1 b2
      have c := chain (i + 1) (m - 1)
      rw [show i + 1 + (m - 1) = i + m by omega] at c
      have h1 := congrArg (dot u) c
      rw [dot_sum, dot_sub'] at h1
      have pos : ∀ l ∈ Ico (i + 1) (i + m), 2 * T2 L - W ≤ dot u (cyc L l) := by
        intro l hl
        rw [mem_Ico] at hl
        have k1 := hw (l - i) (by omega); rw [show i + (l - i) = l by omega] at k1
        have k2 := GG2 l
        have k3 := mul_le_mul_of_nonneg_right (two l) (show 0 ≤ T2 L by linarith)
        linarith
      have h2 := single_le_sum (f := fun l => dot u (cyc L l)) (fun l hl => by have := pos l hl; linarith) (show i + 1 ∈ Ico (i + 1) (i + m) by rw [mem_Ico]; omega)
      have h3 := pos (i + 1) (by rw [mem_Ico]; omega)
      linarith
    refine ⟨m1, ?_⟩
    subst m1
    rw [disjoint_left]
    intro c hc hc'
    have ed : ∀ g, dot u ((2 * c.1 + 1, 2 * c.2 + 1) + dir g - mid (a ((i + 1) % N))) ≤ d + W ∧
        -(d' + W) ≤ dot u ((2 * c.1 + 1, 2 * c.2 + 1) + dir g - mid (a ((i + 1) % N))) := fun g => by
      obtain ⟨e, e1, e2⟩ := exists_rc c g
      have := both e (.inl (by rwa [e1])) (.inl (by rwa [e1]))
      rw [hz, e2] at this; exact this
    have e0 := ed 0; have e1 := ed 1; have e2 := ed 2; have e3 := ed 3
    generalize mid (a ((i + 1) % N)) = z at *
    simp only [dot, dir, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at e0 e1 e2 e3
    have u1 : 2 * |u.1| ≤ d + d' + 2 * W := by rcases abs_cases u.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    have u2 : 2 * |u.2| ≤ d + d' + 2 * W := by rcases abs_cases u.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    have g1 := GG2 i; have g2 := two i
    rw [← hV] at w0
    generalize cyc L i = v at *
    have t1 : dot u v ≤ |u.1| * |v.1| + |u.2| * |v.2| := by
      rw [← abs_mul, ← abs_mul]; exact add_le_add (le_abs_self _) (le_abs_self _)
    have t2 := mul_le_mul_of_nonneg_right u1 (abs_nonneg v.1)
    have t3 := mul_le_mul_of_nonneg_right u2 (abs_nonneg v.2)
    have t4 : (|v.1| + |v.2|) * (d + d' + 3 * W) < (|v.1| + |v.2|) * (2 * T2 L) := mul_lt_mul_of_pos_left hg (by linarith)
    have t5 := mul_le_mul_of_nonneg_right g2 hW0
    linarith
  -- any two pieces with a common edge
  have touch : ∀ i < N, ∀ j < N, i ≠ j → (∃ e, Edg (P i) e ∧ Edg (P j) e) → (j = (i + 1) % N ∨ i = (j + 1) % N) ∧ Disjoint (P i) (P j) := by
    rintro i hi j hj hij ⟨e, he, he'⟩
    obtain ⟨m, hm1, hm2, hm⟩ : ∃ m, 1 ≤ m ∧ m < N ∧ (i + m = j ∨ i + m = j + N) := by
      rcases Nat.lt_or_ge i j with h | h
      · exact ⟨j - i, by omega, by omega, .inl (by omega)⟩
      · exact ⟨j + N - i, by omega, by omega, .inr (by omega)⟩
    have e1 : i % N = i := Nat.mod_eq_of_lt hi
    have e2 : j % N = j := Nat.mod_eq_of_lt hj
    have e3 : (i + m) % N = j := by rcases hm with h | h <;> rw [h] <;> [exact e2; rw [Nat.add_mod_right, e2]]
    have e4 : (j + (N - m)) % N = i := by
      rcases hm with h | h
      · rw [show j + (N - m) = i + N by omega, Nat.add_mod_right, e1]
      · rw [show j + (N - m) = i by omega, e1]
    by_cases c1 : m ≤ 10 * n ^ 2
    · obtain ⟨h1, h2⟩ := near i m hm1 c1 hm2 (by rw [e1, e3]; exact ⟨e, he, he'⟩)
      rw [e1, e3] at h2; subst h1; exact ⟨.inl e3.symm, h2⟩
    · by_cases c2 : N - m ≤ 10 * n ^ 2
      · obtain ⟨h1, h2⟩ := near j (N - m) (by omega) c2 (by omega) (by rw [e2, e4]; exact ⟨e, he', he⟩)
        rw [e2, e4] at h2; rw [h1] at e4; exact ⟨.inr e4.symm, h2.symm⟩
      · exfalso
        refine U.far hα hn (p := i + 1) (r := i + m) (by omega) (by omega) ?_
        have c := chain (i + 1) (m - 1)
        rw [show i + 1 + (m - 1) = i + m by omega, e3] at c
        rw [c]
        have h1 := hz i; rw [e1] at h1
        rw [← h1]
        have b1 := edg_near (hL.piece i hi) he (.inl ((hL.opt i hi).1.bd.It (k i)).1)
        have b2 := edg_near (hL.piece j hj) he' (.inl (hL.opt j hj).1.bd.1)
        simp only [Prod.fst_sub, Prod.snd_sub, abs_le] at b1 b2
        unfold Win.Small; simp only [Prod.fst_sub, Prod.snd_sub, abs_le]
        omega
  constructor
  · intro i hi j hj hij
    rw [disjoint_left]; intro c hc hc'
    obtain ⟨e, e1, _⟩ := exists_rc c 0
    exact disjoint_left.mp (touch i hi j hj hij ⟨e, .inl (by rwa [e1]), .inl (by rwa [e1])⟩).2 hc hc'
  · intro i hi j hj hij h1 h2 c hc d hd hadj
    obtain ⟨e, e1, e2⟩ := exists_between hadj
    rcases (touch i hi j hj hij ⟨e, .inl (by rwa [e1]), .inr (by rwa [e2])⟩).1 with h | h
    exacts [h1 h, h2 h]

end Fences
