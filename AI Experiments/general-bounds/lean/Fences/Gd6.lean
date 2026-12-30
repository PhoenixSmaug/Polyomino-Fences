import Fences.Gd5

/-!
# The rays lemma: the frame, and the theorems
-/

namespace Fences
open Finset

set_option maxHeartbeats 2000000 in
/-- the frame: `a` is the left side of `(A, Ya)`, `b` the right side of `(Bx - 1, Yb)`; there are three free rows at both rays -/
theorem frame {Q : Finset Cell} {A Ya Bx Yb N : ℤ} {s : ℤ} (H : Arc Q (rdart (A, Ya) 1) (rdart (Bx - 1, Yb) 3) s ∅)
    (hN : ∀ q ∈ Q, -N < q.1 ∧ q.1 < N ∧ -N < q.2 ∧ q.2 < N)
    (hA : ∀ q ∈ Q, Ya - 1 ≤ q.2 → q.2 ≤ Ya + 1 → A ≤ q.1) (hB : ∀ q ∈ Q, Yb - 1 ≤ q.2 → q.2 ≤ Yb + 1 → q.1 < Bx)
    (hY : Ya = Yb ∨ Ya + 2 < Yb ∨ Yb + 2 < Ya) : s = -2 := by
  have ha : (A, Ya) ∈ Q := by obtain ⟨_, _, h, _⟩ := H; have := h.bd.1; rwa [rc_rdart] at this
  have hb : (Bx - 1, Yb) ∈ Q := by
    obtain ⟨_, k, h, h2, _⟩ := H; have := (h.bd.It k).1; rwa [h2, rc_rdart] at this
  have na := hN _ ha; have nb := hN _ hb
  have hAB : Ya = Yb → A ≤ Bx - 1 := fun h => hA _ hb (by simp only; omega) (by simp only; omega)
  simp only at na nb
  -- west
  obtain ⟨P1, H1, m1⟩ := H.ray (fun i => (A - i, Ya)) (by intro i; ext <;> simp [dir] <;> ring) (A + N + 1).toNat (by
    intro i h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := hA _ h <;> simp [dir] at this <;> omega)
  rw [Int.toNat_of_nonneg (by omega)] at H1 m1
  beta_reduce at H1 m1
  have mem1 : ∀ x y, (x, y) ∈ P1 → (x, y) ∈ Q ∨ (y = Ya ∧ -N - 1 ≤ x ∧ x < A) := by
    intro x y h
    rcases (m1 _).mp h with h | ⟨i, h1, h2, h3⟩
    · exact .inl h
    · rw [Prod.mk.injEq] at h3; right; omega
  -- south
  have T1 := H1.turn (by
    intro h
    rcases mem1 _ _ h with h | h
    · have := hN _ h; simp [dir] at this; omega
    · simp [dir] at h <;> omega) (by intro h; have := congrArg Prod.snd h; simp [rdart_dir] at this)
  obtain ⟨P2, H2, m2⟩ := Arc.ray (fun i => (A - (A + N + 1), Ya - i)) (by intro i; ext <;> simp [dir] <;> ring) (Ya + N + 1).toNat T1 (by
    intro i h1 h2
    rw [Int.toNat_of_nonneg (by omega)] at h2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases mem1 _ _ h with h | h
    any_goals (have := hN _ h)
    all_goals simp [dir] at *
    all_goals omega)
  rw [Int.toNat_of_nonneg (by omega)] at H2 m2
  beta_reduce at H2 m2
  have mem2 : ∀ x y, (x, y) ∈ P2 → (x, y) ∈ Q ∨ (y = Ya ∧ -N - 1 ≤ x ∧ x < A) ∨ (x = -N - 1 ∧ -N - 1 ≤ y ∧ y < Ya) := by
    intro x y h
    rcases (m2 _).mp h with h | ⟨i, h1, h2, h3⟩
    · exact (mem1 _ _ h).imp id .inl
    · rw [Prod.mk.injEq] at h3; right; right; omega
  -- east
  have T2 := H2.turn (by
    intro h
    rcases mem2 _ _ h with h | h | h
    · have := hN _ h; simp [dir] at this <;> omega
    · simp [dir] at h <;> omega <;> omega
    · simp [dir] at h <;> omega) (by
    intro h; have := congrArg (fun d => (rc d).1) h; simp only [rc_rdart] at this; omega)
  obtain ⟨P3, H3, m3⟩ := Arc.ray (fun i => (A - (A + N + 1) + i, Ya - (Ya + N + 1))) (by intro i; ext <;> simp [dir]) (2 * N + 2).toNat T2 (by
    intro i h1 h2
    rw [Int.toNat_of_nonneg (by omega)] at h2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases mem2 _ _ h with h | h | h
    any_goals (have := hN _ h)
    all_goals simp [dir] at *
    all_goals omega)
  rw [Int.toNat_of_nonneg (by omega)] at H3 m3
  beta_reduce at H3 m3
  have mem3 : ∀ x y, (x, y) ∈ P3 → (x, y) ∈ Q ∨ (y = Ya ∧ -N - 1 ≤ x ∧ x < A) ∨ (x = -N - 1 ∧ -N - 1 ≤ y ∧ y < Ya) ∨
      (y = -N - 1 ∧ -N - 1 < x ∧ x ≤ N + 1) := by
    intro x y h
    rcases (m3 _).mp h with h | ⟨i, h1, h2, h3⟩
    · exact (mem2 _ _ h).imp id (Or.imp id .inl)
    · rw [Prod.mk.injEq] at h3; right; right; right; omega
  -- north
  have T3 := H3.turn (by
    intro h
    rcases mem3 _ _ h with h | h | h | h
    · have := hN _ h; simp [dir] at this <;> omega
    · simp [dir] at h <;> omega <;> omega
    · simp [dir] at h <;> omega <;> omega
    · simp [dir] at h <;> omega) (by
    intro h; have := congrArg (fun d => (rc d).1) h; simp only [rc_rdart] at this; omega)
  obtain ⟨P4, H4, m4⟩ := Arc.ray (fun i => (A - (A + N + 1) + (2 * N + 2), Ya - (Ya + N + 1) + i)) (by intro i; ext <;> simp [dir]) (Yb + N + 1).toNat T3 (by
    intro i h1 h2
    rw [Int.toNat_of_nonneg (by omega)] at h2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases mem3 _ _ h with h | h | h | h
    any_goals (have := hN _ h)
    all_goals simp [dir] at *
    all_goals omega)
  rw [Int.toNat_of_nonneg (by omega)] at H4 m4
  beta_reduce at H4 m4
  have mem4 : ∀ x y, (x, y) ∈ P4 → (x, y) ∈ Q ∨ (y = Ya ∧ -N - 1 ≤ x ∧ x < A) ∨ (x = -N - 1 ∧ -N - 1 ≤ y ∧ y < Ya) ∨
      (y = -N - 1 ∧ -N - 1 < x ∧ x ≤ N + 1) ∨ (x = N + 1 ∧ -N - 1 < y ∧ y ≤ Yb) := by
    intro x y h
    rcases (m4 _).mp h with h | ⟨i, h1, h2, h3⟩
    · exact (mem3 _ _ h).imp id (Or.imp id (Or.imp id .inl))
    · rw [Prod.mk.injEq] at h3; right; right; right; right; omega
  -- west again
  have T4 := H4.turn (by
    intro h
    rcases mem4 _ _ h with h | h | h | h | h
    · have := hN _ h; simp [dir] at this; omega
    all_goals simp [dir] at h
    all_goals omega) (by
    intro h; have := congrArg (fun d => (rc d).1) h; simp only [rc_rdart] at this; omega)
  obtain ⟨P5, H5, m5⟩ := Arc.ray (fun i => (A - (A + N + 1) + (2 * N + 2) - i, Ya - (Ya + N + 1) + (Yb + N + 1))) (by intro i; ext <;> simp [dir] <;> ring)
    (N - Bx).toNat T4 (by
    intro i h1 h2
    rw [Int.toNat_of_nonneg (by omega)] at h2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases mem4 _ _ h with h | h | h | h | h
    any_goals (have := hB _ h)
    all_goals simp [dir] at *
    all_goals omega)
  rw [Int.toNat_of_nonneg (by omega)] at H5 m5
  beta_reduce at H5 m5
  have mem5 : ∀ x y, (x, y) ∈ P5 → (x, y) ∈ Q ∨ (y = Ya ∧ -N - 1 ≤ x ∧ x < A) ∨ (x = -N - 1 ∧ -N - 1 ≤ y ∧ y < Ya) ∨
      (y = -N - 1 ∧ -N - 1 < x ∧ x ≤ N + 1) ∨ (x = N + 1 ∧ -N - 1 < y ∧ y ≤ Yb) ∨ (y = Yb ∧ Bx < x ∧ x ≤ N) := by
    intro x y h
    rcases (m5 _).mp h with h | ⟨i, h1, h2, h3⟩
    · exact (mem4 _ _ h).imp id (Or.imp id (Or.imp id (Or.imp id .inl)))
    · rw [Prod.mk.injEq] at h3; right; right; right; right; right; omega
  -- the last cell
  have hl : lc (rdart (A - (A + N + 1) + (2 * N + 2) - (N - Bx), Ya - (Ya + N + 1) + (Yb + N + 1)) (1 + 1 + 1 + 1 + 1)) = (Bx, Yb) := by
    rw [lc_rdart]; ext <;> simp [dir] <;> ring
  have key := H5.close (by rw [hl, lc_rdart]; simp [dir]) (by rw [rdart_dir, rdart_dir]; decide)
    (by
      rw [hl, rdart_dir]; intro h
      rcases mem5 _ _ h with h | h | h | h | h | h
      any_goals (have := hB _ h)
      all_goals simp [dir] at *
      all_goals omega)
    (by
      rw [hl, rdart_dir]; intro h
      rcases mem5 _ _ h with h | h | h | h | h | h
      any_goals (have := hB _ h)
      all_goals simp [dir] at *
      all_goals omega)
    (w := rdart (A - (A + N + 1), Ya) 1) (by simp) (by
      rw [hl]
      refine RayFree.outer ?_ ?_
      · intro i h
        unfold rayC nrm at h; rw [lc_rdart, rdart_dir] at h
        rcases mem_insert.mp h with h | h
        · have := congrArg Prod.fst h; simp [dir] at this; omega
        · rcases mem5 _ _ h with h | h | h | h | h | h
          any_goals (have := hN _ h)
          all_goals simp [dir] at *
          all_goals omega
      · rw [rc_rdart]
        refine mem_insert_of_mem ?_
        rw [m5, m4, m3, m2, m1]
        exact .inl (.inl (.inl (.inl (.inr ⟨A + N + 1, by omega, le_rfl, rfl⟩)))))
  linarith

/-! ### Rays -/

/-- the cells on the ray of the middle third of an edge, and the two cells beside them -/
theorem up_ray (d : Dart) {i : ℤ} (hi : 1 ≤ i) {e : Cell} (he : e = 0 ∨ e = dir d.2 ∨ e = dir (d.2 + 2)) :
    up (rc (sub 1 d) + (i * (nrm d).1, i * (nrm d).2) + e) = rayC d ((i - 1) / 3).toNat := by
  have h0 : (0 : ℤ) ≤ (i - 1) / 3 := by omega
  unfold rayC; rw [Int.toNat_of_nonneg h0]
  obtain ⟨⟨x, y⟩, h⟩ := d
  rcases he with rfl | rfl | rfl <;> fin_cases h <;> simp [up, sub, rc, lc, quad, nrm, dir] <;> omega

theorem ray_thr {P : Finset Cell} {d : Dart} (h : RayFree P d) {i : ℤ} (hi : 1 ≤ i) {e : Cell} (he : e = 0 ∨ e = dir d.2 ∨ e = dir (d.2 + 2)) :
    rc (sub 1 d) + (i * (nrm d).1, i * (nrm d).2) + e ∉ thr P := by
  rw [mem_thr, up_ray d hi he]; exact h _

theorem rayC_rc (d : Dart) (i : ℕ) : rayC d i = rc d + (((i : ℤ) + 1) * (nrm d).1, ((i : ℤ) + 1) * (nrm d).2) := by
  unfold rayC; rw [lc_eq]; ext <;> simp <;> ring

theorem RayFree.thr {P : Finset Cell} {d : Dart} (h : RayFree P d) : RayFree (thr P) (sub 1 d) := by
  intro i; rw [rayC_rc]
  have := ray_thr h (i := (i : ℤ) + 1) (by omega) (.inl rfl)
  rw [add_zero] at this; exact this

/-- opposite normals, first edge on the left -/
theorem opposite1 {P : Finset Cell} {a : Dart} {k : ℕ} (hP : Connected Adj4 P) (ho : IsOpt P a k) (ha : RayFree P a) (hb : RayFree P (It P a k))
    (h1 : a.2 = 1) (h2 : (It P a k).2 = 3) : optD P a k = 0 := by
  have H := arc_thr hP ho
  obtain ⟨N, _, hN⟩ := exists_box (thr P)
  generalize It P a k = b at *
  have key : ∑ j ∈ range k, tn P (It P a j) = -2 := by
    obtain ⟨⟨x, y⟩, h⟩ := a; obtain ⟨⟨u, v⟩, h'⟩ := b
    simp only at h1 h2; subst h1 h2
    have e1 : sub 1 ((x, y), 1) = rdart (3 * x, 3 * y + 1) 1 := dart_eq (by rw [rc_rdart]; simp [sub, rc, quad, dir]) (by rw [rdart_dir]; rfl)
    have e2 : sub 1 ((u, v), 3) = rdart (3 * u - 1, 3 * v - 2) 3 := dart_eq (by rw [rc_rdart]; simp [sub, rc, quad, dir]; ring) (by rw [rdart_dir]; rfl)
    rw [e1, e2] at H
    refine frame (N := N + 1) H ?_ ?_ ?_ (by omega)
    · intro q hq; have := mem_box.mp (hN hq); omega
    · rintro ⟨q1, q2⟩ hq h3 h4
      simp only at h3 h4 ⊢
      by_contra hc
      refine ha (x - 1 - q1 / 3).toNat ?_
      rw [mem_thr] at hq
      convert hq using 1
      unfold rayC; rw [Int.toNat_of_nonneg (by omega)]
      ext <;> simp [up, lc, quad, nrm, dir] <;> omega
    · rintro ⟨q1, q2⟩ hq h3 h4
      simp only at h3 h4 ⊢
      by_contra hc
      refine hb (q1 / 3 - u).toNat ?_
      rw [mem_thr] at hq
      convert hq using 1
      unfold rayC; rw [Int.toNat_of_nonneg (by omega)]
      ext <;> simp [up, lc, quad, nrm, dir] <;> omega
  unfold optD; rw [key]; norm_num

/-! ### Rotation -/

theorem lc_rd (d : Dart) : lc (rd d) = rcell (lc d) := quad_rv _ _
theorem rc_rd (d : Dart) : rc (rd d) = rcell (rc d) := by unfold rc rd; simp only; rw [fin_g]; exact quad_rv _ _
theorem rd_inj {d e : Dart} (h : rd d = rd e) : d = e := by
  refine dart_eq (rcell_inj ?_) (add_right_cancel (congrArg Prod.snd h : d.2 + 1 = e.2 + 1))
  rw [← rc_rd, ← rc_rd, h]
theorem rayC_rd (d : Dart) (i : ℕ) : rayC (rd d) i = rcell (rayC d i) := by
  unfold rayC; rw [lc_rd]
  have : nrm (rd d) = rv (nrm d) := dir_succ _
  rw [this]; ext <;> simp [rcell, rv] <;> ring
theorem ray_ro {P : Finset Cell} {d : Dart} (h : RayFree P d) : RayFree (ro P) (rd d) := by
  intro i; rw [rayC_rd, mem_ro]; exact h i
theorem connected_ro {P : Finset Cell} (hP : Connected Adj4 P) : Connected Adj4 (ro P) := by
  refine ⟨hP.1.image _, fun p hp q hq => ?_⟩
  obtain ⟨p', hp', rfl⟩ := mem_image.mp hp; obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
  have := hP.2 p' hp' q' hq'
  clear hq hq'
  induction this with
  | refl => exact .refl
  | @tail a b _ h ih =>
    refine ih.tail ⟨mem_ro.mpr h.1, mem_ro.mpr h.2.1, ?_⟩
    have := h.2.2; rw [adj4_iff] at *; obtain ⟨x, y⟩ := a; obtain ⟨u, v⟩ := b
    simp only [rcell, Prod.mk.injEq] at *; omega
theorem opt_ro {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt P a k) : IsOpt (ro P) (rd a) k :=
  ⟨⟨by rw [rc_rd, mem_ro]; exact h.bd.1, by rw [lc_rd, mem_ro]; exact h.bd.2⟩, h.pos, fun j h1 h2 e => h.ne j h1 h2 (rd_inj (by rw [← It_rd, e]))⟩
theorem optD_ro (P : Finset Cell) (a : Dart) (k : ℕ) : optD (ro P) (rd a) k = optD P a k := by
  unfold optD; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [It_rd, tn_rd]

theorem rays_opposite : RaysOppositeStatement := by
  let S : Fin 4 → Prop := fun g => ∀ (P : Finset Cell) (a : Dart) (k : ℕ), a.2 = g → Connected Adj4 P → IsOpt P a k → RayFree P a →
      RayFree P (It P a k) → (It P a k).2 = a.2 + 2 → optD P a k = 0
  have step : ∀ g, S (g + 1) → S g := by
    intro g ih P a k h1 hP ho ha hb h2
    rw [← optD_ro]
    refine ih (ro P) (rd a) k (by rw [← h1]; rfl) (connected_ro hP) (opt_ro ho) (ray_ro ha) (by rw [It_rd]; exact ray_ro hb) ?_
    rw [It_rd]; show (It P a k).2 + 1 = a.2 + 1 + 2; rw [h2]
    exact (show ∀ h : Fin 4, h + 2 + 1 = h + 1 + 2 by decide) _
  have s1 : S 1 := fun P a k h1 hP ho ha hb h2 => opposite1 hP ho ha hb h1 (by rw [h2, h1]; rfl)
  have s0 : S 0 := step 0 s1
  have s3 : S 3 := step 3 s0
  have s2 : S 2 := step 2 s3
  have all : ∀ g, S g := by intro g; fin_cases g <;> assumption
  exact fun P a k => all a.2 P a k rfl

/-- start `a`, end `b`, where the normal of `a` is the normal of `b` turned clockwise -/
theorem corner_ccw {P : Finset Cell} {a : Dart} {k : ℕ} (hP : Connected Adj4 P) (ho : IsOpt P a k) (ha : RayFree P a) (hb : RayFree P (It P a k))
    (hd : ∀ i j, rayC a i ≠ rayC (It P a k) j) (h2 : (It P a k).2 = a.2 + 1) : optD P a k = -1 := by
  have H := arc_thr hP ho
  obtain ⟨N, hN0, hN⟩ := exists_box (thr P)
  have hb' := hb.thr
  generalize hbe : It P a k = b at *
  have ea : sub 1 a = rdart (rc (sub 1 a)) a.2 := (rdart_rc (sub 1 a)).symm
  rw [ea] at H
  obtain ⟨P1, H1, m1⟩ := H.ray (fun i => rc (sub 1 a) + (i * (nrm a).1, i * (nrm a).2)) (fun i => rfl) (2 * N + 1).toNat (by
    intro i h1 _
    refine ⟨ray_thr ha h1 (.inr (.inl rfl)), ray_thr ha h1 (.inr (.inr rfl)), ?_⟩
    have := ray_thr ha (i := i + 1) (by omega) (.inl rfl)
    rw [add_zero] at this; exact this)
  rw [Int.toNat_of_nonneg (by omega)] at H1 m1
  beta_reduce at H1 m1
  have hra : rc (sub 1 a) ∈ thr P := by rw [mem_thr, (up_sub (by omega) (by omega) a).1]; exact ho.bd.1
  have bx := mem_box.mp (hN hra)
  set c := rc (sub 1 a) with hc
  set z : Cell := c + ((2 * N + 1) * (nrm a).1, (2 * N + 1) * (nrm a).2) with hz
  -- the cells beside `z`
  have far : ∀ i : ℤ, 1 ≤ i → z + (i * (dir a.2).1, i * (dir a.2).2) ∉ P1 := by
    intro i hi h
    rcases (m1 _).mp h with h | ⟨j, h1, h2, h3⟩
    · have := mem_box.mp (hN h)
      rw [hz] at this
      clear * - this bx hN0
      unfold nrm at this; generalize a.2 = g at *
      fin_cases g <;> simp [dir] at this <;> omega
    · rw [hz] at h3
      have e1 := congrArg Prod.fst h3; have e2 := congrArg Prod.snd h3
      clear * - e1 e2 hi
      unfold nrm at e1 e2; generalize a.2 = g at *
      fin_cases g <;> simp [dir] at e1 e2 <;> omega
  obtain ⟨hP1, l, hl, hlb, hs, _⟩ := H1
  have hzP : z ∈ P1 := by have := hl.bd.1; rwa [rc_rdart] at this
  have s1 := nxt_corner (P := P1) (c := z) (h := a.2) (by
    have := far 1 le_rfl; rwa [one_mul, one_mul] at this)
  have hbz : rdart z (a.2 + 3) ≠ sub 1 b := by
    intro e; have := congrArg Prod.snd e; rw [rdart_dir] at this
    change a.2 + 3 = b.2 at this; rw [h2] at this
    revert this; generalize a.2 = g; revert g; decide
  have hl2 : 2 ≤ l := by
    by_contra h
    obtain rfl : l = 1 := by have := hl.pos; omega
    exact hbz (by rw [← hlb, ← s1.1]; rfl)
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have it : ∀ j, It P1 (rdart z (a.2 + 3)) j = It P1 (rdart z a.2) (j + 1) := fun j => by rw [It_succ', s1.1]
  have ho2 : IsOpt P1 (rdart z (a.2 + 3)) n := by
    refine ⟨by rw [← s1.1]; exact hl.bd.nxt, by omega, fun j h1 h3 e => ?_⟩
    rw [it] at e
    have : It P1 (rdart z a.2) (j + 1) = It P1 (rdart z a.2) 1 := by rw [e, ← s1.1]; rfl
    exact absurd (It_inj_gr hl (by omega) (by omega) this) (by omega)
  have := rays_opposite P1 (rdart z (a.2 + 3)) n hP1 ho2 (by
    intro i
    rw [rayC_rc, rc_rdart]
    have e : nrm (rdart z (a.2 + 3)) = dir a.2 := by unfold nrm; rw [rdart_dir, fin_c]
    rw [e]; exact far _ (by omega)) (by
    rw [it, hlb]
    intro i h
    rcases (m1 _).mp h with h | ⟨j, h1, _, h3⟩
    · exact hb' i h
    · have e1 := up_ray b (i := (i : ℤ) + 1) (by omega) (.inl rfl)
      have e2 := up_ray a h1 (.inl rfl)
      rw [add_zero] at e1 e2
      rw [rayC_rc] at h3
      exact hd _ _ (by rw [← e2, ← e1]; exact congrArg up h3.symm)) (by
    rw [it, hlb, rdart_dir]; show b.2 = _; rw [h2]
    generalize a.2 = g; revert g; decide)
  unfold optD at this ⊢
  rw [sum_range_succ', It_zero, s1.2] at hs
  simp only [it] at this
  linarith

theorem rays_corner : RaysCornerStatement := by
  intro P a k hP ho ha hb hd
  refine ⟨fun h => ?_, corner_ccw hP ho ha hb hd⟩
  obtain ⟨k', h1, h2, _, h3, _⟩ := sibling P a k hP ⟨ho, ha.outer ho.bd.1⟩
  have := corner_ccw hP h1.1 hb (by rw [h2]; exact ha) (by rw [h2]; exact fun i j e => hd j i e.symm) (by rw [h2, h, fin_c])
  linarith

end Fences
