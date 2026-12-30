import Fences.Ge3

/-!
# Steep and flat pieces

`stP n S`: the cells `(0,0), (0,1)`, for even `n` also `(1,0)`, and a monotone path from `(1,1)` to `(b,b)`, `b = (n-1)/2`. All of them have the four options
`(α,β)`, `D = 0`; `(α,β-1)`, `D = 0`; `(m/2,m/2)`, `D = 1` and `D = -1`.
`flP n S`: monotone paths of `n` cells with 12 steps up.
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Fences.GE
open Finset

/-- the data of all outer options of a piece -/
def Opts (P : Finset Cell) : Set Tup := {t | ∃ a k, IsOuterOpt P a k ∧ tupOf P a k = t}

theorem Opts_congr {P Q : Finset Cell} (h : Congruent P Q) : Opts P = Opts Q := by
  have key : ∀ {P Q : Finset Cell}, Congruent P Q → Opts Q ⊆ Opts P := by
    rintro P Q h t ⟨a, k, ho, rfl⟩
    obtain ⟨a', h1, h2⟩ := opt_congr h ho; exact ⟨a', k, h1, h2.symm⟩
  exact Set.Subset.antisymm (key h.symm) (key h)

/-- straight on: the next cell is in `P`, the one on its left is free -/
theorem nxt_straight {P : Finset Cell} {c : Cell} {h : Fin 4} (h1 : c + dir h ∈ P) (h2 : c + dir (h + 1) + dir h ∉ P) :
    nxt P (rdart c h) = rdart (c + dir h) h ∧ tn P (rdart c h) = 0 := by
  obtain ⟨_, _, q3, q4⟩ := quad_rdart c h
  have hd := rdart_dir c h
  have t : tn P (rdart c h) = 0 := by unfold tn; rw [hd, q3, q4]; simp [h1, h2]
  refine ⟨?_, t⟩
  refine dart_eq ?_ ?_
  · rw [rc_rdart]; unfold nxt rc nd; simp only; rw [hd, q3, q4]; simp only [h1, h2, not_true, not_false_iff, ite_false, ite_true]; exact q3
  · rw [rdart_dir]; unfold nxt nd; simp only; rw [hd, q3, q4]; simp [h1, h2]

/-- what is used about steep pieces -/
structure SteepOpts (n : ℕ) (P : Finset Cell) : Prop where
  /-- the four options; `d` changes by at most `2 n + 2` -/
  ex : ∃ t1 ∈ Opts P, ∃ t2 ∈ Opts P, ∃ t3 ∈ Opts P, ∃ t4 ∈ Opts P,
    ((t1.a : ℤ) = 2 * ((n + 1) / 2 : ℕ) ∧ (t1.c : ℤ) = 2 * ((n - 1) / 2 : ℕ) ∧ t1.D = 0) ∧
    (t2.a = t1.a ∧ t2.c + 2 = t1.c ∧ t2.D = 0 ∧ t2.B ≠ t1.B) ∧ (t3.a + 1 = t1.a ∧ t3.c = t3.a ∧ t3.D = 1 ∧ t3.B ≠ t1.B) ∧
    (t4.a + 1 = t1.a ∧ t4.c = t4.a ∧ t4.D = -1 ∧ t4.B ≠ t1.B) ∧
    (|t2.d - t1.d| ≤ 2 * n + 2 ∧ |t3.d - t1.d| ≤ 2 * n + 2 ∧ |t4.d - t1.d| ≤ 2 * n + 2)
  /-- all options -/
  all : ∀ t ∈ Opts P, (t.a : ℤ) ≤ 2 * ((n + 1) / 2 : ℕ) ∧ (((t.a : ℤ) = 2 * ((n + 1) / 2 : ℕ) ∧ (t.c : ℤ) = 2 * ((n - 1) / 2 : ℕ) ∧ t.D = 0) ∨
    (t.c = t.a ∧ (t.a : ℤ) + 1 = 2 * ((n + 1) / 2 : ℕ)) ∨ (t.a : ℤ) + t.c ≤ 4 * ((n - 1) / 2 : ℕ))
  /-- a steep step -/
  nb : ∀ t ∈ Opts P, (t.a : ℤ) = 2 * ((n + 1) / 2 : ℕ) → (t.c : ℤ) = 2 * ((n - 1) / 2 : ℕ) → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    ∃ t' ∈ Opts P, t'.a + 1 = t.a ∧ t'.c = t'.a ∧ t'.D = σ ∧ t'.B ≠ t.B ∧ |t'.d - t.d| ≤ 2 * n + 2

theorem SteepOpts.congr {n : ℕ} {P Q : Finset Cell} (h : Congruent P Q) (hQ : SteepOpts n Q) : SteepOpts n P := by
  have e := Opts_congr h; exact ⟨by rw [e]; exact hQ.ex, by rw [e]; exact hQ.all, by rw [e]; exact hQ.nb⟩

theorem tup_ac (P : Finset Cell) (a : Dart) (k : ℕ) : ((tupOf P a k).a : ℤ) = cA (optV P a k) ∧ ((tupOf P a k).c : ℤ) = cC (optV P a k) :=
  ⟨kA_cast _, kC_cast _⟩

/-- an option of class `(2b+2, 2b)` in the box joins the corner cells -/
theorem steep_geo {b : ℕ} (hb : 2 ≤ b) {P : Finset Cell} (box : ∀ q ∈ P, 0 ≤ q.1 ∧ q.1 ≤ b ∧ 0 ≤ q.2 ∧ q.2 ≤ b)
    (c0 : ∀ q ∈ P, q.1 = 0 → q.2 ≤ 1) (r0 : ∀ q ∈ P, q.2 = 0 → q.1 ≤ 1) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k)
    (h1 : cA (optV P a k) = 2 * (b : ℤ) + 2) (h2 : cC (optV P a k) = 2 * (b : ℤ)) :
    ∃ s t g e, a = ed s (g + 2) ∧ It P a k = ed t g ∧ (e = g + 1 ∨ e = g + 3) ∧ RayFree P (ed s (g + 2)) ∧ RayFree P (ed t g) ∧ RayFree P (ed t e) ∧ RayFree P (ed s (e + 2)) ∧
      dot (optV P a k) (dir g) = 2 * b + 2 ∧ dot (optV P a k) (dir e) = 2 * b := by
  have hc := ho.1.bd.1; have hd := (ho.1.bd.It k).1
  have a1 := ed_eq a; have a2 := ed_eq (It P a k)
  have b1 := box _ hc; have b2 := box _ hd; have b3 := c0 _ hc; have b4 := c0 _ hd; have b5 := r0 _ hc; have b6 := r0 _ hd
  rw [optV_cells] at h1 h2 ⊢
  unfold nrm at *
  generalize rc a = c at *; generalize rc (It P a k) = d at *
  generalize a.2 + 1 = g at *; generalize (It P a k).2 + 1 = g' at *
  have key : ∃ e, g = g' + 2 ∧ (e = g' + 1 ∨ e = g' + 3) ∧ (∀ q ∈ P, dot (dir (g' + 2)) q ≤ dot (dir (g' + 2)) c) ∧ (∀ q ∈ P, dot (dir g') q ≤ dot (dir g') d) ∧
      (∀ q ∈ P, dot (dir e) q ≤ dot (dir e) d) ∧ (∀ q ∈ P, dot (dir (e + 2)) q ≤ dot (dir (e + 2)) c) ∧
      dot (2 * (d.1 - c.1) + (dir g').1 - (dir g).1, 2 * (d.2 - c.2) + (dir g').2 - (dir g).2) (dir g') = 2 * b + 2 ∧
      dot (2 * (d.1 - c.1) + (dir g').1 - (dir g).1, 2 * (d.2 - c.2) + (dir g').2 - (dir g).2) (dir e) = 2 * b := by
    obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := d
    simp only at b1 b2 b3 b4 b5 b6
    clear hc hd ho c0 r0 a1 a2
    simp only [cA, cC, abs_eq_max_neg] at h1 h2
    have H : (g = 2 ∧ g' = 0 ∧ x = 0 ∧ y = 0 ∧ z = b ∧ w = b) ∨ (g = 0 ∧ g' = 2 ∧ x = b ∧ y = b ∧ z = 0 ∧ w = 0) ∨
        (g = 3 ∧ g' = 1 ∧ x = 0 ∧ y = 0 ∧ z = b ∧ w = b) ∨ (g = 1 ∧ g' = 3 ∧ x = b ∧ y = b ∧ z = 0 ∧ w = 0) := by
      fin_cases g <;> fin_cases g' <;> simp only [dir] at h1 h2 <;> push_cast at h1 h2 <;> simp <;> omega
    have d0 : dir 0 = (1, 0) := rfl
    have d1 : dir 1 = (0, 1) := rfl
    have d2 : dir 2 = (-1, 0) := rfl
    have d3 : dir 3 = (0, -1) := rfl
    have e2 : (0 : Fin 4) + 2 = 2 ∧ (1 : Fin 4) + 2 = 3 ∧ (2 : Fin 4) + 2 = 0 ∧ (3 : Fin 4) + 2 = 1 := by decide
    clear h1 h2 b1 b2 b3 b4 b5 b6
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨1, by decide, by decide, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩ <;>
        (try have := box q hq) <;> simp only [e2, d0, d1, d2, d3, dot] <;> omega
    · refine ⟨3, by decide, by decide, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩ <;>
        (try have := box q hq) <;> simp only [e2, d0, d1, d2, d3, dot] <;> omega
    · refine ⟨0, by decide, by decide, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩ <;>
        (try have := box q hq) <;> simp only [e2, d0, d1, d2, d3, dot] <;> omega
    · refine ⟨2, by decide, by decide, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩ <;>
        (try have := box q hq) <;> simp only [e2, d0, d1, d2, d3, dot] <;> omega
  obtain ⟨e, hg, he, k1, k2, k3, k4, k5, k6⟩ := key
  exact ⟨c, d, g', e, by rw [← a1, hg], a2.symm, he, ray_max k1, ray_max k2, ray_max k3, ray_max k4, k5, k6⟩

/-- an option of class `(2b+2, 2b)` has the rotation 0 -/
theorem steep_D {b : ℕ} (hb : 2 ≤ b) {P : Finset Cell} (hP : Connected Adj4 P) (box : ∀ q ∈ P, 0 ≤ q.1 ∧ q.1 ≤ b ∧ 0 ≤ q.2 ∧ q.2 ≤ b)
    (c0 : ∀ q ∈ P, q.1 = 0 → q.2 ≤ 1) (r0 : ∀ q ∈ P, q.2 = 0 → q.1 ≤ 1) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k)
    (h1 : cA (optV P a k) = 2 * (b : ℤ) + 2) (h2 : cC (optV P a k) = 2 * (b : ℤ)) : optD P a k = 0 := by
  obtain ⟨s, t, g, e, i1, i2, _, r1, r2, _⟩ := steep_geo hb box c0 r0 ho h1 h2
  refine rays_opposite P a k hP ho.1 (by rw [i1]; exact r1) (by rw [i2]; exact r2) ?_
  rw [i2, i1]; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g : Fin 4, g + 3 = g + 2 + 3 + 2) g

/-- parity of the data -/
theorem tup_par_pure (P : Finset Cell) (a : Dart) (k : ℕ) (hk : 1 ≤ k) (h : (It P a k).2 = a.2 ∨ (It P a k).2 = a.2 + 2) :
    (4 : ℤ) ∣ (tupOf P a k).a + (tupOf P a k).c + (tupOf P a k).D - 2 * (tupOf P a k).B := by
  have p := (parity_pure P a k hk h).2.2.2.2
  unfold absV at p; rw [← cA_add_cC, ← (tup_ac P a k).1, ← (tup_ac P a k).2] at p
  have b : (tupOf P a k).B = (optB P a k).natAbs % 2 := rfl
  have d : (tupOf P a k).D = optD P a k := rfl
  rw [d]; omega

/-- mixed options with two outward edges -/
theorem tup_par_corner (P : Finset Cell) (a : Dart) (k : ℕ) (hk : 1 ≤ k) (h : (It P a k).2 = a.2 + 1 ∨ (It P a k).2 = a.2 + 3)
    (h' : dot (nrm a) (optV P a k) < 0 ↔ 0 < dot (nrm (It P a k)) (optV P a k)) :
    (4 : ℤ) ∣ (tupOf P a k).a + (tupOf P a k).c + 2 - 2 * (tupOf P a k).B := by
  have p := (parity_mixed P a k hk h).2.2.2.1 h'
  unfold absV at p; rw [← cA_add_cC, ← (tup_ac P a k).1, ← (tup_ac P a k).2] at p
  have b : (tupOf P a k).B = (optB P a k).natAbs % 2 := rfl
  omega

/-- geometric form of the hypotheses: `P` in the box `[0,b]²` with both corners, `(0,1) ∈ P`, `b ≥ 2` -/
theorem steep_opts {n b : ℕ} (hn : n = 2 * b + 1 ∨ n = 2 * b + 2) (hb : 2 ≤ b) {P : Finset Cell} (hP : Connected Adj4 P)
    (h0 : ((0, 0) : Cell) ∈ P) (h1 : ((0, 1) : Cell) ∈ P) (h2 : (((b : ℤ), (b : ℤ)) : Cell) ∈ P) (box : ∀ q ∈ P, 0 ≤ q.1 ∧ q.1 ≤ b ∧ 0 ≤ q.2 ∧ q.2 ≤ b)
    (c0 : ∀ q ∈ P, q.1 = 0 → q.2 ≤ 1) (r0 : ∀ q ∈ P, q.2 = 0 → q.1 ≤ 1) : SteepOpts n P := by
  have ea : (n + 1) / 2 = b + 1 := by omega
  have ec : (n - 1) / 2 = b := by omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k3, o3, i3, v3, D3⟩ := opt_corner hP h0 h2 (fun q hq _ => (box q hq).1) (fun q hq _ => (box q hq).2.2.2) (.inl (by simp))
    obtain ⟨k4, o4, i4, v4, D4⟩ := opt_corner' hP h0 h2 (fun q hq _ => (box q hq).2.2.1) (fun q hq _ => (box q hq).2.1) (.inl (by simp))
    set a : Dart := rdart (0, 0) 1 with ha
    have k31 := o3.1.pos
    -- the option (α, β)
    have nx := nxt_corner (P := P) (c := ((b : ℤ), (b : ℤ))) (h := 0) (by intro h; have := (box _ h).2.1; simp [dir] at this)
    have i1 : It P a (k3 + 1) = rdart ((b : ℤ), (b : ℤ)) 3 := by rw [It_succ, i3]; exact nx.1
    have o1 : IsOuterOpt P a (k3 + 1) := ⟨⟨o3.1.bd, by omega, fun j j1 j2 => by
      rcases Nat.lt_or_ge k3 j with h | h
      · have : j = k3 + 1 := by omega
        subst this; rw [i1]; exact rdart_ne (by decide)
      · exact o3.1.ne j j1 h⟩, o3.2⟩
    have v1 : optV P a (k3 + 1) = (2 * (b : ℤ) + 2, 2 * (b : ℤ)) := by
      unfold optV; rw [i1, ha, mid_rdart, mid_rdart]; ext <;> simp [ce, dir] <;> ring
    obtain ⟨d1, D1⟩ := corner_out P a k3 k31
    rw [i3, nx.2, v3, v1] at d1; rw [i3, nx.2, D3] at D1
    -- the option from the lower edge
    have ny := nxt_corner (P := P) (c := ((0 : ℤ), (0 : ℤ))) (h := 2) (by intro h; have := (box _ h).1; simp [dir] at this)
    have ny1 : nxt P (rdart (0, 0) 2) = a := ny.1
    set a' : Dart := rdart (0, 0) 2 with ha'
    have i4' : It P a' (k3 + 1 + 1) = rdart ((b : ℤ), (b : ℤ)) 3 := by rw [It_succ', ny1]; exact i1
    have o4' : IsOuterOpt P a' (k3 + 1 + 1) := ⟨⟨o4.1.bd, by omega, fun j j1 j2 e => by
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [It_succ', ny1] at e
      rcases Nat.lt_or_ge j (k3 + 1) with h | h
      · have e2 : It P a (j + 1) = a := by rw [It_succ, e]; exact ny1
        exact o1.1.ne (j + 1) (by omega) (by omega) e2
      · have : j = k3 + 1 := by omega
        subst this; rw [i1] at e; exact rdart_ne (by decide) e⟩, o4.2⟩
    have v4' : optV P a' (k3 + 1 + 1) = (2 * (b : ℤ) + 1, 2 * (b : ℤ) + 1) := by
      unfold optV; rw [i4', ha', mid_rdart, mid_rdart]; ext <;> simp [ce, dir] <;> ring
    obtain ⟨d4, D4'⟩ := corner_in P a' (k3 + 1) (by omega)
    have vv : optV P a' 1 = (-1, 1) := by
      unfold optV; rw [show It P a' 1 = nxt P a' from rfl, ny1, ha, ha', mid_rdart, mid_rdart]; ext <;> simp [ce, dir]
    have ty : tn P a' = -1 := ny.2
    rw [ny1, vv, v1, ty] at d4; rw [ny1, D1, ty] at D4'
    -- the option from the left edge of (0, 1)
    have nz := nxt_straight (P := P) (c := ((0 : ℤ), (0 : ℤ))) (h := 1) (by simpa [dir] using h1) (by intro h; have := (box _ h).1; simp [dir] at this)
    obtain ⟨k, rfl⟩ : ∃ k, k3 = k + 1 := ⟨k3 - 1, by omega⟩
    set a'' : Dart := rdart (0, 1) 1 with ha''
    have nz1 : nxt P a = a'' := by rw [ha, nz.1, ha'']; simp [dir]
    have i2 : It P a'' (k + 1) = rdart ((b : ℤ), (b : ℤ)) 3 := by rw [← nz1, ← It_succ']; exact i1
    have ob : OuterBd P a'' := by rw [← nz1]; exact outer_nxt o3.2
    have o2 : IsOuterOpt P a'' (k + 1) := ⟨⟨ob.1, by omega, fun j j1 j2 e => by
      rw [← nz1, ← It_succ', It_succ] at e
      exact o1.1.ne j j1 (by omega) (nxt_inj (o3.1.bd.It j) o3.1.bd e)⟩, ob⟩
    have v2 : optV P a'' (k + 1) = (2 * (b : ℤ) + 2, 2 * (b : ℤ) - 2) := by
      unfold optV; rw [i2, ha'', mid_rdart, mid_rdart]; ext <;> simp [ce, dir] <;> ring
    obtain ⟨d2, D2⟩ := corner_in P a (k + 1) (by omega)
    have vw : optV P a 1 = (0, 2) := by
      unfold optV; rw [show It P a 1 = nxt P a from rfl, nz1, ha, ha'', mid_rdart, mid_rdart]; ext <;> simp [ce, dir]
    rw [nz1, vw, v2, nz.2] at d2; rw [nz1, nz.2, D1] at D2
    -- parities
    have dir1 : a.2 = 1 := rdart_dir _ _
    have dir2 : a'.2 = 2 := rdart_dir _ _
    have dir3 : a''.2 = 1 := rdart_dir _ _
    have p1 := (parity_pure P a (k + 1 + 1) (by omega) (.inr (by rw [i1, rdart_dir, dir1]; rfl))).2.2.2.2
    have p2 := (parity_pure P a'' (k + 1) (by omega) (.inr (by rw [i2, rdart_dir, dir3]; rfl))).2.2.2.2
    have p3 := (parity_mixed P a (k + 1) (by omega) (.inr (by rw [i3, rdart_dir, dir1]; rfl))).2.2.2.1
    have p4 := (parity_mixed P a' (k + 1 + 1 + 1) (by omega) (.inl (by rw [i4', rdart_dir, dir2]; rfl))).2.2.2.1
    rw [i3, v3, ha, nrm_rdart, nrm_rdart] at p3
    rw [i4', v4', ha', nrm_rdart, nrm_rdart] at p4
    have p3 := p3 (by simp [dot, dir]; omega)
    have p4 := p4 (by simp [dot, dir]; omega)
    unfold absV at p1 p2 p3 p4
    rw [v1, D1] at p1; rw [v2] at p2; rw [v3] at p3; rw [v4'] at p4
    have b2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
    simp only at p1 p2 p3 p4
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at p1 p2
    rw [abs_of_nonneg (by omega), ← ha] at p3
    rw [abs_of_nonneg (by omega), ← ha'] at p4
    have ac := fun (v : Vec) (h1 : 0 ≤ v.2) (h2 : v.2 ≤ v.1) => (⟨by simp only [cA]; rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact max_eq_left h2,
      by simp only [cC]; rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact min_eq_right h2⟩ : cA v = v.1 ∧ cC v = v.2)
    have t1 := tup_ac P a (k + 1 + 1); have t2 := tup_ac P a'' (k + 1); have t3 := tup_ac P a (k + 1); have t4 := tup_ac P a' (k + 1 + 1 + 1)
    rw [v1, (ac _ (by simp only; omega) (by simp only; omega)).1, (ac _ (by simp only; omega) (by simp only; omega)).2] at t1
    rw [v2, (ac _ (by simp only; omega) (by simp only; omega)).1, (ac _ (by simp only; omega) (by simp only; omega)).2] at t2
    rw [v3, (ac _ (by simp only; omega) (by simp only; omega)).1, (ac _ (by simp only; omega) (by simp only; omega)).2] at t3
    rw [v4', (ac _ (by simp only; omega) (by simp only; omega)).1, (ac _ (by simp only; omega) (by simp only; omega)).2] at t4
    simp only at t1 t2 t3 t4
    have B : ∀ P a k, (tupOf P a k).B = (optB P a k).natAbs % 2 := fun _ _ _ => rfl
    have Dd : ∀ P a k, (tupOf P a k).D = optD P a k ∧ (tupOf P a k).d = optd P a k := fun _ _ _ => ⟨rfl, rfl⟩
    refine ⟨_, ⟨a, _, o1, rfl⟩, _, ⟨a'', _, o2, rfl⟩, _, ⟨a, _, o3, rfl⟩, _, ⟨a', _, o4', rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(Dd _ _ _).1]; refine ⟨by rw [t1.1, ea]; push_cast; ring, by rw [t1.2, ec], by rw [D1]; norm_num⟩
    · rw [(Dd _ _ _).1, B, B]; refine ⟨by omega, by omega, by linarith, by omega⟩
    · rw [(Dd _ _ _).1, B, B]; refine ⟨by omega, by omega, D3, by omega⟩
    · rw [(Dd _ _ _).1, B, B]; refine ⟨by omega, by omega, by linarith, by omega⟩
    · rw [(Dd _ _ _).2, (Dd _ _ _).2]; simp only [det] at d2; rw [abs_le]; constructor <;> omega
    · rw [(Dd _ _ _).2, (Dd _ _ _).2]; simp only [det] at d1
      have : optd P a (k + 1 + 1) = optd P a (k + 1) - 4 * b - 3 := by rw [d1]; ring
      rw [abs_le]; constructor <;> omega
    · rw [(Dd _ _ _).2, (Dd _ _ _).2]; simp only [det] at d4; rw [abs_le]; constructor <;> omega
  · rintro _ ⟨a, k, ho, rfl⟩
    have h := tup_ac P a k
    have hD := steep_D hb hP box c0 r0 ho
    rw [h.1, h.2, ea, ec]
    suffices H : cA (optV P a k) ≤ 2 * ((b + 1 : ℕ) : ℤ) ∧ ((cA (optV P a k) = 2 * ((b + 1 : ℕ) : ℤ) ∧ cC (optV P a k) = 2 * (b : ℤ)) ∨
        ((tupOf P a k).c = (tupOf P a k).a ∧ cA (optV P a k) + 1 = 2 * ((b + 1 : ℕ) : ℤ)) ∨ cA (optV P a k) + cC (optV P a k) ≤ 4 * (b : ℤ)) from
      ⟨H.1, H.2.imp (fun e => ⟨e.1, e.2, hD (by rw [e.1]; push_cast; ring) e.2⟩) id⟩
    rw [optV_cells]
    have e2 : ((tupOf P a k).c = (tupOf P a k).a) ↔ cC (optV P a k) = cA (optV P a k) := by rw [← h.1, ← h.2]; exact_mod_cast Iff.rfl
    rw [e2, optV_cells]
    have hc := ho.1.bd.1; have hd := (ho.1.bd.It k).1
    generalize rc a = c at *; generalize rc (It P a k) = d at *
    obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := d
    have b1 := box _ hc; have b2 := box _ hd; have b3 := c0 _ hc; have b4 := c0 _ hd; have b5 := r0 _ hc; have b6 := r0 _ hd
    unfold nrm
    generalize a.2 + 1 = g; generalize (It P a k).2 + 1 = g'
    simp only at b1 b2 b3 b4 b5 b6
    clear * - b1 b2 b3 b4 b5 b6 hb
    simp only [cA, cC, abs_eq_max_neg]
    fin_cases g <;> fin_cases g' <;> simp only [dir] <;> push_cast <;> omega
  · rintro _ ⟨a, k, ho, rfl⟩ q1 q2 σ hσ
    rw [ea] at q1; rw [ec] at q2; push_cast at q1
    obtain ⟨s, t, g, e, i1, i2, he, r1, r2, r3, r4, v1, v2⟩ := steep_geo hb box c0 r0 ho (by rw [← (tup_ac P a k).1, q1]; ring) (by rw [← (tup_ac P a k).2, q2])
    obtain ⟨a', k', o', v', D', b', d'⟩ := pm_mv hP ho i1 i2 he r1 r2 r3 r4 (by rw [v1]; positivity) (by rw [v2]; positivity) σ hσ
    have D0 := steep_D hb hP box c0 r0 ho (by rw [← (tup_ac P a k).1, q1]; ring) (by rw [← (tup_ac P a k).2, q2])
    have w : cA (optV P a' k') = 2 * b + 1 ∧ cC (optV P a' k') = 2 * b + 1 ∧ |det (optV P a k) (dir e - dir g)| = 4 * b + 2 := by
      generalize optV P a k = v at *; generalize optV P a' k' = v'' at *
      obtain ⟨x, y⟩ := v
      clear * - v1 v2 v' he
      have b0 : (0 : ℤ) ≤ b := by positivity
      rcases v' with rfl | rfl <;> rcases he with rfl | rfl <;> fin_cases g <;>
        simp only [dot, dir, cA, cC, det, abs_eq_max_neg, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] at v1 v2 ⊢ <;> omega
    have t1 := tup_ac P a k; have t2 := tup_ac P a' k'
    rw [w.1, w.2.1] at t2
    have dn : (tupOf P a k).D = 0 := D0
    refine ⟨_, ⟨a', k', o', rfl⟩, by omega, by omega, D', ?_, ?_⟩
    · have p1 := tup_par_pure P a k ho.1.pos (.inr (by rw [i2, i1]; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g : Fin 4, g + 3 = g + 2 + 3 + 2) g))
      unfold absV at b'; rw [← cA_add_cC, w.1, w.2.1] at b'
      have q : (tupOf P a' k').B = (optB P a' k').natAbs % 2 := rfl
      have q' : (tupOf P a k).B < 2 := Nat.mod_lt _ (by norm_num)
      rw [dn, q1, q2] at p1
      intro h; rw [h] at q; omega
    · rw [w.2.2] at d'
      have e : (tupOf P a' k').d - (tupOf P a k).d = optd P a' k' - optd P a k := rfl
      rw [e]; omega

/-! ### The steep family -/

/-- steep piece: `(0,0), (0,1)`, for even `n` also `(1,0)`, and the path from `(1,1)` with `2 k` steps, `k` of them up -/
def stP (n k : ℕ) (S : Finset ℕ) : Finset Cell :=
  let Q := insert (0, 0) (insert (0, 1) (pathP (1, 1) S (2 * k)))
  if n % 2 = 1 then Q else insert (1, 0) Q

theorem mem_stP {n k : ℕ} {S : Finset ℕ} {q : Cell} : q ∈ stP n k S ↔ q = (0, 0) ∨ q = (0, 1) ∨ q ∈ pathP (1, 1) S (2 * k) ∨ (n % 2 ≠ 1 ∧ q = (1, 0)) := by
  unfold stP; simp only; split_ifs with h
  · simp only [mem_insert, h]; simp
  · have h' : n % 2 = 0 := by omega
    simp only [mem_insert, h']; simp; tauto

theorem stP_ok {n k : ℕ} (hn : n = 2 * k + 3 ∨ n = 2 * k + 4) (hk : 1 ≤ k) {S : Finset ℕ} (hS : S ∈ powersetCard k (range (2 * k))) :
    IsPolyomino n (stP n k S) ∧ Normal (stP n k S) ∧ SteepOpts n (stP n k S) := by
  obtain ⟨S1, S2⟩ := mem_powersetCard.mp hS
  have pb : ∀ q ∈ pathP (1, 1) S (2 * k), 1 ≤ q.1 ∧ q.1 ≤ k + 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ k + 1 := fun q hq => by
    have := pathP_box S1 hq; rw [S2] at this; push_cast at this; omega
  have first : ((1, 1) : Cell) ∈ pathP (1, 1) S (2 * k) := mem_pathP.mpr ⟨0, by omega, pc4_zero _ _⟩
  have last : (((k + 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ)) ∈ pathP (1, 1) S (2 * k) := mem_pathP.mpr ⟨2 * k, le_rfl, by
    rw [pc4_last _ S1, S2]; push_cast; ext <;> (try simp only) <;> ring⟩
  have c1 := connected_insert (pathP_connected (1, 1) S (2 * k)) first (c := (0, 1)) (by rw [adj4_iff]; simp)
  have c2 := connected_insert c1 (mem_insert_self _ _) (c := (0, 0)) (by rw [adj4_iff]; simp)
  have hc : Connected Adj4 (stP n k S) := by
    unfold stP; simp only; split_ifs
    · exact c2
    · exact connected_insert c2 (mem_insert_self _ _) (c := (1, 0)) (by rw [adj4_iff]; simp)
  have hcard : (stP n k S).card = n := by
    have n1 : ((0, 1) : Cell) ∉ pathP (1, 1) S (2 * k) := fun h => by have := (pb _ h).1; simp at this
    have n2 : ((0, 0) : Cell) ∉ insert ((0, 1) : Cell) (pathP (1, 1) S (2 * k)) := by
      rw [mem_insert, not_or]; exact ⟨by simp, fun h => by have := (pb _ h).1; simp at this⟩
    have n3 : ((1, 0) : Cell) ∉ insert ((0, 0) : Cell) (insert ((0, 1) : Cell) (pathP (1, 1) S (2 * k))) := by
      rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨by simp, by simp, fun h => by have := (pb _ h).2.2.1; simp at this⟩
    unfold stP; simp only; split_ifs with h
    · rw [card_insert_of_notMem n2, card_insert_of_notMem n1, pathP_card]; omega
    · rw [card_insert_of_notMem n3, card_insert_of_notMem n2, card_insert_of_notMem n1, pathP_card]; omega
  have box : ∀ q ∈ stP n k S, 0 ≤ q.1 ∧ q.1 ≤ ((k + 1 : ℕ) : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ ((k + 1 : ℕ) : ℤ) := by
    intro q hq
    rcases mem_stP.mp hq with rfl | rfl | h | ⟨_, rfl⟩
    · simp; omega
    · simp; omega
    · have := pb q h; push_cast; omega
    · simp; omega
  refine ⟨⟨hcard, hc⟩, ⟨fun q hq => ⟨(box q hq).1, (box q hq).2.2.1⟩, ⟨(0, 0), mem_stP.mpr (.inl rfl), rfl⟩, ⟨(0, 0), mem_stP.mpr (.inl rfl), rfl⟩⟩, ?_⟩
  refine steep_opts (b := k + 1) (by omega) (by omega) hc (mem_stP.mpr (.inl rfl)) (mem_stP.mpr (.inr (.inl rfl))) (mem_stP.mpr (.inr (.inr (.inl last)))) box ?_ ?_
  · intro q hq h
    rcases mem_stP.mp hq with rfl | rfl | h' | ⟨_, rfl⟩ <;> first | (simp; done) | (have := pb q h'; omega) | simp at h
  · intro q hq h
    rcases mem_stP.mp hq with rfl | rfl | h' | ⟨_, rfl⟩ <;> first | (simp; done) | (have := pb q h'; omega) | simp at h

theorem stP_inj {n k : ℕ} {S S' : Finset ℕ} (hS : S ∈ powersetCard k (range (2 * k))) (hS' : S' ∈ powersetCard k (range (2 * k))) (h : stP n k S = stP n k S') : S = S' := by
  obtain ⟨S1, _⟩ := mem_powersetCard.mp hS; obtain ⟨S1', _⟩ := mem_powersetCard.mp hS'
  refine pathP_inj S1 S1' (o := (1, 1)) fun q hq => ?_
  have b := pathP_box S1 hq
  have : q ∈ stP n k S' := h ▸ mem_stP.mpr (.inr (.inr (.inl hq)))
  rcases mem_stP.mp this with rfl | rfl | h' | ⟨_, rfl⟩
  · simp at b
  · simp at b
  · exact h'
  · simp at b

open Classical in
/-- a family of normalised pieces: at least one eighth of its members are inequivalent -/
theorem family_reps {n : ℕ} {I : Finset (Finset Cell)} (hI : IsReps n I) (A : Finset (Finset ℕ)) (f : Finset ℕ → Finset Cell)
    (h1 : ∀ S ∈ A, IsPolyomino n (f S) ∧ Normal (f S)) (h2 : ∀ S ∈ A, ∀ S' ∈ A, f S = f S' → S = S') :
    ∃ J ⊆ I, (∀ P ∈ J, ∃ S ∈ A, Congruent P (f S)) ∧ A.card ≤ 8 * J.card := by
  refine ⟨I.filter fun P => ∃ Q ∈ A.image f, Congruent P Q, filter_subset _ _, fun P hP => ?_, ?_⟩
  · obtain ⟨Q, hQ, h⟩ := (mem_filter.mp hP).2
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hQ; exact ⟨S, hS, h⟩
  · rw [← card_image_of_injOn (f := f) (s := A) fun S hS S' hS' h => h2 S hS S' hS' h]
    refine card_le_classes (fun Q hQ => ?_) fun P _ => card_normal8 (fun Q hQ => ?_) P
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp hQ; exact hI.ex _ (h1 S hS).1
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp hQ; exact (h1 S hS).2

theorem four_pow_ge (k : ℕ) (hk : 23 ≤ k) : 104800 * k * (2 * k + 4) ^ 4 ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have : (k + 1) * (2 * (k + 1) + 4) ^ 4 ≤ 4 * (k * (2 * k + 4) ^ 4) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        have e : 4 * ((23 + j) * (2 * (23 + j) + 4) ^ 4) = (23 + j + 1) * (2 * (23 + j + 1) + 4) ^ 4 + (48 * j ^ 5 + 5824 * j ^ 4 + 282368 * j ^ 3 + 6837632 * j ^ 2 + 82691648 * j + 399521216) := by ring
        rw [e]; exact Nat.le_add_right _ _
      calc 104800 * (k + 1) * (2 * (k + 1) + 4) ^ 4 = 104800 * ((k + 1) * (2 * (k + 1) + 4) ^ 4) := by ring
        _ ≤ 104800 * (4 * (k * (2 * k + 4) ^ 4)) := Nat.mul_le_mul_left _ this
        _ = 4 * (104800 * k * (2 * k + 4) ^ 4) := by ring
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (k + 1) := by ring

/-- many steep pieces -/
theorem many_steep {n : ℕ} (hn : 50 ≤ n) {I : Finset (Finset Cell)} (hI : IsReps n I) : ∃ J ⊆ I, (∀ P ∈ J, SteepOpts n P) ∧ 13100 * n ^ 4 ≤ J.card := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 3 ∨ n = 2 * k + 4 := ⟨(n - 3) / 2, by omega⟩
  obtain ⟨J, j1, j2, j3⟩ := family_reps hI (powersetCard k (range (2 * k))) (stP n k)
    (fun S hS => ⟨(stP_ok hk (by omega) hS).1, (stP_ok hk (by omega) hS).2.1⟩) fun S hS S' hS' h => stP_inj hS hS' h
  refine ⟨J, j1, fun P hP => ?_, ?_⟩
  · obtain ⟨S, hS, h⟩ := j2 P hP; exact (stP_ok hk (by omega) hS).2.2.congr h
  · rw [card_powersetCard, card_range, ← Nat.centralBinom_eq_two_mul_choose] at j3
    have a := Nat.four_pow_lt_mul_centralBinom k (by omega)
    have b := four_pow_ge k (by omega)
    have c : k * (104800 * n ^ 4) ≤ k * k.centralBinom := by
      have : n ^ 4 ≤ (2 * k + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      calc k * (104800 * n ^ 4) ≤ k * (104800 * (2 * k + 4) ^ 4) := by gcongr
        _ = 104800 * k * (2 * k + 4) ^ 4 := by ring
        _ ≤ _ := b.trans a.le
    have := Nat.le_of_mul_le_mul_left c (by omega)
    omega

/-! ### The flat family -/

/-- monotone path of `n` cells with 12 steps up -/
def flP (n : ℕ) (S : Finset ℕ) : Finset Cell := pathP (0, 0) S (n - 1)

structure FlatOpts (n : ℕ) (P : Finset Cell) : Prop where
  ex : ∃ t ∈ Opts P, 2 * n ≤ t.a + 24
  all : ∀ t ∈ Opts P, t.c ≤ 26

theorem flP_ok {n : ℕ} (hn : 50 ≤ n) {S : Finset ℕ} (hS : S ∈ powersetCard 12 (range (n - 1))) : IsPolyomino n (flP n S) ∧ Normal (flP n S) ∧ FlatOpts n (flP n S) := by
  obtain ⟨S1, S2⟩ := mem_powersetCard.mp hS
  have box : ∀ q ∈ flP n S, 0 ≤ q.1 ∧ q.1 ≤ (n : ℤ) - 13 ∧ 0 ≤ q.2 ∧ q.2 ≤ 12 := fun q hq => by
    have := pathP_box S1 hq; rw [S2] at this; push_cast [show 1 ≤ n by omega] at this; omega
  have first : ((0, 0) : Cell) ∈ flP n S := mem_pathP.mpr ⟨0, by omega, pc4_zero _ _⟩
  have last : ((((n : ℤ) - 13), 12) : Cell) ∈ flP n S := mem_pathP.mpr ⟨n - 1, le_rfl, by
    rw [pc4_last _ S1, S2]; push_cast [show 1 ≤ n by omega]; ext <;> (try simp only) <;> ring⟩
  have hc : Connected Adj4 (flP n S) := pathP_connected _ _ _
  refine ⟨⟨by rw [flP, pathP_card]; omega, hc⟩, ⟨fun q hq => ⟨(box q hq).1, (box q hq).2.2.1⟩, ⟨_, first, rfl⟩, ⟨_, first, rfl⟩⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨k, ho, _, v, _⟩ := opt_right hc first last (fun q hq _ => (box q hq).1) (fun q hq _ => (box q hq).2.1)
    refine ⟨_, ⟨_, k, ho, rfl⟩, ?_⟩
    have := (tup_ac (flP n S) (rdart (0, 0) 1) k).1
    rw [v] at this; simp only [cA] at this
    have h2 := le_max_left |2 * ((n : ℤ) - 13 - 0) + 2| |2 * (12 - 0)|
    rw [← this] at h2
    have h3 := le_abs_self (2 * ((n : ℤ) - 13 - 0) + 2); omega
  · rintro _ ⟨a, k, ho, rfl⟩
    have h := (tup_ac (flP n S) a k).2
    rw [optV_cells] at h
    have b1 := box _ ho.1.bd.1; have b2 := box _ (ho.1.bd.It k).1
    generalize rc a = c at *; generalize rc (It (flP n S) a k) = d at *
    unfold nrm at h
    generalize a.2 + 1 = g at h; generalize (It (flP n S) a k).2 + 1 = g' at h
    have : ((tupOf (flP n S) a k).c : ℤ) ≤ 26 := by
      rw [h]; refine (min_le_right _ _).trans ?_
      rw [abs_le]
      fin_cases g <;> fin_cases g' <;> simp only [dir] <;> constructor <;> omega
    exact_mod_cast this

theorem many_flat {n : ℕ} (hn : 50 ≤ n) {I : Finset (Finset Cell)} (hI : IsReps n I) : ∃ J ⊆ I, (∀ P ∈ J, FlatOpts n P) ∧ 40 * n ^ 4 ≤ J.card := by
  obtain ⟨J, j1, j2, j3⟩ := family_reps hI (powersetCard 12 (range (n - 1))) (flP n)
    (fun S hS => ⟨(flP_ok hn hS).1, (flP_ok hn hS).2.1⟩) fun S hS S' hS' h => pathP_inj (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS').1 h.subset
  refine ⟨J, j1, fun P hP => ?_, ?_⟩
  · obtain ⟨S, hS, h⟩ := j2 P hP
    have e := Opts_congr h; have f := (flP_ok hn hS).2.2
    exact ⟨by rw [e]; exact f.ex, by rw [e]; exact f.all⟩
  · rw [card_powersetCard, card_range] at j3
    have a := Nat.pow_sub_le_descFactorial (n - 1) 12
    rw [Nat.descFactorial_eq_factorial_mul_choose, show n - 1 + 1 - 12 = n - 12 by omega] at a
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    rw [Nat.add_sub_cancel] at a
    have f : Nat.factorial 12 = 479001600 := by decide
    rw [f] at a
    have h1 : 38 * (m + 12) ≤ 50 * m := by omega
    have h2 : 38 ^ 4 * (m + 12) ^ 4 ≤ 50 ^ 4 * m ^ 4 := by rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 4
    have h3 : 38 ^ 8 * m ^ 4 ≤ m ^ 12 := by rw [show m ^ 12 = m ^ 8 * m ^ 4 by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 8)
    norm_num at h2 h3
    omega

end Fences.GE
