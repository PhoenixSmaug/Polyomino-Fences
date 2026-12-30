import Fences.Linear
import Fences.Compute

/-!
# Correctness of step 2 (Lemma 8 of the paper with multipliers)

`excl_sound`: if `excl M d T lam` evaluates to `true`, no closed sequence of vectors with the multiset `M` of classes
satisfies `64 T ≤ 8 area2 + 8 d`.
-/

namespace Fences
open Finset

/-- the nonzero vectors of `vs` have the classes and multiplicities listed in `M` -/
def HasClasses (vs : List Vec) (M : List Cls) : Prop :=
  ∀ f : ℕ → ℕ → ℤ, f 0 0 = 0 →
    (vs.map fun v => f (cA v).toNat (cC v).toNat).sum = (M.map fun z => (z.m : ℤ) * f z.a z.c).sum

theorem lt_isq (v : ℕ) : v < (isq v + 1) * (isq v + 1) := by
  unfold isq; simp only; split_ifs with h
  · exact h
  · nlinarith

/-! ### Merging -/

def CovP (S : List PS) (x y v : ℤ) : Prop := ∃ s ∈ S, s.x = x ∧ s.y = y ∧ s.v ≤ v

theorem CovP.cons {S : List PS} {x y v : ℤ} (a : PS) (h : CovP S x y v) : CovP (a :: S) x y v := by
  obtain ⟨s, hs, h⟩ := h; exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

theorem covP_cons {S : List PS} {x y v : ℤ} {a : PS} : CovP (a :: S) x y v ↔ (a.x = x ∧ a.y = y ∧ a.v ≤ v) ∨ CovP S x y v := by
  simp [CovP]

theorem mrgP_cov (x y v : ℤ) : ∀ as bs : List PS, CovP as x y v ∨ CovP bs x y v → CovP (mrgP as bs) x y v := by
  intro as
  induction as with
  | nil => intro bs h; simpa [mrgP, CovP] using h
  | cons a as ih =>
      intro bs
      show _ → CovP (mrgP.go a as (mrgP as) bs) x y v
      induction bs with
      | nil => intro h; simpa [mrgP.go, CovP] using h
      | cons b bs ihb =>
          intro h
          unfold mrgP.go
          split_ifs with h1 h2 h3
          · rw [covP_cons] at h ⊢
            rcases h with (h | h) | h
            · exact .inl h
            · exact .inr (ih _ (.inl h))
            · exact .inr (ih _ (.inr h))
          · rw [covP_cons, covP_cons] at h; rw [covP_cons]
            rcases h with (h | h) | (h | h)
            · exact .inl h
            · exact .inr (ih _ (.inl h))
            · exact .inl ⟨h2.1.trans h.1, h2.2.trans h.2.1, h3.trans h.2.2⟩
            · exact .inr (ih _ (.inr h))
          · rw [covP_cons, covP_cons] at h; rw [covP_cons]
            rcases h with (h | h) | (h | h)
            · exact .inl ⟨h2.1.symm.trans h.1, h2.2.symm.trans h.2.1, by have := h.2.2; omega⟩
            · exact .inr (ih _ (.inl h))
            · exact .inl h
            · exact .inr (ih _ (.inr h))
          · rw [covP_cons (S := bs)] at h; rw [covP_cons]
            rcases h with h | (h | h)
            · exact .inr (ihb (.inl h))
            · exact .inl h
            · exact .inr (ihb (.inr h))

theorem foldl_cov {α : Type} (g : α → List PS) (x y v : ℤ) : ∀ (qs : List α) (acc : List PS),
    (CovP acc x y v ∨ ∃ q ∈ qs, CovP (g q) x y v) → CovP (qs.foldl (fun acc q => mrgP acc (g q)) acc) x y v := by
  intro qs
  induction qs with
  | nil => intro acc h; simpa using h
  | cons q qs ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      rcases h with h | ⟨q', hq', h⟩
      · exact .inl (mrgP_cov _ _ _ _ _ (.inl h))
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · exact .inl (mrgP_cov _ _ _ _ _ (.inr h))
        · exact .inr ⟨q', hq', h⟩

theorem foldl_cov2 {α : Type} (G : List PS → α → List PS) (x y v : ℤ)
    (hmono : ∀ acc q, CovP acc x y v → CovP (G acc q) x y v) : ∀ (qs : List α) (acc : List PS),
    (CovP acc x y v ∨ ∃ q ∈ qs, ∀ acc, CovP (G acc q) x y v) → CovP (qs.foldl G acc) x y v := by
  intro qs
  induction qs with
  | nil => intro acc h; simpa using h
  | cons q qs ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      rcases h with h | ⟨q', hq', h⟩
      · exact .inl (hmono _ _ h)
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · exact .inl (h _)
        · exact .inr ⟨q', hq', h⟩

theorem foldl_max_le (l : List PS) (f : PS → ℤ) : ∀ k : ℤ, k ≤ l.foldl (fun k s => max k (f s)) k ∧
    ∀ s ∈ l, f s ≤ l.foldl (fun k s => max k (f s)) k := by
  induction l with
  | nil => intro k; simp
  | cons a l ih =>
      intro k
      obtain ⟨h1, h2⟩ := ih (max k (f a))
      refine ⟨(le_max_left _ _).trans h1, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (le_max_right _ _).trans h1
      · exact h2 s hs

theorem le_iabsMax {l : List PS} {s : PS} (hs : s ∈ l) (f : PS → ℤ) : f s ≤ iabsMax l f := (foldl_max_le l f _).2 s hs

theorem mem_irange {lo hi z : ℤ} : z ∈ irange lo hi ↔ lo ≤ z ∧ z ≤ hi := by
  unfold irange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(z - lo).toNat, by omega, by omega⟩

theorem abs_le_isq {ds e bud : ℤ} (hds : 0 < ds) (h : ds * e ^ 2 ≤ bud) : |e| ≤ (isq (bud / ds).toNat : ℕ) := by
  have h1 : e ^ 2 ≤ bud / ds := by rw [Int.le_ediv_iff_mul_le hds]; linarith
  have h2 := lt_isq (bud / ds).toNat
  have h3 : ((bud / ds).toNat : ℤ) = bud / ds := Int.toNat_of_nonneg (le_trans (sq_nonneg e) h1)
  have h4 : bud / ds < ((isq (bud / ds).toNat : ℕ) + 1) * ((isq (bud / ds).toNat : ℕ) + 1) := by
    rw [← h3]; exact_mod_cast h2
  have h5 : e ^ 2 < ((isq (bud / ds).toNat : ℤ) + 1) ^ 2 := by nlinarith
  have := abs_lt_of_sq_lt_sq h5 (by positivity)
  omega

theorem step_cov {t : Th} {bud : ℤ} {S : List PS} {x y v p q : ℤ} (hA : 0 < t.A) (hds : 0 < t.ds) (hdt : 0 ≤ t.dt)
    (hC : t.C = 0 ∨ 0 < t.dt) (h : CovP S x y v) (hp0 : 0 ≤ p) (hpm : p ≤ t.m) (hq : |q| ≤ p) (hpar : (p - q) % 2 = 0)
    (hcost : t.cost (x + t.A * p) (y + t.C * q) ≤ bud) :
    CovP (t.step bud S) (x + t.A * p) (y + t.C * q)
      (v + t.cost (x + t.A * p) (y + t.C * q) + t.lam * (4 * (x + t.A * p) - t.X)) := by
  obtain ⟨s, hs, rfl, rfl, hv⟩ := h
  have c1 : t.ds * (4 * (s.x + t.A * p) - t.X) ^ 2 ≤ bud := by
    have : 0 ≤ 16 * t.dt * (s.y + t.C * q) ^ 2 := by positivity
    unfold Th.cost at hcost; linarith
  have c2 : 16 * t.dt * (s.y + t.C * q) ^ 2 ≤ bud := by
    have : 0 ≤ t.ds * (4 * (s.x + t.A * p) - t.X) ^ 2 := by positivity
    unfold Th.cost at hcost; linarith
  have e1 := abs_le_isq hds c1
  have hA' : (0 : ℤ) < t.A := by exact_mod_cast hA
  have m1 := le_iabsMax hs (·.x)
  have m2 := le_iabsMax hs (- ·.x)
  have m3 := le_iabsMax hs (·.y)
  have m4 := le_iabsMax hs (- ·.y)
  rw [abs_le] at e1
  unfold Th.step
  simp only
  generalize (isq (bud / t.ds).toNat : ℤ) = e at *
  generalize iabsMax S (·.x) = xM at *
  generalize iabsMax S (- ·.x) = xm at *
  have hpr : p ∈ irange (max 0 (((t.X - e) / 4 - xM) / t.A)) (min (t.m : ℤ) (((t.X + e) / 4 - -xm) / t.A)) := by
    rw [mem_irange]
    refine ⟨max_le hp0 ?_, le_min hpm ?_⟩
    · refine Int.ediv_le_of_le_mul hA' ?_
      have : (t.X - e) / 4 ≤ s.x + t.A * p := by omega
      linarith
    · rw [Int.le_ediv_iff_mul_le hA']
      have : s.x + t.A * p ≤ (t.X + e) / 4 := by omega
      linarith
  refine foldl_cov2 _ _ _ _ ?_ _ _ (.inr ⟨p, hpr, ?_⟩)
  · intro acc p' hc; exact foldl_cov _ _ _ _ _ _ (.inl hc)
  intro acc
  have hin : ∀ q' : ℤ, t.C * q' = t.C * q → CovP (S.filterMap fun s =>
        if t.cost (s.x + t.A * p) (s.y + t.C * q') ≤ bud then
          some (⟨s.x + t.A * p, s.y + t.C * q', s.v + t.cost (s.x + t.A * p) (s.y + t.C * q') + t.lam * (4 * (s.x + t.A * p) - t.X)⟩ : PS)
        else none) (s.x + t.A * p) (s.y + t.C * q)
      (v + t.cost (s.x + t.A * p) (s.y + t.C * q) + t.lam * (4 * (s.x + t.A * p) - t.X)) := by
    intro q' hq'
    refine ⟨⟨s.x + t.A * p, s.y + t.C * q, s.v + t.cost (s.x + t.A * p) (s.y + t.C * q) + t.lam * (4 * (s.x + t.A * p) - t.X)⟩, ?_, rfl, rfl, by simp only; linarith⟩
    rw [List.mem_filterMap]
    exact ⟨s, hs, by rw [hq', ite_eq_left hcost]⟩
  refine foldl_cov _ _ _ _ _ _ (.inr ?_)
  by_cases hC0 : t.C = 0
  · refine ⟨0, by simp [hC0], ?_⟩
    exact hin 0 (by simp [hC0])
  · have hdt' : 0 < t.dt := hC.resolve_left hC0
    refine ⟨q, ?_, hin q rfl⟩
    rw [ite_eq_right hC0, ite_eq_right hC0, List.mem_filter, mem_irange]
    have e2 := abs_le_isq (by positivity : 0 < 16 * t.dt) c2
    have hC' : (0 : ℤ) < t.C := by exact_mod_cast Nat.pos_of_ne_zero hC0
    have : |q| ≤ ((isq (bud / (16 * t.dt)).toNat : ℕ) + max (iabsMax S (·.y)) (iabsMax S (- ·.y))) / (t.C : ℤ) := by
      rw [Int.le_ediv_iff_mul_le hC']
      have e3 : |q| * t.C = |(s.y + t.C * q) - s.y| := by
        rw [show (s.y + t.C * q) - s.y = q * t.C by ring, abs_mul, abs_of_pos hC']
      rw [e3]
      have e4 : |s.y| ≤ max (iabsMax S (·.y)) (iabsMax S (- ·.y)) := abs_le'.mpr ⟨m3.trans (le_max_left _ _), m4.trans (le_max_right _ _)⟩
      exact (abs_sub _ _).trans (add_le_add e2 e4)
    have h5 := le_min hq this
    rw [abs_le] at h5
    exact ⟨h5, by simpa using hpar⟩

/-! ### The path of one arc -/

abbrev kA (v : Vec) : ℕ := (cA v).toNat
abbrev kC (v : Vec) : ℕ := (cC v).toNat
theorem kA_cast (v : Vec) : (kA v : ℤ) = cA v := Int.toNat_of_nonneg (cA_nonneg v)
theorem kC_cast (v : Vec) : (kC v : ℤ) = cC v := Int.toNat_of_nonneg (cC_nonneg v)

theorem class_mem {vs : List Vec} {M : List Cls} (h : HasClasses vs M) {v : Vec} (hv : v ∈ vs) (h0 : ¬ (kA v = 0 ∧ kC v = 0)) :
    ∃ z ∈ M, z.a = kA v ∧ z.c = kC v := by
  by_contra hcon; push Not at hcon
  have := h (fun a c => if a = kA v ∧ c = kC v then 1 else 0) (by
    show (if 0 = kA v ∧ 0 = kC v then (1 : ℤ) else 0) = 0
    rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact h0 ⟨h1.symm, h2.symm⟩)
  have h2 : (M.map fun z => (z.m : ℤ) * if z.a = kA v ∧ z.c = kC v then 1 else 0).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right, mul_zero]; rintro ⟨h1, h2⟩; exact hcon z hz h1 h2
  rw [h2] at this
  have h3 : (1 : ℤ) ≤ (vs.map fun w => if kA w = kA v ∧ kC w = kC v then (1 : ℤ) else 0).sum := by
    refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨v, hv, by simp⟩)
    intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> simp
  have h4 : (vs.map fun w => if kA w = kA v ∧ kC w = kC v then (1 : ℤ) else 0).sum = 0 := this
  omega

def xk (vs : List Vec) (k : Fin 4) (pr : ℕ → ℕ → Bool) : ℤ := (vs.map fun v => if arc v = k ∧ pr (kA v) (kC v) = true then cA v else 0).sum
def yk (vs : List Vec) (k : Fin 4) (pr : ℕ → ℕ → Bool) : ℤ := (vs.map fun v => if arc v = k ∧ pr (kA v) (kC v) = true then cB v else 0).sum

theorem sum_map_eq {α : Type} (l : List α) (f g h : α → ℤ) (c : ℤ) (H : ∀ v ∈ l, f v = g v + c * h v) :
    (l.map f).sum = (l.map g).sum + c * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih fun v hv => H v (List.mem_cons_of_mem _ hv), H a (by simp)]; ring

theorem sum_map_le {α : Type} (l : List α) (f g : α → ℤ) (H : ∀ v ∈ l, f v ≤ g v) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (H a (by simp)) (ih fun v hv => H v (List.mem_cons_of_mem _ hv))

theorem abs_sum_map_le {α : Type} (l : List α) (f g : α → ℤ) (H : ∀ v ∈ l, |f v| ≤ g v) : |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (H a (by simp)) (ih fun v hv => H v (List.mem_cons_of_mem _ hv)))

theorem sum_map_mod {α : Type} (l : List α) (f g : α → ℤ) (H : ∀ v ∈ l, (f v - g v) % 2 = 0) :
    ((l.map f).sum - (l.map g).sum) % 2 = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := H a (by simp); have h2 := ih fun v hv => H v (List.mem_cons_of_mem _ hv); omega

/-- the cost of threshold `t` for the arc `k` -/
def kcost (vs : List Vec) (k : Fin 4) (t : Th) : ℤ := t.cost (xk vs k t.sl) (yk vs k t.sl)

theorem arc_path {vs : List Vec} {M : List Cls} (hM : HasClasses vs M) (k : Fin 4) (bud : ℤ) :
    ∀ (ts : List Th) (prev : ℕ → ℕ → Bool) (S : List PS) (v : ℤ), validTh M prev ts = true →
      CovP S (xk vs k prev) (yk vs k prev) v → (∀ t ∈ ts, kcost vs k t ≤ bud) →
      ∃ s ∈ ts.foldl (fun S t => t.step bud S) S, s.v ≤ v + (ts.map fun t => kcost vs k t + t.lam * (4 * xk vs k t.sl - t.X)).sum := by
  intro ts
  induction ts with
  | nil => intro prev S v _ h _; obtain ⟨s, hs, _, _, h⟩ := h; exact ⟨s, hs, by simpa using h⟩
  | cons t ts ih =>
      intro prev S v hval hcov hbud
      simp only [validTh, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.not_eq_false'] at hval
      obtain ⟨⟨⟨⟨⟨⟨⟨hA, hds⟩, hdt⟩, hC⟩, hcls⟩, hm⟩, hX⟩, hrest⟩ := hval
      let nw : Vec → Prop := fun v => t.sl (kA v) (kC v) = true ∧ prev (kA v) (kC v) = false
      have hz : ∀ v ∈ vs, (prev (kA v) (kC v) = true → t.sl (kA v) (kC v) = true) ∧
          (nw v → cA v = t.A * (kA v / t.A : ℕ) ∧ cC v = t.C * (kA v / t.A : ℕ)) := by
        intro v hv
        by_cases h0 : kA v = 0 ∧ kC v = 0
        · refine ⟨fun _ => by simp [Th.sl, h0.1, h0.2], fun _ => ?_⟩
          rw [← kA_cast, ← kC_cast, h0.1, h0.2]; simp
        · obtain ⟨z, hzM, ha, hc⟩ := class_mem hM hv h0
          obtain ⟨h1, h2⟩ := hcls z hzM
          rw [ha, hc] at h1 h2
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h1 with h1 | h1
            · rw [h] at h1; exact absurd h1 (by simp)
            · exact h1
          · rcases h2 with h2 | ⟨h2, h3⟩
            · rcases h2 with h2 | h2
              · rw [h.1] at h2; exact absurd h2 (by simp)
              · rw [h.2] at h2; exact absurd h2 (by simp)
            · rw [← kA_cast, ← kC_cast]; exact ⟨by exact_mod_cast h2.symm, by exact_mod_cast h3.symm⟩
      classical
      let pf : Vec → ℤ := fun v => if arc v = k ∧ nw v then ((kA v / t.A : ℕ) : ℤ) else 0
      let qf : Vec → ℤ := fun v => if arc v = k ∧ nw v then (if 0 ≤ cB v then ((kA v / t.A : ℕ) : ℤ) else -((kA v / t.A : ℕ) : ℤ)) else 0
      have ex : xk vs k t.sl = xk vs k prev + t.A * (vs.map pf).sum := by
        refine sum_map_eq _ _ _ _ _ fun v hv => ?_
        obtain ⟨h1, h2⟩ := hz v hv
        simp only [pf]
        by_cases hk : arc v = k
        · by_cases hp : prev (kA v) (kC v) = true
          · simp [hk, hp, h1 hp, nw]
          · by_cases hs : t.sl (kA v) (kC v) = true
            · have hp' : prev (kA v) (kC v) = false := by simpa using hp
              have hn : nw v := ⟨hs, hp'⟩
              simp only [hk, hs, hp', hn, and_self, and_false, Bool.false_eq_true, ite_true, ite_false, zero_add]
              exact (h2 hn).1
            · simp [hk, hs, hp, nw]
        · simp [hk]
      have ey : yk vs k t.sl = yk vs k prev + t.C * (vs.map qf).sum := by
        refine sum_map_eq _ _ _ _ _ fun v hv => ?_
        obtain ⟨h1, h2⟩ := hz v hv
        simp only [qf]
        by_cases hk : arc v = k
        · by_cases hp : prev (kA v) (kC v) = true
          · simp [hk, hp, h1 hp, nw]
          · by_cases hs : t.sl (kA v) (kC v) = true
            · have hp' : prev (kA v) (kC v) = false := by simpa using hp
              have hn : nw v := ⟨hs, hp'⟩
              simp only [hk, hs, hp', hn, and_self, and_false, Bool.false_eq_true, ite_true, ite_false, zero_add]
              have h3 := (h2 hn).2
              have h4 := cB_abs v
              rw [h3] at h4
              split_ifs with h5
              · rw [abs_of_nonneg h5] at h4; exact h4
              · rw [abs_of_neg (by omega)] at h4; linarith
            · simp [hk, hs, hp, nw]
        · simp [hk]
      have hp0 : 0 ≤ (vs.map pf).sum := by
        refine List.sum_nonneg ?_
        intro x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        simp only [pf]; split_ifs <;> positivity
      have hpm : (vs.map pf).sum ≤ t.m := by
        have h1 := hM (fun a c => ((if t.sl a c && !prev a c then a / t.A else 0 : ℕ) : ℤ)) (by simp)
        have hm' : (M.map fun z => z.m * if t.sl z.a z.c && !prev z.a z.c then z.a / t.A else 0).sum ≤ t.m := by
          simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hm
        have h2 : (M.map fun z => (z.m : ℤ) * ((if t.sl z.a z.c && !prev z.a z.c then z.a / t.A else 0 : ℕ) : ℤ)).sum ≤ t.m := by
          refine le_trans (le_of_eq ?_) (by exact_mod_cast hm' : (((M.map fun z => z.m * if t.sl z.a z.c && !prev z.a z.c then z.a / t.A else 0).sum : ℕ) : ℤ) ≤ t.m)
          rw [Nat.cast_list_sum, List.map_map]; refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
          simp only [Function.comp]; push_cast; rfl
        rw [← h1] at h2
        refine le_trans (sum_map_le _ _ _ fun v _ => ?_) h2
        simp only [pf, nw]
        by_cases h3 : t.sl (kA v) (kC v) = true <;> by_cases h4 : prev (kA v) (kC v) = true <;> by_cases h5 : arc v = k <;>
          simp [h3, h4, h5] <;> positivity
      have hq : |(vs.map qf).sum| ≤ (vs.map pf).sum := by
        refine abs_sum_map_le _ _ _ fun v _ => ?_
        have hn : (0 : ℤ) ≤ ((kA v / t.A : ℕ) : ℤ) := Int.natCast_nonneg _
        simp only [qf, pf]; split_ifs
        · rw [abs_of_nonneg hn]
        · rw [abs_neg, abs_of_nonneg hn]
        · rw [abs_zero]
      have hpar : ((vs.map pf).sum - (vs.map qf).sum) % 2 = 0 := by
        refine sum_map_mod _ _ _ fun v _ => ?_
        simp only [qf, pf]; split_ifs <;> omega
      have hb := hbud t (by simp)
      unfold kcost at hb
      rw [ex, ey] at hb
      have hstep := step_cov hA hds hdt hC hcov hp0 hpm hq hpar hb
      rw [← ex, ← ey] at hstep
      obtain ⟨s, hs, hle⟩ := ih t.sl _ _ hrest hstep fun t' ht' => hbud t' (List.mem_cons_of_mem _ ht')
      refine ⟨s, hs, hle.trans (le_of_eq ?_)⟩
      simp only [List.map_cons, List.sum_cons, kcost]; ring

theorem phi_nat (v w : Vec) : phi v w = (phiC (kA v) (kC v) (kA w) (kC w) : ℕ) := by
  unfold phi phiC; push_cast; rw [Int.toNat_of_nonneg (cA_nonneg v), Int.toNat_of_nonneg (cC_nonneg v),
    Int.toNat_of_nonneg (cA_nonneg w), Int.toNat_of_nonneg (cC_nonneg w)]

theorem Phi64_eq {vs : List Vec} {M : List Cls} (hM : HasClasses vs M) : Phi vs = Phi64 M := by
  unfold Phi
  have h1 : ∀ v : Vec, (vs.map fun w => phi v w).sum = (M.map fun z => (z.m : ℤ) * (phiC (kA v) (kC v) z.a z.c : ℕ)).sum := by
    intro v
    rw [← hM (fun a c => (phiC (kA v) (kC v) a c : ℕ)) (by simp [phiC])]
    exact congrArg List.sum (List.map_congr_left fun w _ => phi_nat v w)
  simp only [h1]
  have h2 := hM (fun a c => (M.map fun z => (z.m : ℤ) * (phiC a c z.a z.c : ℕ)).sum) (by simp [phiC])
  refine h2.trans ?_
  unfold Phi64
  rw [Nat.cast_list_sum, List.map_map]; refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp]; push_cast; congr 1
  rw [List.map_map]; refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp]; push_cast; rfl

theorem validTh_mem {M : List Cls} : ∀ (ts : List Th) (prev : ℕ → ℕ → Bool), validTh M prev ts = true → ∀ t ∈ ts,
    0 < t.ds ∧ 0 ≤ t.dt ∧ t.X = ((M.map fun z => z.m * if t.sl z.a z.c then z.a else 0).sum : ℕ) := by
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
      intro prev h t' ht'
      simp only [validTh, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.2⟩
      · exact ih _ h.2 t' ht'

/-- the thresholds of the certificate as a system in the sense of `Loss.lean` -/
noncomputable def certTh {M : List Cls} {Q : ℕ} {ts : List Th} (hQ : 0 < Q) (h1 : validTh M (fun _ _ => false) ts = true)
    (h2 : pairTh M Q ts = true) : Thresholds (Fin ts.length) (fun v => cA v = 0 ∨ ∃ z ∈ M, z.a = kA v ∧ z.c = kC v) where
  Q := Q
  Q_pos := by exact_mod_cast hQ
  ds j := ts[j].ds
  dt j := ts[j].dt
  ds_nonneg j := by exact_mod_cast (validTh_mem ts _ h1 _ (List.getElem_mem _)).1.le
  dt_nonneg j := by exact_mod_cast (validTh_mem ts _ h1 _ (List.getElem_mem _)).2.1
  I j v := if ts[j].sl (kA v) (kC v) then 1 else 0
  smax v w hv hw := by
    by_cases hv0 : cA v = 0
    · have : cC v = 0 := le_antisymm (hv0 ▸ cC_le_cA v) (cC_nonneg v)
      simp [hv0, this]
    by_cases hw0 : cA w = 0
    · have : cC w = 0 := le_antisymm (hw0 ▸ cC_le_cA w) (cC_nonneg w)
      simp [hw0, this]
    obtain ⟨z, hz, ha, hc⟩ := hv.resolve_left hv0
    obtain ⟨u, hu, ha', hc'⟩ := hw.resolve_left hw0
    simp only [pairTh, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    have := (h2 z hz u hu).1
    rw [ha, hc, ha', hc'] at this
    have h3 : ((ts.map fun t => if t.sl (kA v) (kC v) = true ∧ t.sl (kA w) (kC w) = true then t.ds else 0).sum : ℤ) =
        ∑ j : Fin ts.length, if ts[j].sl (kA v) (kC v) = true ∧ ts[j].sl (kA w) (kC w) = true then ts[j].ds else 0 :=
      (Fin.sum_univ_fun_getElem ts fun t => if t.sl (kA v) (kC v) = true ∧ t.sl (kA w) (kC w) = true then t.ds else 0).symm
    rw [h3] at this
    have h4 : ((Q : ℤ) * max (cA v * cC w) (cC v * cA w) : ℤ) = cA v * cA w * ((Q : ℤ) - ∑ j : Fin ts.length,
        if ts[j].sl (kA v) (kC v) = true ∧ ts[j].sl (kA w) (kC w) = true then ts[j].ds else 0) := by
      rw [← kA_cast, ← kC_cast, ← kA_cast, ← kC_cast]; exact_mod_cast this
    have h5 : (∑ j : Fin ts.length, (ts[j].ds : ℚ) * ((if ts[j].sl (kA v) (kC v) then 1 else 0) * (if ts[j].sl (kA w) (kC w) then 1 else 0)))
        = ((∑ j : Fin ts.length, if ts[j].sl (kA v) (kC v) = true ∧ ts[j].sl (kA w) (kC w) = true then ts[j].ds else 0 : ℤ) : ℚ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      generalize ts[(j : ℕ)] = t
      by_cases h : t.sl (kA v) (kC v) = true <;> by_cases h' : t.sl (kA w) (kC w) = true <;> simp [h, h']
    rw [h5]; exact_mod_cast h4
  smin v w hv hw := by
    by_cases hv0 : cA v = 0
    · have : cC v = 0 := le_antisymm (hv0 ▸ cC_le_cA v) (cC_nonneg v)
      simp [hv0, this]
    by_cases hw0 : cA w = 0
    · have : cC w = 0 := le_antisymm (hw0 ▸ cC_le_cA w) (cC_nonneg w)
      simp [hw0, this]
    obtain ⟨z, hz, ha, hc⟩ := hv.resolve_left hv0
    obtain ⟨u, hu, ha', hc'⟩ := hw.resolve_left hw0
    simp only [pairTh, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    have := (h2 z hz u hu).2
    rw [ha, hc, ha', hc'] at this
    have h3 : ((ts.map fun t => if t.sl (kA v) (kC v) = true ∧ t.sl (kA w) (kC w) = true then t.dt else 0).sum : ℤ) =
        ∑ j : Fin ts.length, if ts[j].sl (kA v) (kC v) = true ∧ ts[j].sl (kA w) (kC w) = true then ts[j].dt else 0 :=
      (Fin.sum_univ_fun_getElem ts fun t => if t.sl (kA v) (kC v) = true ∧ t.sl (kA w) (kC w) = true then t.dt else 0).symm
    rw [h3] at this
    have h4 : ((Q : ℤ) * min (cA v * cC w) (cC v * cA w) : ℤ) = cC v * cC w * ((Q : ℤ) + ∑ j : Fin ts.length,
        if ts[j].sl (kA v) (kC v) = true ∧ ts[j].sl (kA w) (kC w) = true then ts[j].dt else 0) := by
      rw [← kA_cast, ← kC_cast, ← kA_cast, ← kC_cast]; exact_mod_cast this
    have h5 : (∑ j : Fin ts.length, (ts[j].dt : ℚ) * ((if ts[j].sl (kA v) (kC v) then 1 else 0) * (if ts[j].sl (kA w) (kC w) then 1 else 0)))
        = ((∑ j : Fin ts.length, if ts[j].sl (kA v) (kC v) = true ∧ ts[j].sl (kA w) (kC w) = true then ts[j].dt else 0 : ℤ) : ℚ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      generalize ts[(j : ℕ)] = t
      by_cases h : t.sl (kA v) (kC v) = true <;> by_cases h' : t.sl (kA w) (kC w) = true <;> simp [h, h']
    rw [h5]; exact_mod_cast h4

theorem sum_xk {vs : List Vec} {M : List Cls} (hM : HasClasses vs M) (pr : ℕ → ℕ → Bool) :
    ∑ k, xk vs k pr = ((M.map fun z => z.m * if pr z.a z.c then z.a else 0).sum : ℕ) := by
  have h1 := hM (fun a c => ((if pr a c then a else 0 : ℕ) : ℤ)) (by simp)
  have h2 : ∑ k, xk vs k pr = (vs.map fun v => ((if pr (kA v) (kC v) then kA v else 0 : ℕ) : ℤ)).sum := by
    unfold xk
    induction vs with
    | nil => simp
    | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        clear hM h1
        have ih' : ∑ k, (vs.map fun v => if arc v = k ∧ pr (kA v) (kC v) = true then cA v else 0).sum =
            (vs.map fun v => ((if pr (kA v) (kC v) then kA v else 0 : ℕ) : ℤ)).sum := by
          clear ih
          induction vs with
          | nil => simp
          | cons w vs ih =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
              congr 1
              by_cases h : pr (kA w) (kC w) = true <;> simp [h, cA_nonneg]
        rw [ih']; congr 1
        by_cases h : pr (kA v) (kC v) = true <;> simp [h, cA_nonneg]
  rw [h2]; refine h1.trans ?_
  rw [Nat.cast_list_sum, List.map_map]; refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp]; push_cast; rfl

/-- **Correctness of step 2.** -/
theorem excl_sound {M : List Cls} {d : ℤ} {T : ℕ} {lam : List ℤ} (h : excl M d T lam = true) {vs : List Vec}
    (h0 : vs.sum = 0) (hM : HasClasses vs M) : 8 * area2 vs + 8 * d < 64 * T := by
  by_contra hcon
  push Not at hcon
  have hPhi := Phi64_eq hM
  have harea := area2_le_Phi vs h0
  unfold excl at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨hQ, h1⟩, h2⟩, h3⟩
  · rw [← hPhi] at h; linarith
  generalize mkTh _ 0 _ lam = ts at *
  generalize lcmAll (slopes M) = Q at *
  set bud : ℤ := 4 * Q * (Phi64 M + 8 * d - 64 * T) with hbud
  let θ := certTh hQ h1 h2
  have key := lossBound θ vs h0 (fun v hv => by
    by_cases h0 : kA v = 0 ∧ kC v = 0
    · left; rw [← kA_cast, h0.1]; rfl
    · exact .inr (class_mem hM hv h0))
  have ex : ∀ (j : Fin ts.length) k, xs θ vs j k = (xk vs k ts[j].sl : ℚ) := by
    intro j k
    unfold xs xk
    rw [list_sum_fin, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ind k _ * (if ts[j].sl (kA _) (kC _) then (1 : ℚ) else 0) * _ = _
    unfold ind
    generalize vs[(i : ℕ)] = u
    generalize ts[(j : ℕ)] = t
    by_cases ha : arc u = k <;> by_cases hb : t.sl (kA u) (kC u) = true <;> simp [ha, hb]
  have ey : ∀ (j : Fin ts.length) k, ys θ vs j k = (yk vs k ts[j].sl : ℚ) := by
    intro j k
    unfold ys yk
    rw [list_sum_fin, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ind k _ * (if ts[j].sl (kA _) (kC _) then (1 : ℚ) else 0) * _ = _
    unfold ind
    generalize vs[(i : ℕ)] = u
    generalize ts[(j : ℕ)] = t
    by_cases ha : arc u = k <;> by_cases hb : t.sl (kA u) (kC u) = true <;> simp [ha, hb]
  have eX : ∀ j : Fin ts.length, ∑ k, xk vs k ts[j].sl = ts[j].X := fun j => by
    rw [sum_xk hM]; exact (validTh_mem ts _ h1 _ (List.getElem_mem _)).2.2.symm
  -- the sum of all costs is at most the budget
  have hsum : ∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] ≤ bud := by
    have e1 : ((∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] : ℤ) : ℚ) = 4 * (∑ j, θ.ds j * (4 * ∑ k, xs θ vs j k ^ 2 - (∑ k, xs θ vs j k) ^ 2)
      + 4 * ∑ j, θ.dt j * ∑ k, ys θ vs j k ^ 2) := by
      rw [Int.cast_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ex, ey]
      have eX' : (∑ k, (xk vs k ts[j].sl : ℚ)) = ts[j].X := by exact_mod_cast eX j
      rw [eX']
      show _ = 4 * ((ts[j].ds : ℚ) * _) + 4 * (4 * ((ts[j].dt : ℚ) * _))
      rw [Int.cast_sum]
      simp only [kcost, Th.cost, Fin.sum_univ_four] at eX' ⊢
      push_cast; linear_combination (-8 * (ts[j].ds : ℚ) * ts[j].X) * eX'
    have e2 : θ.Q = Q := rfl
    have : ((∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] : ℤ) : ℚ) ≤ bud := by
      rw [e1, hbud, ← hPhi]
      have hc : (64 * T : ℚ) ≤ 8 * area2 vs + 8 * d := by exact_mod_cast hcon
      have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
      rw [e2] at key
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc hQ'.le]
    exact_mod_cast this
  have hnn : ∀ (t : Th), t ∈ ts → ∀ k, 0 ≤ kcost vs k t := by
    intro t ht k
    obtain ⟨a, b, _⟩ := validTh_mem ts _ h1 t ht
    unfold kcost Th.cost; positivity
  have hle : ∀ k, ∀ t ∈ ts, kcost vs k t ≤ bud := by
    intro k t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    refine le_trans ?_ hsum
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin ts.length => ∑ k, kcost vs k ts[j])
      (fun j _ => Finset.sum_nonneg fun k _ => hnn _ (List.getElem_mem _) k) (Finset.mem_univ ⟨i, hi⟩))
    exact Finset.single_le_sum (f := fun k => kcost vs k ts[i]) (fun k _ => hnn _ ht k) (Finset.mem_univ k)
  -- each arc costs more than a quarter
  have harc : ∀ k, bud < 4 * (ts.map fun t => kcost vs k t + t.lam * (4 * xk vs k t.sl - t.X)).sum := by
    intro k
    obtain ⟨s, hs, hsv⟩ := arc_path hM k bud ts (fun _ _ => false) [⟨0, 0, 0⟩] 0 h1
      ⟨⟨0, 0, 0⟩, by simp, by simp [xk], by simp [yk], le_rfl⟩ (hle k)
    have := (List.all_eq_true.mp h3) s hs
    rw [decide_eq_true_eq] at this
    linarith
  have htot : ∑ k, (ts.map fun t => kcost vs k t + t.lam * (4 * xk vs k t.sl - t.X)).sum = ∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] := by
    have : ∀ k, (ts.map fun t => kcost vs k t + t.lam * (4 * xk vs k t.sl - t.X)).sum =
        ∑ j : Fin ts.length, (kcost vs k ts[j] + ts[j].lam * (4 * xk vs k ts[j].sl - ts[j].X)) := fun k =>
      (Fin.sum_univ_fun_getElem ts fun t => kcost vs k t + t.lam * (4 * xk vs k t.sl - t.X)).symm
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, eX j]
    simp
  have h4 := harc 0; have h5 := harc 1; have h6 := harc 2; have h7 := harc 3
  rw [Fin.sum_univ_four] at htot
  linarith

end Fences
