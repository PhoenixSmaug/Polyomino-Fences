import Fences.Gc8

/-!
# Lemma 11.1 (balanced polygon)
-/

set_option linter.unusedSimpArgs false

namespace Fences

/-- sign of corner `k` in `Wsum` -/
def eps (k : Fin 4) : ℤ := if k = 0 ∨ k = 2 then 1 else -1

theorem diag_sum (k : Fin 4) (l : List ℤ) : ((l.map gcdd).map (rotV k)).sum = rotV k (l.sum, l.sum) := by
  induction l with
  | nil => match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | cons b l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.sum_cons]
      match k with
      | 0 => simp [rotV, gcdd]
      | 1 => simp [rotV, gcdd]; ring
      | 2 => simp [rotV, gcdd]; ring
      | 3 => simp [rotV, gcdd]; ring

theorem diag_Wsum (k : Fin 4) (l : List ℤ) (h : ∀ b ∈ l, 0 < b) : Wsum ((l.map gcdd).map (rotV k)) = eps k * l.sum := by
  induction l with
  | nil => simp [Wsum]
  | cons b l ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨a1, _, a3, _⟩ := cls_diag k h.1
      have : Wsum [rotV k (gcdd b)] = eps k * b := by
        simp only [Wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, a3, eps]
        match k with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
      rw [List.map_cons, List.map_cons, ← List.singleton_append, Wsum_append, this, ih h.2, List.sum_cons]; ring

variable {n : ℕ} {K : Fin 4 → List (Vec × ℤ)} {dl pd : Fin 4 → List ℤ} {σ : Fin 4 → List Vec}

/-- load of a corner -/
def Ld (n : ℕ) (dl pd : Fin 4 → List ℤ) (σ : Fin 4 → List Vec) (k : Fin 4) : ℤ := (dl k).sum + (pd k).sum + n * (σ k).length

/-- all vectors at corner `k` -/
def Cv (dl pd : Fin 4 → List ℤ) (σ : Fin 4 → List Vec) (k : Fin 4) : List Vec :=
  (σ k).map (rotV k) ++ (((dl k).map gcdd).map (rotV k) ++ ((pd k).map gcdd).map (rotV k))

theorem Corner.sigma (h : Corner n K dl pd σ) (k : Fin 4) : σ k = [] ∨ σ k = [secC n] := by
  rcases h.sig with s | ⟨k0, s0, s1⟩
  · exact .inl (s k)
  · by_cases e : k = k0
    · subst e; exact .inr s0
    · exact .inl (s1 k e)

theorem Cv_sum (h : Corner n K dl pd σ) (k : Fin 4) :
    (Cv dl pd σ k).sum = rotV k (Ld n dl pd σ k + (σ k).length, Ld n dl pd σ k - (σ k).length) := by
  simp only [Cv, List.sum_append, diag_sum, Ld]
  rcases h.sigma k with e | e <;> rw [e] <;> match k with
    | 0 => ext <;> simp [rotV, secC] <;> ring
    | 1 => ext <;> simp [rotV, secC] <;> ring
    | 2 => ext <;> simp [rotV, secC] <;> ring
    | 3 => ext <;> simp [rotV, secC] <;> ring

theorem Cv_Wsum (hn : 50 ≤ n) (h : Corner n K dl pd σ) (hpd : ∀ k, ∀ b ∈ pd k, 0 < b) (k : Fin 4) :
    Wsum (Cv dl pd σ k) = eps k * (Ld n dl pd σ k - (σ k).length) := by
  simp only [Cv, Wsum_append, diag_Wsum k _ (fun b hb => (h.pos k b hb).1), diag_Wsum k _ (hpd k), Ld]
  rcases h.sigma k with e | e <;> rw [e]
  · simp [Wsum]; ring
  · obtain ⟨a1, _, a3, _⟩ := arc_rot k (sec_abs n hn).1
    have : Wsum ([secC n].map (rotV k)) = eps k * (n - 1) := by
      simp only [Wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, secC, a1, a3, eps]
      split_ifs <;> ring
    rw [this]; simp; ring

theorem altD_len (j : ℕ) : (altD j).length = 2 * j + 1 := by simp [altD]; ring

theorem odd_sum (l : List ℤ) (h : ∀ b ∈ l, Odd b) : l.sum % 2 = (l.length : ℤ) % 2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨c, hc⟩ := h.1; have := ih h.2
      rw [List.sum_cons, List.length_cons]; push_cast; omega
theorem even_sum (l : List ℤ) (h : ∀ b ∈ l, Even b) : l.sum % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨c, hc⟩ := h.1; have := ih h.2
      rw [List.sum_cons]; omega

/-- load plus number of second classes is odd at each corner -/
theorem load_odd (h : Corner n K dl pd σ) (ho : ∀ k, ∀ b ∈ dl k, Odd b) (he : ∀ k, ∀ b ∈ pd k, Even b) (hs : ∀ k, σ k ≠ [] → Odd ((n : ℤ) + 1)) (k : Fin 4) :
    (Ld n dl pd σ k + (σ k).length) % 2 = 1 := by
  have a := odd_sum _ (ho k); have b := even_sum _ (he k)
  obtain ⟨j, hj⟩ := h.alt k
  have l1 := congrArg List.length hj
  rw [altD_len, List.length_map] at l1
  have l2 : (K k).length = (σ k).length + (dl k).length := by
    rcases h.shape k with e | ⟨b, l, e1, e2, e3⟩
    · have := congrArg List.length e; simpa using this
    · have := congrArg List.length e3; rw [e1, e2]; simp at this ⊢; omega
  unfold Ld
  rcases h.sigma k with e | e <;> rw [e] at l2 ⊢
  · simp at l2 ⊢; omega
  · obtain ⟨c, hc⟩ := hs k (by rw [e]; simp)
    simp at l2 ⊢; omega

theorem rot_neg (k : Fin 4) (v : Vec) (b : ℤ) : rotV k (v.1, v.2) = rotV k v ∧ rotV (k + 3) (gcdd b) = rotV k (b, -b) := by
  refine ⟨rfl, ?_⟩
  match k with | 0 => rfl | 1 => simp [show (1 : Fin 4) + 3 = 0 from rfl, rotV, gcdd] | 2 => simp [show (2 : Fin 4) + 3 = 1 from rfl, rotV, gcdd] | 3 => simp [show (3 : Fin 4) + 3 = 2 from rfl, rotV, gcdd]

theorem rot_inj (k : Fin 4) {v w : Vec} (h : rotV k v = rotV k w) : v = w := by
  obtain ⟨a, b⟩ := v; obtain ⟨c, d⟩ := w
  match k with
  | 0 => exact h
  | 1 => simp [rotV] at h; ext <;> simp [h]
  | 2 => simp [rotV] at h; ext <;> simp [h]
  | 3 => simp [rotV] at h; ext <;> simp [h]

theorem dd_ne_sec (b : ℤ) : gcdd b ≠ secC n := by intro h; simp only [gcdd, secC, Prod.mk.injEq] at h; omega

theorem no_sec (k : Fin 4) (l : List ℤ) (i : ℕ) : ((l.map gcdd).map (rotV k))[i]? ≠ some (rotV k (secC n)) := by
  intro h
  have := List.mem_of_getElem? h
  simp only [List.mem_map] at this
  obtain ⟨_, ⟨b, _, rfl⟩, e⟩ := this
  exact dd_ne_sec b (rot_inj k e)

theorem all4_rot {α : Type} (A : Fin 4 → List α) : (all4 fun k => A (k + 1)).Perm (all4 A) := by
  have e0 : (0 : Fin 4) + 1 = 1 := rfl
  have e1 : (1 : Fin 4) + 1 = 2 := rfl
  have e2 : (2 : Fin 4) + 1 = 3 := rfl
  have e3 : (3 : Fin 4) + 1 = 0 := rfl
  rw [← Multiset.coe_eq_coe]; simp only [all4, e0, e1, e2, e3, ← Multiset.coe_add]; abel

theorem next_prev : ∀ k k0 : Fin 4, k + 1 = k0 → k = k0 + 3 := by decide

/-- the contents of the corners may be moved to the next corner -/
theorem Corner.rot (h : Corner n K dl pd σ) : Corner n (fun k => K (k + 1)) (fun k => dl (k + 1)) (fun k => pd (k + 1)) (fun k => σ (k + 1)) where
  alt k := h.alt _
  shape k := h.shape _
  sig := by
    rcases h.sig with s | ⟨k0, s0, s1⟩
    · exact .inl fun k => s _
    · refine .inr ⟨k0 + 3, by rw [prev_next]; exact s0, fun k hk => s1 _ fun e => hk ?_⟩
      exact next_prev k k0 e
  pos k := h.pos _
  range k k' := h.range _ _

/-- The corners, with a prescribed sign of their contribution to the last term of the loss identity -/
theorem corners_sign (w : ℤ) {D : List ℤ} {C : Multiset (Vec × ℤ)}
    (h : ∃ K dl pd σ, Corner n K dl pd σ ∧ (all4 pd).Perm D ∧ ((all4 K : List (Vec × ℤ)) : Multiset (Vec × ℤ)) = C) :
    ∃ K dl pd σ, Corner n K dl pd σ ∧ (all4 pd).Perm D ∧ ((all4 K : List (Vec × ℤ)) : Multiset (Vec × ℤ)) = C ∧
      ((0 ≤ w ∧ Ld n dl pd σ 0 - Ld n dl pd σ 1 + Ld n dl pd σ 2 - Ld n dl pd σ 3 ≤ 0) ∨ (w ≤ 0 ∧ 0 ≤ Ld n dl pd σ 0 - Ld n dl pd σ 1 + Ld n dl pd σ 2 - Ld n dl pd σ 3)) := by
  obtain ⟨K, dl, pd, σ, h1, h2, h3⟩ := h
  have r0 : (0 : Fin 4) + 1 = 1 := rfl
  have r1 : (1 : Fin 4) + 1 = 2 := rfl
  have r2 : (2 : Fin 4) + 1 = 3 := rfl
  have r3 : (3 : Fin 4) + 1 = 0 := rfl
  by_cases c : (0 ≤ w ∧ Ld n dl pd σ 0 - Ld n dl pd σ 1 + Ld n dl pd σ 2 - Ld n dl pd σ 3 ≤ 0) ∨ (w ≤ 0 ∧ 0 ≤ Ld n dl pd σ 0 - Ld n dl pd σ 1 + Ld n dl pd σ 2 - Ld n dl pd σ 3)
  · exact ⟨K, dl, pd, σ, h1, h2, h3, c⟩
  · refine ⟨_, _, _, _, h1.rot, (all4_rot pd).trans h2, (Multiset.coe_eq_coe.mpr (all4_rot K)).trans h3, ?_⟩
    have e : ∀ k, Ld n (fun k => dl (k + 1)) (fun k => pd (k + 1)) (fun k => σ (k + 1)) k = Ld n dl pd σ (k + 1) := fun _ => rfl
    rw [e, e, e, e, r0, r1, r2, r3]; omega

/-- **The balanced polygon** (Lemma 11.1). -/
theorem balanced : BalancedStatement := by
  classical
  intro n M hn hM
  obtain ⟨En, D, P, N, i, j, eM, hE, hD, hP, hN, hsec⟩ := split_input n M fun x hx => ⟨hM.shape x hx, hM.type x hx⟩
  -- at most one second class
  have hij : i + j ≤ 1 := by
    refine le_trans ?_ hM.second
    have l : i • ({(secC n, 1)} : Multiset (Vec × ℤ)) + j • {(secC n, -1)} ≤ M := by
      rw [eM, Cset, add_assoc _ (i • _), ← add_assoc]; exact Multiset.le_add_left _ _
    refine le_trans (le_of_eq ?_) (Multiset.countP_le_of_le _ l)
    have ne : (n : ℤ) - 1 ≠ n + 1 := by omega
    rw [Multiset.countP_add, Multiset.countP_nsmul, Multiset.countP_nsmul, ← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_cons]; simp [secC, ne]
  have hrot : P.length + i = N.length + j + 4 := by
    have := hM.rotation
    rw [eM] at this
    simp [Cset, Multiset.map_nsmul, Multiset.sum_nsmul, Function.comp_def] at this
    omega
  have cE : ∀ z : Vec, z.2 < z.1 → M.count (z, 0) = En.count z := by
    intro z hz
    rw [eM, Multiset.count_add, Multiset.count_add]
    have a : (En.map fun z => (z, (0 : ℤ))).count (z, 0) = En.count z := Multiset.count_map_eq_count' _ _ (fun a b h => (Prod.mk.injEq .. ▸ h : _ ∧ _).1) _
    have b : (((D.map fun b => (gcdd b, (0 : ℤ)) : List (Vec × ℤ)) : Multiset (Vec × ℤ))).count (z, 0) = 0 := by
      rw [Multiset.count_eq_zero]; intro h
      simp only [Multiset.mem_coe, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨b, _, e, _⟩ := h; rw [← e] at hz; simp [gcdd] at hz
    have c : (Cset n P N i j).count (z, 0) = 0 := by
      rw [Multiset.count_eq_zero]; intro h
      simp [Cset, Multiset.mem_nsmul] at h
    rw [a, b, c]; ring
  obtain ⟨c1, c2, c3, c4, c5⟩ := steepC_cl n hn
  obtain ⟨w, w1, nd⟩ := nondiag n hn En (fun z hz => (hE z hz).1) (fun z hz => (hE z hz).2)
    (fun z hz => by
      obtain ⟨h, w1, w2, w3, rfl⟩ := hz
      rw [← cE _ (by simp only; omega)]; exact hM.long h w1 w2 w3)
    (by rw [← cE _ c1.2]; exact hM.steep)
  obtain ⟨K, dl, pd, σ, hC, hpD, hKC, hsg⟩ := corners_sign w (corners n P N D i j hij hrot (fun b hb => (hP b hb).1) (fun b hb => (hN b hb).1) (fun b hb => (hD b hb).1))
  have pdm : ∀ k, ∀ b ∈ pd k, (0 < b ∧ b ≤ (n : ℤ)) ∧ Even b := fun k b hb => hD b (hpD.mem_iff.mp (mem_all4.mpr ⟨k, hb⟩))
  have pd0 : ∀ k, ∀ b ∈ pd k, 0 < b := fun k b hb => (pdm k b hb).1.1
  -- membership in the corners
  have Kmem : ∀ k, ∀ x ∈ K k, (∃ b, 0 < b ∧ Odd b ∧ x.1 = gcdd b) ∨ (x.1 = secC n ∧ 0 < i + j) := by
    intro k x hx
    have : x ∈ Cset n P N i j := by rw [← hKC]; exact mem_all4.mpr ⟨k, hx⟩
    simp only [Cset, Multiset.mem_add, Multiset.mem_coe, List.mem_map, Multiset.mem_nsmul, Multiset.mem_singleton] at this
    rcases this with ((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨h0, rfl⟩) | ⟨h0, rfl⟩
    · exact .inl ⟨b, (hP b hb).1.1, (hP b hb).2, rfl⟩
    · exact .inl ⟨b, (hN b hb).1.1, (hN b hb).2, rfl⟩
    · exact .inr ⟨rfl, by omega⟩
    · exact .inr ⟨rfl, by omega⟩
  have Kfst : ∀ k, ((K k).map Prod.fst).Perm (σ k ++ (dl k).map gcdd) := by
    intro k; rcases hC.shape k with e | ⟨b, l, e1, e2, e3⟩
    · rw [e]
    · rw [e3, e1, e2]; exact List.Perm.swap _ _ _
  have dlo : ∀ k, ∀ b ∈ dl k, Odd b := by
    intro k b hb
    have : gcdd b ∈ (K k).map Prod.fst := (Kfst k).mem_iff.mpr (List.mem_append.mpr (.inr (List.mem_map_of_mem hb)))
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp this
    rcases Kmem k x hx with ⟨b', _, o, e⟩ | ⟨e, _⟩
    · rw [ex] at e; simp only [gcdd, Prod.mk.injEq] at e; rw [e.1]; exact o
    · rw [ex] at e; exact absurd e (dd_ne_sec b)
  have hs : ∀ k, σ k ≠ [] → Odd ((n : ℤ) + 1) := by
    intro k hk
    have e := (hC.sigma k).resolve_left hk
    have : secC n ∈ (K k).map Prod.fst := (Kfst k).mem_iff.mpr (List.mem_append.mpr (.inl (by rw [e]; simp)))
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp this
    rcases Kmem k x hx with ⟨b', _, _, e⟩ | ⟨_, e⟩
    · rw [ex] at e; exact absurd e.symm (dd_ne_sec b')
    · exact hsec e
  have lo := load_odd hC dlo (fun k b hb => (pdm k b hb).2) hs
  have rg : ∀ k k', Ld n dl pd σ k - Ld n dl pd σ k' ≤ 2 * n := hC.range
  have ml : ∀ k, (σ k).length = 0 ∨ (σ k).length = 1 := fun k => by rcases hC.sigma k with e | e <;> rw [e] <;> simp
  have ml2 : ((σ 0).length + (σ 1).length + (σ 2).length + (σ 3).length : ℕ) ≤ 1 := by
    rcases hC.sig with s | ⟨k0, s0, s1⟩
    · simp [s]
    · match k0 with
      | 0 => simp [s0, s1 1 (by decide), s1 2 (by decide), s1 3 (by decide)]
      | 1 => simp [s0, s1 0 (by decide), s1 2 (by decide), s1 3 (by decide)]
      | 2 => simp [s0, s1 0 (by decide), s1 1 (by decide), s1 3 (by decide)]
      | 3 => simp [s0, s1 0 (by decide), s1 1 (by decide), s1 2 (by decide)]
  -- the sum of the vectors at the corners
  set CV := all4 (Cv dl pd σ) with hCV
  have cs := Cv_sum hC
  have T1 : CV.sum.1 = Ld n dl pd σ 0 + (σ 0).length - (Ld n dl pd σ 1 - (σ 1).length) - (Ld n dl pd σ 2 + (σ 2).length) + (Ld n dl pd σ 3 - (σ 3).length) := by
    simp only [hCV, all4, List.sum_append, cs, rotV, Prod.fst_add]; ring
  have T2 : CV.sum.2 = Ld n dl pd σ 0 - (σ 0).length + (Ld n dl pd σ 1 + (σ 1).length) - (Ld n dl pd σ 2 - (σ 2).length) - (Ld n dl pd σ 3 + (σ 3).length) := by
    simp only [hCV, all4, List.sum_append, cs, rotV, Prod.snd_add]; ring
  have l0 := lo 0; have l1 := lo 1; have l2 := lo 2; have l3 := lo 3
  have r02 := rg 0 2; have r20 := rg 2 0; have r13 := rg 1 3; have r31 := rg 3 1
  -- parity
  have par : (4 : ℤ) ∣ (En.map fun z => z.1 + z.2).sum + 2 * D.sum + 2 * (Ld n dl pd σ 0 + Ld n dl pd σ 1 + Ld n dl pd σ 2 + Ld n dl pd σ 3 - (all4 pd).sum) := by
    have := hM.parity
    rw [eM, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, Multiset.map_map, ← hKC, Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe] at this
    have dsum : ∀ l : List ℤ, ((l.map gcdd).map fun z : Vec => z.1 + z.2).sum = 2 * l.sum := by
      intro l; induction l with
      | nil => rfl
      | cons b l ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.sum_cons]; simp only [gcdd]; ring
    have k1 : ∀ k, ((K k).map fun x => x.1.1 + x.1.2).sum = 2 * (Ld n dl pd σ k - (pd k).sum) := by
      intro k
      have p := ((Kfst k).map fun z : Vec => z.1 + z.2).sum_eq
      rw [List.map_map, List.map_append, List.sum_append, dsum] at p
      rw [show ((K k).map fun x => x.1.1 + x.1.2) = (K k).map ((fun z : Vec => z.1 + z.2) ∘ Prod.fst) from rfl, p, Ld]
      rcases hC.sigma k with e | e <;> rw [e] <;> simp [secC] <;> ring
    have k2 : ((D.map fun b => (gcdd b, (0 : ℤ))).map fun x => x.1.1 + x.1.2).sum = 2 * D.sum := by rw [← dsum, List.map_map, List.map_map]; rfl
    rw [k2] at this
    simp only [all4, List.map_append, List.sum_append, k1] at this ⊢
    have e : (En.map ((fun x : Vec × ℤ => x.1.1 + x.1.2) ∘ fun z => (z, 0))).sum = (En.map fun z => z.1 + z.2).sum := rfl
    rw [e] at this
    refine this.trans (dvd_of_eq ?_); ring
  have eD : (all4 pd).sum = D.sum := hpD.sum_eq
  have Dev := even_sum D fun b hb => (hD b hb).2
  obtain ⟨V, v1, v2, v3, v4, v4', v5, v6, v7, v8⟩ := nd CV.sum
    (by rw [T1, T2, abs_le]; constructor <;> omega) (by rw [T1, T2, abs_le]; constructor <;> omega)
    (by rw [T1, T2]; rw [eD] at par; omega) (by rw [T2]; omega)
  have hV : ∀ v ∈ V, cC v < cA v ∧ cA v + cC v ≤ 2 * n ∧ Even (cA v) ∧ Even (cC v) := by
    intro v hv
    have := hE (cls v) (by rw [← v1]; exact Multiset.mem_map_of_mem _ hv)
    exact ⟨this.1.1.2, this.1.2, this.2.1, this.2.2⟩
  obtain ⟨S, hS⟩ := exists_Sorted n V hV
  have hSV : ∀ k, ∀ v ∈ S k, v ∈ V := fun k v hv => hS.perm.mem_iff.mp (mem_all4.mpr ⟨k, hv⟩)
  set E := Est pd S with hEdef
  set Kf : Fin 4 → List (Vec × ℤ) := fun k => (K k).map fun x => (rotV k x.1, x.2) with hKf
  have Kfv : ∀ k, (Kf k).map Prod.fst = ((K k).map Prod.fst).map (rotV k) := by intro k; simp [hKf, Function.comp_def]
  have ringe : ringList E Kf = ringV E fun k => ((K k).map Prod.fst).map (rotV k) := by simp only [ringList, ringV, Kfv]
  -- all lists are permutations of the same one
  have pB : (ringV E (Kst dl σ)).Perm (V ++ CV) := by
    refine (ringV_perm _ _).trans ?_
    refine List.Perm.trans ?_ (hS.perm.append_right CV)
    rw [← Multiset.coe_eq_coe]
    have e0 : (0 : Fin 4) + 3 = 3 := rfl
    have e1 : (1 : Fin 4) + 3 = 0 := rfl
    have e2 : (2 : Fin 4) + 3 = 1 := rfl
    have e3 : (3 : Fin 4) + 3 = 2 := rfl
    simp only [hEdef, hCV, all4, Est, Pst, Kst, Cv, e0, e1, e2, e3, List.map_append, ← Multiset.coe_add]; abel
  obtain ⟨xa, xp⟩ := exchange_area hC E
  have pR : (ringList E Kf).Perm (ringV E (Kst dl σ)) := by
    rw [ringe]
    exact (((xp 0).append_left _).append ((xp 1).append_left _)).append ((xp 2).append_left _) |>.append ((xp 3).append_left _)
  have sum0 : (V ++ CV).sum = 0 := by rw [List.sum_append, v2]; simp
  obtain ⟨X, Y, r1, r2⟩ := ring_rot dl pd σ S
  have arcs := Bst_arcs hn hC pd0 hS
  have pYX : (Y ++ X).Perm (V ++ CV) := (List.perm_append_comm.trans (by rw [← r1])).trans pB
  -- the vectors at the corners split into the second class and the diagonal ones
  have pC : CV.Perm (all4 (fun k => (σ k).map (rotV k)) ++ all4 (fun k => ((dl k).map gcdd).map (rotV k) ++ ((pd k).map gcdd).map (rotV k))) := by
    rw [← Multiset.coe_eq_coe]; simp only [hCV, Cv, all4, ← Multiset.coe_add]; abel
  have sv : all4 (fun k => (σ k).map (rotV k)) = [] ∨ (Odd ((n : ℤ) + 1) ∧ ∃ k, all4 (fun k => (σ k).map (rotV k)) = [rotV k (secC n)]) := by
    rcases hC.sig with s | ⟨k0, s0, s1⟩
    · left; simp [all4, s]
    · right; refine ⟨hs k0 (by rw [s0]; simp), k0, ?_⟩
      match k0 with
      | 0 => simp [all4, s0, s1 1 (by decide), s1 2 (by decide), s1 3 (by decide)]
      | 1 => simp [all4, s0, s1 0 (by decide), s1 2 (by decide), s1 3 (by decide)]
      | 2 => simp [all4, s0, s1 0 (by decide), s1 1 (by decide), s1 3 (by decide)]
      | 3 => simp [all4, s0, s1 0 (by decide), s1 1 (by decide), s1 2 (by decide)]
  have dv : ∀ N τ : ℕ, τ < N → GcBd N τ (all4 (fun k => ((dl k).map gcdd).map (rotV k) ++ ((pd k).map gcdd).map (rotV k))) 0 0 := by
    intro N τ hτ
    refine Bd_zero _ _ _ fun v hv => ?_
    obtain ⟨k, hk⟩ := mem_all4.mp hv
    have : ∃ b, 0 < b ∧ v = rotV k (gcdd b) := by
      rcases List.mem_append.mp hk with hk | hk <;> simp only [List.mem_map] at hk <;> obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hk
      · exact ⟨b, (hC.pos k b hb).1, rfl⟩
      · exact ⟨b, pd0 k b hb, rfl⟩
    obtain ⟨b, hb, rfl⟩ := this
    obtain ⟨_, a2, _, a4⟩ := cls_diag k hb
    rw [a2, a4, not_le, mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hτ) hb
  have A0 : (steepC n).1 = ((2 * ((n + 1) / 2) : ℕ) : ℤ) := by simp [steepC]
  have C0 : (steepC n).2 = ((2 * ((n - 1) / 2) : ℕ) : ℤ) := by simp [steepC]
  -- below the steep class the corners do not contribute
  have corner0 : ∀ N τ : ℕ, (τ : ℤ) * (steepC n).1 < (steepC n).2 * N → GcQ N τ CV 0 0 := by
    intro N τ hτ'
    have hτ : τ * (2 * ((n + 1) / 2)) < (2 * ((n - 1) / 2)) * N := by rw [A0, C0] at hτ'; exact_mod_cast hτ'
    have tN : τ < N := by
      by_contra q
      have : N * (2 * ((n - 1) / 2)) ≤ τ * (2 * ((n + 1) / 2)) := Nat.mul_le_mul (by omega) (by omega)
      rw [mul_comm] at this; omega
    have sB : GcBd N τ (all4 (fun k => (σ k).map (rotV k))) 0 0 := by
      rcases sv with e | ⟨o, k, e⟩ <;> rw [e]
      · exact Bd_nil N τ
      · refine Bd_zero _ _ _ fun v hv => ?_
        rw [List.mem_singleton] at hv; subst hv
        obtain ⟨_, a2, _, a4⟩ := arc_rot k (sec_abs n hn).1
        simp only [secC]; rw [a2, a4, (sec_abs n hn).2, not_le]
        have eA : (steepC n).1 = n := by obtain ⟨c, hc⟩ := o; rw [A0]; omega
        have eC : (steepC n).2 = n - 2 := by omega
        rw [eA, eC] at hτ'
        have : (τ : ℤ) < N := by exact_mod_cast tN
        linarith
    exact GcBd.toQ0 (by simpa using (sB.append (dv N τ tN)).perm pC.symm)
  have loss := loss_le n (2 * ((n + 1) / 2)) (2 * ((n - 1) / 2)) hn (by omega) (by omega) (Bst dl pd σ S) arcs (Y ++ X) r2.symm (by rw [pYX.sum_eq, sum0])
    (by
      intro N τ hN hτ
      have hτ' : (τ : ℤ) * (steepC n).1 < (steepC n).2 * N := by
        have h' : (3 * τ + 1 : ℤ) ≤ N := by exact_mod_cast hτ
        have := mul_le_mul_of_nonneg_left h' (show (0 : ℤ) ≤ (steepC n).2 by omega)
        have := mul_le_mul_of_nonneg_left (show (steepC n).1 ≤ 3 * (steepC n).2 by omega) (Int.natCast_nonneg τ)
        linarith
      simpa using ((v4 N τ hN hτ).append (corner0 N τ hτ')).perm pYX.symm)
    (by
      intro N τ hN hτ1 hτ
      have hτ' : (τ : ℤ) * (steepC n).1 < (steepC n).2 * N := by rw [A0, C0]; exact_mod_cast hτ
      simpa using ((v4' N τ hN hτ1 hτ').append (corner0 N τ hτ')).perm pYX.symm)
    (by
      intro N τ hN tN
      have nq : (50 : ℚ) ≤ n := by exact_mod_cast hn
      have b1 := v5 N τ hN
      have sB : GcQ N τ (all4 (fun k => (σ k).map (rotV k))) (1.74 * (n + 1)) n := by
        rcases sv with e | ⟨o, k, e⟩ <;> rw [e]
        · exact (Bd_nil N τ).toQ0.mono (by positivity) (by positivity)
        · obtain ⟨_, a2, _, a4⟩ := arc_rot k (sec_abs n hn).1
          have := Q_one N τ (rotV k (secC n))
          simp only [secC] at this ⊢; rw [a2, a4, (sec_abs n hn).2] at this
          exact this.mono (by push_cast; linarith) (by push_cast; linarith)
      have := (b1.append ((sB.append (dv N τ tN).toQ0).perm pC.symm)).perm pYX.symm
      exact this.mono (by linarith) (by linarith))
    (by
      rw [Wsum_perm pYX, Wsum_append]
      have w := Cv_Wsum hn hC pd0
      have : Wsum CV = (Ld n dl pd σ 0 - (σ 0).length) - (Ld n dl pd σ 1 - (σ 1).length) + (Ld n dl pd σ 2 - (σ 2).length) - (Ld n dl pd σ 3 - (σ 3).length) := by
        simp only [hCV, all4, Wsum_append, w, eps]; simp; ring
      rw [this, v3]
      have r01 := rg 0 1; have r10 := rg 1 0; have r23 := rg 2 3; have r32 := rg 3 2
      rw [abs_le] at w1 ⊢; constructor <;> omega)
  have areaE : area2 (ringV E (Kst dl σ)) = area2 (Y ++ X) := by
    rw [r1]; exact area2_rot X Y (by rw [← r1, pB.sum_eq, sum0])
  have clsD : ∀ k b, 0 < b → cls (rotV k (gcdd b)) = gcdd b := fun k b hb => by obtain ⟨_, a2, _, a4⟩ := cls_diag k hb; simp only [cls, a2, a4]; rfl
  have clsS : ∀ k, cls (rotV k (secC n)) = secC n := fun k => by simp only [secC]; rw [cls_rot k (sec_abs n hn).1, (sec_abs n hn).2]
  have cntE : ∀ v, V.count v ≤ (E 0 ++ E 1 ++ E 2 ++ E 3).count v := by
    intro v
    rw [← hS.perm.count_eq]
    simp only [hEdef, Est, all4, List.count_append]; omega
  refine ⟨E, Kf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- classes
    have k1 : ((Kf 0 ++ Kf 1 ++ Kf 2 ++ Kf 3 : List (Vec × ℤ)) : Multiset (Vec × ℤ)).map (fun x => (cls x.1, x.2)) = Cset n P N i j := by
      rw [← hKC, Multiset.map_coe]; congr 1
      have : ∀ k, (Kf k).map (fun x => (cls x.1, x.2)) = K k := by
        intro k; simp only [hKf, List.map_map]
        conv_rhs => rw [← List.map_id (K k)]
        refine List.map_congr_left fun x hx => ?_
        simp only [Function.comp]
        rcases Kmem k x hx with ⟨b, hb, _, e⟩ | ⟨e, _⟩
        · rw [e, clsD k b hb, ← e]; rfl
        · rw [e, clsS k, ← e]; rfl
      simp only [List.map_append, this, all4]
    have k2 : ((E 0 ++ E 1 ++ E 2 ++ E 3 : List Vec) : Multiset Vec) = ((all4 (Pst pd) : List Vec) : Multiset Vec) + (V : Multiset Vec) := by
      rw [← Multiset.coe_eq_coe.mpr hS.perm]
      have e0 : (0 : Fin 4) + 3 = 3 := rfl
      have e1 : (1 : Fin 4) + 3 = 0 := rfl
      have e2 : (2 : Fin 4) + 3 = 1 := rfl
      have e3 : (3 : Fin 4) + 3 = 2 := rfl
      simp only [hEdef, Est, all4, e0, e1, e2, e3, ← Multiset.coe_add]; abel
    have k3 : ((all4 (Pst pd) : List Vec) : Multiset Vec).map (fun v => (cls v, (0 : ℤ))) = ((D.map fun b => (gcdd b, (0 : ℤ)) : List (Vec × ℤ)) : Multiset (Vec × ℤ)) := by
      rw [← Multiset.coe_eq_coe.mpr (hpD.map fun b => (gcdd b, (0 : ℤ))), Multiset.map_coe]; congr 1
      have : ∀ k, (Pst pd k).map (fun v => (cls v, (0 : ℤ))) = (pd k).map fun b => (gcdd b, (0 : ℤ)) := by
        intro k; simp only [Pst, List.map_map]
        exact List.map_congr_left fun b hb => by simp only [Function.comp]; rw [clsD k b (pd0 k b hb)]
      simp only [all4, List.map_append, this]
    have k4 : (V : Multiset Vec).map (fun v => (cls v, (0 : ℤ))) = En.map fun z => (z, (0 : ℤ)) := by rw [← v1, Multiset.map_map]; rfl
    rw [k1, k2, Multiset.map_add, k3, k4, eM]; abel
  · intro k v hv
    rcases List.mem_append.mp hv with hv | hv
    · simp only [Pst, List.mem_map] at hv; obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hv
      exact ⟨b, -b, by rw [abs_neg, abs_of_pos (pd0 _ b hb)], (rot_neg k 0 b).2⟩
    · refine ⟨cA v, cB v, cB_le v, ?_⟩
      have a := hS.arc k v hv
      rcases arc_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> · rw [← a, h]; exact e
  · intro k
    have s : (E k).Pairwise SlopeLe := by
      refine (arcs.slope k).sublist ?_
      simp only [Bst, hEdef, Est]; exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have m : ∀ v ∈ E k, arc v = k := fun v hv => arcs.arc k v (by simp only [Bst]; exact List.mem_append_left _ (List.mem_append_right _ hv))
    exact s.imp_of_mem fun hv hw h => det_arc_nonneg (by rw [m _ hv, m _ hw]) h
  · intro k; obtain ⟨j, hj⟩ := hC.alt k
    exact ⟨j, by rw [← altD, ← hj]; simp [hKf, Function.comp_def]⟩
  · intro k x hx
    simp only [hKf, List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
    rcases Kmem k y hy with ⟨b, hb, _, e⟩ | ⟨e, _⟩
    · left; exact ⟨b, hb, by simp only [e]; rfl⟩
    · right; simp only [e]; rfl
  · intro k i hi
    rw [Kfv] at hi
    refine ⟨?_, ?_⟩
    · rcases hC.shape k with e | ⟨b, l, _, _, e3⟩
      · rcases hC.sigma k with s | s <;> rw [e, s] at hi
        · exact absurd hi (no_sec k _ i)
        · match i, hi with
          | 0, _ => omega
          | i + 1, hi => simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ] at hi; exact absurd hi (no_sec k _ i)
      · rw [e3] at hi
        match i, hi with
        | 0, _ => omega
        | 1, _ => omega
        | i + 2, hi => simp only [List.map_cons, List.getElem?_cons_succ] at hi; exact absurd hi (no_sec k _ i)
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · simp only [Pst, List.mem_map] at hb; obtain ⟨_, ⟨b', hb', rfl⟩, e⟩ := hb
        rw [(rot_neg k 0 b').2] at e
        have := rot_inj k e; have p := pd0 _ b' hb'
        simp only [Prod.mk.injEq] at this; omega
      · have := (hS.cl _ (hSV k _ hb)).1
        have e : cC (rotV k (b, b)) = cA (rotV k (b, b)) := by
          match k with | 0 => simp [rotV, cA, cC] | 1 => simp [rotV, cA, cC] | 2 => simp [rotV, cA, cC] | 3 => simp [rotV, cA, cC]
        omega
  · rw [(pR.trans pB).sum_eq, sum0]
  · intro v h0 hv hne
    have := v6 v h0 hv hne; have := cntE v; rw [cE (cls v) hv]; omega
  · intro v h0 hv
    have := v7 v h0 hv; have := cntE v; rw [cE (cls v) (by simp only [cls]; omega)]; omega
  · intro v e
    exact (v8 v e).trans_le (cntE v)
  · have p1 : Phi (ringList E Kf) = Phi (Y ++ X) := Phi_perm ((pR.trans pB).trans pYX.symm)
    rw [p1]; rw [← ringe, areaE] at xa
    linarith

end Fences
