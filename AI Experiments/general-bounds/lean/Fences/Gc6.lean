import Fences.Gc5

/-!
# All vectors with `a > c`, with a prescribed sum
-/

namespace Fences

theorem count_mods_nonneg (ms : List (Vec × Vec × Vec)) (v : Vec) : 0 ≤ (mods ms).count v := Nat.zero_le _

theorem mods_append (a b : List (Vec × Vec × Vec)) : mods (a ++ b) = mods a ++ mods b := by simp [mods]

/-- one long exchange (or none): lower bound for the uses of `v` -/
theorem count_long (n : ℕ) (L : List (Vec × Vec × Vec)) (σ : ℤ) (hL : L = [] ∨ ∃ z s d, L = [(z, s, d)] ∧ Mv z s d ∧ LongC n z ∧ s.2 * σ < 0)
    (v : Vec) (hv : cC v < cA v) : (L.map Prod.fst).count (cls v) ≤ (mods L).count v + (if v.2 * σ < 0 then 1 else 0) := by
  rcases hL with rfl | ⟨z, s, d, rfl, h1, _, h3⟩
  · simp
  · simp only [List.map_cons, List.map_nil, mods, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons, List.count_nil, zero_add]
    by_cases e : z = cls v
    · subst e
      have c1 := (count_orb hv).1; have c2 := modo_count h1 v
      by_cases q : v = s
      · subst q; simp only [h3, beq_self_eq_true, ite_true]; omega
      · simp only [q, ite_false] at c2; simp only [beq_self_eq_true, ite_true]; omega
    · have : (z == cls v) = false := by simpa using e
      simp [this]

/-- the greedy part: `|Y| (N + τ) ≤ 2nτ` in terms of the slope -/
theorem greedy_Q {n N τ : ℕ} {G : List Vec} (hN : 0 < N) (b1 : GcBd N τ G (2 * n) (n - 1)) (b2 : ∀ k, |Ys N τ G k| * (N + τ) ≤ 2 * n * τ) :
    GcQ N τ G (4 * n) (4 * n * τ / N) ∧ (N ≤ 3 * τ → GcQ N τ G (4 * n) (3 * n * τ / N)) ∧ GcQ N τ G (4 * n) (2 * n) := by
  have Nq : (0 : ℚ) < N := by exact_mod_cast hN
  have b2' : ∀ k, |(Ys N τ G k : ℚ)| * (N + τ) ≤ 2 * n * τ := fun k => by exact_mod_cast b2 k
  have ab := fun k => abs_nonneg (Ys N τ G k : ℚ)
  have t0 : (0 : ℚ) ≤ τ := by positivity
  refine ⟨?_, fun h => ?_, ?_⟩
  · refine (toQ (h := 2 * n * τ / N) b1.x fun k => ?_).mono (le_of_eq (by push_cast; ring)) (le_of_eq (by ring))
    rw [le_div_iff₀ Nq]; have := b2' k; have := mul_nonneg (ab k) t0; linarith
  · refine (toQ (h := 3 / 2 * n * τ / N) b1.x fun k => ?_).mono (le_of_eq (by push_cast; ring)) (le_of_eq (by ring))
    have h' : (N : ℚ) ≤ 3 * τ := by exact_mod_cast h
    rw [le_div_iff₀ Nq]; have := b2' k; have := mul_le_mul_of_nonneg_left h' (ab k); linarith
  · refine (toQ (h := n) b1.x fun k => ?_).mono (le_of_eq (by push_cast; ring)) le_rfl
    have h1 := b1.y k; have h2 : |Ys N τ G k| ≤ n := by linarith
    exact_mod_cast h2

set_option maxHeartbeats 1000000 in
theorem nondiag (n : ℕ) (hn : 50 ≤ n) (En : Multiset Vec) (hE : ∀ z ∈ En, Cl z ∧ z.1 + z.2 ≤ 2 * n) (hE2 : ∀ z ∈ En, Even z.1 ∧ Even z.2)
    (long : ∀ z, LongC n z → 16 ≤ En.count z) (steep : 100 * n ^ 2 ≤ En.count (steepC n))
    : ∃ w : ℤ, |w| ≤ 4 * n - 4 ∧ ∀ T : Vec, |T.1 + T.2| ≤ 4 * n + 2 → |T.1 - T.2| ≤ 4 * n + 2 → 4 ∣ (En.map fun z => z.1 + z.2).sum + (T.1 + T.2) → 2 ∣ T.2 →
    ∃ V : List Vec, (V : Multiset Vec).map cls = En ∧ V.sum = -T ∧ Wsum V = w ∧
      (∀ N τ : ℕ, 0 < N → 3 * τ < N → GcQ N τ V (4 * n) (4 * n * τ / N)) ∧
      (∀ N τ : ℕ, 0 < N → N ≤ 3 * τ → (τ : ℤ) * (steepC n).1 < (steepC n).2 * N → GcQ N τ V (12.49 * n) (7.25 * n * τ / N)) ∧
      (∀ N τ : ℕ, 0 < N → GcQ N τ V (12.49 * n + 22.64 * (n + 1)) (16.15 * n)) ∧
      (∀ v, 0 < cC v → cC v < cA v → cls v ≠ steepC n → En.count (cls v) / 8 ≤ V.count v + 1) ∧
      (∀ v, cC v = 0 → 0 < cA v → 2 * (En.count (cls v) / 8) ≤ V.count v) ∧
      (∀ v, cls v = steepC n → 12 * n ^ 2 < V.count v) := by
  classical
  obtain ⟨Q0, R, hQR, hQ0⟩ := div8 En
  have hRm : ∀ z ∈ R, z ∈ En := fun z h => by rw [hQR]; exact Multiset.mem_add.mpr (.inr h)
  -- the greedy part
  obtain ⟨R', pR, sR⟩ := exists_sorted (fun z : Vec => (z.2 : ℚ) / z.1) R.toList
  have hR' : ∀ z ∈ R', z ∈ En := fun z h => hRm z (by rw [← Multiset.mem_toList]; exact pR.mem_iff.mp h)
  have eR : (R' : Multiset Vec) = R := by rw [Multiset.coe_eq_coe.mpr pR, Multiset.coe_toList]
  obtain ⟨G, hG, hb⟩ := greedy n (by omega) R' (fun z h => ⟨(hE z (hR' z h)).1.1, (hE z (hR' z h)).1.2, (hE z (hR' z h)).2⟩)
    (sR.imp_of_mem fun {z w} hz hw h => by
      have a := (hE z (hR' z hz)).1; have b := (hE w (hR' w hw)).1
      have a' : (0 : ℚ) < z.1 := by exact_mod_cast a.1.trans_lt a.2
      have b' : (0 : ℚ) < w.1 := by exact_mod_cast b.1.trans_lt b.2
      rw [div_le_div_iff₀ a' b'] at h; exact_mod_cast h)
  -- the defect of closure
  obtain ⟨g1, _⟩ := hb 1 1 one_pos
  have gx := g1.x; have gy := fun k => abs_le.mp (g1.y k)
  refine ⟨Wsum G, by rw [Wsum_frames, abs_le]; have := gy 0; have := gy 1; have := gy 2; have := gy 3; constructor <;> omega, fun T T1 T2 P1 P2 => ?_⟩
  have G4 := sum_mod4 G (fun v hv => hE2 _ (hR' _ (by rw [← hG]; exact List.mem_map_of_mem hv)))
  rw [hG] at G4
  have eS : (En.map fun z => z.1 + z.2).sum = 8 * (Q0.map fun z => z.1 + z.2).sum + (R'.map fun z => z.1 + z.2).sum := by
    rw [hQR, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, ← eR, Multiset.map_coe, Multiset.sum_coe]; simp
  rw [eS] at P1
  have f1 := sum_fst G; have f2 := sum_snd G
  obtain ⟨p, hp⟩ : ∃ p, G.sum.1 + T.1 + (G.sum.2 + T.2) = 4 * p := by
    have : (4 : ℤ) ∣ G.sum.1 + T.1 + (G.sum.2 + T.2) := by have := G4.1; omega
    exact this
  obtain ⟨q, hq⟩ : ∃ q, G.sum.1 + T.1 - (G.sum.2 + T.2) = 4 * q := by
    have : (4 : ℤ) ∣ G.sum.1 + T.1 - (G.sum.2 + T.2) := by have := G4.2; omega
    exact this
  rw [abs_le] at T1 T2
  have x02 := gx 0 2; have x20 := gx 2 0; have x13 := gx 1 3; have x31 := gx 3 1
  have y0 := gy 0; have y1 := gy 1; have y2 := gy 2; have y3 := gy 3
  have p3 : |-p| ≤ 3 * n := by rw [abs_le]; constructor <;> omega
  have q3 : |-q| ≤ 3 * n := by rw [abs_le]; constructor <;> omega
  obtain ⟨S1, L1, s1, s2, l1, e1⟩ := moves n hn true (-p) p3
  obtain ⟨S2, L2, t1, t2, l2, e2⟩ := moves n hn false (-q) q3
  obtain ⟨c1, c2, c3, c4, c5⟩ := steepC_cl n hn
  set st := steepC n with hst
  have hS : ∀ x ∈ S1 ++ S2, x.1 = st ∧ Mv x.1 x.2.1 x.2.2 := fun x hx => (List.mem_append.mp hx).elim (s2 x) (t2 x)
  have hLm : ∀ x ∈ L1 ++ L2, LongC n x.1 ∧ Mv x.1 x.2.1 x.2.2 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases l1 with rfl | ⟨z, s, d, rfl, h1, h2, _⟩
      · simp at hx
      · rw [List.mem_singleton] at hx; subst hx; exact ⟨h2, h1⟩
    · rcases l2 with rfl | ⟨z, s, d, rfl, h1, h2, _⟩
      · simp at hx
      · rw [List.mem_singleton] at hx; subst hx; exact ⟨h2, h1⟩
  have lenL : (L1 ++ L2).length ≤ 2 := by
    rcases l1 with rfl | ⟨_, _, _, rfl, _⟩ <;> rcases l2 with rfl | ⟨_, _, _, rfl, _⟩ <;> simp
  have lenS : (S1 ++ S2).length ≤ 8 := by rw [List.length_append]; omega
  have longst : ∀ z, LongC n z → z ≠ st := by
    rintro z ⟨h, k1, k2, _, rfl⟩ e; rw [← e] at c2; simp only at c2; omega
  set MS := (S1 ++ S2).map Prod.fst with hMS
  set ML := (L1 ++ L2).map Prod.fst with hML
  have cMS : ∀ z, z ≠ st → MS.count z = 0 := fun z hz => List.count_eq_zero.mpr fun h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact hz (hS x hx).1
  have lMS : MS.length ≤ 8 := by rw [hMS, List.length_map]; exact lenS
  have lML : ML.length ≤ 2 := by rw [hML, List.length_map]; exact lenL
  have cML : ∀ z, ML.count z = 0 ∨ LongC n z := fun z => by
    by_cases h : z ∈ ML
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact .inr (hLm x hx).1
    · exact .inl (List.count_eq_zero.mpr h)
  have sq : 50 * n ≤ n ^ 2 := by nlinarith
  have Qst : 10 ≤ Q0.count st := by rw [hQ0]; omega
  have le : ((MS ++ ML : List Vec) : Multiset Vec) ≤ Q0 := by
    rw [Multiset.le_iff_count]; intro z
    rw [Multiset.coe_count, List.count_append]
    have a1 := (List.count_le_length (a := z) (l := MS)); have a2 := (List.count_le_length (a := z) (l := ML))
    by_cases hz : z = st
    · subst hz; omega
    · rw [cMS z hz]
      rcases cML z with h | h
      · omega
      · have := long z h; rw [hQ0]; omega
  obtain ⟨Q, hQ⟩ := Multiset.le_iff_exists_add.mp le
  have cQ : ∀ z, Q0.count z = MS.count z + ML.count z + Q.count z := fun z => by
    rw [hQ, Multiset.count_add, Multiset.coe_count, List.count_append]
  have hQcl : ∀ z ∈ Q.toList, Cl z := fun z hz => by
    rw [Multiset.mem_toList] at hz
    have : z ∈ En := by
      rw [hQR]; refine Multiset.mem_add.mpr (.inl ?_)
      rw [Multiset.mem_nsmul_of_ne_zero (by norm_num), hQ]; exact Multiset.mem_add.mpr (.inr hz)
    exact (hE z this).1
  obtain ⟨o1, o2, o3, o4⟩ := orbs_facts Q.toList hQcl
  obtain ⟨m2, m3, m4⟩ := mods_facts (S1 ++ S2) (fun x hx => (hS x hx).2)
  obtain ⟨k2, k3, k4⟩ := mods_facts (L1 ++ L2) (fun x hx => (hLm x hx).2)
  have cO : ∀ v w, w ≤ (orb (cls v)).count v → w * Q.count (cls v) ≤ (Q.toList.flatMap orb).count v := fun v w hw => by
    have := orbs_count Q.toList v w hw
    rwa [← Multiset.coe_count, Multiset.coe_toList] at this
  have cN : ∀ N τ : ℕ, 0 < N → 3 * τ < N → (τ : ℤ) * st.1 < st.2 * N := fun N τ hN h => by
    have h' : (3 * τ + 1 : ℤ) ≤ N := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' (show (0 : ℤ) ≤ st.2 by omega)
    have := mul_le_mul_of_nonneg_left (show st.1 ≤ 3 * st.2 by omega) (Int.natCast_nonneg τ)
    linarith
  have bSl : ∀ N τ : ℕ, (τ : ℤ) * st.1 < st.2 * N → GcQ N τ (mods (S1 ++ S2)) 0 0 := fun N τ hτ => by
    have := mods_Bd (S1 ++ S2) N τ 8 0 0 le_rfl le_rfl lenS (fun x hx => by
      have := modo_Bd (hS x hx).2 N τ
      rw [(hS x hx).1] at this ⊢
      rwa [ite_eq_right (by linarith), ite_eq_right (by linarith)] at this)
    simpa using GcBd.toQ0 (by simpa using this)
  have zeroL : ∀ {N τ : ℕ} {x : Vec × Vec × Vec}, x ∈ L1 ++ L2 → ¬ x.1.2 * N ≤ τ * x.1.1 → GcQ N τ (modo x.1 x.2.1 x.2.2) 0 0 := fun {N τ x} hx hi => by
    have m := modo_Bd (hLm x hx).2 N τ
    rw [ite_eq_right hi, ite_eq_right hi] at m; exact m.toQ0
  have oQ : ∀ N τ, GcQ N τ (Q.toList.flatMap orb) 0 0 := fun N τ => (o1 N τ).toQ0
  have nq : (50 : ℚ) ≤ n := by exact_mod_cast hn
  refine ⟨G ++ Q.toList.flatMap orb ++ mods (S1 ++ S2) ++ mods (L1 ++ L2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.map_add, Multiset.map_add, Multiset.map_add, o4, m4, k4, Multiset.map_coe, hG, eR,
      Multiset.coe_toList, hQR, hQ, ← Multiset.coe_add]
    simp only [smul_add]; abel
  · rw [List.sum_append, List.sum_append, List.sum_append, o2, m2, k2, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have : G.sum + 0 + ((S1.map fun x => x.2.2 - x.2.1).sum + (S2.map fun x => x.2.2 - x.2.1).sum) + ((L1.map fun x => x.2.2 - x.2.1).sum + (L2.map fun x => x.2.2 - x.2.1).sum)
        = G.sum + (((S1.map fun x => x.2.2 - x.2.1).sum + (L1.map fun x => x.2.2 - x.2.1).sum) + ((S2.map fun x => x.2.2 - x.2.1).sum + (L2.map fun x => x.2.2 - x.2.1).sum)) := by abel
    rw [this, e1, e2]
    ext <;> simp [dirV] <;> linarith
  · rw [Wsum_append, Wsum_append, Wsum_append, o3, m3, k3]; ring
  · -- slopes below 1/3: no exchanged vector
    intro N τ hN hτ
    obtain ⟨b1, b2⟩ := hb N τ hN
    have bL := mods_Q (L1 ++ L2) N τ 2 0 0 le_rfl le_rfl lenL (fun x hx => zeroL hx (by
      obtain ⟨h, w1, w2, w3, w4⟩ := (hLm x hx).1
      have h' : (3 * τ + 1 : ℤ) ≤ N := by exact_mod_cast hτ
      have c0 : 0 < x.1.2 := by rw [w4]; simp only; omega
      have c1 : x.1.1 ≤ 3 * x.1.2 := by rw [w4]; simp only; omega
      have := mul_le_mul_of_nonneg_left h' c0.le
      have := mul_le_mul_of_nonneg_left c1 (Int.natCast_nonneg τ)
      linarith))
    exact ((((greedy_Q hN b1 b2).1.append (oQ N τ)).append (bSl N τ (cN N τ hN hτ))).append bL).mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  · -- slopes below the steep class: at most two long exchanges
    intro N τ hN hτ1 hτ
    have Nq : (0 : ℚ) < N := by exact_mod_cast hN
    obtain ⟨b1, b2⟩ := hb N τ hN
    have bL := mods_Q (L1 ++ L2) N τ 2 (4.245 * n) (2.1225 * n * τ / N) (by positivity) (by positivity) lenL (fun x hx => by
      by_cases hi : x.1.2 * N ≤ τ * x.1.1
      · obtain ⟨h, w1, w2, w3, w4⟩ := (hLm x hx).1
        have a1 : 2 * x.1.1 ≤ 3 * n := by rw [w4]; simp only; omega
        have a2 : x.1.1 + x.1.2 = 2 * n := by rw [w4]; simp only; ring
        have a1' : (2 * x.1.1 : ℚ) ≤ 3 * n := by exact_mod_cast a1
        have c0 : (0 : ℚ) ≤ x.1.2 := by exact_mod_cast (hLm x hx).2.cl.1
        refine (modo_Q (hLm x hx).2 hi).mono (by linarith) ?_
        have hi' : (x.1.2 * N : ℚ) ≤ τ * x.1.1 := by exact_mod_cast hi
        have t' : (N : ℚ) ≤ 3 * τ := by exact_mod_cast hτ1
        have a2q : (x.1.1 : ℚ) + x.1.2 = 2 * n := by exact_mod_cast a2
        have a2' : (x.1.1 : ℚ) = 2 * n - x.1.2 := by linarith
        rw [le_div_iff₀ Nq]
        rw [a2'] at hi'
        have := mul_le_mul_of_nonneg_left t' c0
        linarith
      · exact (zeroL hx hi).mono (by positivity) (by positivity))
    refine ((((greedy_Q hN b1 b2).2.1 hτ1).append (oQ N τ)).append (bSl N τ hτ)).append bL |>.mono (by push_cast; linarith) ?_
    have : (0 : ℚ) ≤ n * τ / N := by positivity
    have e : (3 * n * τ / N + 0 + 0 + (2 : ℕ) * (2.1225 * n * τ / N) : ℚ) = 7.245 * (n * τ / N) := by push_cast; ring
    have e' : (7.25 * n * τ / N : ℚ) = 7.25 * (n * τ / N) := by ring
    rw [e, e']; linarith
  · intro N τ hN
    obtain ⟨b1, b2⟩ := hb N τ hN
    have bS := mods_Q (S1 ++ S2) N τ 8 (2.83 * (n + 1)) (1.415 * n) (by positivity) (by positivity) lenS (fun x hx => by
      have hx1 := (hS x hx).1
      by_cases hi : x.1.2 * N ≤ τ * x.1.1
      · refine (modo_Q (hS x hx).2 hi).mono ?_ ?_ <;> rw [hx1]
        · have : (st.1 : ℚ) ≤ n + 1 := by exact_mod_cast c4
          linarith
        · have : st.2 ≤ n := by linarith
          have : (st.2 : ℚ) ≤ n := by exact_mod_cast this
          linarith
      · have m := modo_Bd (hS x hx).2 N τ
        rw [ite_eq_right hi, ite_eq_right hi] at m; exact m.toQ0.mono (by positivity) (by positivity))
    have bL := mods_Q (L1 ++ L2) N τ 2 (4.245 * n) (1.415 * n) (by positivity) (by positivity) lenL (fun x hx => by
      by_cases hi : x.1.2 * N ≤ τ * x.1.1
      · obtain ⟨h, w1, w2, w3, w4⟩ := (hLm x hx).1
        have a1 : 2 * x.1.1 ≤ 3 * n := by rw [w4]; simp only; omega
        have a2 : x.1.2 ≤ n := by rw [w4]; simp only; omega
        have a1' : (2 * x.1.1 : ℚ) ≤ 3 * n := by exact_mod_cast a1
        have a2' : (x.1.2 : ℚ) ≤ n := by exact_mod_cast a2
        exact (modo_Q (hLm x hx).2 hi).mono (by linarith) (by linarith)
      · exact (zeroL hx hi).mono (by positivity) (by positivity))
    exact ((((greedy_Q hN b1 b2).2.2.append (oQ N τ)).append bS).append bL).mono (by push_cast; linarith) (by push_cast; linarith)
  · intro v h0 hv hne
    have c := cO v 1 (count_orb hv).1
    have a1 := count_long n L1 _ l1 v hv
    have a2 := count_long n L2 _ l2 v hv
    have a3 := cQ (cls v)
    rw [cMS _ hne, hML, List.map_append, List.count_append] at a3
    rw [← hQ0, List.count_append, List.count_append, List.count_append, mods_append L1 L2, List.count_append]
    have : ¬ (v.2 * (dirV true).2 < 0 ∧ v.2 * (dirV false).2 < 0) := by simp only [dirV]; simp; omega
    split_ifs at a1 a2 <;> omega
  · intro v h0 hv
    have c := cO v 2 ((count_orb (by omega)).2 h0)
    have hne : cls v ≠ st := by
      intro e; have := congrArg Prod.snd e; simp only [cls, h0] at this; omega
    have a3 := cQ (cls v)
    rw [cMS _ hne] at a3
    have : ML.count (cls v) = 0 := (cML _).resolve_right (by
      rintro ⟨h, w1, w2, w3, w4⟩; have := congrArg Prod.snd w4; simp only [cls, h0] at this; omega)
    rw [← hQ0, List.count_append, List.count_append, List.count_append]; omega
  · intro v e
    have hv : cC v < cA v := by have := c1.2; rw [← e] at this; exact this
    have c := cO v 1 (count_orb hv).1
    have a1 := (List.count_le_length (a := st) (l := MS)); have a2 := (List.count_le_length (a := st) (l := ML))
    have a3 := cQ st
    rw [e] at c
    rw [hQ0] at a3
    rw [List.count_append, List.count_append, List.count_append]; omega

end Fences
