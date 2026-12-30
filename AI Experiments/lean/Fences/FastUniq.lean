import Fences.FastKey

/-!
# No free polyomino is accepted twice

`accepted_spec`: the visited and accepted polyominoes are `n`-ominoes, and no two of them are congruent.
-/

namespace Fences.Fast
open Finset

/-- invariant of the enumeration -/
structure Gd (un : List Cell) (B : ℕ) (cur : List Cell) : Prop where
  sane : Sane (un, B)
  nd : cur.Nodup
  dis : ∀ c ∈ un, c ∉ cur
  cbit : ∀ c ∈ cur, B.testBit (bitOf c) = true
  aft : (∀ c ∈ un, after c = true) ∧ ∀ c ∈ cur, after c = true
  bu : ∀ c ∈ un, |c.1| ≤ cur.length
  bc : ∀ c ∈ cur, |c.1| ≤ cur.length
  adj : ∀ c ∈ un, cur = [] ∧ c = (0, 0) ∨ ∃ p ∈ cur, Adj4 p c
  conn : cur = [] ∨ (Connected Adj4 cur.toFinset ∧ (0, 0) ∈ cur)

theorem push1_aft {c d : Cell} {s : List Cell × ℕ} (h : d ∈ (push1 c s).1) : d ∈ s.1 ∨ (d = c ∧ after c = true) := by
  unfold push1 at h
  split_ifs at h with hc
  · rcases List.mem_cons.mp h with h | h
    · simp only [Bool.and_eq_true] at hc; exact .inr ⟨h, hc.1⟩
    · exact .inl h
  · exact .inl h

theorem pushN_mem {c d : Cell} {s : List Cell × ℕ} (h : d ∈ (pushN c s).1) : d ∈ s.1 ∨ (Adj4 c d ∧ after d = true) := by
  have a1 : Adj4 c (c.1, c.2 - 1) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  have a2 : Adj4 c (c.1, c.2 + 1) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  have a3 : Adj4 c (c.1 - 1, c.2) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  have a4 : Adj4 c (c.1 + 1, c.2) := adj4_iff.mpr (by obtain ⟨x, y⟩ := c; simp)
  unfold pushN at h
  rcases push1_aft h with h | ⟨rfl, h'⟩
  · rcases push1_aft h with h | ⟨rfl, h'⟩
    · rcases push1_aft h with h | ⟨rfl, h'⟩
      · rcases push1_aft h with h | ⟨rfl, h'⟩
        · exact .inl h
        · exact .inr ⟨a1, h'⟩
      · exact .inr ⟨a2, h'⟩
    · exact .inr ⟨a3, h'⟩
  · exact .inr ⟨a4, h'⟩

theorem adj4_fst {c d : Cell} (h : Adj4 c d) : |d.1| ≤ |c.1| + 1 := by
  unfold Adj4 at h
  have h1 : |c.1 - d.1| ≤ 1 := by have := abs_nonneg (c.2 - d.2); omega
  rw [abs_le] at h1
  rcases abs_cases d.1 with h | h <;> rcases abs_cases c.1 with h' | h' <;> omega

theorem Gd.step {c : Cell} {rest : List Cell} {B : ℕ} {cur : List Cell} (h : Gd (c :: rest) B cur) (hl : cur.length ≤ 30) :
    Gd (pushN c (rest, B)).1 (pushN c (rest, B)).2 (c :: cur) := by
  have hnd := List.nodup_cons.mp h.sane.nd
  have hb := h.bu c (by simp); rw [abs_le] at hb
  have hsr : Sane (rest, B) := ⟨hnd.2, fun d hd => h.sane.bit d (by simp only; simp only at hd; simp [hd]), fun d hd => h.sane.rg d (by simp only; simp only at hd; simp [hd])⟩
  have hp := pushN_spec (c := c) (by omega) (by omega) hsr
  have hcB : B.testBit (bitOf c) = true := h.sane.bit c (by simp)
  have hcc : c ∉ cur := h.dis c (by simp)
  refine ⟨hp.sane, List.nodup_cons.mpr ⟨hcc, h.nd⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, .inr ?_⟩
  · intro d hd hd'
    rcases hp.old d hd with h1 | h1
    · rcases List.mem_cons.mp hd' with rfl | hd'
      · exact hnd.1 h1
      · exact h.dis d (by simp only at h1; simp [h1]) hd'
    · simp only at h1
      rcases List.mem_cons.mp hd' with rfl | hd'
      · rw [hcB] at h1; exact absurd h1 (by simp)
      · rw [h.cbit d hd'] at h1; exact absurd h1 (by simp)
  · intro d hd; rcases List.mem_cons.mp hd with rfl | hd; exacts [hp.mono _ hcB, hp.mono _ (h.cbit d hd)]
  · intro d hd; rcases pushN_mem hd with h1 | h1
    · exact h.aft.1 d (by simp only at h1; simp [h1])
    · exact h1.2
  · intro d hd; rcases List.mem_cons.mp hd with rfl | hd; exacts [h.aft.1 d (by simp), h.aft.2 d hd]
  · intro d hd
    have hc := h.bu c (by simp)
    rw [List.length_cons]; push_cast
    rcases pushN_mem hd with h1 | h1
    · have := h.bu d (by simp only at h1; simp [h1]); omega
    · have := adj4_fst h1.1; omega
  · intro d hd
    rw [List.length_cons]; push_cast
    rcases List.mem_cons.mp hd with rfl | hd
    · have := h.bu d (by simp); omega
    · have := h.bc d hd; omega
  · intro d hd; right
    rcases pushN_mem hd with h1 | h1
    · rcases h.adj d (by simp only at h1; simp [h1]) with ⟨h2, h3⟩ | ⟨p, hp, h2⟩
      · -- only the start has one untried cell
        rcases h.adj c (by simp) with ⟨_, h4⟩ | ⟨p, hp, _⟩
        · exact absurd (h3.trans h4.symm ▸ h1) hnd.1
        · rw [h2] at hp; simp at hp
      · exact ⟨p, by simp [hp], h2⟩
    · exact ⟨c, by simp, h1.1⟩
  · rcases h.adj c (by simp) with ⟨h2, h3⟩ | ⟨p, hp, h2⟩
    · subst h2 h3
      refine ⟨⟨by simp, fun p hp q hq => ?_⟩, by simp⟩
      simp at hp hq; rw [hp, hq]
    · rcases h.conn with h3 | h3
      · rw [h3] at hp; simp at hp
      · rw [List.toFinset_cons]
        exact ⟨h3.1.insert_cell (List.mem_toFinset.mpr hp) h2, by simp [h3.2]⟩

theorem Gd.tail {c : Cell} {rest : List Cell} {B : ℕ} {cur : List Cell} (h : Gd (c :: rest) B cur) : Gd rest B cur :=
  ⟨⟨(List.nodup_cons.mp h.sane.nd).2, fun d hd => h.sane.bit d (by simp only; simp only at hd; simp [hd]), fun d hd => h.sane.rg d (by simp only; simp only at hd; simp [hd])⟩,
    h.nd, fun d hd => h.dis d (by simp [hd]), h.cbit, ⟨fun d hd => h.aft.1 d (by simp [hd]), h.aft.2⟩, fun d hd => h.bu d (by simp [hd]), h.bc, fun d hd => h.adj d (by simp [hd]), h.conn⟩

/-- what holds for every generated list -/
structure Out (un : List Cell) (B : ℕ) (cur : List Cell) (k : ℕ) (L : List Cell) : Prop where
  len : L.length = cur.length + k
  nd : L.Nodup
  aft : ∀ c ∈ L, after c = true
  bd : ∀ c ∈ L, |c.1| ≤ L.length
  conn : L = [] ∨ (Connected Adj4 L.toFinset ∧ (0, 0) ∈ L)
  sup : ∀ c ∈ cur, c ∈ L
  new : ∀ c ∈ L, c ∈ cur ∨ c ∈ un ∨ B.testBit (bitOf c) = false

theorem genL_out : ∀ (k : ℕ) (un : List Cell) (B : ℕ) (cur : List Cell), Gd un B cur → cur.length + k ≤ 31 →
    (∀ L ∈ genL k un B cur, Out un B cur k L) ∧ (genL k un B cur).Pairwise fun L L' => L.toFinset ≠ L'.toFinset := by
  intro k; induction k with
  | zero =>
      intro un B cur h _
      refine ⟨fun L hL => ?_, by simp [genL]⟩
      simp only [genL, List.mem_singleton] at hL; subst hL
      exact ⟨rfl, h.nd, h.aft.2, h.bc, h.conn, fun _ h => h, fun _ h => .inl h⟩
  | succ k ih =>
      intro un B cur h hl
      show (∀ L ∈ genL.goL k (genL k) B cur un, _) ∧ (genL.goL k (genL k) B cur un).Pairwise _
      induction un with
      | nil => exact ⟨by simp [genL.goL], by simp [genL.goL]⟩
      | cons c rest ihr =>
          obtain ⟨r1, r2⟩ := ihr h.tail
          have hs := h.step (by omega)
          obtain ⟨s1, s2⟩ := ih _ _ _ hs (by rw [List.length_cons]; omega)
          have hnd := List.nodup_cons.mp h.sane.nd
          have hcc : c ∉ cur := h.dis c (by simp)
          have hcB : B.testBit (bitOf c) = true := h.sane.bit c (by simp)
          have hb := h.bu c (by simp); rw [abs_le] at hb
          have hsr : Sane (rest, B) := h.tail.sane
          have hp := pushN_spec (c := c) (by omega) (by omega) hsr
          have e : (match k with | 0 => genL k [] 0 (c :: cur) | _ + 1 => let s := pushN c (rest, B); genL k s.1 s.2 (c :: cur)) =
              genL k (pushN c (rest, B)).1 (pushN c (rest, B)).2 (c :: cur) := by cases k <;> rfl
          have e2 : genL.goL k (genL k) B cur (c :: rest) = genL k (pushN c (rest, B)).1 (pushN c (rest, B)).2 (c :: cur) ++ genL.goL k (genL k) B cur rest := by
            rw [← e]; cases k <;> rfl
          rw [e2]
          constructor
          · intro L hL
            rcases List.mem_append.mp hL with hL | hL
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := s1 L hL
              refine ⟨by rw [a1, List.length_cons]; ring, a2, a3, a4, a5, fun d hd => a6 d (by simp [hd]), fun d hd => ?_⟩
              rcases a7 d hd with h1 | h1 | h1
              · rcases List.mem_cons.mp h1 with rfl | h1
                · exact .inr (.inl (by simp))
                · exact .inl h1
              · rcases hp.old d h1 with h2 | h2
                · exact .inr (.inl (by simp only at h2; simp [h2]))
                · exact .inr (.inr h2)
              · right; right
                by_contra hc; rw [Bool.not_eq_false] at hc
                rw [hp.mono _ hc] at h1; exact absurd h1 (by simp)
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := r1 L hL
              refine ⟨a1, a2, a3, a4, a5, a6, fun d hd => ?_⟩
              rcases a7 d hd with h1 | h1 | h1
              exacts [.inl h1, .inr (.inl (by simp [h1])), .inr (.inr h1)]
          · refine List.pairwise_append.mpr ⟨s2, r2, fun L hL L' hL' e => ?_⟩
            have h1 : c ∈ L := (s1 L hL).sup c (by simp)
            have h2 : c ∉ L' := by
              intro hc
              rcases (r1 L' hL').new c hc with h | h | h
              · exact hcc h
              · exact hnd.1 h
              · rw [hcB] at h; exact absurd h (by simp)
            rw [← List.mem_toFinset, e, List.mem_toFinset] at h1; exact h2 h1

theorem genS_flat : ∀ (j k : ℕ) (s : GSt), 0 < k → (genS j s).flatMap (fun s => genL k s.un s.B s.cur) = genL (j + k) s.un s.B s.cur := by
  intro j; induction j with
  | zero => intro k s _; simp [genS]
  | succ j ih =>
      intro k s hk
      have e : j + 1 + k = (j + k) + 1 := by ring
      rw [e]
      show (genS.go s.B s.cur s.un (genS j)).flatMap _ = genL.goL (j + k) (genL (j + k)) s.B s.cur s.un
      obtain ⟨m, hm⟩ : ∃ m, j + k = m + 1 := ⟨j + k - 1, by omega⟩
      generalize s.un = un
      induction un with
      | nil => rfl
      | cons c rest ihr =>
          unfold genS.go
          rw [List.flatMap_append, ihr, ih k _ hk]
          rw [hm]; rfl

theorem visited_out {n k0 : ℕ} (hk : k0 < n) (hn : n ≤ 31) : (∀ L ∈ visited k0 (n - k0), Out start.un start.B start.cur n L) ∧
    (visited k0 (n - k0)).Pairwise fun L L' => L.toFinset ≠ L'.toFinset := by
  have e : visited k0 (n - k0) = genL n start.un start.B start.cur := by
    unfold visited; rw [genS_flat k0 (n - k0) start (by omega), show k0 + (n - k0) = n by omega]
  rw [e]
  refine genL_out n _ _ _ ?_ (by simpa [start] using hn)
  refine ⟨⟨by simp [start], by decide, ?_⟩, by simp [start], by simp [start], by simp [start], ⟨?_, by simp [start]⟩, by simp [start], by simp [start], by simp [start], .inl rfl⟩
  · intro c hc; simp only [start, List.mem_singleton] at hc; subst hc; unfold Rg; decide
  · intro c hc; simp only [start, List.mem_singleton] at hc; subst hc; decide

/-- an accepted polyomino has the least key -/
theorem accept_le {n : ℤ} {L : List Cell} (h0 : (0, 0) ∈ L) (ha : ∀ c ∈ L, after c = true) (hb : Bnd L) (h : accept n L = true)
    (g : Bool × Bool × Bool) : lk (kk n L) (normN L) ≤ lk (kk n (L.map (symC g.1 g.2.1 g.2.2))) (normN (L.map (symC g.1 g.2.1 g.2.2))) := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2⟩ := stat_spec L 0 0 0 0 0
  have g1 : ∀ c ∈ L, -900 < c.1 ∧ c.1 < 900 ∧ -900 < c.2 ∧ c.2 < 900 := fun c hc => by have := hb c hc; rw [abs_lt, abs_lt] at this; omega
  have hy : ∀ c ∈ L, 0 ≤ c.2 := by
    intro c hc; have := ha c hc
    simp only [after, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega
  unfold accept at h
  simp only at h
  generalize stat L 0 0 0 0 0 = r at *
  have e1 : lo Prod.fst L = r.mx := lo_unique (fun c hc => by have := g1 c hc; omega) (by
    rcases a1 with h | h; exacts [⟨(0, 0), h0, h.symm⟩, h]) a3
  have e2 : hi Prod.fst L = r.Mx := hi_unique (fun c hc => by have := g1 c hc; omega) (by
    rcases b1 with h | h; exacts [⟨(0, 0), h0, h.symm⟩, h]) b3
  have e3 : hi Prod.snd L = r.My := hi_unique (fun c hc => by have := g1 c hc; omega) (by
    rcases c1 with h | h; exacts [⟨(0, 0), h0, h.symm⟩, h]) c3
  have e4 : lo Prod.snd L = 0 := lo_unique (fun c hc => by have := g1 c hc; omega) ⟨(0, 0), h0, rfl⟩ hy
  rw [zero_add] at d1 d2
  have hk : kk n L = (r.My, r.sx - n * r.mx, r.sy) := by unfold kk; rw [e1, e3, e4, d1, d2]; simp
  suffices hall : le4 (r.My, r.sx - n * r.mx, r.sy) (imgKey n (r.Mx - r.mx) r.My (r.sx - n * r.mx) r.sy g.1 g.2.1 g.2.2)
      (fun _ => normN L) (fun _ => normN (L.map (symC g.1 g.2.1 g.2.2))) = true by
    rw [le4_iff] at hall
    rw [kk_sym, hk, e1, e2, e3, e4, ← d1, ← d2]
    simpa using hall
  generalize r.sx - n * r.mx = SX at *
  generalize r.Mx - r.mx = W at *
  split_ifs at h with q1 q2 q3 q4
  · clear a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 g1 hy e1 e2 e3 e4 hk
    obtain ⟨a, b, c⟩ := g
    have hid : L.map (symC false false false) = L := (List.map_congr_left fun x _ => by simp [symC]).trans (List.map_id L)
    cases a <;> cases b <;> cases c <;>
      simp only [le4, imgKey, Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hid, Nat.ble_eq, true_and, lt_self_iff_false, false_or, le_refl, and_true, or_true] <;> omega
  · exact List.all_eq_true.mp h g (mem_allSym g)

theorem congr_same {n : ℕ} (hn31 : n ≤ 31) {L L' : List Cell} (hL : Out start.un start.B start.cur n L) (hL' : Out start.un start.B start.cur n L')
    (hn : 1 ≤ n) (ha : accept n L = true) (ha' : accept n L' = true) (hc : Congruent L.toFinset L'.toFinset) : L.toFinset = L'.toFinset := by
  have len : ∀ {L}, Out start.un start.B start.cur n L → L.length = n := fun h => by have := h.len; simpa [start] using this
  have ne : ∀ {L}, Out start.un start.B start.cur n L → L ≠ [] := fun h e => by have := len h; rw [e] at this; simp at this; omega
  have cn : ∀ {L}, Out start.un start.B start.cur n L → Connected Adj4 L.toFinset ∧ (0, 0) ∈ L := fun h => h.conn.resolve_left (ne h)
  -- differences of coordinates
  have df : ∀ {L}, Out start.un start.B start.cur n L → ∀ c ∈ L, ∀ e ∈ L, c.1 - e.1 ≤ (n : ℤ) - 1 ∧ c.2 - e.2 ≤ (n : ℤ) - 1 := by
    intro L h c hc e he
    have hP : IsPolyomino n L.toFinset := ⟨by rw [List.toFinset_card_of_nodup h.nd, len h], (cn h).1⟩
    obtain ⟨q, hq, a, b, d, t, hcong⟩ := reps_complete n hn (by omega) _ hP
    have hbox := reps_small n hn (by omega) q hq
    rw [← List.mem_toFinset, hcong, mem_image] at hc he
    obtain ⟨c', hc', rfl⟩ := hc; obtain ⟨e', he', rfl⟩ := he
    have h1 := hbox c' (List.mem_toFinset.mp hc'); have h2 := hbox e' (List.mem_toFinset.mp he')
    cases a <;> cases b <;> cases d <;> simp [sym] <;> omega
  have bd : ∀ {L}, Out start.un start.B start.cur n L → ∀ c ∈ L, |c.1| ≤ 60 ∧ |c.2| ≤ 60 := by
    intro L h c hc
    have h1 := df h c hc _ (cn h).2; have h2 := df h _ (cn h).2 c hc
    simp only at h1 h2; rw [abs_le, abs_le]; omega
  have bS : ∀ {L}, Out start.un start.B start.cur n L → ∀ a b c, Bnd (L.map (symC a b c)) := by
    intro L h a b c x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := bd h e he; rw [abs_le, abs_le] at this
    rw [abs_lt, abs_lt]
    cases a <;> cases b <;> cases c <;> simp [symC] <;> omega
  have bN : ∀ {L}, Out start.un start.B start.cur n L → Bnd L := fun h c hc => by have := bd h c hc; omega
  -- the keys agree
  have key : ∀ {L L'}, Out start.un start.B start.cur n L → Out start.un start.B start.cur n L' → accept n L = true → Congruent L.toFinset L'.toFinset →
      lk (kk n L) (normN L) ≤ lk (kk n L') (normN L') := by
    intro L L' h h' hac ⟨a, b, c, t, e⟩
    have hinj : Function.Injective fun x => sym a b c x + t := by
      obtain ⟨b', c', e⟩ := sym_inv a b c
      intro x y h; have := add_right_cancel h; rw [← e x, this, e]
    have hp : L'.Perm ((L.map (symC a b c)).map (· + t)) := by
      rw [List.map_map]
      refine List.perm_of_nodup_nodup_toFinset_eq h'.nd (h.nd.map hinj) ?_
      rw [e]; ext x; simp only [mem_image, List.mem_toFinset, List.mem_map]; rfl
    obtain ⟨k1, k2⟩ := key_translate (n := n) t hp (by simpa using ne h) (by simp [len h]) (bS h a b c) (bN h')
    rw [k1, k2]
    exact accept_le (cn h).2 h.aft (bN h) hac (a, b, c)
  have heq := le_antisymm (key hL hL' ha hc) (key hL' hL ha' hc.symm)
  have hcode : normN L = normN L' := by
    simp only [lk, toLex_inj, Prod.mk.injEq] at heq; exact heq.2.2.2
  -- both are translates of the same set
  have dn : ∀ {L}, Out start.un start.B start.cur n L → ∃ t : Cell, ∀ c, c ∈ decodeN n (normN L) ↔ ∃ e ∈ L, c = e + t := by
    intro L h
    obtain ⟨t, h1, _⟩ := decode_norm (M := L) (ne h) (w := (n : ℤ) - 1) (by omega) (fun c hc => by have := bd h c hc; rw [abs_le, abs_le] at this; omega) (df h)
    rw [len h] at h1; exact ⟨t, h1⟩
  obtain ⟨t, h1⟩ := dn hL; obtain ⟨t', h2⟩ := dn hL'
  rw [← hcode] at h2
  have mv : ∀ {L L' : List Cell} {t t' : Cell} {K : List Cell}, (∀ c, c ∈ K ↔ ∃ e ∈ L, c = e + t) → (∀ c, c ∈ K ↔ ∃ e ∈ L', c = e + t') → ∀ c ∈ L, c + (t - t') ∈ L' := by
    intro L L' t t' K h1 h2 c hc
    obtain ⟨e, he, h⟩ := (h2 (c + t)).mp ((h1 _).mpr ⟨c, hc, rfl⟩)
    rw [show c + (t - t') = e by rw [← add_sub_assoc, h]; abel]; exact he
  have z1 := hL'.aft _ (mv h1 h2 _ (cn hL).2)
  have z2 := hL.aft _ (mv h2 h1 _ (cn hL').2)
  simp only [after, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z1 z2
  have ht : t - t' = 0 := by ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] <;> omega
  have ht' : t' - t = 0 := by rw [← neg_sub, ht, neg_zero]
  ext c; rw [List.mem_toFinset, List.mem_toFinset]
  exact ⟨fun h => by have := mv h1 h2 c h; rwa [ht, add_zero] at this, fun h => by have := mv h2 h1 c h; rwa [ht', add_zero] at this⟩

theorem accepted_spec {n k0 : ℕ} (hn : 1 ≤ n) (hk : k0 < n) (hn31 : n ≤ 31) :
    (∀ L ∈ (visited k0 (n - k0)).filter (accept n), L.Nodup ∧ IsPolyomino n L.toFinset) ∧
    ((visited k0 (n - k0)).filter (accept n)).Pairwise fun L L' => ¬ Congruent L.toFinset L'.toFinset := by
  obtain ⟨h1, h2⟩ := visited_out hk hn31
  have len : ∀ {L}, Out start.un start.B start.cur n L → L.length = n := fun h => by have := h.len; simpa [start] using this
  constructor
  · intro L hL
    have h := h1 L (List.mem_filter.mp hL).1
    refine ⟨h.nd, by rw [List.toFinset_card_of_nodup h.nd, len h], (h.conn.resolve_left ?_).1⟩
    intro e; have := len h; rw [e] at this; simp at this; omega
  · refine List.Pairwise.imp_of_mem ?_ (h2.filter _)
    intro L L' hL hL' hne hc
    rw [List.mem_filter] at hL hL'
    exact hne (congr_same hn31 (h1 L hL.1) (h1 L' hL'.1) hn hL.2 hL'.2 hc)

end Fences.Fast
