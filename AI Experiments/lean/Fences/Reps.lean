import Fences.Options

/-!
# Completeness of the list of free polyominoes

`reps_complete`: every `m`-omino (`1 ≤ m ≤ 32`) is congruent to one of the polyominoes in `repsN m`.
-/

namespace Fences
open Finset

/-! ### Congruence -/

theorem sym_add (a b c : Bool) (p q : Cell) : sym a b c (p + q) = sym a b c p + sym a b c q := by
  cases a <;> cases b <;> cases c <;> ext <;> simp [sym] <;> ring

theorem sym_comp (a b c a' b' c' : Bool) : ∃ a'' b'' c'', ∀ p, sym a b c (sym a' b' c' p) = sym a'' b'' c'' p := by
  cases a
  · exact ⟨a', xor b b', xor c c', fun p => by cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> simp [sym]⟩
  · exact ⟨!a', xor b c', xor c b', fun p => by cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> simp [sym]⟩

theorem sym_inv (a b c : Bool) : ∃ b' c', ∀ p, sym a b' c' (sym a b c p) = p := by
  cases a
  · exact ⟨b, c, fun p => by cases b <;> cases c <;> simp [sym]⟩
  · exact ⟨c, b, fun p => by cases b <;> cases c <;> simp [sym]⟩

theorem Congruent.trans {P Q S : Finset Cell} (h : Congruent P Q) (h' : Congruent Q S) : Congruent P S := by
  obtain ⟨a, b, c, t, rfl⟩ := h
  obtain ⟨a', b', c', t', rfl⟩ := h'
  obtain ⟨a'', b'', c'', e⟩ := sym_comp a' b' c' a b c
  refine ⟨a'', b'', c'', sym a' b' c' t + t', ?_⟩
  rw [Finset.image_image]; refine Finset.image_congr fun p _ => ?_
  simp only [Function.comp, sym_add, e]; abel

theorem Congruent.symm {P Q : Finset Cell} (h : Congruent P Q) : Congruent Q P := by
  obtain ⟨a, b, c, t, rfl⟩ := h
  obtain ⟨b', c', e⟩ := sym_inv a b c
  refine ⟨a, b', c', - sym a b' c' t, ?_⟩
  rw [Finset.image_image]
  have : ∀ p, ((fun p => sym a b' c' p + -sym a b' c' t) ∘ fun p => sym a b c p + t) p = p := by
    intro p; simp only [Function.comp, sym_add, e]; abel
  rw [Finset.image_congr (fun p _ => this p)]; simp

theorem sym_adj (a b c : Bool) (t p q : Cell) : Adj4 (sym a b c p + t) (sym a b c q + t) ↔ Adj4 p q := by
  obtain ⟨x, y⟩ := p; obtain ⟨z, w⟩ := q; obtain ⟨u, v⟩ := t
  rw [adj4_iff, adj4_iff]
  cases a <;> cases b <;> cases c <;> simp [sym] <;> omega

/-! ### Removing a cell -/

theorem Connected.insert_cell {Q : Finset Cell} (h : Connected Adj4 Q) {q x : Cell} (hq : q ∈ Q) (ha : Adj4 q x) :
    Connected Adj4 (insert x Q) := by
  have mono : ∀ {a b : Cell}, Relation.ReflTransGen (fun a b => a ∈ Q ∧ b ∈ Q ∧ Adj4 a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ insert x Q ∧ b ∈ insert x Q ∧ Adj4 a b) a b := fun h =>
    rtg_mono (fun a b h => ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2.1, h.2.2⟩) h
  have e1 : Relation.ReflTransGen (fun a b => a ∈ insert x Q ∧ b ∈ insert x Q ∧ Adj4 a b) q x :=
    .single ⟨mem_insert_of_mem hq, mem_insert_self _ _, ha⟩
  have e2 : Relation.ReflTransGen (fun a b => a ∈ insert x Q ∧ b ∈ insert x Q ∧ Adj4 a b) x q :=
    .single ⟨mem_insert_self _ _, mem_insert_of_mem hq, adj4_symm ha⟩
  refine ⟨⟨x, mem_insert_self _ _⟩, fun a ha' b hb => ?_⟩
  have hto : Relation.ReflTransGen (fun a b => a ∈ insert x Q ∧ b ∈ insert x Q ∧ Adj4 a b) a q := by
    rcases mem_insert.mp ha' with rfl | h'
    exacts [e2, mono (h.2 _ h' _ hq)]
  have hfr : Relation.ReflTransGen (fun a b => a ∈ insert x Q ∧ b ∈ insert x Q ∧ Adj4 a b) q b := by
    rcases mem_insert.mp hb with rfl | h'
    exacts [e1, mono (h.2 _ hq _ h')]
  exact hto.trans hfr

theorem exists_erase {P : Finset Cell} (h : Connected Adj4 P) (h2 : 2 ≤ P.card) :
    ∃ c ∈ P, Connected Adj4 (P.erase c) ∧ ∃ p ∈ P.erase c, Adj4 p c := by
  classical
  obtain ⟨c0, hc0⟩ := h.1
  let F := P.powerset.filter fun Q => c0 ∈ Q ∧ Connected Adj4 Q ∧ Q ≠ P
  have hF : F.Nonempty := by
    refine ⟨{c0}, mem_filter.mpr ⟨by simpa using hc0, by simp, ⟨by simp, ?_⟩, ?_⟩⟩
    · intro p hp q hq; rw [mem_singleton] at hp hq; rw [hp, hq]
    · intro e; rw [← e] at h2; simp at h2
  obtain ⟨Q, hQ, hmax⟩ := F.exists_max_image card hF
  obtain ⟨hQP, hc0Q, hQc, hne⟩ := mem_filter.mp hQ
  rw [mem_powerset] at hQP
  obtain ⟨y, hyP, hyQ⟩ : ∃ y ∈ P, y ∉ Q := by
    by_contra hcon; push Not at hcon; exact hne (Finset.Subset.antisymm hQP hcon)
  -- a step that leaves `Q`
  have : ∃ q ∈ Q, ∃ x ∈ P, x ∉ Q ∧ Adj4 q x := by
    by_contra hcon; push Not at hcon
    have := h.2 c0 hc0 y hyP
    have hin : ∀ z, Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ Adj4 a b) c0 z → z ∈ Q := by
      intro z hz; induction hz with
      | refl => exact hc0Q
      | tail _ hs ih => by_contra hb; exact hcon _ ih _ hs.2.1 hb hs.2.2
    exact hyQ (hin y this)
  obtain ⟨q, hq, x, hxP, hxQ, ha⟩ := this
  have hins : insert x Q = P := by
    by_contra hne'
    have := hmax (insert x Q) (mem_filter.mpr ⟨by rw [mem_powerset]; exact insert_subset hxP hQP, mem_insert_of_mem hc0Q,
      hQc.insert_cell hq ha, hne'⟩)
    rw [card_insert_of_notMem hxQ] at this; omega
  have he : P.erase x = Q := by rw [← hins, erase_insert hxQ]
  exact ⟨x, hxP, by rw [he]; exact hQc, q, by rw [he]; exact hq, ha⟩

/-! ### The normal form -/

def decB (a : ℕ) : Cell := (((a % 1024 / 32 : ℕ) : ℤ), ((a % 32 : ℕ) : ℤ))

theorem decode_foldl (l : List ℕ) (h : ∀ a ∈ l, a < 1024) (k : ℕ) :
    decodeN l.length (l.foldl (fun k a => k * 1024 + a) k) = l.reverse.map decB := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
      have ha : a < 1024 := h a (by simp)
      rw [List.foldl_append, List.length_append]
      simp only [List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil, zero_add, decodeN]
      generalize l.foldl (fun k a => k * 1024 + a) k = K at *
      rw [show (K * 1024 + a) / 1024 = K by omega, ih fun b hb => h b (by simp [hb])]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.singleton_append]
      congr 1
      unfold decB
      rw [show (K * 1024 + a) % 1024 = a % 1024 by omega, show (K * 1024 + a) % 32 = a % 32 by omega]

theorem insN_perm (a : ℕ) (l : List ℕ) : (insN a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
      unfold insN; split_ifs
      · exact .refl _
      · exact (ih.cons b).trans (.swap _ _ _)

theorem sort_perm (l : List ℕ) : (l.foldr insN []).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (insN_perm _ _).trans (ih.cons a)

theorem minZ_spec (l : List ℤ) (hne : l ≠ []) (hb : ∀ x ∈ l, x < 1000) : minZ l ∈ l ∧ ∀ x ∈ l, minZ l ≤ x := by
  have gen : ∀ (l : List ℤ) (k : ℤ), (l.foldl min k = k ∨ l.foldl min k ∈ l) ∧ l.foldl min k ≤ k ∧ ∀ x ∈ l, l.foldl min k ≤ x := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a l ih =>
        intro k
        obtain ⟨h1, h2, h3⟩ := ih (min k a)
        rw [List.foldl_cons]
        refine ⟨?_, h2.trans (min_le_left _ _), ?_⟩
        · rcases h1 with h1 | h1
          · rcases min_choice k a with h | h
            · left; rw [h1, h]
            · right; rw [h1, h]; simp
          · right; simp [h1]
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          exacts [h2.trans (min_le_right _ _), h3 x hx]
  obtain ⟨h1, _, h3⟩ := gen l 1000
  refine ⟨?_, h3⟩
  rcases h1 with h1 | h1
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
    have := h3 x hx; have := hb x hx; rw [h1] at *; omega
  · exact h1

/-- decoding the normal form gives a translated copy -/
theorem decode_norm {M : List Cell} (hne : M ≠ []) {w : ℤ} (hw : w ≤ 31) (hb : ∀ c ∈ M, c.1 < 1000 ∧ c.2 < 1000)
    (hs : ∀ c ∈ M, ∀ e ∈ M, c.1 - e.1 ≤ w ∧ c.2 - e.2 ≤ w) :
    ∃ t : Cell, (∀ c, c ∈ decodeN M.length (normN M) ↔ ∃ e ∈ M, c = e + t) ∧
      ∀ c ∈ decodeN M.length (normN M), 0 ≤ c.1 ∧ c.1 ≤ w ∧ 0 ≤ c.2 ∧ c.2 ≤ w := by
  obtain ⟨hx1, hx2⟩ := minZ_spec (M.map Prod.fst) (by simpa using hne) (by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hb c hc).1)
  obtain ⟨hy1, hy2⟩ := minZ_spec (M.map Prod.snd) (by simpa using hne) (by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hb c hc).2)
  set mx := minZ (M.map Prod.fst) with hmx
  set my := minZ (M.map Prod.snd) with hmy
  obtain ⟨cx, hcx, ex⟩ := List.mem_map.mp hx1
  obtain ⟨cy, hcy, ey⟩ := List.mem_map.mp hy1
  have bd : ∀ c ∈ M, 0 ≤ c.1 - mx ∧ c.1 - mx ≤ w ∧ 0 ≤ c.2 - my ∧ c.2 - my ≤ w := by
    intro c hc
    have h1 := hx2 _ (List.mem_map_of_mem (f := Prod.fst) hc)
    have h2 := hy2 _ (List.mem_map_of_mem (f := Prod.snd) hc)
    have h3 := (hs c hc cx hcx).1
    have h4 := (hs c hc cy hcy).2
    omega
  let codes := M.map fun c : Cell => ((c.1 - mx).toNat * 32 + (c.2 - my).toNat)
  have hperm := sort_perm codes
  have hlen : (codes.foldr insN []).length = M.length := by rw [hperm.length_eq]; simp [codes]
  have hdec : decodeN M.length (normN M) = (codes.foldr insN []).reverse.map decB := by
    rw [← hlen]
    refine decode_foldl _ ?_ 0
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp ha)
    have := bd c hc; omega
  have hmem : ∀ c, c ∈ decodeN M.length (normN M) ↔ ∃ e ∈ M, c = e + (-mx, -my) := by
    intro c
    rw [hdec, List.mem_map]
    have dec : ∀ e ∈ M, decB ((e.1 - mx).toNat * 32 + (e.2 - my).toNat) = e + (-mx, -my) := by
      intro e he
      have := bd e he
      unfold decB; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_reverse.mp ha))
      exact ⟨e, he, dec e he⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨_, List.mem_reverse.mpr (hperm.mem_iff.mpr (List.mem_map_of_mem he)), dec e he⟩
  refine ⟨(-mx, -my), hmem, ?_⟩
  intro c hc
  obtain ⟨e, he, rfl⟩ := (hmem c).mp hc
  have := bd e he
  simp only [Prod.fst_add, Prod.snd_add]; omega

theorem canon_mem (L : List Cell) : ∃ M ∈ syms L, canon L = normN M := by
  have gen : ∀ (l : List (List Cell)) (k : ℕ), l.foldl (fun k M => min k (normN M)) k = k ∨ ∃ M ∈ l, l.foldl (fun k M => min k (normN M)) k = normN M := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons M l ih =>
        intro k
        rw [List.foldl_cons]
        rcases ih (min k (normN M)) with h | ⟨N, hN, h⟩
        · rcases min_choice k (normN M) with h' | h'
          · left; rw [h, h']
          · right; exact ⟨M, by simp, by rw [h, h']⟩
        · right; exact ⟨N, by simp [hN], h⟩
  rcases gen (syms L) (normN L) with h | h
  · exact ⟨L, by simp [syms], h⟩
  · exact h

theorem syms_spec {L M : List Cell} (h : M ∈ syms L) : M.length = L.length ∧ ∃ a b c, ∀ x, x ∈ M ↔ ∃ e ∈ L, x = sym a b c e := by
  simp only [syms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, false, false, false, fun x => by simp [sym]⟩
  · exact ⟨by simp, false, true, false, fun x => by simp [sym, eq_comm]⟩
  · exact ⟨by simp, false, false, true, fun x => by simp [sym, eq_comm]⟩
  · exact ⟨by simp, false, true, true, fun x => by simp [sym, eq_comm]⟩
  · exact ⟨by simp, true, false, false, fun x => by simp [sym, eq_comm]⟩
  · exact ⟨by simp, true, true, false, fun x => by simp [sym, eq_comm]⟩
  · exact ⟨by simp, true, false, true, fun x => by simp [sym, eq_comm]⟩
  · exact ⟨by simp, true, true, true, fun x => by simp [sym, eq_comm]⟩

/-- decoding the canonical form gives a congruent polyomino with small coordinates -/
theorem canon_spec {L : List Cell} (hne : L ≠ []) {w : ℤ} (hw : w ≤ 31) (hb : ∀ c ∈ L, |c.1| < 1000 ∧ |c.2| < 1000)
    (hs : ∀ c ∈ L, ∀ e ∈ L, c.1 - e.1 ≤ w ∧ c.2 - e.2 ≤ w) :
    Congruent L.toFinset (decodeN L.length (canon L)).toFinset ∧
      ∀ c ∈ decodeN L.length (canon L), 0 ≤ c.1 ∧ c.1 ≤ w ∧ 0 ≤ c.2 ∧ c.2 ≤ w := by
  obtain ⟨M, hM, e⟩ := canon_mem L
  obtain ⟨hlen, a, b, c, hmem⟩ := syms_spec hM
  have hMne : M ≠ [] := by intro h; rw [h] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  obtain ⟨t, h1, h2⟩ := decode_norm hMne hw (by
    intro x hx; obtain ⟨e, he, rfl⟩ := (hmem x).mp hx
    obtain ⟨h1, h2⟩ := hb e he; rw [abs_lt] at h1 h2
    cases a <;> cases b <;> cases c <;> simp [sym] <;> omega) (by
    intro x hx y hy
    obtain ⟨e, he, rfl⟩ := (hmem x).mp hx
    obtain ⟨f, hf, rfl⟩ := (hmem y).mp hy
    have h1 := hs e he f hf; have h2 := hs f hf e he
    cases a <;> cases b <;> cases c <;> simp [sym] <;> omega)
  rw [e, ← hlen]
  refine ⟨⟨a, b, c, t, ?_⟩, h2⟩
  ext x
  rw [List.mem_toFinset, h1, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; obtain ⟨e, he, rfl⟩ := (hmem y).mp hy; exact ⟨e, by simpa using he, rfl⟩
  · rintro ⟨e, he, rfl⟩; exact ⟨_, (hmem _).mpr ⟨e, by simpa using he, rfl⟩, rfl⟩

/-! ### The list -/

theorem insS_mem {a b : ℕ} {l : List ℕ} : b ∈ insS a l ↔ b = a ∨ b ∈ l := by
  induction l with
  | nil => simp [insS]
  | cons c l ih =>
      unfold insS; split_ifs with h1 h2
      · simp
      · subst h2; simp
      · simp only [List.mem_cons, ih]; tauto

theorem foldl_insS {α : Type} (f : α → ℕ) (b : ℕ) : ∀ (l : List α) (acc : List ℕ),
    b ∈ l.foldl (fun acc c => insS (f c) acc) acc ↔ b ∈ acc ∨ ∃ c ∈ l, b = f c := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons c l ih => intro acc; rw [List.foldl_cons, ih, insS_mem]; simp only [List.mem_cons, exists_eq_or_imp]; tauto

theorem foldl_foldl_insS {α β : Type} (g : β → List α) (f : β → α → ℕ) (b : ℕ) : ∀ (l : List β) (acc : List ℕ),
    b ∈ l.foldl (fun acc k => (g k).foldl (fun acc c => insS (f k c) acc) acc) acc ↔ b ∈ acc ∨ ∃ k ∈ l, ∃ c ∈ g k, b = f k c := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons c l ih => intro acc; rw [List.foldl_cons, ih, foldl_insS]; simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem reps_succ_mem {m : ℕ} (hm : 1 ≤ m) {K : ℕ} : K ∈ repsN (m + 1) ↔
    ∃ k ∈ repsN m, ∃ c ∈ nbrs (decodeN m k), K = canon (c :: decodeN m k) := by
  obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have := foldl_foldl_insS (fun k => nbrs (decodeN (m + 1) k)) (fun k c => canon (c :: decodeN (m + 1) k)) K (repsN (m + 1)) []
  simpa [repsN] using this

theorem decodeN_length (m k : ℕ) : (decodeN m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [decodeN, ih]

theorem nbrs_mem {L : List Cell} {c : Cell} : c ∈ nbrs L ↔ c ∉ L ∧ ∃ p ∈ L, Adj4 p c := by
  unfold nbrs
  rw [List.mem_filter, List.mem_flatMap]
  have h1 : (!memL L c) = true ↔ c ∉ L := by rw [← memL_iff L c]; simp
  rw [h1, and_comm]
  refine and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ => ?_
  rw [adj4_iff]
  obtain ⟨x, y⟩ := p; obtain ⟨z, w⟩ := c
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]; omega

theorem reps_small : ∀ m, 1 ≤ m → m ≤ 32 → ∀ k ∈ repsN m, ∀ c ∈ decodeN m k,
    0 ≤ c.1 ∧ c.1 ≤ (m : ℤ) - 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (m : ℤ) - 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _ k hk c hc; simp [repsN] at hk; subst hk; simp [decodeN] at hc; subst hc; simp
  | succ m hm ih =>
      intro hm16 K hK
      obtain ⟨k, hk, c, hc, rfl⟩ := (reps_succ_mem hm).mp hK
      have hL := ih (by omega) k hk
      obtain ⟨_, p, hp, ha⟩ := nbrs_mem.mp hc
      have := (canon_spec (L := c :: decodeN m k) (by simp) (w := m) (by omega) ?_ ?_).2
      · rw [List.length_cons, decodeN_length] at this
        intro x hx; have := this x hx; push_cast; omega
      · have hp' := hL p hp
        have hc1 : -1 ≤ c.1 ∧ c.1 ≤ m ∧ -1 ≤ c.2 ∧ c.2 ≤ m := by
          rcases adj4_iff.mp ha with rfl | rfl | rfl | rfl <;> simp only at * <;> omega
        intro x hx; rw [abs_lt, abs_lt]
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hL x hx; omega
      · have hp' := hL p hp
        have hc1 : -1 ≤ c.1 ∧ c.1 ≤ m ∧ -1 ≤ c.2 ∧ c.2 ≤ m := by
          rcases adj4_iff.mp ha with rfl | rfl | rfl | rfl <;> simp only at * <;> omega
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hL y hy'; omega
        · have := hL x hx'; omega
        · have := hL x hx'; have := hL y hy'; omega

/-- **Completeness of the list of free polyominoes.** -/
theorem reps_complete : ∀ m, 1 ≤ m → m ≤ 32 → ∀ P, IsPolyomino m P → ∃ k ∈ repsN m, Congruent (decodeN m k).toFinset P := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      intro _ P hP
      obtain ⟨c, rfl⟩ := card_eq_one.mp hP.1
      exact ⟨0, by simp [repsN], false, false, false, c, by simp [decodeN, sym]⟩
  | succ m hm ih =>
      intro hm16 P hP
      obtain ⟨c, hcP, hcon, p, hp, ha⟩ := exists_erase hP.2 (by rw [hP.1]; omega)
      obtain ⟨k, hk, sw, nx, ny, t, he⟩ := ih (by omega) (P.erase c) ⟨by rw [card_erase_of_mem hcP, hP.1]; omega, hcon⟩
      set L := decodeN m k with hL
      -- the removed cell in the coordinates of `L`
      obtain ⟨nx', ny', hinv⟩ := sym_inv sw nx ny
      obtain ⟨c', hc'⟩ : ∃ c', sym sw nx ny c' + t = c := by
        have hs : Function.Surjective (sym sw nx ny) := by
          rintro ⟨x, y⟩
          cases sw <;> cases nx <;> cases ny
          · exact ⟨(x, y), by simp [sym]⟩
          · exact ⟨(x, -y), by simp [sym]⟩
          · exact ⟨(-x, y), by simp [sym]⟩
          · exact ⟨(-x, -y), by simp [sym]⟩
          · exact ⟨(y, x), by simp [sym]⟩
          · exact ⟨(-y, x), by simp [sym]⟩
          · exact ⟨(y, -x), by simp [sym]⟩
          · exact ⟨(-y, -x), by simp [sym]⟩
        obtain ⟨c', h⟩ := hs (c - t); exact ⟨c', by rw [h]; abel⟩
      rw [he] at hp
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
      rw [List.mem_toFinset] at hp'
      have hc'L : c' ∉ L := by
        intro h
        have : c ∈ P.erase c := by rw [he]; exact mem_image.mpr ⟨c', by simpa using h, hc'⟩
        simp at this
      have hnb : c' ∈ nbrs L := nbrs_mem.mpr ⟨hc'L, p', hp', by rw [← hc', sym_adj] at ha; exact ha⟩
      have hK : canon (c' :: L) ∈ repsN (m + 1) := (reps_succ_mem hm).mpr ⟨k, hk, c', hnb, rfl⟩
      refine ⟨_, hK, ?_⟩
      have hLs := reps_small m hm (by omega) k hk
      have h1 : Congruent (c' :: L).toFinset P := by
        refine ⟨sw, nx, ny, t, ?_⟩
        rw [List.toFinset_cons, image_insert, ← he, hc', insert_erase hcP]
      have hp'' := hLs p' hp'
      have ha' : Adj4 p' c' := (nbrs_mem.mp hnb).2.elim fun _ _ => by rw [← hc', sym_adj] at ha; exact ha
      have hc1 : -1 ≤ c'.1 ∧ c'.1 ≤ m ∧ -1 ≤ c'.2 ∧ c'.2 ≤ m := by
        rcases adj4_iff.mp ha' with rfl | rfl | rfl | rfl <;> simp only at * <;> omega
      have h2 := (canon_spec (L := c' :: L) (by simp) (w := m) (by omega) (by
        intro x hx; rw [abs_lt, abs_lt]
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hLs x hx; omega) (by
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hLs y hy'; omega
        · have := hLs x hx'; omega
        · have := hLs x hx'; have := hLs y hy'; omega)).1
      rw [List.length_cons, hL, decodeN_length] at h2
      exact h2.symm.trans h1

end Fences
