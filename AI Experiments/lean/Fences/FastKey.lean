import Fences.FastEnum
import Fences.Tree
import Mathlib.Order.Prod.Lex.Basic

/-!
# Every free polyomino is accepted once in some position

`piece_complete`: for every `n`-omino `P` there is a visited polyomino `L`, congruent to `P`, with `accept n L = true`.
-/

namespace Fences.Fast
open Finset

theorem symC_eq (a b c : Bool) : symC a b c = sym a b c := rfl

/-! ### Extreme values and sums -/

def lo (f : Cell → ℤ) (M : List Cell) : ℤ := minZ (M.map f)
def hi (f : Cell → ℤ) (M : List Cell) : ℤ := -minZ (M.map fun c => -f c)
def sm (f : Cell → ℤ) (M : List Cell) : ℤ := (M.map f).sum

theorem lo_unique {f : Cell → ℤ} {M : List Cell} {m : ℤ} (hb : ∀ c ∈ M, f c < 1000) (h1 : ∃ c ∈ M, f c = m) (h2 : ∀ c ∈ M, m ≤ f c) : lo f M = m := by
  refine minZ_unique (by intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact hb c hc) ?_ ?_
  · obtain ⟨c, hc, e⟩ := h1; exact List.mem_map.mpr ⟨c, hc, e⟩
  · intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact h2 c hc

theorem hi_unique {f : Cell → ℤ} {M : List Cell} {m : ℤ} (hb : ∀ c ∈ M, -1000 < f c) (h1 : ∃ c ∈ M, f c = m) (h2 : ∀ c ∈ M, f c ≤ m) : hi f M = m := by
  have : lo (fun c => -f c) M = -m := lo_unique (fun c hc => by have := hb c hc; omega) (by obtain ⟨c, hc, e⟩ := h1; exact ⟨c, hc, by rw [e]⟩)
    (fun c hc => by have := h2 c hc; omega)
  show -lo (fun c => -f c) M = m; rw [this]; ring

theorem lo_spec {f : Cell → ℤ} {M : List Cell} (hne : M ≠ []) (hb : ∀ c ∈ M, f c < 1000) : (∃ c ∈ M, f c = lo f M) ∧ ∀ c ∈ M, lo f M ≤ f c := by
  obtain ⟨h1, h2⟩ := minZ_spec (M.map f) (by simpa using hne) (by intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact hb c hc)
  exact ⟨by obtain ⟨c, hc, e⟩ := List.mem_map.mp h1; exact ⟨c, hc, e⟩, fun c hc => h2 _ (List.mem_map_of_mem hc)⟩

theorem hi_spec {f : Cell → ℤ} {M : List Cell} (hne : M ≠ []) (hb : ∀ c ∈ M, -1000 < f c) : (∃ c ∈ M, f c = hi f M) ∧ ∀ c ∈ M, f c ≤ hi f M := by
  obtain ⟨⟨c, hc, e⟩, h2⟩ := lo_spec (f := fun c => -f c) hne (fun c hc => by have := hb c hc; omega)
  have e2 : hi f M = -lo (fun c => -f c) M := rfl
  exact ⟨⟨c, hc, by omega⟩, fun c hc => by have := h2 c hc; omega⟩

theorem lo_neg (f : Cell → ℤ) (M : List Cell) : lo (fun c => -f c) M = -hi f M := by unfold hi lo; ring
theorem hi_neg (f : Cell → ℤ) (M : List Cell) : hi (fun c => -f c) M = -lo f M := by simp [hi, lo]
theorem sm_neg (f : Cell → ℤ) (M : List Cell) : sm (fun c => -f c) M = -sm f M := by
  unfold sm; induction M with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lo_map (f : Cell → ℤ) (g : Cell → Cell) (M : List Cell) : lo f (M.map g) = lo (fun c => f (g c)) M := by unfold lo; rw [List.map_map]; rfl
theorem hi_map (f : Cell → ℤ) (g : Cell → Cell) (M : List Cell) : hi f (M.map g) = hi (fun c => f (g c)) M := by unfold hi; rw [List.map_map]; rfl
theorem sm_map (f : Cell → ℤ) (g : Cell → Cell) (M : List Cell) : sm f (M.map g) = sm (fun c => f (g c)) M := by unfold sm; rw [List.map_map]; rfl

/-- height, sums of the distances from the left and lower side -/
def kk (n : ℤ) (M : List Cell) : ℤ × ℤ × ℤ := (hi Prod.snd M - lo Prod.snd M, sm Prod.fst M - n * lo Prod.fst M, sm Prod.snd M - n * lo Prod.snd M)

theorem kk_sym (n : ℤ) (M : List Cell) (a b c : Bool) : kk n (M.map (symC a b c)) =
    imgKey n (hi Prod.fst M - lo Prod.fst M) (hi Prod.snd M - lo Prod.snd M) (sm Prod.fst M - n * lo Prod.fst M) (sm Prod.snd M - n * lo Prod.snd M) a b c := by
  unfold kk imgKey
  simp only [lo_map, hi_map, sm_map]
  have f1 : (fun c : Cell => c.1) = Prod.fst := rfl
  have f2 : (fun c : Cell => c.2) = Prod.snd := rfl
  cases a <;> cases b <;> cases c <;>
    simp only [symC, Bool.false_eq_true, ite_true, ite_false, lo_neg, hi_neg, sm_neg, f1, f2, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring1

/-- everything is bounded -/
def Bnd (M : List Cell) : Prop := ∀ c ∈ M, |c.1| < 900 ∧ |c.2| < 900

theorem key_translate {n : ℤ} {M M' : List Cell} (t : Cell) (hp : M'.Perm (M.map (· + t))) (hne : M ≠ []) (hn : (M.length : ℤ) = n) (hb : Bnd M) (hb' : Bnd M') :
    kk n M' = kk n M ∧ normN M' = normN M := by
  have l1 : ∀ (f : Cell → ℤ) (u : ℤ), (∀ c, f (c + t) = f c + u) → (∀ c ∈ M, |f c| < 900) → (∀ c ∈ M', |f c| < 900) →
      lo f M' = lo f M + u ∧ hi f M' = hi f M + u ∧ sm f M' = sm f M + n * u := by
    intro f u hf h1 h2
    have g1 : ∀ c ∈ M, f c < 1000 ∧ -1000 < f c := fun c hc => by have := h1 c hc; rw [abs_lt] at this; omega
    have g2 : ∀ c ∈ M', f c < 1000 ∧ -1000 < f c := fun c hc => by have := h2 c hc; rw [abs_lt] at this; omega
    obtain ⟨⟨c, hc, e⟩, h3⟩ := lo_spec hne fun c hc => (g1 c hc).1
    obtain ⟨⟨d, hd, e'⟩, h4⟩ := hi_spec hne fun c hc => (g1 c hc).2
    refine ⟨lo_unique (fun c hc => (g2 c hc).1) ⟨c + t, hp.mem_iff.mpr (List.mem_map_of_mem hc), by rw [hf, e]⟩ ?_,
      hi_unique (fun c hc => (g2 c hc).2) ⟨d + t, hp.mem_iff.mpr (List.mem_map_of_mem hd), by rw [hf, e']⟩ ?_, ?_⟩
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hx); rw [hf]; have := h3 y hy; omega
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hx); rw [hf]; have := h4 y hy; omega
    · unfold sm; rw [(hp.map f).sum_eq, List.map_map, ← hn]
      clear * - hf
      induction M with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Function.comp, hf, List.length_cons] at ih ⊢; rw [ih]; push_cast; ring
  obtain ⟨a1, a2, a3⟩ := l1 Prod.fst t.1 (fun _ => rfl) (fun c hc => (hb c hc).1) (fun c hc => (hb' c hc).1)
  obtain ⟨b1, b2, b3⟩ := l1 Prod.snd t.2 (fun _ => rfl) (fun c hc => (hb c hc).2) (fun c hc => (hb' c hc).2)
  refine ⟨?_, normN_translate t hp hne (fun c hc => ?_) (fun c hc => ?_)⟩
  · unfold kk; rw [a1, a3, b1, b2, b3]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · have := hb c hc; rw [abs_lt, abs_lt] at this; omega
  · have := hb' c hc; rw [abs_lt, abs_lt] at this; omega

/-! ### The program -/

theorem stat_spec : ∀ (l : List Cell) (mx Mx My sx sy : ℤ),
    ((stat l mx Mx My sx sy).mx = mx ∨ ∃ c ∈ l, c.1 = (stat l mx Mx My sx sy).mx) ∧ (stat l mx Mx My sx sy).mx ≤ mx ∧ (∀ c ∈ l, (stat l mx Mx My sx sy).mx ≤ c.1) ∧
    ((stat l mx Mx My sx sy).Mx = Mx ∨ ∃ c ∈ l, c.1 = (stat l mx Mx My sx sy).Mx) ∧ Mx ≤ (stat l mx Mx My sx sy).Mx ∧ (∀ c ∈ l, c.1 ≤ (stat l mx Mx My sx sy).Mx) ∧
    ((stat l mx Mx My sx sy).My = My ∨ ∃ c ∈ l, c.2 = (stat l mx Mx My sx sy).My) ∧ My ≤ (stat l mx Mx My sx sy).My ∧ (∀ c ∈ l, c.2 ≤ (stat l mx Mx My sx sy).My) ∧
    (stat l mx Mx My sx sy).sx = sx + sm Prod.fst l ∧ (stat l mx Mx My sx sy).sy = sy + sm Prod.snd l := by
  intro l; induction l with
  | nil => intro mx Mx My sx sy; simp [stat, sm]
  | cons a l ih =>
      intro mx Mx My sx sy
      unfold stat
      obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2⟩ := ih (if a.1 < mx then a.1 else mx) (if Mx < a.1 then a.1 else Mx) (if My < a.2 then a.2 else My) (sx + a.1) (sy + a.2)
      generalize stat l (if a.1 < mx then a.1 else mx) (if Mx < a.1 then a.1 else Mx) (if My < a.2 then a.2 else My) (sx + a.1) (sy + a.2) = r at *
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases a1 with h | ⟨c, hc, h⟩
        · split_ifs at h
          · exact .inr ⟨a, by simp, h.symm⟩
          · exact .inl h
        · exact .inr ⟨c, by simp [hc], h⟩
      · split_ifs at a2 <;> omega
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · split_ifs at a2 <;> omega
        · exact a3 c hc
      · rcases b1 with h | ⟨c, hc, h⟩
        · split_ifs at h
          · exact .inr ⟨a, by simp, h.symm⟩
          · exact .inl h
        · exact .inr ⟨c, by simp [hc], h⟩
      · split_ifs at b2 <;> omega
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · split_ifs at b2 <;> omega
        · exact b3 c hc
      · rcases c1 with h | ⟨c, hc, h⟩
        · split_ifs at h
          · exact .inr ⟨a, by simp, h.symm⟩
          · exact .inl h
        · exact .inr ⟨c, by simp [hc], h⟩
      · split_ifs at c2 <;> omega
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · split_ifs at c2 <;> omega
        · exact c3 c hc
      · rw [d1]; simp only [sm, List.map_cons, List.sum_cons]; ring
      · rw [d2]; simp only [sm, List.map_cons, List.sum_cons]; ring

/-- lexicographic order of the keys -/
def lk (a : ℤ × ℤ × ℤ) (k : ℕ) : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℕ := toLex (a.1, toLex (a.2.1, toLex (a.2.2, k)))

theorem le4_iff (a b : ℤ × ℤ × ℤ) (ka kb : Unit → ℕ) : le4 a b ka kb = true ↔ lk a (ka ()) ≤ lk b (kb ()) := by
  unfold le4 lk
  simp only [Prod.Lex.le_iff, ofLex_toLex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq]

theorem mem_allSym (g : Bool × Bool × Bool) : g ∈ allSym := by
  obtain ⟨a, b, c⟩ := g; cases a <;> cases b <;> cases c <;> simp [allSym]

theorem accept_of {n : ℤ} {L : List Cell} (h0 : (0, 0) ∈ L) (ha : ∀ c ∈ L, after c = true) (hb : Bnd L)
    (h : ∀ g : Bool × Bool × Bool, lk (kk n L) (normN L) ≤ lk (kk n (L.map (symC g.1 g.2.1 g.2.2))) (normN (L.map (symC g.1 g.2.1 g.2.2)))) :
    accept n L = true := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2⟩ := stat_spec L 0 0 0 0 0
  have g1 : ∀ c ∈ L, -900 < c.1 ∧ c.1 < 900 ∧ -900 < c.2 ∧ c.2 < 900 := fun c hc => by have := hb c hc; rw [abs_lt, abs_lt] at this; omega
  have hy : ∀ c ∈ L, 0 ≤ c.2 := by
    intro c hc; have := ha c hc
    simp only [after, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega
  unfold accept
  simp only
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
  have hall : ∀ g : Bool × Bool × Bool, le4 (r.My, r.sx - n * r.mx, r.sy) (imgKey n (r.Mx - r.mx) r.My (r.sx - n * r.mx) r.sy g.1 g.2.1 g.2.2)
      (fun _ => normN L) (fun _ => normN (L.map (symC g.1 g.2.1 g.2.2))) = true := by
    intro g
    rw [le4_iff]
    have := h g
    rw [kk_sym, hk, e1, e2, e3, e4, ← d1, ← d2] at this
    simpa using this
  have k1 := hall (true, false, false)
  have k2 := hall (false, true, false)
  have k3 := hall (false, false, true)
  simp only [le4, imgKey, Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k1 k2 k3
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  split_ifs
  · rfl
  · exact List.all_eq_true.mpr fun g _ => hall g

/-! ### Every free polyomino -/

theorem piece_complete {n : ℕ} (hn : 1 ≤ n) (hn31 : n ≤ 31) {P : Finset Cell} (hP : IsPolyomino n P) {j k : ℕ} (hjk : n = j + k) :
    ∃ L ∈ visited j k, accept n L = true ∧ Congruent L.toFinset P := by
  classical
  obtain ⟨q, hq, hcong⟩ := reps_complete n hn (by omega) P hP
  set L0 := decodeN n q with hL0
  have hlen : L0.length = n := decodeN_length n q
  have hbox := reps_small n hn (by omega) q hq
  have hpoly0 : IsPolyomino n L0.toFinset := IsPolyomino.congr hcong.symm hP
  have hnd0 : L0.Nodup := nodup_of_card (by rw [hpoly0.1, hlen])
  have hne0 : L0 ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  -- the image with the least key
  obtain ⟨g, _, hg⟩ := (Finset.univ : Finset (Bool × Bool × Bool)).exists_min_image
    (fun g => lk (kk n (L0.map (symC g.1 g.2.1 g.2.2))) (normN (L0.map (symC g.1 g.2.1 g.2.2)))) ⟨(false, false, false), Finset.mem_univ _⟩
  set M := L0.map (symC g.1 g.2.1 g.2.2) with hM
  have hMne : M ≠ [] := by simpa [hM] using hne0
  have hMlen : M.length = n := by simp [hM, hlen]
  have hsymb : ∀ (a b c : Bool) (x : Cell), 0 ≤ x.1 ∧ x.1 ≤ (n : ℤ) - 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) - 1 → |(symC a b c x).1| ≤ 30 ∧ |(symC a b c x).2| ≤ 30 := by
    intro a b c x hx
    rw [abs_le, abs_le]
    cases a <;> cases b <;> cases c <;> simp [symC] <;> omega
  have hMb : ∀ c ∈ M, |c.1| ≤ 30 ∧ |c.2| ≤ 30 := by
    intro c hc; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact hsymb _ _ _ e (hbox e he)
  have hMd : ∀ c ∈ M, ∀ d ∈ M, c.1 - d.1 ≤ (n : ℤ) - 1 := by
    intro c hc d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
    have h1 := hbox e he; have h2 := hbox f hf
    generalize g.1 = a; generalize g.2.1 = b; generalize g.2.2 = c
    cases a <;> cases b <;> cases c <;> simp [symC] <;> omega
  -- its first cell in the order of the rows
  obtain ⟨y0, hy0, hymin⟩ := M.toFinset.exists_min_image (fun c => toLex (c.2, c.1)) ⟨_, List.mem_toFinset.mpr (List.head_mem hMne)⟩
  rw [List.mem_toFinset] at hy0
  set S := (M.map (· + -y0)).toFinset with hS
  have hScong : Congruent L0.toFinset S := by
    refine ⟨g.1, g.2.1, g.2.2, -y0, ?_⟩
    ext x; simp only [hS, hM, List.map_map, List.mem_toFinset, List.mem_map, mem_image, Function.comp, symC_eq]
  have hSpoly : IsPolyomino n S := IsPolyomino.congr hScong hpoly0
  have hmemS : ∀ c ∈ S, ∃ d ∈ M, c = d + -y0 := by
    intro c hc; rw [hS, List.mem_toFinset, List.mem_map] at hc; obtain ⟨d, hd, rfl⟩ := hc; exact ⟨d, hd, rfl⟩
  have hNrm : Nrm S := by
    refine ⟨hSpoly.2, ?_, ?_, ?_⟩
    · rw [hS, List.mem_toFinset]; exact List.mem_map.mpr ⟨y0, hy0, add_neg_cancel y0⟩
    · intro c hc; obtain ⟨d, hd, rfl⟩ := hmemS c hc
      have := hymin d (List.mem_toFinset.mpr hd)
      rw [Prod.Lex.le_iff] at this
      simp only [ofLex_toLex] at this
      simp only [after, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · intro c hc; obtain ⟨d, hd, rfl⟩ := hmemS c hc
      have h1 := hMd d hd y0 hy0; have h2 := hMd y0 hy0 d hd
      simp only [Prod.fst_add, Prod.fst_neg]; omega
  obtain ⟨L, hL, hLS, hLnd⟩ := visited_complete hNrm (j := j) (k := k) (by rw [hSpoly.1, hjk])
  refine ⟨L, hL, ?_, by rw [hLS]; exact hScong.symm.trans hcong⟩
  -- the key of `L` is minimal
  have hMnd : (M.map (· + -y0)).Nodup := by
    refine List.Nodup.map (fun x y h => add_right_cancel h) ?_
    rw [hM]
    obtain ⟨b', c', e⟩ := sym_inv g.1 g.2.1 g.2.2
    exact hnd0.map fun x y h => by rw [symC_eq] at h; rw [← e x, h, e]
  have hperm : L.Perm (M.map (· + -y0)) := List.perm_of_nodup_nodup_toFinset_eq hLnd hMnd (by rw [hLS])
  have hLb : ∀ c ∈ L, |c.1| ≤ 60 ∧ |c.2| ≤ 60 := by
    intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hc)
    have h1 := hMb d hd; have h2 := hMb y0 hy0
    rw [abs_le, abs_le] at h1 h2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; omega
  have hsymB : ∀ (a b c : Bool) (N : List Cell) (m : ℤ), m < 900 → (∀ x ∈ N, |x.1| ≤ m ∧ |x.2| ≤ m) → Bnd (N.map (symC a b c)) := by
    intro a b c N m hm h x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := h e he; rw [abs_le, abs_le] at this
    rw [abs_lt, abs_lt]
    cases a <;> cases b <;> cases c <;> simp [symC] <;> omega
  have hkey : ∀ a b c : Bool, ∃ g' : Bool × Bool × Bool, kk n (L.map (symC a b c)) = kk n (L0.map (symC g'.1 g'.2.1 g'.2.2)) ∧
      normN (L.map (symC a b c)) = normN (L0.map (symC g'.1 g'.2.1 g'.2.2)) ∧ ((a, b, c) = (false, false, false) → g' = g) := by
    intro a b c
    have hMM : L.map (symC a b c) = L.map (symC a b c) := rfl
    have h1 : (L.map (symC a b c)).Perm ((M.map (symC a b c)).map (· + sym a b c (-y0))) := by
      refine (hperm.map _).trans (List.Perm.of_eq ?_)
      generalize M = N
      rw [List.map_map, List.map_map]; refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp, symC_eq, sym_add]
    obtain ⟨h2, h3⟩ := key_translate (n := n) _ h1 (by simpa using hMne) (by simp [hMlen]) (hsymB a b c M 30 (by norm_num) hMb) (hsymB a b c L 60 (by norm_num) hLb)
    by_cases h0 : (a, b, c) = (false, false, false)
    · obtain ⟨rfl, rfl, rfl⟩ : a = false ∧ b = false ∧ c = false := by simpa using h0
      have : M.map (symC false false false) = M := (List.map_congr_left fun x _ => by simp [symC]).trans (List.map_id M)
      rw [this] at h2 h3
      exact ⟨g, h2, h3, fun _ => rfl⟩
    · obtain ⟨a'', b'', c'', ec⟩ := sym_comp a b c g.1 g.2.1 g.2.2
      have : M.map (symC a b c) = L0.map (symC a'' b'' c'') := by
        rw [hM, List.map_map]; exact List.map_congr_left fun x _ => ec x
      rw [this] at h2 h3
      exact ⟨(a'', b'', c''), h2, h3, fun h => absurd h h0⟩
  have hid : L.map (symC false false false) = L := (List.map_congr_left fun x _ => by simp [symC]).trans (List.map_id L)
  refine accept_of (by rw [← List.mem_toFinset, hLS]; exact hNrm.z) (fun c hc => hNrm.aft c (by rw [← hLS]; exact List.mem_toFinset.mpr hc))
    (fun c hc => by have := hLb c hc; omega) fun h => ?_
  obtain ⟨g0, e1, e2, e3⟩ := hkey false false false
  rw [hid, e3 rfl] at e1 e2
  obtain ⟨g', f1, f2, _⟩ := hkey h.1 h.2.1 h.2.2
  rw [e1, e2, f1, f2]
  exact hg g' (Finset.mem_univ _)

end Fences.Fast
