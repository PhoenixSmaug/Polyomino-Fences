import Fences.Lower
import Fences.ComputeTree

/-!
# The tree of polyominoes

`leaves_perm`: the lists `leavesN d m k` for all `k` in `repsN m` contain together every free polyomino with `m + d` cells exactly once.
-/

namespace Fences
open Finset

/-! ### The connectivity test -/

theorem Connected.union_adj {V : Finset Cell} {c : Cell} (hc : c ∈ V) : ∀ (l : List Cell), (∀ x ∈ l, Adj4 c x) → Connected Adj4 V →
    Connected Adj4 (V ∪ l.toFinset) := by
  intro l; induction l with
  | nil => intro _ h; simpa using h
  | cons x l ih =>
      intro h1 h
      have := (ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) h).insert_cell (q := c) (x := x) (mem_union_left _ hc) (h1 x (by simp))
      rwa [List.toFinset_cons, union_insert]

theorem part_union (p : Cell → Bool) (l : List Cell) (V : Finset Cell) :
    V ∪ (l.filter p).toFinset ∪ (l.filter (not ∘ p)).toFinset = V ∪ l.toFinset := by
  ext x; simp only [mem_union, List.mem_toFinset, List.mem_filter, Function.comp, Bool.not_eq_true']
  cases p x <;> simp

theorem part_length (p : Cell → Bool) (l : List Cell) : (l.filter p).length + (l.filter (not ∘ p)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega

theorem reachL_sound : ∀ (f : ℕ) (todo rest : List Cell) (V : Finset Cell), (∀ c ∈ todo, c ∈ V) → Connected Adj4 V → reachL f todo rest = true →
    Connected Adj4 (V ∪ rest.toFinset) := by
  intro f; induction f with
  | zero =>
      intro todo rest V _ hV h
      cases rest with
      | nil => simpa using hV
      | cons r rest => simp [reachL] at h
  | succ f ih =>
      intro todo rest V ht hV h
      cases rest with
      | nil => simpa using hV
      | cons r rest =>
        cases todo with
        | nil => simp [reachL] at h
        | cons c todo =>
          simp only [reachL, List.partition_eq_filter_filter] at h
          have h1 := ih _ _ (V ∪ ((r :: rest).filter (adjL c)).toFinset) (by
            intro x hx; rcases List.mem_append.mp hx with hx | hx
            · exact mem_union_right _ (List.mem_toFinset.mpr hx)
            · exact mem_union_left _ (ht x (by simp [hx])))
            (hV.union_adj (ht c (by simp)) _ fun x hx => adjL_iff.mp (List.mem_filter.mp hx).2) h
          rwa [part_union] at h1

theorem reachL_complete : ∀ (f : ℕ) (todo rest : List Cell) (V : Finset Cell), V.Nonempty → Connected Adj4 (V ∪ rest.toFinset) →
    (∀ r ∈ rest, r ∉ V) → (∀ v ∈ V, v ∉ todo → ∀ r ∈ rest, ¬ Adj4 v r) → todo.length + rest.length ≤ f → reachL f todo rest = true := by
  intro f; induction f with
  | zero =>
      intro todo rest V _ _ _ _ hl
      cases rest with
      | nil => simp [reachL]
      | cons r rest => simp at hl
  | succ f ih =>
      intro todo rest V hne hV hd hi hl
      cases rest with
      | nil => simp [reachL]
      | cons r rest =>
        cases todo with
        | nil =>
            exfalso
            obtain ⟨v, hv⟩ := hne
            have h1 := hV.2 v (mem_union_left _ hv) r (mem_union_right _ (by simp))
            have h2 : ∀ z, Relation.ReflTransGen (fun a b => a ∈ V ∪ (r :: rest).toFinset ∧ b ∈ V ∪ (r :: rest).toFinset ∧ Adj4 a b) v z → z ∈ V := by
              intro z hz; induction hz with
              | refl => exact hv
              | tail _ hs ih' =>
                  rcases mem_union.mp hs.2.1 with h | h
                  · exact h
                  · exact absurd hs.2.2 (hi _ ih' (by simp) _ (List.mem_toFinset.mp h))
            exact hd r (by simp) (h2 r h1)
        | cons c todo =>
          simp only [reachL, List.partition_eq_filter_filter]
          refine ih _ _ (V ∪ ((r :: rest).filter (adjL c)).toFinset) (hne.mono subset_union_left) (by rwa [part_union]) ?_ ?_ ?_
          · intro x hx h
            obtain ⟨hx, hx'⟩ := List.mem_filter.mp hx
            rcases mem_union.mp h with h | h
            · exact hd x hx h
            · have := (List.mem_filter.mp (List.mem_toFinset.mp h)).2; simp [this] at hx'
          · intro v hv hvt x hx ha
            obtain ⟨hx, hx'⟩ := List.mem_filter.mp hx
            rw [List.mem_append, not_or] at hvt
            rcases mem_union.mp hv with h | h
            · by_cases e : v = c
              · subst e; rw [← adjL_iff] at ha; simp [ha] at hx'
              · exact hi v h (by simp [e, hvt.2]) x hx ha
            · exact hvt.1 (List.mem_toFinset.mp h)
          · have := part_length (adjL c) (r :: rest)
            rw [List.length_append]; rw [List.length_cons] at hl; omega

theorem connB_iff {L : List Cell} (hnd : L.Nodup) : connB L = true ↔ Connected Adj4 L.toFinset := by
  cases L with
  | nil => simp [connB, Connected]
  | cons c l =>
      have h0 : Connected Adj4 ({c} : Finset Cell) := ⟨by simp, fun p hp q hq => by rw [mem_singleton] at hp hq; rw [hp, hq]⟩
      have e : ({c} : Finset Cell) ∪ l.toFinset = (c :: l).toFinset := by rw [List.toFinset_cons]; rfl
      unfold connB
      constructor
      · intro h; rw [← e]; exact reachL_sound _ _ _ {c} (by simp) h0 h
      · intro h
        refine reachL_complete _ _ _ {c} (by simp) (by rwa [e]) ?_ ?_ (by simp; omega)
        · intro r hr h; rw [mem_singleton] at h; subst h; exact (List.nodup_cons.mp hnd).1 hr
        · intro v hv hn; rw [mem_singleton] at hv; simp [hv] at hn

theorem firstRem_spec : ∀ (l pre : List Cell), (∃ l1 c l2, l = l1 ++ c :: l2 ∧ connB (pre ++ l1 ++ l2) = true) →
    ∃ l1 c l2, l = l1 ++ c :: l2 ∧ firstRem pre l = pre ++ l1 ++ l2 ∧ connB (pre ++ l1 ++ l2) = true := by
  intro l; induction l with
  | nil => rintro pre ⟨l1, c, l2, h, _⟩; simp at h
  | cons a l ih =>
      rintro pre ⟨l1, c, l2, h, hc⟩
      unfold firstRem
      by_cases ha : connB (pre ++ l) = true
      · exact ⟨[], a, l, rfl, by simp [ha], by simpa using ha⟩
      · cases l1 with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [h.2] at ha; simp at hc; exact absurd hc ha
        | cons b l1 =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨m1, c', m2, e1, e2, e3⟩ := ih (pre ++ [a]) ⟨l1, c, l2, h, by simpa using hc⟩
          exact ⟨a :: m1, c', m2, by simp [e1], by simp [ha, e2], by simpa using e3⟩

/-! ### The elements of `repsN` -/

theorem box_small {m : ℕ} (hm : m ≤ 32) {L : List Cell} (h : ∀ c ∈ L, 0 ≤ c.1 ∧ c.1 ≤ (m : ℤ) - 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (m : ℤ) - 1) : Small L := by
  intro c hc; have := h c hc; rw [abs_lt, abs_lt]; omega

/-- the cells of `c :: L` for a neighbour `c` -/
theorem nb_box {m : ℕ} {L : List Cell} (h : ∀ c ∈ L, 0 ≤ c.1 ∧ c.1 ≤ (m : ℤ) - 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (m : ℤ) - 1) {c : Cell} (hc : c ∈ nbrs L) :
    ∀ x ∈ c :: L, -1 ≤ x.1 ∧ x.1 ≤ m ∧ -1 ≤ x.2 ∧ x.2 ≤ m := by
  obtain ⟨_, p, hp, ha⟩ := nbrs_mem.mp hc
  have hp' := h p hp
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases adj4_iff.mp ha with rfl | rfl | rfl | rfl <;> simp only at * <;> omega
  · have := h x hx; omega

theorem nodup_of_card {L : List Cell} (h : L.toFinset.card = L.length) : L.Nodup := by
  rw [← List.dedup_eq_self]
  exact (List.dedup_sublist L).eq_of_length (by rw [← h, List.card_toFinset])

structure Rep (m k : ℕ) : Prop where
  poly : IsPolyomino m (decodeN m k).toFinset
  nd : (decodeN m k).Nodup
  box : ∀ c ∈ decodeN m k, 0 ≤ c.1 ∧ c.1 ≤ (m : ℤ) - 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (m : ℤ) - 1
  can : canon (decodeN m k) = k

theorem canon_congr {p q : List Cell} (hp : p.Nodup) (hq : q.Nodup) (hne : p ≠ []) (sp : Small p) (sq : Small q)
    (h : Congruent p.toFinset q.toFinset) : canon p = canon q := by
  have hq' : q ≠ [] := by
    rintro rfl
    obtain ⟨a, b, c, t, e⟩ := h
    simp only [List.toFinset_nil] at e
    exact hne (List.toFinset_eq_empty_iff p |>.mp (image_eq_empty.mp e.symm))
  exact le_antisymm (canon_congr_le hp hq hne sp sq h) (canon_congr_le hq hp hq' sq sp h.symm)

theorem rep_spec : ∀ m, 1 ≤ m → m ≤ 32 → ∀ k ∈ repsN m, Rep m k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      intro _ k hk
      simp [repsN] at hk; subst hk
      refine ⟨⟨by decide, by decide, ?_⟩, by decide, by decide, by decide⟩
      intro p hp q hq
      simp [decodeN] at hp hq; rw [hp, hq]
  | succ m hm ih =>
      intro hm16 K hK
      have hbox := reps_small (m + 1) (by omega) hm16 K hK
      obtain ⟨k, hk, c, hc, rfl⟩ := (reps_succ_mem hm).mp hK
      obtain ⟨hp, hnd, hb, _⟩ := ih (by omega) k hk
      set L := decodeN m k with hL
      have hx := nb_box hb hc
      have hsm : Small (c :: L) := by intro x h; have := hx x h; rw [abs_lt, abs_lt]; omega
      have hnd' : (c :: L).Nodup := List.nodup_cons.mpr ⟨(nbrs_mem.mp hc).1, hnd⟩
      have h1 := (canon_spec (L := c :: L) (by simp) (w := 31) le_rfl (fun x h => by have := hsm x h; constructor <;> linarith [this.1, this.2]) (by
        intro x hx' y hy
        have hc' := nbrs_mem.mp hc
        obtain ⟨p, hpL, ha⟩ := hc'.2
        have hpb := hb p hpL
        have hcb : -1 ≤ c.1 ∧ c.1 ≤ m ∧ -1 ≤ c.2 ∧ c.2 ≤ m := hx c (by simp)
        rcases List.mem_cons.mp hx' with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
        · rw [h1, h2]; omega
        · have := hb y h2; rw [h1]; omega
        · have := hb x h1; rw [h2]; omega
        · have := hb x h1; have := hb y h2; omega)).1
      rw [List.length_cons, hL, decodeN_length, ← hL] at h1
      have hpoly : IsPolyomino (m + 1) (c :: L).toFinset := by
        refine ⟨by rw [List.toFinset_card_of_nodup hnd']; simp [hL, decodeN_length], ?_⟩
        obtain ⟨_, p, hpL, ha⟩ := nbrs_mem.mp hc
        rw [List.toFinset_cons]
        exact hp.2.insert_cell (List.mem_toFinset.mpr hpL) ha
      have hpoly' := IsPolyomino.congr h1 hpoly
      have hnd2 : (decodeN (m + 1) (canon (c :: L))).Nodup := nodup_of_card (by rw [hpoly'.1, decodeN_length])
      exact ⟨hpoly', hnd2, hbox, (canon_congr hnd' hnd2 (by simp) hsm (box_small hm16 hbox) h1).symm⟩

/-! ### Parents and children -/

theorem kids_mem {m k K : ℕ} : K ∈ kidsN m k ↔ (∃ c ∈ nbrs (decodeN m k), K = canon (c :: decodeN m k)) ∧ parentN (m + 1) K = k := by
  unfold kidsN
  simp only [List.mem_filter, beq_iff_eq]
  refine and_congr_left fun _ => ?_
  generalize hl : ((nbrs (decodeN m k)).eraseDups.map fun c => canon (c :: decodeN m k)) = l
  have hs : (l.mergeSort).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by simp; omega) (by simp; omega) l
    exact this.imp fun h => by simpa using h
  rw [← List.mem_reverse, (dedupR_spec _ hs).2, (List.mergeSort_perm _ _).mem_iff, ← hl]
  simp only [List.mem_map, List.mem_eraseDups, eq_comm]

theorem kids_nodup (m k : ℕ) : (kidsN m k).Nodup := by
  unfold kidsN
  refine List.Nodup.filter _ ?_
  generalize ((nbrs (decodeN m k)).eraseDups.map fun c => canon (c :: decodeN m k)) = l
  have hs : (l.mergeSort).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by simp; omega) (by simp; omega) l
    exact this.imp fun h => by simpa using h
  exact List.nodup_reverse.mp ((dedupR_spec _ hs).1.imp fun h => ne_of_lt h)

theorem parent_spec {m : ℕ} (hm : 1 ≤ m) (hm16 : m + 1 ≤ 32) {K : ℕ} (hK : K ∈ repsN (m + 1)) :
    parentN (m + 1) K ∈ repsN m ∧ K ∈ kidsN m (parentN (m + 1) K) := by
  obtain ⟨hp, hnd, hbox, hcan⟩ := rep_spec (m + 1) (by omega) hm16 K hK
  have hlen := decodeN_length (m + 1) K
  have hpdef : parentN (m + 1) K = canon (firstRem [] (decodeN (m + 1) K)) := rfl
  generalize decodeN (m + 1) K = L at *
  -- there is a removable cell
  obtain ⟨l1, c, l2, e1, e2, e3⟩ := firstRem_spec L [] (by
    obtain ⟨c, hc, hcon, _⟩ := exists_erase hp.2 (by rw [hp.1]; omega)
    obtain ⟨l1, l2, e⟩ := List.append_of_mem (List.mem_toFinset.mp hc)
    refine ⟨l1, c, l2, e, ?_⟩
    rw [e] at hnd hcon
    have hnd' : (l1 ++ l2).Nodup := hnd.sublist (by simp)
    rw [List.nil_append, connB_iff hnd']
    have : ((l1 ++ c :: l2).toFinset).erase c = (l1 ++ l2).toFinset := by
      have h := (List.nodup_middle.mp hnd); rw [List.nodup_cons] at h
      ext x; simp only [mem_erase, List.mem_toFinset, List.mem_append, List.mem_cons]
      constructor
      · rintro ⟨h1, h2 | h2 | h2⟩; exacts [.inl h2, absurd h2 h1, .inr h2]
      · intro hx; exact ⟨fun e => h.1 (by rw [← e]; simpa using hx), hx.elim .inl fun h => .inr (.inr h)⟩
    rwa [this] at hcon)
  rw [List.nil_append] at e2 e3
  set Q := l1 ++ l2 with hQ
  have hLQ : L.Perm (c :: Q) := by rw [e1]; exact List.perm_middle
  have hndQ : (c :: Q).Nodup := hLQ.nodup_iff.mp hnd
  have hcQ := (List.nodup_cons.mp hndQ).1
  have hconQ := (connB_iff (List.nodup_cons.mp hndQ).2).mp e3
  have hQlen : Q.length = m := by have := hLQ.length_eq; rw [hlen, List.length_cons] at this; omega
  have hpQ : IsPolyomino m Q.toFinset := ⟨by rw [List.toFinset_card_of_nodup (List.nodup_cons.mp hndQ).2, hQlen], hconQ⟩
  have hsQ : Small (c :: Q) := fun x hx => box_small hm16 hbox x (hLQ.mem_iff.mpr hx)
  obtain ⟨k, hk, hkQ⟩ := reps_complete m hm (by omega) Q.toFinset hpQ
  obtain ⟨hpk, hndk, hbk, hck⟩ := rep_spec m hm (by omega) k hk
  have hpar : parentN (m + 1) K = k := by
    rw [hpdef, e2, ← hck]
    refine (canon_congr hndk (List.nodup_cons.mp hndQ).2 ?_ (box_small (by omega) hbk) (fun x hx => hsQ x (List.mem_cons_of_mem _ hx)) hkQ).symm
    intro e; have := decodeN_length m k; rw [e] at this; simp at this; omega
  rw [hpar]
  refine ⟨hk, kids_mem.mpr ⟨?_, hpar⟩⟩
  -- `c` touches a cell of `Q`
  obtain ⟨p, hpQ', hap⟩ : ∃ p ∈ Q, Adj4 c p := by
    obtain ⟨q, hq⟩ := hconQ.1
    rw [List.mem_toFinset] at hq
    have hcL : c ∈ L.toFinset := by rw [List.mem_toFinset, hLQ.mem_iff]; simp
    have hqL : q ∈ L.toFinset := by rw [List.mem_toFinset, hLQ.mem_iff]; simp [hq]
    rcases (hp.2.2 c hcL q hqL).cases_head with h | ⟨b, ⟨_, hb, hab⟩, _⟩
    · exact absurd (h ▸ hq) hcQ
    · rw [List.mem_toFinset, hLQ.mem_iff] at hb
      rcases List.mem_cons.mp hb with h | h
      · subst h; simp [Adj4] at hab
      · exact ⟨b, h, hab⟩
  obtain ⟨sw, nx, ny, t, he⟩ := hkQ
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
  have hnb : c' ∈ nbrs (decodeN m k) := by
    rw [nbrs_mem]
    refine ⟨fun h => hcQ ?_, ?_⟩
    · rw [← List.mem_toFinset, he]; exact mem_image.mpr ⟨c', by simpa using h, hc'⟩
    · rw [← List.mem_toFinset, he] at hpQ'
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hpQ'
      exact ⟨p', List.mem_toFinset.mp hp', by rw [← hc', sym_adj] at hap; exact adj4_symm hap⟩
  refine ⟨c', hnb, ?_⟩
  have hnd3 : (c' :: decodeN m k).Nodup := List.nodup_cons.mpr ⟨(nbrs_mem.mp hnb).1, hndk⟩
  have hs3 : Small (c' :: decodeN m k) := by intro x h; have := nb_box hbk hnb x h; rw [abs_lt, abs_lt]; omega
  rw [← hcan]
  refine (canon_congr hnd3 hnd (by simp) hs3 (box_small hm16 hbox) ⟨sw, nx, ny, t, ?_⟩).symm
  rw [List.toFinset_eq_of_perm _ _ hLQ, List.toFinset_cons, List.toFinset_cons, image_insert, ← he, hc']

theorem kids_perm {m : ℕ} (hm : 1 ≤ m) (hm16 : m + 1 ≤ 32) : ((repsN m).flatMap (kidsN m)).Perm (repsN (m + 1)) := by
  refine (List.perm_ext_iff_of_nodup ?_ (repsN_nodup _)).mpr fun K => ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => kids_nodup m k, (repsN_nodup m).imp fun {a b} hab => ?_⟩
    intro K h1 h2
    exact hab ((kids_mem.mp h1).2.symm.trans (kids_mem.mp h2).2)
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨k, hk, h⟩
      obtain ⟨c, hc, e⟩ := (kids_mem.mp h).1
      exact (reps_succ_mem hm).mpr ⟨k, hk, c, hc, e⟩
    · intro h; exact ⟨_, parent_spec hm hm16 h⟩

/-- **Every free polyomino is a leaf exactly once.** -/
theorem leaves_perm : ∀ (d m : ℕ), 1 ≤ m → m + d ≤ 32 → ((repsN m).flatMap (leavesN d m)).Perm (repsN (m + d)) := by
  intro d; induction d with
  | zero => intro m _ _; simp only [leavesN, Nat.add_zero]; rw [List.flatMap_singleton']
  | succ d ih =>
      intro m hm h16
      have e : (repsN m).flatMap (leavesN (d + 1) m) = ((repsN m).flatMap (kidsN m)).flatMap (leavesN d (m + 1)) := by
        rw [List.flatMap_assoc]; rfl
      rw [e, show m + (d + 1) = m + 1 + d by omega]
      exact ((kids_perm hm (by omega)).flatMap_right _).trans (ih (m + 1) (by omega) (by omega))

end Fences
