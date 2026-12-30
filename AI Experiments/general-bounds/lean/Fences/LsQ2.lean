import Fences.LsQ1

/-! Lists of rows and positioned animals. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset

def wt (L : List (Finset ℤ)) : ℕ := (L.map Finset.card).sum
theorem wt_cons (S : Finset ℤ) (L : List (Finset ℤ)) : wt (S :: L) = S.card + wt L := by simp [wt]
theorem wt_append (L L' : List (Finset ℤ)) : wt (L ++ L') = wt L + wt L' := by simp [wt]

theorem ok_ne {R : Rel2} (h : IsSt R) {L : List (Finset ℤ)} (ho : Ok R L) : ∀ S ∈ L, S.Nonempty := by
  induction L generalizing R with
  | nil => simp
  | cons S L ih =>
    intro S' hS'
    have hS := ho.1.ne h
    rcases List.mem_cons.1 hS' with rfl | h1
    · exact hS
    · exact ih (st_nx h.sy hS) ho.2 S' h1

/-- the row of height `t` -/
def row (P : Finset Cell) (t : ℤ) : Finset ℤ := (P.filter fun c => c.2 = t).image Prod.fst
theorem mem_row {P : Finset Cell} {t x : ℤ} : x ∈ row P t ↔ (x, t) ∈ P := by
  unfold row; rw [mem_image]; constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; obtain ⟨h1, rfl⟩ := mem_filter.1 hp; exact h1
  · exact fun h => ⟨(x, t), mem_filter.2 ⟨h, rfl⟩, rfl⟩

theorem row_cel (L : List (Finset ℤ)) (b : ℤ) (i : ℕ) : row (cel b L) (b + i) = (L[i]?).getD ∅ := by
  ext x; rw [mem_row, mem_cel]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have : i = j := by simp only at h1; omega
    subst this; rw [List.getElem?_eq_getElem hj]; exact h2
  · intro h
    by_cases hi : i < L.length
    · rw [List.getElem?_eq_getElem hi] at h; exact ⟨i, hi, rfl, h⟩
    · rw [List.getElem?_eq_none (by omega)] at h; simp at h

theorem row_cel_neg (L : List (Finset ℤ)) (b t : ℤ) (h : t < b) : row (cel b L) t = ∅ := by
  ext x; rw [mem_row, mem_cel]; simp; intro j hj h1; omega

/-- the lists of nonempty rows are determined by the cells -/
theorem cel_inj {L L' : List (Finset ℤ)} (h : ∀ S ∈ L, S.Nonempty) (h' : ∀ S ∈ L', S.Nonempty) {b : ℤ} (he : cel b L = cel b L') : L = L' := by
  apply List.ext_getElem?
  intro i
  have h1 := row_cel L b i; have h2 := row_cel L' b i
  rw [he, h2] at h1
  rcases h3 : L[i]? with _ | S <;> rcases h4 : L'[i]? with _ | S'
  · rfl
  · rw [h3, h4] at h1; simp at h1; have := h' S' (List.mem_of_getElem? h4); rw [h1] at this; simp at this
  · rw [h3, h4] at h1; simp at h1; have := h S (List.mem_of_getElem? h3); rw [← h1] at this; simp at this
  · rw [h3, h4] at h1; simp at h1; rw [h1]

theorem con_rows {P : Finset Cell} (h : Connected Adj4 P) {p q : Cell} (hp : p ∈ P) (hq : q ∈ P) {y : ℤ} (h1 : p.2 ≤ y) (h2 : y ≤ q.2) : ∃ c ∈ P, c.2 = y := by
  obtain ⟨c, hc, e⟩ := GS.con_cols (GS.sw_con h) (p := p.swap) (q := q.swap) (GS.mem_sw.2 (by simpa)) (GS.mem_sw.2 (by simpa)) (x := y) (by simpa) (by simpa)
  exact ⟨c.swap, GS.mem_sw.1 hc, by simpa using e⟩

/-- a list that is an animal -/
def Val (S₀ : Finset ℤ) (L : List (Finset ℤ)) : Prop := S₀.Nonempty ∧ Ok (ini S₀) L ∧ One (rn (ini S₀) L)
theorem Val.ne {S₀ : Finset ℤ} {L : List (Finset ℤ)} (h : Val S₀ L) : ∀ S ∈ S₀ :: L, S.Nonempty := fun S hS => by
  rcases List.mem_cons.1 hS with rfl | h1
  · exact h.1
  · exact ok_ne (st_ini h.1) h.2.1 S h1
theorem Val.con {S₀ : Finset ℤ} {L : List (Finset ℤ)} (h : Val S₀ L) (b : ℤ) : Connected Adj4 (cel b (S₀ :: L)) :=
  (sem h.1 (fun S hS => h.ne S (List.mem_cons_of_mem _ hS)) b).2 h.2

/-- every animal is a list of rows -/
theorem rep {P : Finset Cell} (h : Connected Adj4 P) {b : ℤ} (h1 : ∀ c ∈ P, b ≤ c.2) (h2 : ∃ c ∈ P, c.2 = b) : ∃ S₀ L, Val S₀ L ∧ P = cel b (S₀ :: L) := by
  obtain ⟨c₀, hc₀, hb⟩ := h2
  obtain ⟨c₁, hc₁, hmax⟩ := P.exists_max_image Prod.snd h.1
  set n := (c₁.2 - b).toNat with hn
  have hbc := h1 c₁ hc₁
  let M : List (Finset ℤ) := (List.range (n + 1)).map fun i : ℕ => row P (b + (i : ℤ))
  have hM : P = cel b M := by
    ext c; rw [mem_cel]; constructor
    · intro hc
      have a1 := h1 c hc; have a2 := hmax c hc
      refine ⟨(c.2 - b).toNat, by simp [M]; omega, by omega, ?_⟩
      simp only [M, List.getElem_map, List.getElem_range]; rw [mem_row]
      have : b + ((c.2 - b).toNat : ℤ) = c.2 := by omega
      rw [this]; exact hc
    · rintro ⟨i, hi, e1, e2⟩
      simp only [M, List.getElem_map, List.getElem_range] at e2
      rw [mem_row, ← e1] at e2; exact e2
  have hne : ∀ S ∈ M, S.Nonempty := fun S hS => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hS
    have hi := List.mem_range.1 hi
    obtain ⟨c, hc, e⟩ := con_rows h hc₀ hc₁ (y := b + i) (by omega) (by omega)
    exact ⟨c.1, mem_row.2 (by rw [← e]; exact hc)⟩
  obtain ⟨S₀, L, hSL⟩ : ∃ S₀ L, M = S₀ :: L := ⟨_, _, by simp only [M]; rw [List.range_succ_eq_map, List.map_cons]⟩
  rw [hSL] at hM hne
  have h0 := hne S₀ (by simp)
  have hL : ∀ S ∈ L, S.Nonempty := fun S hS => hne S (by simp [hS])
  exact ⟨S₀, L, ⟨h0, (sem h0 hL b).1 (hM ▸ h)⟩, hM⟩

theorem cel_low {S₀ : Finset ℤ} (h : S₀.Nonempty) (L : List (Finset ℤ)) (b : ℤ) : (∀ c ∈ cel b (S₀ :: L), b ≤ c.2) ∧ ∃ c ∈ cel b (S₀ :: L), c.2 = b := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨i, -, h1, -⟩ := mem_cel.1 hc; omega
  · obtain ⟨x, hx⟩ := h; exact ⟨(x, b), mem_union_left _ (mem_image.2 ⟨x, hx, rfl⟩), rfl⟩

/-- the top row -/
theorem spp_rn (S₀ : Finset ℤ) (L : List (Finset ℤ)) : spp (rn (ini S₀) L) = (((S₀ :: L))[L.length]?).getD ∅ := by
  induction L using List.reverseRecOn with
  | nil => simp [rn, ini, spp_nx]
  | append_singleton L S ih => rw [rn_append]; change spp (nx _ S) = _; rw [spp_nx]; simp

/-! ### the splitting at a marked row -/

/-- an animal as a list, cut above a row that contains 0 -/
abbrev TX := {x : Finset ℤ × List (Finset ℤ) × List (Finset ℤ) // Val x.1 (x.2.1 ++ x.2.2) ∧ (0 : ℤ) ∈ spp (rn (ini x.1) x.2.1)}

def txP (x : TX) : Finset Cell := cel (-(x.1.2.1.length : ℤ)) (x.1.1 :: (x.1.2.1 ++ x.1.2.2))

theorem txP_mem (x : TX) : Connected Adj4 (txP x) ∧ (0, 0) ∈ txP x := by
  refine ⟨x.2.1.con _, ?_⟩
  have h := x.2.2; rw [spp_rn] at h
  have h2 : (0 : ℤ) = -(x.1.2.1.length : ℤ) + (x.1.2.1.length : ℕ) := by ring
  have h3 : (0 : ℤ) ∈ row (txP x) (-(x.1.2.1.length : ℤ) + (x.1.2.1.length : ℕ)) := by
    unfold txP; rw [row_cel, ← List.cons_append, List.getElem?_append_left (by simp)]; exact h
  rw [← h2] at h3; exact mem_row.1 h3

theorem txP_bij : Function.Bijective fun x : TX => (⟨txP x, txP_mem x⟩ : {P : Finset Cell // Connected Adj4 P ∧ (0, 0) ∈ P}) := by
  constructor
  · rintro ⟨⟨S, L, L'⟩, h1, h2⟩ ⟨⟨S₂, L₂, L₂'⟩, h3, h4⟩ he
    have he := congrArg Subtype.val he
    simp only [txP] at he
    obtain ⟨a1, c, hc, a2⟩ := cel_low h1.1 (L ++ L') (-(L.length : ℤ)); obtain ⟨b1, d, hd, b2⟩ := cel_low h3.1 (L₂ ++ L₂') (-(L₂.length : ℤ))
    have k1 := b1 c (he ▸ hc); have k2 := a1 d (he ▸ hd)
    have hlen : L.length = L₂.length := by omega
    rw [hlen] at he
    have := cel_inj h1.ne h3.ne he
    obtain ⟨rfl, h5⟩ := List.cons.inj this
    obtain ⟨rfl, rfl⟩ := List.append_inj h5 hlen
    rfl
  · rintro ⟨P, hP, h0⟩
    obtain ⟨c, hc, hmin⟩ := P.exists_min_image Prod.snd hP.1
    obtain ⟨S₀, L, hv, e⟩ := rep hP (b := c.2) hmin ⟨c, hc, rfl⟩
    have hc0 : c.2 ≤ 0 := hmin _ h0
    set j := (-c.2).toNat with hj
    have hcj : c.2 = -(j : ℤ) := by omega
    have hjL : j ≤ L.length := by
      rw [e] at h0; obtain ⟨i, hi, h1, -⟩ := mem_cel.1 h0
      simp only at h1; simp at hi; omega
    have hlen : (L.take j).length = j := by simp [hjL]
    refine ⟨⟨(S₀, L.take j, L.drop j), by simp only; rw [List.take_append_drop]; exact hv, ?_⟩, ?_⟩
    · simp only; rw [spp_rn, hlen]
      have h1 : (0 : ℤ) ∈ row P (c.2 + j) := by rw [mem_row, hcj, neg_add_cancel]; exact h0
      rw [e, row_cel] at h1
      have h2 : (S₀ :: L.take j)[j]? = (S₀ :: L)[j]? := by
        have : S₀ :: L = (S₀ :: L.take j) ++ L.drop j := by rw [List.cons_append, List.take_append_drop]
        rw [this, List.getElem?_append_left (by simp [hjL])]
      rw [h2]; exact h1
    · apply Subtype.ext; simp only [txP]; rw [hlen, List.take_append_drop, ← hcj]; exact e.symm

theorem txP_card (x : TX) : (txP x).card = x.1.1.card + wt x.1.2.1 + wt x.1.2.2 := by
  unfold txP; rw [cel_card]; change wt _ = _; rw [wt_cons, wt_append, add_assoc]

theorem txP_row (x : TX) (t : ℕ) : row (txP x) t = ((x.1.1 :: (x.1.2.1 ++ x.1.2.2))[x.1.2.1.length + t]?).getD ∅ := by
  unfold txP; rw [← row_cel (b := -(x.1.2.1.length : ℤ))]; congr 1; push_cast; ring

/-! ### monotonicity in the state -/

theorem LkT.mono {R R' : Rel2} (h : R ⊆ R') {S : Finset ℤ} {x y : ℤ} (hl : LkT R S x y) : LkT R' S x y := by
  induction hl with
  | refl => exact .refl
  | tail _ h1 ih => exact ih.tail ⟨h1.1, h1.2.1, by rcases h1.2.2 with h2 | h2 | h2; exacts [Or.inl h2, Or.inr (Or.inl h2), Or.inr (Or.inr (h h2))]⟩
theorem nx_mono {R R' : Rel2} (h : R ⊆ R') (S : Finset ℤ) : nx R S ⊆ nx R' S := fun ⟨x, y⟩ hp => by
  have := mem_nx.1 hp; exact mem_nx.2 ⟨this.1, this.2.1, this.2.2.mono h⟩

theorem mono_same {R R' : Rel2} (h : R ⊆ R') (hs : spp R = spp R') {L : List (Finset ℤ)} (ho : Ok R L) (h1 : One (rn R L)) : Ok R' L ∧ One (rn R' L) := by
  induction L generalizing R R' with
  | nil => exact ⟨trivial, fun x hx y hy => h (h1 x (by change x ∈ spp R; rw [hs]; exact hx) y (by change y ∈ spp R; rw [hs]; exact hy))⟩
  | cons S L ih =>
    obtain ⟨a, b⟩ := ih (nx_mono h S) (by rw [spp_nx, spp_nx]) ho.2 h1
    exact ⟨⟨fun x hx => by obtain ⟨y, hy, hxy⟩ := ho.1 x (hs ▸ hx); exact ⟨y, hy, h hxy⟩, a⟩, b⟩

/-- an interval is one block -/
theorem ini_Icc (a b : ℤ) : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (x, y) ∈ ini (Icc a b) := by
  have key : ∀ (n : ℕ) (x : ℤ), x ∈ Icc a b → x + n ∈ Icc a b → LkT ∅ (Icc a b) x (x + n) := fun n => by
    induction n with
    | zero => intro x _ _; simp; exact .refl
    | succ n ih =>
      intro x h1 h2
      rw [mem_Icc] at h1 h2; push_cast at h2
      refine (ih x (mem_Icc.2 h1) (mem_Icc.2 ⟨by omega, by omega⟩)).tail ⟨mem_Icc.2 ⟨by omega, by omega⟩, mem_Icc.2 ⟨by push_cast; omega, by push_cast; omega⟩, Or.inr (Or.inl (by push_cast; ring))⟩
  intro x hx y hy
  refine mem_nx.2 ⟨hx, hy, ?_⟩
  rcases le_total x y with h | h
  · have := key (y - x).toNat x hx (by rw [show x + ((y - x).toNat : ℤ) = y by omega]; exact hy)
    rwa [show x + ((y - x).toNat : ℤ) = y by omega] at this
  · have := key (x - y).toNat y hy (by rw [show y + ((x - y).toNat : ℤ) = x by omega]; exact hx)
    rw [show y + ((x - y).toNat : ℤ) = x by omega] at this
    exact this.symm fun _ _ h => by simp at h

/-- a future of a state is a future of an interval that contains the state -/
theorem to_Icc {R : Rel2} (h : IsSt R) {a b : ℤ} (hab : ∀ x ∈ spp R, x ∈ Icc a b) {L : List (Finset ℤ)} (ho : Ok R L) (h1 : One (rn R L)) : Val (Icc a b) L := by
  have hR : R ⊆ ini (Icc a b) := fun ⟨x, y⟩ hp => ini_Icc a b x (hab x (h.mem hp).1) y (hab y (h.mem hp).2)
  obtain ⟨x, hx⟩ : ∃ x, x ∈ spp R := by obtain ⟨⟨u, v⟩, hp⟩ := h.ne; exact ⟨u, (h.mem hp).1⟩
  refine ⟨⟨x, hab x hx⟩, ?_⟩
  cases L with
  | nil =>
    refine ⟨trivial, fun u hu v hv => ?_⟩
    change u ∈ spp (nx _ _) at hu; change v ∈ spp (nx _ _) at hv
    rw [spp_nx] at hu hv; exact ini_Icc a b u hu v hv
  | cons S L =>
    obtain ⟨y, hy, hxy⟩ := ho.1 x hx
    have ht : Tc (ini (Icc a b)) S := fun u hu => by
      change u ∈ spp (nx _ _) at hu; rw [spp_nx] at hu
      exact ⟨y, hy, ini_Icc a b u hu y (hab y (h.mem hxy).2)⟩
    obtain ⟨a1, a2⟩ := mono_same (nx_mono hR S) (by rw [spp_nx, spp_nx]) ho.2 h1
    exact ⟨⟨ht, a1⟩, a2⟩

end Fences.LS
