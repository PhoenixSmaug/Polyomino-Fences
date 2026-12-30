import Fences.OneArc

/-!
# Correctness of step 1 (Lemma 7, budget, and the listing of the selections)

`interval_sound`: if `interval` evaluates to `true` for `[l,u]`, then every selection of options with `l ≤ G ≤ u`, `ΣD = 4`,
`ΣB` even and enough area leads to a multiset that is excluded by `exclA`.
-/

namespace Fences

def CovS (S : List St) (code : ℕ) (D : ℤ) (B : ℕ) (d p : ℤ) : Prop :=
  ∃ s ∈ S, s.code = code ∧ s.D = D ∧ s.B = B ∧ d ≤ s.d ∧ s.p ≤ p

theorem covS_cons {S : List St} {a : St} {code : ℕ} {D : ℤ} {B : ℕ} {d p : ℤ} : CovS (a :: S) code D B d p ↔
    (a.code = code ∧ a.D = D ∧ a.B = B ∧ d ≤ a.d ∧ a.p ≤ p) ∨ CovS S code D B d p := by simp [CovS]

theorem mrgS_cov (code : ℕ) (D : ℤ) (B : ℕ) (d p : ℤ) : ∀ as bs : List St,
    CovS as code D B d p ∨ CovS bs code D B d p → CovS (mrgS as bs) code D B d p := by
  intro as
  induction as with
  | nil => intro bs h; simpa [mrgS, CovS] using h
  | cons a as ih =>
      intro bs
      show _ → CovS (mrgS.go a as (mrgS as) bs) code D B d p
      induction bs with
      | nil => intro h; simpa [mrgS.go, CovS] using h
      | cons b bs ihb =>
          intro h
          unfold mrgS.go
          split_ifs with h1 h2
          · rw [covS_cons] at h ⊢
            rcases h with (h | h) | h
            · exact .inl h
            · exact .inr (ih _ (.inl h))
            · exact .inr (ih _ (.inr h))
          · simp only [St.same, Bool.and_eq_true, decide_eq_true_eq] at h2
            obtain ⟨⟨e1, e2⟩, e3⟩ := h2
            rw [covS_cons, covS_cons] at h; rw [covS_cons]
            rcases h with (h | h) | (h | h)
            · exact .inl ⟨h.1, h.2.1, h.2.2.1, le_max_of_le_left h.2.2.2.1, min_le_of_left_le h.2.2.2.2⟩
            · exact .inr (ih _ (.inl h))
            · exact .inl ⟨e1.trans h.1, e2.trans h.2.1, e3.trans h.2.2.1, le_max_of_le_right h.2.2.2.1, min_le_of_right_le h.2.2.2.2⟩
            · exact .inr (ih _ (.inr h))
          · rw [covS_cons (S := bs)] at h; rw [covS_cons]
            rcases h with h | (h | h)
            · exact .inr (ihb (.inl h))
            · exact .inl h
            · exact .inr (ihb (.inr h))

theorem foldlS_cov {α : Type} (g : α → List St) (code : ℕ) (D : ℤ) (B : ℕ) (d p : ℤ) : ∀ (qs : List α) (acc : List St),
    (CovS acc code D B d p ∨ ∃ q ∈ qs, CovS (g q) code D B d p) →
      CovS (qs.foldl (fun acc q => mrgS acc (g q)) acc) code D B d p := by
  intro qs
  induction qs with
  | nil => intro acc h; simpa using h
  | cons q qs ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      rcases h with h | ⟨q', hq', h⟩
      · exact .inl (mrgS_cov _ _ _ _ _ _ _ (.inl h))
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · exact .inl (mrgS_cov _ _ _ _ _ _ _ (.inr h))
        · exact .inr ⟨q', hq', h⟩

/-- `S` covers the total of the options in `a` with price `p` -/
def Cov (S : List St) (a : List SO) (p : ℤ) : Prop :=
  CovS S (a.map (·.code)).sum (a.map (·.D)).sum ((a.map (·.B)).sum % 2) (a.map (·.d)).sum p

abbrev price (lam : ℤ) (b o : SO) : ℤ := b.score lam - o.score lam

theorem stepS_mono {lam bud : ℤ} {phi : ℤ → ℕ → ℤ} {b : SO} {devs : List SO} {S : List St} {a : List SO} {p : ℤ}
    (h : Cov S a p) : Cov (stepS lam bud phi b devs S) a p := foldlS_cov _ _ _ _ _ _ _ _ (.inl h)

theorem stepS_move {lam bud : ℤ} {phi : ℤ → ℕ → ℤ} {b o : SO} {devs : List SO} {S : List St} {pre rem : List SO} {p : ℤ}
    (h : Cov S (pre ++ b :: rem) p) (ho : o ∈ devs)
    (hb : p + price lam b o + phi (4 - ((pre ++ o :: rem).map (·.D)).sum) (((pre ++ o :: rem).map (·.B)).sum % 2) ≤ bud) :
    Cov (stepS lam bud phi b devs S) (pre ++ o :: rem) (p + price lam b o) := by
  refine foldlS_cov _ _ _ _ _ _ _ _ (.inr ⟨o, ho, ?_⟩)
  obtain ⟨s, hs, h1, h2, h3, h4, h5⟩ := h
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at *
  refine ⟨s.move lam b o, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.mem_filterMap]
    refine ⟨s, hs, ?_⟩
    rw [ite_eq_left]
    have e1 : (s.move lam b o).D = (pre.map (·.D)).sum + (o.D + (rem.map (·.D)).sum) := by
      simp only [St.move, h2]; ring
    have e2 : (s.move lam b o).B = ((pre.map (·.B)).sum + (o.B + (rem.map (·.B)).sum)) % 2 := by
      simp only [St.move, h3]; omega
    have e3 : (s.move lam b o).p ≤ p + price lam b o := by simp only [St.move, price]; linarith
    rw [e1, e2]; linarith
  · simp only [St.move, h1]; omega
  · simp only [St.move, h2]; ring
  · simp only [St.move, h3]; omega
  · simp only [St.move]; linarith
  · simp only [St.move, price]; linarith

theorem cov_perm {S : List St} {a a' : List SO} {p : ℤ} (h : a.Perm a') (hc : Cov S a p) : Cov S a' p := by
  unfold Cov at *
  rwa [← (h.map _).sum_eq, ← (h.map _).sum_eq, ← (h.map _).sum_eq, ← (h.map _).sum_eq]

/-- condition for keeping the state in which the options `a` are chosen -/
def Keep (phi : ℤ → ℕ → ℤ) (bud : ℤ) (a : List SO) (p : ℤ) : Prop :=
  p + phi (4 - (a.map (·.D)).sum) ((a.map (·.B)).sum % 2) ≤ bud

theorem iterS_cov {lam bud : ℤ} {phi : ℤ → ℕ → ℤ} {b : SO} {devs : List SO} : ∀ (m : ℕ) (l : List SO) (S : List St)
    (pre rem : List SO) (p : ℤ), l.length ≤ m → (∀ o ∈ l, o = b ∨ o ∈ devs) →
    Cov S (pre ++ (List.replicate l.length b ++ rem)) p →
    (∀ l₁ l₂, l = l₁ ++ l₂ → Keep phi bud (pre ++ (l₁ ++ (List.replicate l₂.length b ++ rem))) (p + (l₁.map (price lam b)).sum)) →
    Cov (iterS (stepS lam bud phi b devs) m S) (pre ++ (l ++ rem)) (p + (l.map (price lam b)).sum) := by
  intro m
  -- the case in which a step changes nothing
  have stable : ∀ (l : List SO) (S : List St) (pre rem : List SO) (p : ℤ), stepS lam bud phi b devs S = S →
      (∀ o ∈ l, o = b ∨ o ∈ devs) → Cov S (pre ++ (List.replicate l.length b ++ rem)) p →
      (∀ l₁ l₂, l = l₁ ++ l₂ → Keep phi bud (pre ++ (l₁ ++ (List.replicate l₂.length b ++ rem))) (p + (l₁.map (price lam b)).sum)) →
      Cov S (pre ++ (l ++ rem)) (p + (l.map (price lam b)).sum) := by
    intro l
    induction l with
    | nil => intro S pre rem p _ _ h _; simpa using h
    | cons o l ih =>
        intro S pre rem p hS ho h hk
        have h1 : Cov S (pre ++ o :: (List.replicate l.length b ++ rem)) (p + price lam b o) := by
          rcases ho o (by simp) with rfl | hd
          · simpa [price, List.replicate_succ] using h
          · rw [← hS]
            refine stepS_move (by simpa [List.replicate_succ] using h) hd ?_
            have := hk [o] l rfl
            simpa [Keep] using this
        have h2 := ih S (pre ++ [o]) rem (p + price lam b o) hS (fun o' ho' => ho o' (List.mem_cons_of_mem _ ho')) (by simpa using h1)
          (fun l₁ l₂ e => by
            have := hk (o :: l₁) l₂ (by rw [e]; rfl)
            simpa [add_assoc] using this)
        simpa [add_assoc] using h2
  induction m with
  | zero =>
      intro l S pre rem p hl _ h _
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simpa [iterS] using h
  | succ m ih =>
      intro l S pre rem p hl ho h hk
      unfold iterS
      simp only
      split_ifs with hS
      · exact stable l S pre rem p hS ho h hk
      cases l with
      | nil => 
          have := ih [] (stepS lam bud phi b devs S) pre rem p (by simp) (by simp) (stepS_mono h) hk
          simpa using this
      | cons o l =>
          have h1 : Cov (stepS lam bud phi b devs S) (pre ++ o :: (List.replicate l.length b ++ rem)) (p + price lam b o) := by
            rcases ho o (by simp) with rfl | hd
            · have := stepS_mono (lam := lam) (bud := bud) (phi := phi) (b := o) (devs := devs) h
              simpa [price, List.replicate_succ] using this
            · refine stepS_move (by simpa [List.replicate_succ] using h) hd ?_
              have := hk [o] l rfl
              simpa [Keep] using this
          have h2 := ih l _ (pre ++ [o]) rem (p + price lam b o) (by simpa using hl) (fun o' ho' => ho o' (List.mem_cons_of_mem _ ho'))
            (by simpa using h1) (fun l₁ l₂ e => by
              have := hk (o :: l₁) l₂ (by rw [e]; rfl)
              simpa [add_assoc] using this)
          simpa [add_assoc] using h2

theorem bestO_ge (lam : ℤ) : ∀ (l : List SO) (b : SO), b.score lam ≤ (bestO lam b l).score lam ∧
    ∀ o ∈ l, o.score lam ≤ (bestO lam b l).score lam := by
  intro l
  induction l with
  | nil => intro b; simp [bestO]
  | cons a l ih =>
      intro b
      unfold bestO
      obtain ⟨h1, h2⟩ := ih (if b.score lam < a.score lam then a else b)
      have h3 : b.score lam ≤ (if b.score lam < a.score lam then a else b).score lam := by split_ifs <;> omega
      have h4 : a.score lam ≤ (if b.score lam < a.score lam then a else b).score lam := by split_ifs <;> omega
      refine ⟨h3.trans h1, fun o ho => ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      exacts [h4.trans h1, h2 o ho]

/-- the lower bound `phi` is valid for replacing `b` by `o` -/
def StepOK (phi : ℤ → ℕ → ℤ) (lam : ℤ) (b o : SO) : Prop :=
  0 ≤ price lam b o ∧ ∀ (D : ℤ) (B : ℕ), B < 2 → phi (D + (o.D - b.D)) ((B + (o.B + b.B)) % 2) ≤ phi D B + price lam b o

/-- the chosen options of the items: `l` for the item `i` -/
def Fits (lam : ℤ) (i : Item) (l : List SO) : Prop :=
  l.length = i.m ∧ ∀ o ∈ l, (o = i.b ∨ o ∈ i.devs) ∧ 0 ≤ price lam i.b o

abbrev bests (items : List Item) : List SO := items.flatMap fun i => List.replicate i.m i.b

def totalPrice (lam : ℤ) (items : List Item) (sel : List (List SO)) : ℤ :=
  (List.zipWith (fun i l => (l.map (price lam i.b)).sum) items sel).sum

abbrev Bound := ℤ → ℕ → ℤ

/-- `phi` is a valid lower bound for the price of a change that the items can still make; `r` = the items with a real choice and their bounds -/
inductive Chain (lam : ℤ) : List Item → List (Item × Bound) → Bound → Prop
  | nil {phi} : phi 0 0 ≤ 0 → Chain lam [] [] phi
  | skip {i items r phi} : i.devs = [] → Chain lam items r phi → Chain lam (i :: items) r phi
  | cons {i items r phi psi} : (∀ o ∈ i.devs, 0 ≤ price lam i.b o → StepOK phi lam i.b o) → (∀ D B, B < 2 → phi D B ≤ psi D B) →
      Chain lam items r psi → Chain lam (i :: items) ((i, phi) :: r) phi

theorem stepOK_self (phi : Bound) (lam : ℤ) (b : SO) : StepOK phi lam b b := by
  refine ⟨by simp [price], fun D B hB => ?_⟩
  have e : (B + (b.B + b.B)) % 2 = B := by omega
  rw [e]; simp [price]

theorem chain_list {phi : ℤ → ℕ → ℤ} {lam : ℤ} {b : SO} : ∀ (l : List SO) (D : ℤ) (B : ℕ), B < 2 → (∀ o ∈ l, StepOK phi lam b o) →
    0 ≤ (l.map (price lam b)).sum ∧
    phi (D + ((l.map (·.D)).sum - l.length * b.D)) ((B + ((l.map (·.B)).sum + l.length * b.B)) % 2) ≤ phi D B + (l.map (price lam b)).sum := by
  intro l
  induction l with
  | nil => intro D B hB _; simp [Nat.mod_eq_of_lt hB]
  | cons o l ih =>
      intro D B hB h
      obtain ⟨h1, h2⟩ := h o (by simp)
      obtain ⟨h3, h4⟩ := ih (D + (o.D - b.D)) ((B + (o.B + b.B)) % 2) (Nat.mod_lt _ (by norm_num)) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
      refine ⟨by simp only [List.map_cons, List.sum_cons]; linarith, ?_⟩
      have h5 := h2 D B hB
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have e1 : D + (o.D + (l.map (·.D)).sum - ((l.length + 1 : ℕ) : ℤ) * b.D) = D + (o.D - b.D) + ((l.map (·.D)).sum - l.length * b.D) := by
        push_cast; ring
      have e2 : (B + (o.B + (l.map (·.B)).sum + (l.length + 1) * b.B)) % 2 =
          ((B + (o.B + b.B)) % 2 + ((l.map (·.B)).sum + l.length * b.B)) % 2 := by
        rw [Nat.add_mul, one_mul]; generalize l.length * b.B = z; omega
      rw [e1, e2]; linarith

theorem totalPrice_cons (lam : ℤ) (i : Item) (items : List Item) (l : List SO) (sel : List (List SO)) :
    totalPrice lam (i :: items) (l :: sel) = (l.map (price lam i.b)).sum + totalPrice lam items sel := by simp [totalPrice]

theorem all_best {lam : ℤ} {i : Item} {l : List SO} (h : Fits lam i l) (hd : i.devs = []) :
    l = List.replicate l.length i.b := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun o ho => ?_⟩
  rcases (h.2 o ho).1 with h | h
  · exact h
  · rw [hd] at h; simp at h

theorem chain_items {lam : ℤ} {items : List Item} {r : List (Item × Bound)} {phi : Bound} (h : Chain lam items r phi) :
    ∀ sel : List (List SO), List.Forall₂ (Fits lam) items sel → 0 ≤ totalPrice lam items sel ∧
    phi ((sel.flatten.map (·.D)).sum - ((bests items).map (·.D)).sum) (((sel.flatten.map (·.B)).sum + ((bests items).map (·.B)).sum) % 2)
      ≤ totalPrice lam items sel := by
  induction h with
  | nil h0 => intro sel hs; cases hs; simpa [totalPrice, bests] using h0
  | @skip i items r phi hd _ ih =>
      intro sel hs
      cases hs with
      | @cons _ l _ sel h1 h2 =>
        obtain ⟨a1, a2⟩ := ih sel h2
        have hl := all_best h1 hd
        have hp : (l.map (price lam i.b)).sum = 0 := by rw [hl]; simp [price]
        rw [totalPrice_cons, hp, zero_add]
        refine ⟨a1, ?_⟩
        have e1 : (l.map (·.D)).sum = l.length * i.b.D := (congrArg (fun l : List SO => (l.map (·.D)).sum) hl).trans (by simp)
        have e2 : (l.map (·.B)).sum = l.length * i.b.B := (congrArg (fun l : List SO => (l.map (·.B)).sum) hl).trans (by simp)
        have e3 : (((l :: sel).flatten.map (·.D)).sum - ((bests (i :: items)).map (·.D)).sum) = ((sel.flatten.map (·.D)).sum - ((bests items).map (·.D)).sum) := by
          simp only [bests, List.flatten_cons, List.flatMap_cons, List.map_append, List.sum_append, e1, ← h1.1, List.map_replicate, List.sum_replicate, nsmul_eq_mul]; ring
        have e4 : (((l :: sel).flatten.map (·.B)).sum + ((bests (i :: items)).map (·.B)).sum) % 2 = ((sel.flatten.map (·.B)).sum + ((bests items).map (·.B)).sum) % 2 := by
          simp only [bests, List.flatten_cons, List.flatMap_cons, List.map_append, List.sum_append, e2, ← h1.1, List.map_replicate, List.sum_replicate, smul_eq_mul]
          generalize l.length * i.b.B = z; omega
        rw [e3, e4]; exact a2
  | @cons i items r phi psi hst hle _ ih =>
      intro sel hs
      cases hs with
      | @cons _ l _ sel h1 h2 =>
        obtain ⟨a1, a2⟩ := ih sel h2
        have hok : ∀ o ∈ l, StepOK phi lam i.b o := fun o ho => by
          rcases (h1.2 o ho).1 with rfl | h
          · exact stepOK_self _ _ _
          · exact hst o h (h1.2 o ho).2
        obtain ⟨b1, b2⟩ := chain_list l ((sel.flatten.map (·.D)).sum - ((bests items).map (·.D)).sum)
          (((sel.flatten.map (·.B)).sum + ((bests items).map (·.B)).sum) % 2) (Nat.mod_lt _ (by norm_num)) hok
        have b3 := hle ((sel.flatten.map (·.D)).sum - ((bests items).map (·.D)).sum) (((sel.flatten.map (·.B)).sum + ((bests items).map (·.B)).sum) % 2) (Nat.mod_lt _ (by norm_num))
        rw [totalPrice_cons]
        refine ⟨by linarith, ?_⟩
        have e3 : (((l :: sel).flatten.map (·.D)).sum - ((bests (i :: items)).map (·.D)).sum) =
            ((sel.flatten.map (·.D)).sum - ((bests items).map (·.D)).sum) + ((l.map (·.D)).sum - l.length * i.b.D) := by
          simp only [bests, List.flatten_cons, List.flatMap_cons, List.map_append, List.sum_append, ← h1.1, List.map_replicate, List.sum_replicate, nsmul_eq_mul]; ring
        have e4 : (((l :: sel).flatten.map (·.B)).sum + ((bests (i :: items)).map (·.B)).sum) % 2 =
            (((sel.flatten.map (·.B)).sum + ((bests items).map (·.B)).sum) % 2 + ((l.map (·.B)).sum + l.length * i.b.B)) % 2 := by
          simp only [bests, List.flatten_cons, List.flatMap_cons, List.map_append, List.sum_append, ← h1.1, List.map_replicate, List.sum_replicate, smul_eq_mul]
          generalize l.length * i.b.B = z; omega
        rw [e3, e4]; linarith

/-- the enumeration covers every selection within the budget -/
theorem run_cov {lam bud : ℤ} {items : List Item} {r : List (Item × Bound)} {phi : Bound} (h : Chain lam items r phi) :
    ∀ (sel : List (List SO)) (S : List St) (pre : List SO) (p : ℤ), List.Forall₂ (Fits lam) items sel → Cov S (pre ++ bests items) p →
    p + totalPrice lam items sel ≤ bud → ((pre ++ sel.flatten).map (·.D)).sum = 4 → ((pre ++ sel.flatten).map (·.B)).sum % 2 = 0 →
    Cov (r.foldl (fun S i => iterS (stepS lam bud i.2 i.1.b i.1.devs) i.1.m S) S) (pre ++ sel.flatten) (p + totalPrice lam items sel) := by
  induction h with
  | nil _ => intro sel S pre p hs hcov _ _ _; cases hs; simpa [totalPrice, bests] using hcov
  | @skip i items r phi hd _ ih =>
      intro sel S pre p hs hcov hbud hD hB
      cases hs with
      | @cons _ l _ sel h1 h2 =>
        have hl := all_best h1 hd
        have hp : (l.map (price lam i.b)).sum = 0 := by rw [hl]; simp [price]
        rw [totalPrice_cons, hp, zero_add] at hbud ⊢
        have hbests : bests (i :: items) = l ++ bests items := by
          conv_rhs => rw [hl]
          simp [bests, h1.1]
        rw [hbests] at hcov
        have := ih sel S (pre ++ l) p h2 (by simpa using hcov) hbud (by simpa using hD) (by simpa using hB)
        simpa using this
  | @cons i items r phi psi hst hle hrest ih =>
      intro sel S pre p hs hcov hbud hD hB
      cases hs with
      | @cons _ l _ sel h1 h2 =>
        rw [totalPrice_cons] at hbud ⊢
        have hbests : bests (i :: items) = List.replicate l.length i.b ++ bests items := by simp [bests, h1.1]
        rw [hbests] at hcov
        have key : Cov (iterS (stepS lam bud phi i.b i.devs) i.m S) (pre ++ (l ++ bests items)) (p + (l.map (price lam i.b)).sum) := by
          refine iterS_cov i.m l S pre (bests items) p h1.1.le (fun o ho => (h1.2 o ho).1) hcov ?_
          intro l₁ l₂ e
          subst e
          have hl2 : List.Forall₂ (Fits lam) ({ i with m := l₂.length } :: items) (l₂ :: sel) :=
            .cons ⟨rfl, fun o ho => h1.2 o (List.mem_append_right _ ho)⟩ h2
          have hc := (chain_items (Chain.cons (i := { i with m := l₂.length }) hst hle hrest) _ hl2).2
          rw [totalPrice_cons] at hc
          unfold Keep
          simp only [List.map_append, List.sum_append, List.flatten_cons, bests, List.flatMap_cons] at hc hD hB hbud ⊢
          have e2 : ((l₂.map (·.D)).sum + (sel.flatten.map (·.D)).sum - (((List.replicate l₂.length i.b).map (·.D)).sum + ((items.flatMap fun i => List.replicate i.m i.b).map (·.D)).sum))
              = 4 - ((pre.map (·.D)).sum + ((l₁.map (·.D)).sum + (((List.replicate l₂.length i.b).map (·.D)).sum + ((items.flatMap fun i => List.replicate i.m i.b).map (·.D)).sum))) := by
            rw [← hD]; ring
          have e3 : ((l₂.map (·.B)).sum + (sel.flatten.map (·.B)).sum + (((List.replicate l₂.length i.b).map (·.B)).sum + ((items.flatMap fun i => List.replicate i.m i.b).map (·.B)).sum)) % 2
              = ((pre.map (·.B)).sum + ((l₁.map (·.B)).sum + (((List.replicate l₂.length i.b).map (·.B)).sum + ((items.flatMap fun i => List.replicate i.m i.b).map (·.B)).sum))) % 2 := by
            omega
          rw [e2, e3] at hc
          linarith
        have h3 := ih sel _ (pre ++ l) (p + (l.map (price lam i.b)).sum) h2 (by simpa using key) (by linarith) (by simpa using hD) (by simpa using hB)
        rw [List.foldl_cons]
        simpa [add_assoc] using h3

/-- outside of the extended range the table depends only on the parity -/
theorem ixT_reduce (R : ℕ) (D : ℤ) : ∃ D' : ℤ, -(R : ℤ) - 40 ≤ D' ∧ D' ≤ (R : ℤ) + 40 ∧
    ∀ e : ℤ, -38 ≤ e → e ≤ 38 → ∀ B, ixT R (D + e) B = ixT R (D' + e) B := by
  by_cases h1 : D < -(R : ℤ) - 40
  · refine ⟨-(R : ℤ) - 39 - (-(R : ℤ) - 39 - D) % 2, by omega, by omega, fun e he1 he2 B => ?_⟩
    unfold ixT; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega
  by_cases h2 : (R : ℤ) + 40 < D
  · refine ⟨(R : ℤ) + 39 + (D - (R : ℤ) - 39) % 2, by omega, by omega, fun e he1 he2 B => ?_⟩
    unfold ixT; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega
  · exact ⟨D, by omega, by omega, fun _ _ _ _ => rfl⟩

theorem rangeB_spec {R : ℕ} {f : ℤ → ℕ → Bool} (h : rangeB R f = true) {D : ℤ} {B : ℕ} (hB : B < 2) (h1 : -(R : ℤ) - 40 ≤ D)
    (h2 : D ≤ (R : ℤ) + 40) : f D B = true := by
  have h1 := List.all_eq_true.mp h D (by rw [mem_irange]; omega)
  rw [Bool.and_eq_true] at h1
  have : B = 0 ∨ B = 1 := by omega
  rcases this with rfl | rfl; exacts [h1.1, h1.2]

def headT (t0 : Array ℤ) : List (Item × Array ℤ) → Array ℤ
  | [] => t0
  | (_, t) :: _ => t

theorem chain_of_its {lam : ℤ} {R : ℕ} {cap : ℤ} {t0 : Array ℤ} : ∀ (items : List Item) (its : List (Item × Array ℤ)),
    its.map Prod.fst = (items.filter fun i => !i.devs.isEmpty) → tablesOK lam R cap t0 its = true →
    Chain lam items (its.map fun q => (q.1, phiT R cap q.2)) (phiT R cap (headT t0 its)) := by
  intro items
  induction items with
  | nil =>
      intro its e h
      simp only [List.filter_nil, List.map_eq_nil_iff] at e
      subst e; refine .nil ?_; simpa [tablesOK, headT] using h
  | cons i items ih =>
      intro its e h
      by_cases hd : i.devs = []
      · have e' : (i :: items).filter (fun i => !i.devs.isEmpty) = items.filter fun i => !i.devs.isEmpty := by simp [hd]
        rw [e'] at e; exact .skip hd (ih its e h)
      · have e' : (i :: items).filter (fun i => !i.devs.isEmpty) = i :: items.filter fun i => !i.devs.isEmpty := by simp [hd]
        rw [e'] at e
        cases its with
        | nil => simp at e
        | cons q r =>
          obtain ⟨j, t⟩ := q
          simp only [List.map_cons, List.cons.injEq] at e
          obtain ⟨rfl, e⟩ := e
          simp only [tablesOK, Bool.and_eq_true] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          refine Chain.cons ?_ ?_ (ih r e h3)
          · intro o ho hp
            refine ⟨hp, fun D B hB => ?_⟩
            have h4 := List.all_eq_true.mp h1 (o.D - j.b.D, (o.B + j.b.B) % 2, price lam j.b o) (List.mem_map.mpr ⟨o, ho, rfl⟩)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
            obtain ⟨⟨e1, e2⟩, h4⟩ := h4
            obtain ⟨D', d1, d2, d3⟩ := ixT_reduce R D
            have h5 := rangeB_spec h4 hB d1 d2
            rw [decide_eq_true_eq] at h5
            simp only [Nat.add_mod_mod] at h5
            have d4 := d3 0 (by norm_num) (by norm_num) B
            rw [add_zero, add_zero] at d4
            unfold phiT at h5 ⊢
            simp only [headT]
            rw [d3 _ e1 e2, d4]; exact h5
          · intro D B hB
            obtain ⟨D', d1, d2, d3⟩ := ixT_reduce R D
            have d4 := d3 0 (by norm_num) (by norm_num) B
            rw [add_zero, add_zero] at d4
            have h5 := rangeB_spec h2 hB d1 d2
            rw [decide_eq_true_eq] at h5
            show phiT R cap t D B ≤ phiT R cap (headT t0 r) D B
            unfold phiT at h5 ⊢; rw [d4]
            refine h5.trans (le_of_eq ?_)
            cases r <;> rfl

theorem tables_fst (lam : ℤ) (R : ℕ) (cap : ℤ) (t0 : Array ℤ) : ∀ l : List Item, (tables lam R cap t0 l).2.map Prod.fst = l := by
  intro l; induction l with
  | nil => rfl
  | cons i l ih => simp [tables, ih]

theorem sum_score (lam : ℤ) (l : List SO) : (l.map (·.score lam)).sum = lam * (l.map fun o => (o.g : ℤ)).sum + (l.map (·.y)).sum := by
  induction l with
  | nil => simp
  | cons o l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; simp only [SO.score]; ring

/-- step 1 is complete for `l ≤ G ≤ u` -/
def IntervalOK (P : Par) (A : ℕ) (tys : List (ℕ × List SO)) (dd l u : ℤ) : Prop :=
  ∀ sel : List (List SO), List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ o ∈ l, o ∈ ty.2) tys sel →
    (sel.flatten.map (·.D)).sum = 4 → (sel.flatten.map (·.B)).sum % 2 = 0 →
    64 * P.H * P.T ≤ (l + u) * (sel.flatten.map fun o => (o.g : ℤ)).sum - l * u + (sel.flatten.map (·.y)).sum + 8 * P.H * dd + 32 * P.H * P.mu →
    ∃ d, (sel.flatten.map (·.d)).sum + dd ≤ d ∧
      ∃ lam, exclA (decodeCode P.bits A (sel.flatten.map (·.code)).sum) d P.T lam = true

def budget (P : Par) (tys : List (ℕ × List SO)) (dd l u : ℤ) : ℤ :=
  (tys.map fun ty => (ty.1 : ℤ) * (bestO (l + u) (ty.2.headD default) ty.2).score (l + u)).sum + 8 * P.H * dd + 32 * P.H * P.mu - l * u - 64 * P.H * P.T

def startS (items : List Item) : St := ⟨(items.map fun i => i.m * i.b.code).sum, (items.map fun i => (i.m : ℤ) * i.b.D).sum,
    (items.map fun i => i.m * i.b.B).sum % 2, (items.map fun i => (i.m : ℤ) * i.b.d).sum, 0⟩

/-- step 1 for arbitrary valid lower bounds; `r` = the items with a real choice and their bounds, `S` = the final list of states -/
theorem interval_core {P : Par} {A : ℕ} {tys : List (ℕ × List SO)} {dd l u : ℤ} {r : List (Item × Bound)} {S : List St}
    (h : ¬ budget P tys dd l u < 0 → (∃ phi, Chain (l + u) (tys.map (mkItem (l + u) (budget P tys dd l u))) r phi) ∧
      r.foldl (fun S i => iterS (stepS (l + u) (budget P tys dd l u) i.2 i.1.b i.1.devs) i.1.m S)
        [startS (tys.map (mkItem (l + u) (budget P tys dd l u)))] = S ∧
      ∀ s ∈ S, s.D = 4 → s.B = 0 → ∃ lam, exclA (decodeCode P.bits A s.code) (s.d + dd) P.T lam = true) :
    IntervalOK P A tys dd l u := by
  intro sel hsel hD hB hT
  set lam := l + u with hlam
  set base := (tys.map fun ty => (ty.1 : ℤ) * (bestO lam (ty.2.headD default) ty.2).score lam).sum with hbase
  set bud := base + 8 * P.H * dd + 32 * P.H * P.mu - l * u - 64 * P.H * P.T with hbud
  set items := tys.map (mkItem lam bud) with hitems
  -- the total price
  have hprice : totalPrice lam items sel = base - (sel.flatten.map (·.score lam)).sum := by
    rw [hbase, hitems]
    clear hbase hitems hbud hD hB hT h
    generalize bud = bd
    induction hsel with
    | nil => simp [totalPrice]
    | @cons ty l tys sel h1 _ ih =>
        simp only [totalPrice, List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append] at ih ⊢
        rw [ih]
        have : ∀ l : List SO, (l.map (price lam (mkItem lam bd ty).b)).sum = l.length * (bestO lam (ty.2.headD default) ty.2).score lam - (l.map (·.score lam)).sum := by
          intro l; induction l with
          | nil => simp
          | cons o l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; simp only [price, mkItem]; ring
        rw [this, h1.1]; ring
  have htot : totalPrice lam items sel ≤ bud := by
    rw [hprice, sum_score, hbud]; linarith
  -- prices are nonnegative
  have hpos : ∀ ty ∈ tys, ∀ o ∈ ty.2, 0 ≤ price lam (mkItem lam bud ty).b o := fun ty _ o ho =>
    sub_nonneg.mpr ((bestO_ge lam ty.2 _).2 o ho)
  have hpart : ∀ (tys : List (ℕ × List SO)) (sel : List (List SO)), List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ o ∈ l, o ∈ ty.2) tys sel →
      0 ≤ totalPrice lam (tys.map (mkItem lam bud)) sel ∧
      (totalPrice lam (tys.map (mkItem lam bud)) sel ≤ bud → List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ o ∈ l, o ∈ ty.2 ∧ price lam (mkItem lam bud ty).b o ≤ bud) tys sel) := by
    intro tys sel h
    induction h with
    | nil => simp [totalPrice]
    | @cons ty l tys sel h1 _ ih =>
        have hp : ∀ o ∈ l, 0 ≤ price lam (mkItem lam bud ty).b o := fun o ho => sub_nonneg.mpr ((bestO_ge lam ty.2 _).2 o (h1.2 o ho))
        have hs : 0 ≤ (l.map (price lam (mkItem lam bud ty).b)).sum := List.sum_nonneg (by
          intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx; exact hp o ho)
        have e : totalPrice lam ((ty :: tys).map (mkItem lam bud)) (l :: sel) = (l.map (price lam (mkItem lam bud ty).b)).sum + totalPrice lam (tys.map (mkItem lam bud)) sel := by
          simp [totalPrice]
        rw [e]
        refine ⟨by linarith [ih.1], fun h => .cons ⟨h1.1, fun o ho => ⟨h1.2 o ho, ?_⟩⟩ (ih.2 (by linarith))⟩
        have : price lam (mkItem lam bud ty).b o ≤ (l.map (price lam (mkItem lam bud ty).b)).sum := List.single_le_sum (by
          intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx; exact hp o ho) _ (List.mem_map_of_mem ho)
        linarith [ih.1]
  have hsel' := (hpart tys sel hsel).2 htot
  have hbud0 : ¬ bud < 0 := by have := (hpart tys sel hsel).1; rw [← hitems] at this; linarith
  have hbb : budget P tys dd l u = bud := by rw [hbud, hbase, hlam]; rfl
  rw [hbb] at h
  obtain ⟨⟨phi, hchain⟩, hfold, hall⟩ := h hbud0
  rw [← hitems] at hchain hfold
  have hfits : List.Forall₂ (Fits lam) items sel := by
    have gen : ∀ (tys' : List (ℕ × List SO)) (sel' : List (List SO)), List.Forall₂ (fun ty l => l.length = ty.1 ∧
        ∀ o ∈ l, o ∈ ty.2 ∧ price lam (mkItem lam bud ty).b o ≤ bud) tys' sel' → (∀ ty ∈ tys', ty ∈ tys) →
        List.Forall₂ (Fits lam) (tys'.map (mkItem lam bud)) sel' := by
      intro tys' sel' h'
      induction h' with
      | nil => intro _; exact .nil
      | @cons ty l tys' sel' h1 _ ih =>
          intro hmem
          refine .cons ⟨h1.1, fun o ho => ?_⟩ (ih fun ty h => hmem ty (List.mem_cons_of_mem _ h))
          obtain ⟨ho1, ho2⟩ := h1.2 o ho
          refine ⟨?_, hpos ty (hmem ty (by simp)) o ho1⟩
          by_cases he : o = (mkItem lam bud ty).b
          · exact .inl he
          · right
            refine List.mem_filter.mpr ⟨ho1, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ho2, he⟩
    exact gen tys sel hsel' fun _ h => h
  have hs0 : Cov [startS items] ([] ++ bests items) 0 := by
    have e : ((bests items).map (·.code)).sum = (items.map fun i => i.m * i.b.code).sum ∧ ((bests items).map (·.D)).sum = (items.map fun i => (i.m : ℤ) * i.b.D).sum ∧
        ((bests items).map (·.B)).sum = (items.map fun i => i.m * i.b.B).sum ∧ ((bests items).map (·.d)).sum = (items.map fun i => (i.m : ℤ) * i.b.d).sum := by
      clear hfits hchain hfold hall htot hprice hitems
      induction items with
      | nil => simp [bests]
      | cons i items ih =>
          obtain ⟨a, b, c, d⟩ := ih
          simp only [bests, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at a b c d ⊢
          rw [a, b, c, d]; simp
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [List.nil_append]
    exact ⟨e.1.symm, e.2.1.symm, by rw [e.2.2.1]; rfl, e.2.2.2.le, le_rfl⟩
  obtain ⟨s, hs, e1, e2, e3, e4, _⟩ := run_cov (bud := bud) hchain sel _ [] 0 hfits hs0 (by linarith) (by simpa using hD) (by simpa using hB)
  simp only [List.nil_append] at e1 e2 e3 e4
  rw [hfold] at hs
  obtain ⟨lm, hlm⟩ := hall s hs (e2.trans hD) (e3.trans hB)
  refine ⟨s.d + dd, by linarith, lm, ?_⟩
  rw [← e1]; exact hlm

theorem interval_sound {P : Par} {A R : ℕ} {cert : List (List Cls × List ℤ)} {tys : List (ℕ × List SO)} {dd l u : ℤ}
    (h : (interval P A R cert tys dd l u).1 = true) {sel : List (List SO)}
    (hsel : List.Forall₂ (fun ty l => l.length = ty.1 ∧ ∀ o ∈ l, o ∈ ty.2) tys sel)
    (hD : (sel.flatten.map (·.D)).sum = 4) (hB : (sel.flatten.map (·.B)).sum % 2 = 0)
    (hT : 64 * P.H * P.T ≤ (l + u) * (sel.flatten.map fun o => (o.g : ℤ)).sum - l * u + (sel.flatten.map (·.y)).sum + 8 * P.H * dd + 32 * P.H * P.mu) :
    ∃ d, (sel.flatten.map (·.d)).sum + dd ≤ d ∧
      ∃ lam, exclA (decodeCode P.bits A (sel.flatten.map (·.code)).sum) d P.T lam = true := by
  let bu := budget P tys dd l u
  let t0 : Array ℤ := (Array.replicate (4 * R + 4) (bu + 1)).setIfInBounds (2 * R) 0
  let its := (tables (l + u) R (bu + 1) t0 ((tys.map (mkItem (l + u) bu)).filter fun i => !i.devs.isEmpty)).2
  let r : List (Item × Bound) := its.map fun q => (q.1, phiT R (bu + 1) q.2)
  refine interval_core (r := r)
    (S := r.foldl (fun S i => iterS (stepS (l + u) bu i.2 i.1.b i.1.devs) i.1.m S) [startS (tys.map (mkItem (l + u) bu))])
    (fun hb => ?_) sel hsel hD hB hT
  unfold interval at h
  simp only at h
  change (if budget P tys dd l u < 0 then _ else _ : Bool × ℕ × ℕ).1 = true at h
  rw [ite_eq_right hb] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨⟨_, chain_of_its _ _ (tables_fst _ _ _ _ _) h.1⟩, rfl, fun s hs h1 h2 => ⟨lookupLam cert (decodeCode P.bits A s.code), ?_⟩⟩
  simp only [r, List.foldl_map] at hs
  have := List.all_eq_true.mp h.2 s hs
  simpa [h1, h2] using this

end Fences
