import Fences.ComputeOne
import Fences.ComputeFour

/-!
# The programs that Lean evaluates, second part: enumeration of the multisets, complete check for small `n` (definitions only)
-/

namespace Fences

/-! ### Step 1: all selections within the budget -/

/-- an option prepared for scoring: `y = 8H(d - mu D)`, `code` = digit of its class -/
structure SO where
  g : Nat
  y : Int
  code : Nat
  D : Int
  B : Nat
  d : Int
deriving Repr, Inhabited, DecidableEq

structure Par where
  L : List Cls
  H : Nat
  mu : Int
  bits : Nat
  T : Nat

def gOf (L : List Cls) (a c : Nat) : Nat := (L.map fun w => w.m * phiC a c w.a w.c).sum

def idx (a c : Nat) : Nat := a * (a + 1) / 2 + c

def Par.so (P : Par) (t : Tup) : SO :=
  ⟨gOf P.L t.a t.c, 8 * P.H * (t.d - P.mu * t.D), if t.a = 0 then 0 else 2 ^ (P.bits * idx t.a t.c), t.D, t.B, t.d⟩

def SO.score (lam : Int) (o : SO) : Int := lam * o.g + o.y

/-- a state of the enumeration; `p` = used budget -/
structure St where
  code : Nat
  D : Int
  B : Nat
  d : Int
  p : Int
deriving Repr, Inhabited, DecidableEq

def St.lt (a b : St) : Bool := a.code < b.code || (a.code = b.code && (a.D < b.D || (a.D = b.D && a.B < b.B)))
def St.same (a b : St) : Bool := a.code = b.code && a.D = b.D && a.B = b.B

def mrgS : List St → List St → List St
  | [] => id
  | a :: as =>
      let f := mrgS as
      let rec go : List St → List St
        | [] => a :: as
        | b :: bs =>
            if a.lt b then a :: f (b :: bs)
            else if a.same b then ⟨a.code, a.D, a.B, max a.d b.d, min a.p b.p⟩ :: f bs
            else b :: go bs
      go

/-- the best option of a type for `lam` -/
def bestO (lam : Int) : SO → List SO → SO
  | b, [] => b
  | b, o :: l => bestO lam (if b.score lam < o.score lam then o else b) l

/-- index in the table: `[-R,R] × {0,1}`, and two entries for all `D` outside of this range (by the parity of `D + B`;
most cheap exchanges keep this parity) -/
def ixT (R : Int) (D : Int) (B : Nat) : Nat := if D < -R ∨ R < D then (4 * R + 2).toNat + (D.natAbs + B) % 2 else (D + R).toNat * 2 + B

/-- lower bound for the price of a change of `(ΣD, ΣB)` -/
def phiT (R : Int) (cap : Int) (t : Array Int) (D : Int) (B : Nat) : Int := t.getD (ixT R D B) cap

/-- the state after replacing the best option `b` of a piece by `o` -/
def St.move (lam : Int) (b o : SO) (s : St) : St :=
  ⟨s.code + o.code - b.code, s.D + o.D - b.D, (s.B + o.B + b.B) % 2, s.d + o.d - b.d, s.p + (b.score lam - o.score lam)⟩

def stepS (lam bud : Int) (phi : Int → Nat → Int) (b : SO) (devs : List SO) (S : List St) : List St :=
  devs.foldl (fun acc o => mrgS acc (S.filterMap fun s =>
    let s' := s.move lam b o
    if s'.p + phi (4 - s'.D) s'.B ≤ bud then some s' else none)) S

/-- up to `m` pieces of one type leave their best option -/
def iterS (step : List St → List St) : Nat → List St → List St
  | 0, S => S
  | m + 1, S => let S' := step S; if S' = S then S else iterS step m S'

structure Item where
  m : Nat
  b : SO
  devs : List SO
deriving Repr, DecidableEq, Inhabited

def mkItem (lam bud : Int) (ty : Nat × List SO) : Item :=
  let b := bestO lam (ty.2.headD default) ty.2
  ⟨ty.1, b, ty.2.filter fun o => decide (b.score lam - o.score lam ≤ bud) && decide (o ≠ b)⟩

/-- untrusted: shortest paths for `phiT` -/
def relax (R : Nat) (cap : Int) (steps : List (Int × Nat × Int)) : Nat → Array Int → Array Int
  | 0, t => t
  | f + 1, t =>
      let t' := (List.range (2 * R + 81)).foldl (fun t (i : Nat) => [0, 1].foldl (fun t (B : Nat) =>
        let D : Int := (i : Int) - R - 40
        let v := t.getD (ixT R D B) cap
        if v < cap then steps.foldl (fun t (e : Int × Nat × Int) =>
          let k := ixT R (D + e.1) ((B + e.2.1) % 2)
          if v + e.2.2 < t.getD k cap then t.setIfInBounds k (v + e.2.2) else t) t else t) t) t
      if t' == t then t else relax R cap steps f t'

def decodeCode (bits A : Nat) (code : Nat) : List Cls :=
  (List.range (A + 1)).flatMap fun a => (List.range (a + 1)).filterMap fun c =>
    let m := (code >>> (bits * idx a c)) % 2 ^ bits
    if m = 0 then none else some ⟨a, c, m⟩

def lookupLam (cert : List (List Cls × List Int)) (M : List Cls) : List Int :=
  match cert with
  | [] => []
  | (M', l) :: r => if M = M' then l else lookupLam r M

/-- the changes of `(ΣD, ΣB)` that item `i` offers, with their prices -/
def Item.steps (lam : Int) (i : Item) : List (Int × Nat × Int) :=
  i.devs.map fun o => (o.D - i.b.D, (o.B + i.b.B) % 2, i.b.score lam - o.score lam)

/-- untrusted: only the cheapest step for each change -/
def cheapest (l : List (Int × Nat × Int)) : List (Int × Nat × Int) :=
  l.foldl (fun acc e => match acc.find? fun x => x.1 == e.1 && x.2.1 == e.2.1 with
    | some x => if e.2.2 < x.2.2 then e :: acc.erase x else acc
    | none => e :: acc) []

/-- untrusted: tables of lower bounds for the remaining items, last item first; the first component is the table before all items -/
def tables (lam : Int) (R : Nat) (cap : Int) (t0 : Array Int) : List Item → Array Int × List (Item × Array Int)
  | [] => (t0, [])
  | i :: r => let q := tables lam R cap t0 r
              let t := relax R cap (cheapest (i.steps lam)) 100 q.1
              (t, (i, t) :: q.2)

def rangeB (R : Nat) (f : Int → Nat → Bool) : Bool := (irange (-R - 40) (R + 40)).all fun D => f D 0 && f D 1

/-- check of the tables: a step of item `i` costs at least the decrease of its table, and the table is at most the next one -/
def tablesOK (lam : Int) (R : Nat) (cap : Int) (t0 : Array Int) : List (Item × Array Int) → Bool
  | [] => decide (phiT R cap t0 0 0 ≤ 0)
  | (i, t) :: r =>
      ((i.steps lam).all fun e => decide (-38 ≤ e.1) && decide (e.1 ≤ 38) && rangeB R fun D B => decide (phiT R cap t (D + e.1) ((B + e.2.1) % 2) ≤ phiT R cap t D B + e.2.2)) &&
      (let t' := match r with | [] => t0 | (_, t') :: _ => t'
       rangeB R fun D B => decide (phiT R cap t D B ≤ phiT R cap t' D B)) &&
      tablesOK lam R cap t0 r

/-- all selections with `l ≤ G ≤ u`; `dd` is added to `Σ d` -/
def interval (P : Par) (A R : Nat) (cert : List (List Cls × List Int)) (tys : List (Nat × List SO)) (dd l u : Int) : Bool × Nat × Nat :=
  let lam := l + u
  let base := (tys.map fun ty => (ty.1 : Int) * (bestO lam (ty.2.headD default) ty.2).score lam).sum
  let bud := base + 8 * P.H * dd + 32 * P.H * P.mu - l * u - 64 * P.H * P.T
  if bud < 0 then (true, 0, 0) else
  let items := tys.map (mkItem lam bud)
  let s0 : St := ⟨(items.map fun i => i.m * i.b.code).sum, (items.map fun i => (i.m : Int) * i.b.D).sum,
    (items.map fun i => i.m * i.b.B).sum % 2, (items.map fun i => (i.m : Int) * i.b.d).sum, 0⟩
  let cap := bud + 1
  let t0 := (Array.replicate (4 * R + 4) cap).setIfInBounds (2 * R) 0
  let its := (tables lam R cap t0 (items.filter fun i => !i.devs.isEmpty)).2
  let S := its.foldl (fun S i => iterS (stepS lam bud (phiT R cap i.2) i.1.b i.1.devs) i.1.m S) [s0]
  (tablesOK lam R cap t0 its && S.all fun s => decide (s.D ≠ 4) || decide (s.B ≠ 0) ||
    (let M := decodeCode P.bits A s.code; exclA M (s.d + dd) P.T (lookupLam cert M)), S.length, its.length)

/-! ### The complete check for small `n` (no grouping of equal pieces) -/

/-- conditions on the parameters and on the lists of options -/
def parOK (P : Par) (A n : Nat) (os : List (List Tup)) : Bool :=
  decide (0 < P.H) && decide (P.H = Phi64 P.L) && (P.L.all fun w => decide (w.c ≤ w.a)) &&
  (os.all fun l => l.all fun t => decide (t.a ≤ A)) && decide (os.length < 2 ^ P.bits) && decide (4 * n ^ 2 < P.T)

def maxG (l : List SO) : Nat := l.foldl (fun k o => max k o.g) 0

/-- the intervals between consecutive break points -/
def runAll (P : Par) (A R : Nat) (cert : List (List Cls × List Int)) (tys : List (Nat × List SO)) : List Int → Bool
  | l :: u :: br => (interval P A R cert tys 0 l u).1 && runAll P A R cert tys (u :: br)
  | _ => true

def lastI : Int → List Int → Int
  | x, [] => x
  | _, y :: l => lastI y l

def stepOne (P : Par) (A R : Nat) (cert : List (List Cls × List Int)) (br : List Int) (os : List (List Tup)) : Bool :=
  let tys := os.map fun l => (1, l.map P.so)
  decide (br.headD 1 ≤ 0) && decide (((tys.map fun ty => maxG ty.2).sum : Int) < lastI (br.headD 1) br.tail) && runAll P A R cert tys br

def allOpts (n : Nat) : Option (List (List Tup)) := (repsN n).mapM fun k => optsFree (decodeN n k)

def upperOK (P : Par) (A R n : Nat) (cert : List (List Cls × List Int)) (br : List Int) : Bool :=
  match allOpts n with
  | none => false
  | some os => parOK P A n os && stepOne P A R cert br os

end Fences
