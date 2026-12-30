import Fences.ComputeBig
import Fences.ComputeLower

/-!
# The check of the upper bound in parts (definitions only)

The list of all pieces is not kept in memory. Every piece `K` with `m + 1` cells has exactly one parent `parentN (m + 1) K` with `m` cells;
`leavesN d m k` are the descendants of `k` with `m + d` cells. The pass over the pieces is cut into parts (ranges of ancestors); each part starts
with the result of the part before (a literal in the data files) and is evaluated by its own lemma.
-/

namespace Fences

/-- search in a set of cells: `todo` = reached, but not treated; `rest` = not reached -/
def reachL : Nat → List CC → List CC → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | _ + 1, [], _ :: _ => false
  | f + 1, c :: todo, r :: rest => let q := (r :: rest).partition (adjL c); reachL f (q.1 ++ todo) q.2

/-- the cells are connected -/
def connB : List CC → Bool
  | [] => false
  | c :: l => reachL (l.length + 1) [c] l

/-- the first set `pre ++ (l without one cell)` that is connected -/
def firstRem : List CC → List CC → List CC
  | _, [] => []
  | pre, c :: l => let Q := pre ++ l; if connB Q then Q else firstRem (pre ++ [c]) l

def parentN (m K : Nat) : Nat := canon (firstRem [] (decodeN m K))

/-- the pieces with `m + 1` cells whose parent is `k` -/
def kidsN (m k : Nat) : List Nat :=
  let L := decodeN m k
  (dedupR ((nbrs L).eraseDups.map fun c => canon (c :: L)).mergeSort).filter fun K => parentN (m + 1) K == k

def leavesN : Nat → Nat → Nat → List Nat
  | 0, _, k => [k]
  | d + 1, m, k => (kidsN m k).flatMap (leavesN d (m + 1))

/-- `foldAcc` over the descendants of `k` -/
def foldTree (P : Par) (A n : Nat) (tab : Array Nat) (K : Core) : Nat → Nat → Nat → Acc → Option Acc
  | 0, _, k, a => foldAcc P A n tab K [k] a
  | d + 1, m, k, a => (kidsN m k).foldlM (fun a k' => foldTree P A n tab K d (m + 1) k' a) a

/-- the pass over the descendants of the ancestors with the numbers `p, ..., q - 1` (`n - d` cells) -/
def BigData.part (B : BigData) (n d p q : Nat) (a : Acc) : Option Acc :=
  let tab := gTab B.P.L B.A
  let K := B.K
  (((repsF (n - d)).take q).drop p).foldlM (fun a k => foldTree B.P B.A n tab K d (n - d) k a) a

def BigData.init (B : BigData) : Acc := ⟨[], 0, (pairs B.low ++ pairs B.high).map fun _ => 0, 0⟩

def Acc.eqb (a b : Acc) : Bool := decide (a.tys = b.tys) && decide (a.dd = b.dd) && decide (a.outer = b.outer) && decide (a.gmax = b.gmax)

/-- one part of the pass: from `a` to `a'` -/
def partOK (B : BigData) (n d p q : Nat) (a a' : Acc) : Bool :=
  match B.part n d p q a with
  | none => false
  | some b => b.eqb a'

/-- the conditions on the parameters and on the final result of the pass -/
def finOK (B : BigData) (n : Nat) (a : Acc) : Bool :=
  decide (0 < B.P.H) && decide (B.P.H = Phi64 B.P.L) && (B.P.L.all fun w => decide (w.c ≤ w.a)) && decide (4 * n ^ 2 < B.P.T) &&
  gTabOK B.P.L B.A (gTab B.P.L B.A) && decide ((a.tys.map (·.1)).sum < 2 ^ B.P.bits) &&
  decide (B.low.headD 1 ≤ 0) && decide (lastI (B.low.headD 1) B.low.tail = B.core.headD 0) &&
  decide (lastI (B.core.headD 0) B.core.tail = B.high.headD 0) && decide (a.gmax < lastI (B.high.headD 0) B.high.tail) &&
  ascending B.core && decide (0 ≤ B.drop) &&
  ((a.outer.zip (pairs B.low ++ pairs B.high)).all fun e =>
    decide (e.1 - e.2.1 * e.2.2 + 32 * B.P.H * B.P.mu < 64 * B.P.H * B.P.T))

/-- the core intervals -/
def coreOK (B : BigData) (a : Acc) : Bool :=
  let tys := finalTys B.P a
  (pairs B.core).all fun e => decide (budOf B.P tys a.dd e.1 e.2 ≤ B.drop) && (interval B.P B.A B.R B.cert tys a.dd e.1 e.2).1

end Fences
