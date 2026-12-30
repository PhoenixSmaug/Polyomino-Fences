import Fences.ComputeTree

/-!
# The fence checker for large `n` (definitions only)

A cell `(x, y)` is stored as the number `y * 2^26 + x`. The fence is given by the placement of every piece, in the order of `leavesN`.
All cells are kept in arrays of small numbers. Functions marked "untrusted" need no proof: their results are checked.
-/

namespace Fences

def wid : Nat := 67108864

/-- `true` for all `i < n` -/
@[specialize] def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => f i && allB f i

@[specialize] def sumB (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | i + 1, s => sumB f i (s + f i)

/-! ### The cells of the pieces -/

/-- a placement: symmetry (as in `sym`) and translation -/
structure Plc where
  sw : Bool
  nx : Bool
  ny : Bool
  tx : Int
  ty : Int
deriving Inhabited

def Plc.app (p : Plc) (c : CC) : CC :=
  let q : CC := if p.sw then (c.2, c.1) else c
  ((if p.nx then -q.1 else q.1) + p.tx, (if p.ny then -q.2 else q.2) + p.ty)

def inBox (c : CC) : Bool := decide (1 ≤ c.1) && decide (c.1 + 1 < wid) && decide (1 ≤ c.2)
def keyC (c : CC) : Nat := c.2.toNat * wid + c.1.toNat

/-- the state: next number of a piece, all cells are in the box, keys of all cells -/
structure PSt where
  j : Nat
  ok : Bool
  ks : Array Nat

def pushCells (p : Plc) : List CC → Bool → Array Nat → Bool × Array Nat
  | [], ok, a => (ok, a)
  | c :: l, ok, a => let e := p.app c; pushCells p l (ok && inBox e) (a.push (keyC e))

def placeTree (n : Nat) (pl : Nat → Plc) : Nat → Nat → Nat → PSt → PSt
  | 0, _, k, s => let r := pushCells (pl s.j) (decodeN n k) s.ok s.ks; ⟨s.j + 1, r.1, r.2⟩
  | d + 1, m, k, s => (kidsN m k).foldl (fun s k' => placeTree n pl d (m + 1) k' s) s

/-- six bits per letter -/
def digit6 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat - 48
def num6 (b : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | f + 1, i, v => num6 b f (i + 1) (v * 64 + digit6 b i)
/-- piece number `j`: 1 letter for the symmetry, 5 for `x`, 5 for `y` -/
def readPlc (b : ByteArray) (j : Nat) : Plc :=
  let s := digit6 b (11 * j)
  ⟨s / 4 % 2 == 1, s / 2 % 2 == 1, s % 2 == 1, num6 b 5 (11 * j + 1) 0, num6 b 5 (11 * j + 6) 0⟩

/-- the parts of the list of ancestors: `cuts` = (number of ancestors, number of the first piece) -/
def chunk (l : List Nat) : List (Nat × Nat) → List (List Nat × Nat)
  | [] => [(l, 0)]
  | (c, j) :: r => (l.take c, j) :: chunk (l.drop c) r

/-- all cells, computed in parallel -/
def cellsPar (n d : Nat) (cuts : List (Nat × Nat)) (b : ByteArray) : Bool × Array Nat :=
  let ts := (chunk (repsF (n - d)) cuts).map fun c => Task.spawn fun _ =>
    c.1.foldl (fun s k => placeTree n (readPlc b) d (n - d) k s) ⟨c.2, true, #[]⟩
  ts.foldl (fun r t => let s := t.get; (r.1 && s.ok, r.2 ++ s.ks)) (true, #[])

/-! ### Sorting (untrusted) -/

def bucket : Nat := 8192

/-- one pass of radix sort for the order `I` by `P[i] / div % 8192` -/
def radixPass (P I : Array Nat) (div : Nat) : Array Nat := Id.run do
  let mut cnt : Array Nat := Array.replicate (bucket + 1) 0
  for i in [0:P.size] do
    let b := P.getD i 0 / div % bucket + 1
    cnt := cnt.setIfInBounds b (cnt.getD b 0 + 1)
  for b in [0:bucket] do cnt := cnt.setIfInBounds (b + 1) (cnt.getD (b + 1) 0 + cnt.getD b 0)
  let mut out : Array Nat := Array.replicate P.size 0
  for t in [0:P.size] do
    let i := I.getD t 0
    let b := P.getD i 0 / div % bucket
    let c := cnt.getD b 0
    out := out.setIfInBounds c i
    cnt := cnt.setIfInBounds b (c + 1)
  return out

def sortIdx (P : Array Nat) : Array Nat :=
  let I0 := Array.range P.size
  let I1 := radixPass P I0 1
  let I2 := radixPass P I1 bucket
  let I3 := radixPass P I2 (bucket * bucket)
  radixPass P I3 (bucket * bucket * bucket)

/-- `S` is strictly increasing, and `S[i] = P[Q[i]]` -/
def sortedOK (P Q S : Array Nat) : Bool :=
  decide (S.size = P.size) &&
  allB (fun i => decide (Q.getD i 0 < P.size) && decide (P.getD (Q.getD i 0) 0 = S.getD i 0) &&
    (decide (i + 1 = S.size) || decide (S.getD i 0 < S.getD (i + 1) 0))) S.size

/-! ### Search in the sorted array (untrusted) -/

/-- bisection: largest index `i` in `[lo, hi)` with `S[i] ≤ z`, if `S[lo] ≤ z < S[hi]` -/
def bisect (S : Array Nat) (z : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi => if hi ≤ lo + 1 then lo else let m := (lo + hi) / 2; if S.getD m 0 ≤ z then bisect S z f m hi else bisect S z f lo m

def gallopUp (S : Array Nat) (z : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, w => let hi := lo + w
      if S.size ≤ hi then bisect S z 64 lo S.size else if S.getD hi 0 ≤ z then gallopUp S z f hi (2 * w) else bisect S z 64 lo hi

def gallopDown (S : Array Nat) (z : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, hi, w => let lo := hi - w
      if S.getD lo 0 ≤ z ∨ lo = 0 then bisect S z 64 lo hi else gallopDown S z f lo (2 * w)

/-- index of the largest entry `≤ z`, search from index `i` -/
def look (S : Array Nat) (i z : Nat) : Nat := if S.getD i 0 ≤ z then gallopUp S z 64 i 1 else gallopDown S z 64 i 1

/-! ### Search in a graph: marks reach only what is connected to the start -/

@[specialize] def visit (E : Nat → Nat → Bool) (i : Nat) (st : Array Bool × List Nat) (j : Nat) : Array Bool × List Nat :=
  match st with
  | (fl, nx) => if fl.getD i false && E i j && !fl.getD j false then (fl.setIfInBounds j true, j :: nx) else (fl, nx)

@[specialize] def flood (E : Nat → Nat → Bool) (nb : Nat → List Nat) : Nat → Array Bool → List Nat → Array Bool
  | 0, fl, _ => fl
  | _ + 1, fl, [] => fl
  | f + 1, fl, i :: cur =>
      let r := (i :: cur).foldl (fun st i => (nb i).foldl (visit E i) st) (fl, [])
      flood E nb f r.1 r.2

/-! ### The fence is connected -/

def adjK (a b : Nat) : Bool := decide (a + 1 = b) || decide (b + 1 = a) || decide (a + wid = b) || decide (b + wid = a)

def fenceConn (S : Array Nat) : Bool :=
  let vis := flood (fun i j => adjK (S.getD i 0) (S.getD j 0))
    (fun i => let z := S.getD i 0; [i + 1, i - 1, look S i (z + wid), look S i (z - wid)]) S.size ((Array.replicate S.size false).setIfInBounds 0 true) [0]
  allB (fun i => vis.getD i false) S.size

/-! ### The region: gaps between consecutive fence cells of a row; gap `t` lies between `S[t]` and `S[t+1]` -/

def gapOK (S : Array Nat) (t : Nat) : Bool :=
  decide (t + 1 < S.size) && decide (S.getD t 0 / wid = S.getD (t + 1) 0 / wid) && decide (S.getD t 0 + 1 < S.getD (t + 1) 0)

/-- gaps of neighbouring rows with cells that share an edge or a corner -/
def touchG (S : Array Nat) (t u : Nat) : Bool :=
  let a := S.getD t 0; let b := S.getD (t + 1) 0; let c := S.getD u 0; let d := S.getD (u + 1) 0
  gapOK S t && gapOK S u && ((decide (a + wid < d) && decide (c < b + wid)) || (decide (c + wid < b) && decide (a < d + wid)))

/-- untrusted: the indices from `j` on with `S[j] < hi` -/
def walk (S : Array Nat) (hi : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, j => if j < S.size ∧ S.getD j 0 < hi then j :: walk S hi f (j + 1) else []

def nbG (S : Array Nat) (t : Nat) : List Nat :=
  let a := S.getD t 0; let b := S.getD (t + 1) 0
  walk S (b + wid) S.size (look S t (a + wid)) ++ walk S (b - wid) S.size (look S t (a - wid))

def regionFl (S : Array Nat) (root : Nat) : Array Bool :=
  flood (touchG S) (nbG S) S.size ((Array.replicate S.size false).setIfInBounds root true) [root]

/-- every number from `S[j]` to `hi` is an entry of `S` or lies in a marked gap -/
def coverG (S : Array Nat) (fl : Array Bool) (hi : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, j => if hi ≤ S.getD j 0 then true else
      decide (j + 1 < S.size) && (decide (S.getD (j + 1) 0 = S.getD j 0 + 1) || fl.getD j false) && coverG S fl hi f (j + 1)

def coverFrom (S : Array Nat) (fl : Array Bool) (i lo hi : Nat) : Bool :=
  let j := look S i lo
  decide (j < S.size) && decide (S.getD j 0 ≤ lo) && coverG S fl hi S.size j

def closedG (S : Array Nat) (fl : Array Bool) : Bool :=
  allB (fun t => if fl.getD t false then
    let a := S.getD t 0; let b := S.getD (t + 1) 0
    decide (wid ≤ a) && coverFrom S fl t (a + wid) (b + wid) && coverFrom S fl t (a - wid) (b - wid) else true) S.size

def areaG (S : Array Nat) (fl : Array Bool) : Nat :=
  sumB (fun t => if fl.getD t false then S.getD (t + 1) 0 - S.getD t 0 - 1 else 0) S.size 0

/-- untrusted: the longest gap -/
def longest (S : Array Nat) : Nat := Id.run do
  let mut best := 0
  let mut len := 0
  for t in [0:S.size] do
    if gapOK S t then
      let l := S.getD (t + 1) 0 - S.getD t 0
      if l > len then best := t; len := l
  return best

def regionG (S : Array Nat) (A : Nat) : Bool :=
  let root := longest S
  let fl := regionFl S root
  gapOK S root && closedG S fl && decide (areaG S fl = A)

def sortAll (P : Array Nat) : Bool × Array Nat :=
  let Q := sortIdx P
  let S := Q.map fun i => P.getD i 0
  (sortedOK P Q S, S)

/-- **the check of the fence** -/
def fenceOK (n A d : Nat) (cuts : List (Nat × Nat)) (b : ByteArray) : Bool :=
  let r := cellsPar n d cuts b
  r.1 && (let q := sortAll r.2; q.1 && decide (0 < q.2.size) && fenceConn q.2 && regionG q.2 A)

end Fences
