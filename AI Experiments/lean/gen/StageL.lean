/-! (untrusted) prints Lean source: the fence check for small n in steps -/
namespace Fences
def sI (z : Int) : String := if z < 0 then s!"({z})" else toString z
def sL {α} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"
def sC (c : CC) : String := s!"({sI c.1}, {sI c.2})"
def stageL (n A : Nat) (str : String) : IO Unit := do
  let (ps, par) := parse str
  let w := build ps
  for (p, j) in ps.zipIdx do
    IO.println s!"def p{j} : List Cell := {sL sC p}"
    IO.println s!"theorem hp{j} : (decide (p{j}.length = {n}) && connL p{j} && (shift0 p{j}).all fun c => (shift0 p{j}).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel"
    IO.println s!"theorem hc{j} : canon (shift0 p{j}) = {canon (shift0 p)} := by decide +kernel"
  let idx := List.range ps.length
  IO.println s!"def ps : List (List Cell) := {sL (fun j => s!"p{j}") idx}"
  IO.println s!"def ppar : Array Nat := #{par.toList}"
  IO.println s!"def w : Wit where\n  y0 := {sI w.y0}\n  rows := {sL (sL fun g : Seg => s!"⟨{sI g.s}, {sI g.e}, {g.r}⟩") w.rows}\n  tree := #{sL (fun r : Run => s!"⟨{sI r.y}, {sI r.s}, {sI r.e}⟩") w.tree.toList}\n  par := #{w.par.toList}"
  IO.println s!"theorem hall : (ps.all fun p => decide (p.length = {n}) && connL p && (shift0 p).all fun c => (shift0 p).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by"
  IO.println s!"  simp only [ps, List.all_cons, List.all_nil, Bool.and_true, {", ".intercalate (idx.map fun j => s!"hp{j}")}]"
  IO.println s!"theorem hkeys : (ps.map fun p => canon (shift0 p)).Perm (repsN {n}) := by"
  IO.println s!"  rw [show repsN {n} = _ from hks]"
  IO.println s!"  simp only [ps, List.map_cons, List.map_nil, {", ".intercalate (idx.map fun j => s!"hc{j}")}]"
  IO.println s!"  exact List.isPerm_iff.mp (by decide +kernel)"
  IO.println s!"theorem lower : ∃ F, IsFence {n} F ∧ ∃ R, IsRegion F R ∧ R.card = {A} :="
  IO.println s!"  lower_core (ps := ps) (ppar := ppar) (w := w) (by decide) (by decide) hall hkeys (by decide +kernel) (List.isPerm_iff.mp (by decide +kernel)) (by decide +kernel) (by decide +kernel)"
  IO.println s!"    (List.isPerm_iff.mp (by decide +kernel)) (by decide +kernel)"
end Fences
