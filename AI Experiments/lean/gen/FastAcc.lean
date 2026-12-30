/-! (untrusted) `acc out N`: reads the results of the N parts, prints the accumulated result as Lean literal -/
open Fences Fences.DataNN Fences.Fast
def toks (l : String) : List Int := (l.splitOn " ").filterMap String.toInt?
def tups : List Int → List Tup
  | a :: c :: D :: B :: d :: r => ⟨a.toNat, c.toNat, D, B.toNat, d⟩ :: tups r
  | _ => []
def litT (t : Tup) : String := s!"⟨{t.a}, {t.c}, {t.D}, {t.B}, {t.d}⟩"
def litL (l : List Tup) : String := "[" ++ ", ".intercalate (l.map litT) ++ "]"
def main (args : List String) : IO Unit := do
  let mut rs : List Res := []
  for i in [0:args[1]!.toNat!] do
    let ls := (← IO.FS.lines s!"{args[0]!}/{i}.txt").toList
    rs := rs ++ [((ls.tail.filterMap fun l => match toks l with | m :: r => some (tups r, m.toNat) | [] => none), (ls.headD "").toInt!)]
  let a := accOf B rs
  IO.println s!"import Fences.ComputeFast\nimport Fences.Data{NN}\n\n/-! Result of the pass over the pieces, n = {NN}, written by gen/mkfast.sh. Nothing in this file has to be trusted. -/\n\nnamespace Fences.Data{NN}\n"
  IO.println ("def a1 : Acc := ⟨[" ++ ",\n  ".intercalate (a.tys.map fun e => s!"({e.1}, {litL e.2})") ++ s!"],\n  {a.dd}, {a.outer}, {a.gmax}⟩\n")
  IO.println s!"end Fences.Data{NN}"
  IO.eprintln s!"pieces {(a.tys.map (·.1)).sum}, types {a.tys.length}, in the parts {(rs.map (·.1.length))}, finF {finF B NN (args[2]!.toNat!) rs a}, margin {marginOK B (args[2]!.toNat!)}"
