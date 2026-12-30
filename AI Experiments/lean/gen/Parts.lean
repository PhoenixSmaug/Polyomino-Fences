/-! (untrusted) `parts out d N`: cuts the pass into N parts, writes the result of part i (started with the empty state) to out/i.txt; existing files are kept -/
open Fences Fences.DataNN
def showT (t : Tup) : String := s!"{t.a} {t.c} {t.D} {t.B} {t.d}"
def showA (a : Acc) : String :=
  "\n".intercalate ([s!"{a.dd}", s!"{a.gmax}", " ".intercalate (a.outer.map toString)] ++ a.tys.map fun ty => s!"{ty.1} " ++ " ".intercalate (ty.2.map showT)) ++ "\n"
def main (args : List String) : IO Unit := do
  let out := args[0]!; let d := args[1]!.toNat!; let N := args[2]!.toNat!; let n := NN
  let anc := repsF (n - d)
  let ws := (anc.map fun k => Task.spawn fun _ => (leavesN (d - 3) (n - d) k).length).map Task.get
  let tot := ws.sum
  let mut cuts : Array Nat := #[0]; let mut s := 0; let mut i := 0
  for w in ws do
    s := s + w; i := i + 1
    if s * N ≥ tot * cuts.size && cuts.size < N then cuts := cuts.push i
  cuts := cuts.push anc.length
  IO.FS.writeFile s!"{out}/cuts.txt" (" ".intercalate (cuts.toList.map toString))
  IO.println s!"{anc.length} ancestors, cuts {cuts}"
  let ts ← (List.range (cuts.size - 1)).mapM fun i => IO.asTask do
    let f := s!"{out}/{i}.txt"
    if !(← System.FilePath.pathExists f) then
      let t0 ← IO.monoMsNow
      match B.part n d cuts[i]! cuts[i+1]! B.init with
      | none => IO.println s!"part {i} FAILED"
      | some a =>
        IO.FS.writeFile (f ++ ".tmp") (showA a); IO.FS.rename (f ++ ".tmp") f
        IO.println s!"part {i}: {(a.tys.map (·.1)).sum} pieces, {a.tys.length} types, {(← IO.monoMsNow) - t0} ms"; (← IO.getStdout).flush
  for t in ts do let _ ← IO.wait t
  IO.println "DONE"
