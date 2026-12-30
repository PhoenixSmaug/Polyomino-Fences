/-! (untrusted) pass with placements: `lay out k0 N delta [lo hi]`: cuts the states with k0 cells into N parts, writes the result of part i to out/i.txt; existing files are kept -/
open Fences Fences.DataNN Fences.Fast Fences.Lay
def showT (t : Tup) : String := s!"{t.a} {t.c} {t.D} {t.B} {t.d}"
def showC : Option Cl → String
  | none => "9999 0 0"
  | some (.co W H) => s!"C {W} {H}"
  | some (.st W H p) => s!"{p.s * 1000 + p.s' * 100 + p.f * 10 + p.g} {W} {H}"
def main (args : List String) : IO Unit := do
  let out := args[0]!; let k0 := args[1]!.toNat!; let N := args[2]!.toNat!; let δ := args[3]!.toNat!; let n := NN
  let S := genS k0 start
  let ws := (S.map fun s => genF (fun a _ => a + 1) (min 4 (n - k0)) s.un s.B s.cur 0)
  let tot := ws.sum
  let mut cuts : Array Nat := #[0]; let mut s := 0; let mut i := 0
  for w in ws do
    s := s + w; i := i + 1
    if s * N ≥ tot * cuts.size && cuts.size < N then cuts := cuts.push i
  cuts := cuts.push S.length
  IO.FS.writeFile s!"{out}/cuts.txt" (" ".intercalate (cuts.toList.map toString))
  IO.println s!"{S.length} states, cuts {cuts}"; (← IO.getStdout).flush
  let ts ← (List.range (cuts.size - 1)).mapM fun i => IO.asTask do
    let f := s!"{out}/{i}.txt"
    if !(← System.FilePath.pathExists f) then
      let t0 ← IO.monoMsNow
      let r := passL (wTab P.L) B.A δ n (n - k0) ((S.take cuts[i+1]!).drop cuts[i]!)
      if !r.ok then IO.println s!"part {i} FAILED" else
      let l := r.m.toList
      IO.FS.writeFile (f ++ ".tmp") ("\n".intercalate (s!"{r.dd}" :: l.map fun e => s!"{e.2} " ++ " ".intercalate (e.1.map fun u => showT u.1 ++ " " ++ showC u.2)) ++ "\n"); IO.FS.rename (f ++ ".tmp") f
      IO.println s!"part {i}: {(l.map (·.2)).sum} pieces, {l.length} types, {(← IO.monoMsNow) - t0} ms"; (← IO.getStdout).flush
  for t in ts do let _ ← IO.wait t
  IO.println "DONE"
