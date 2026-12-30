import Fences.ComputeLay
open Fences Fences.Lay
/-! `layctl dir N n area`: the final check of the lower bound outside of Lean, and with damaged data -/
def main (args : List String) : IO Unit := do
  let d := args[0]!; let N := args[1]!.toNat!; let n := args[2]!.toNat!; let A := args[3]!.toNat!
  let res ← (List.range N).mapM fun i => do pure (rdRes (← IO.FS.readFile s!"{d}/{i+1}.txt"))
  let al := rdAl (← IO.FS.readFile s!"{d}/al.txt"); let rs := rdRuns (← IO.FS.readFile s!"{d}/runs.txt")
  let say := fun (s : String) (b : Unit → Bool) => do let t ← IO.monoMsNow; let r := b (); IO.println s!"{s}: {r} {(← IO.monoMsNow) - t} ms"; (← IO.getStdout).flush
  IO.println s!"{res.map (·.1.length) |>.sum} groups in the parts, {al.length} allocations, {(rs.map fun r => r.bl.length)} blocks"
  say "finL" fun _ => finL n 2 A res al rs
  say "area one larger" fun _ => finL n 2 (A + 1) res al rs
  let mb := fun (k j : Nat) (f : Blk → Blk) => rs.zipIdx.map fun e => if e.2 = k then { e.1 with bl := e.1.bl.zipIdx.map fun b => if b.2 = j then f b.1 else b.1 } else e.1
  say "one piece missing in the arrangement" fun _ => finL n 2 A res al (mb 1 100 fun b => { b with m := b.m + 1 })
  say "wrong profile in the arrangement" fun _ => finL n 2 A res al (mb 2 50 fun b => { b with st := b.st.map fun s => { s with p := ⟨s.p.s, s.p.s' + 1, s.p.f, s.p.g⟩ } })
  say "one piece less in the pass" fun _ => finL n 2 A (match res with | (g :: l, x) :: r => ((g.1, g.2 - 1) :: l, x) :: r | r => r) al rs
  say "sum of d changed by 8" fun _ => finL n 2 A (match res with | (l, x) :: r => (l, x + 8) :: r | r => r) al rs
  let r1 : List RunL := mb 0 300 fun b => { b with st := b.st.map fun s => { s with p := ⟨2, 2, 0, 0⟩ } }
  say s!"violated R1 (runs ok {r1.map (RunL.ok 2)})" fun _ => finL n 2 A res al r1
