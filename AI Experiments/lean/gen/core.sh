#!/bin/bash
# core.sh n: (after mkparts.py) bisects the core outside of Lean, prints statistics, writes gen/core{n}.txt and Data{n}.lean
cd "$(dirname "$0")/.."; n=$1; M=tmp/parts$n/Core.lean; rm -f gen/core$n.txt; python3 gen/genbig.py $n
last=$(grep -oP '^def \Ka\d+' Fences/Acc$n.lean | tail -1)
{ echo "import Fences.ComputeTree"; echo 'set_option maxRecDepth 100000'; grep -v "^import" gen/Dump.lean; grep -v "^import" Fences/Data$n.lean; echo "namespace Fences.Data$n"; awk "/^def $last /{p=1} p" Fences/Acc$n.lean
cat <<E2
open Fences Fences.Data$n
partial def bis (tys : List (Nat × List SO)) (dd W l u : Int) : List Int :=
  let b := budOf P tys dd l u
  if b < 0 || u - l ≤ W then [u] else let m := (l + u) / 2; bis tys dd W l m ++ bis tys dd W m u
def join (tys : List (Nat × List SO)) (dd : Int) : List Int → List Int
  | a :: b :: c :: r => if budOf P tys dd a c < 0 then join tys dd (a :: c :: r) else a :: join tys dd (b :: c :: r)
  | l => l
termination_by l => l.length
def main (args : List String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let a := $last
  IO.eprintln s!"{a.tys.length} types, finOK {finOK B $n a} {(← IO.monoMsNow) - t0} ms"
  let tys := finalTys P a
  let c0 := B.core.headD 0
  let bb := (budOf P tys a.dd ((c0 + lastI c0 B.core.tail) / 2) ((c0 + lastI c0 B.core.tail) / 2) / (64 * P.H)).toNat
  let div := ((args.head?.bind String.toNat?).getD 40)
  let br := join tys a.dd (c0 :: bis tys a.dd (((isq (64 * P.H * 4 * (Nat.max 1 bb) / div) : Nat) : Int)) c0 (lastI c0 B.core.tail))
  IO.eprintln s!"middle budget {bb}, drop {B.drop / (64 * P.H)}; {br.length - 1} core intervals, budgets {(pairs br).map fun e => budOf P tys a.dd e.1 e.2 / (64 * P.H)}"
  IO.FS.writeFile "gen/core$n.txt" (" ".intercalate (br.map toString))
  if (← IO.getEnv "NOEVAL").isSome then return
  for e in pairs br do
    let r := dump P B.A B.R tys a.dd e.1 e.2
    IO.eprintln s!"{r.1.length} multisets, (ok, states, items) {r.2}, interval {(interval P B.A B.R B.cert tys a.dd e.1 e.2).1} {(← IO.monoMsNow) - t0} ms"
E2
} > $M
./cexe.sh $M tmp/parts$n/core || exit 1
( ulimit -v ${MEM:-6000000}; ulimit -s 1000000; time tmp/parts$n/core $2 ); python3 gen/genbig.py $n
