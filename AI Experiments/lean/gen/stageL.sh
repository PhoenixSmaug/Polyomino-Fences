#!/bin/bash
# stageL.sh n area: writes Fences/K{n}L.lean (fence for n checked in small steps by the kernel)
cd "$(dirname "$0")/.."; n=$1; A=$2; S=.lake/gen; mkdir -p $S; M=.lake/gen/StageL$n.lean
{ echo "import Fences.ComputeLower"; grep -v "^import" gen/StageL.lean; echo "open Fences"; echo "def main : IO Unit := do stageL $n $A (← IO.FS.readFile \"data/fence-$n.txt\")"; } > $M
./cexe.sh $M $S/Sl$n | grep error
{ cat <<E2
import Fences.Kernel
import Fences.K${n}U

/-! The fence for n = $n, checked in small steps by the kernel (no \`native_decide\`). Written by gen/stageL.sh; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.all false
namespace Fences.K$n
E2
$S/Sl$n; echo "end Fences.K$n"; } > Fences/K${n}L.lean; ls -la Fences/K${n}L.lean
