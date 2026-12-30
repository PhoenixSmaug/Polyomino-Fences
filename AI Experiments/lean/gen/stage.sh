#!/bin/bash
# stage.sh n: writes Fences/K{n}U.lean (upper bound for n in small steps, kernel evaluation)
cd "$(dirname "$0")/.."; n=$1; S=.lake/gen; mkdir -p $S; M=.lake/gen/Stage$n.lean
{ echo "import Fences.Compute"; grep -v "^import" gen/Stage.lean; grep -v "^import" Fences/Data$n.lean; echo "open Fences Fences.Data$n"; echo "def main : IO Unit := stage $n P A R cert br"; } > $M
./cexe.sh $M $S/St$n | grep error
{ cat <<E2
import Fences.Kernel

/-! Upper bound for n = $n, evaluated in small steps by the kernel (no \`native_decide\`). Written by gen/stage.sh; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option linter.all false
namespace Fences.K$n
E2
grep "^def" Fences/Data$n.lean | sed 's/^def R : Nat/abbrev R : Nat/'
echo "abbrev n : Nat := $n"
$S/St$n; echo "end Fences.K$n"; } > Fences/K${n}U.lean; ls -la Fences/K${n}U.lean
