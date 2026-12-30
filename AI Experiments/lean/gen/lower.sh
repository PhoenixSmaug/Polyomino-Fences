#!/bin/bash
# lower.sh n d area fence: placements data/pl-{n}.txt from a fence file, Lean files L{n}.lean (evaluation) and N{n}.lean (theorem)
cd "$(dirname "$0")/.."; n=$1; d=$2; A=$3
[ tmp/conv -nt gen/conv.cpp ] || g++ -O3 -march=native -std=c++20 -pthread -o tmp/conv gen/conv.cpp || exit 1
tmp/conv $n $d ${PARTS:-64} $4 data/pl-$n.txt tmp/cuts$n.txt || exit 1
cat > Fences/L$n.lean <<E2
import Fences.ComputeArr

/-! Evaluation of the fence check for n = $n (\`native_decide\`; build with LIB=1, see mklib.sh). data/pl-$n.txt: placement of every piece. -/

namespace Fences
set_option maxHeartbeats 0 in
theorem lower_check_$n : fenceOK $n $A $d
    $(fold -s -w 150 tmp/cuts$n.txt | sed '2,$s/^/    /')
    (include_str "../data/pl-$n.txt").toUTF8 = true := by native_decide
end Fences
E2
cat > Fences/N$n.lean <<E2
import Fences.LowerArr
import Fences.U$n
import Fences.L$n

/-! The optimal $n-omino fence. The evaluations use \`native_decide\` (trusts the Lean compiler). -/

namespace Fences
/-- uses \`native_decide\` -/
theorem goal_$n : Goal $n :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (Data$n.upper hF hR)) (lower_bound_arr (by norm_num) (by norm_num) lower_check_$n)
end Fences
E2
