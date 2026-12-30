#!/bin/bash
# check.sh n: prints the theorem for n with all definitions of the claim written out, and its axioms (the names of the evaluations are only counted)
cd "$(dirname "$0")"; n=$1; f=tmp/check$n.lean; mkdir -p tmp; A=$(grep -oP "^  \| $n => \K\d+" Fences/Statement.lean)
printf "import Fences.N$n\nopen Fences\ntheorem check_$n : IsGreatest {a | ∃ F, IsFence $n F ∧ IsArea F a} $A := goal_$n\n#print axioms check_$n\n" > $f
./c.sh $f > tmp/check$n.log 2>&1 || { cat tmp/check$n.log; echo "FAILED check $n"; exit 1; }
python3 - $n $A tmp/check$n.log <<'P'
import re, sys
t = open(sys.argv[3]).read(); a = re.split(r',\s*', t[t.index('[') + 1:t.rindex(']')].strip()); s = [x for x in a if 'native_decide' not in x]
print(f"n = {sys.argv[1]}: IsGreatest {{a | ∃ F, IsFence {sys.argv[1]} F ∧ IsArea F a}} {sys.argv[2]}; axioms: {', '.join(s)} and {len(a) - len(s)} evaluations by native_decide")
sys.exit(0 if sorted(s) == ['Classical.choice', 'Quot.sound', 'propext'] else 'FAILED: unexpected axioms')
P
