#!/usr/bin/env python3
"""Optimal areas for n = 16..22: upper bound and existence of a matching fence.    usage: run.py [--upper] [--explicit] [--threads K] n [n ...]

  table       table.cpp       one pass over all free n-ominoes: types of pieces (kept options, multiplicity) and placement profiles
  UPPER BOUND, target T = optimum + 1
  step 1      multisets2.cpp  lists all multisets that could reach T; must equal the list in certificates/
  step 2      check.cpp       one-arc bound with the stored multipliers excludes every multiset; for n = 17 all but two and for n = 21 all but one, which are excluded by the
                              exact four-arc search, done twice (directions.cpp and the separately written dir_check.py)
  LOWER BOUND
  step 3      directions.cpp  closed polygon with the optimal value;  arrange.py  a sequence of runs of pieces
  step 4      check_arr.py    checks the conditions of the layout criterion (paper, Appendix A): closure, order, profiles, every piece once, area
  --explicit  n = 16, 17: also writes the fence cell by cell (realize.cpp) and checks it (verify2.cpp); 1.7 and 6.8 GB of disk, 5 GB of memory
--upper stops after step 2.

Time with 6 threads for the pass: n = 16: 4 s, 17: 15 s, 18: 1 min, 19: 5 min, 20: 13 min, 21: 80 min, 22: 3 h; the other steps take up to 4 minutes. Memory below 7 GB.
Needs g++ with C++20, Boost headers (multiprecision) and a processor with AVX2. Reference multisets, multipliers and thresholds need not be trusted."""
import argparse, glob, os, re, resource, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
SRC, B = f"{HERE}/src", f"{HERE}/build"
OPTIMUM = {16: 917858093797379, 17: 14627764259598025, 18: 233572915622194227, 19: 3735351333953780790, 20: 59824850558333171730,
           21: 959361321970614636250, 22: 15402465077619002540459}
KEEP = {16: 16000000, 17: 64000000, 18: 256000000, 19: 1000000000, 20: 4000000000, 21: 16000000000, 22: 64000000000}      # threshold for dropping options (1/8 cells); too small: abort
SEARCH = {17: 2, 21: 1}                                                                        # number of multisets left for the exact search


def run(cmd, ok=(0,), env=None, gigabytes=7.5):
    limit = lambda: resource.setrlimit(resource.RLIMIT_AS, (int(gigabytes * 2**30),) * 2)
    r = subprocess.run([str(c) for c in cmd], cwd=B, capture_output=True, text=True, preexec_fn=limit, env={**os.environ, **(env or {})})
    if r.returncode not in ok:
        sys.exit(f"FAILED (exit code {r.returncode}): {' '.join(map(str, cmd))}\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return r.stdout


def lines(name, head):
    return [l[2:].strip() for l in open(name) if l.startswith(head)]


def listing(name):
    l = open(name).read().splitlines()
    assert l[-1] == f"DONE {len(l) - 1}"
    return l[:-1]


def undecided(certificate, T):
    """numbers of the multisets that the one-arc bound does not exclude"""
    return [int(k) for k in re.findall(r"^(\d+): .*NOT excluded", run(["./check", certificate, T, "-v"], ok=(0, 1)), re.M)]


def directions(certificate, k, T, out):
    """least loss over all closed polygons with multiset k (exact, whole vectors); True if a polygon reaches T"""
    M, L = lines(f"{B}/{certificate}" if "/" not in certificate else certificate, "M ")[k - 1], lines(f"{B}/{certificate}" if "/" not in certificate else certificate, "L ")[k - 1]
    open(f"{B}/{out}.ms", "w").write(f"{M}\nEND 1 {T}\n")
    open(f"{B}/{out}.cert", "w").write(f"M {M}\nL {L}\n")
    if os.path.exists(f"{B}/{out}.dirs"):
        os.remove(f"{B}/{out}.dirs")
    log = run(["./directions", f"{out}.ms", T, 60000000, f"{out}.dirs", f"{out}.cert"], ok=(0, 1, 2), env={"MUIT": "0"})
    if "STATE LIMIT" in log or "FATAL" in log or "MAX" not in log:
        sys.exit(f"FAILED: exact search not finished\n{log[-1000:]}")
    return os.path.exists(f"{B}/{out}.dirs")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("n", type=int, nargs="+", choices=list(OPTIMUM))
    ap.add_argument("--upper", action="store_true")
    ap.add_argument("--explicit", action="store_true")
    ap.add_argument("--threads", type=int, default=6)
    arg = ap.parse_args()
    os.makedirs(B, exist_ok=True)
    for p in ("table", "multisets2", "check", "find_multipliers", "directions", "realize", "verify2"):
        run(["g++", "-O3", "-march=native", "-std=c++20", "-pthread", "-w", "-o", p, f"{SRC}/{p}.cpp"])
    py = lambda script, *a, **k: run([sys.executable, f"{SRC}/{script}.py", *a], **k)
    for n in arg.n:
        A, T, t0 = OPTIMUM[n], OPTIMUM[n] + 1, time.time()
        say = lambda *a: print(f"n={n} [{time.time() - t0:5.0f} s]", *a, flush=True)
        ref, cert, tab, w = f"{HERE}/reference/n{n}.txt", f"{HERE}/certificates/n{n}.txt", f"t{n}.txt", f"w{n}.txt"
        open(f"{B}/{w}", "w").write(py("norm", ref, 1))
        run(["./table", n, w, 19, KEEP[n], tab, arg.threads])
        head = open(f"{B}/{tab}").readline().split()
        pieces, base = int(head[7]), int(head[8])
        say(f"{pieces} free polyominoes, {head[9]} types")
        # ---- upper bound
        run(["./multisets2", T, ref, f"m{n}.txt", 0, tab])
        listed = listing(f"{B}/m{n}.txt")
        if sorted(listed) != sorted(lines(cert, "M ")):
            sys.exit(f"FAILED: the certificate for n={n} does not contain exactly the multisets of step 1")
        left = undecided(cert, T)
        if len(left) != SEARCH.get(n, 0):
            sys.exit(f"FAILED: {len(left)} multisets are not excluded by the one-arc bound")
        say(f"T={T}: {len(listed)} multisets, {len(listed) - len(left)} excluded by the one-arc bound")
        for k in left:
            if directions(cert, k, T, f"x{n}.{k}") or "NONE" not in py("dir_check", f"x{n}.{k}.ms", T, f"x{n}.{k}.cert"):
                sys.exit(f"FAILED: multiset {k} is not excluded")
            say(f"multiset {k}: no polygon reaches T (two programs)")
        say(f"UPPER BOUND CONFIRMED: no fence with area >= {T}")
        if arg.upper:
            continue
        # ---- lower bound
        run(["./multisets2", A, ref, f"l{n}.txt", 0, tab], env={"USE": f"u{n}.txt"})
        run(["./find_multipliers", f"l{n}.txt", A, f"c{n}.txt", 600, cert], env={"NT": str(arg.threads)})
        done = False
        for k in undecided(f"c{n}.txt", A):
            if not directions(f"c{n}.txt", k, A, f"d{n}"):
                continue
            which = lines(f"{B}/u{n}.txt", "M ").index(lines(f"{B}/c{n}.txt", "M ")[k - 1]) + 1
            py("prof2p", f"u{n}.txt", which, f"p{n}.txt", tab)
            r = subprocess.run([sys.executable, f"{SRC}/arrange.py", str(n), f"u{n}.txt", str(which), f"d{n}.dirs", f"p{n}.txt", str(base), f"a{n}.txt"], cwd=B, capture_output=True, text=True)
            if r.returncode:
                say(f"multiset {k}: no arrangement found ({r.stderr.strip().splitlines()[-1][:120]})")
                continue
            r = py("check_arr", f"a{n}.txt", f"u{n}.txt", which, f"p{n}.txt", base, pieces).strip()
            done = r.startswith("VALID") and r.endswith(f"area={A}")
            say(r)
            if done:
                break
        if not done:
            sys.exit(f"FAILED: no arrangement with area {A}")
        say(f"LOWER BOUND CONFIRMED: a fence with area {A} exists")
        if arg.explicit and n <= 17:
            run(["./realize", n, w, 19, KEEP[n], f"u{n}.txt", which, f"a{n}.txt", f"f{n}.bin", arg.threads], gigabytes=20)
            say("fence written")
            r = run(["./verify2", n, f"f{n}.bin", 2 if n == 16 else 4, 2 if n == 16 else 6], gigabytes=20).strip()
            say(r)
            if not r.startswith("VALID") or f"area={A} " not in r + " ":
                sys.exit("FAILED: explicit fence")


if __name__ == "__main__":
    main()
