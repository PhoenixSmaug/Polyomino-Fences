#!/usr/bin/env python3
"""Upper bounds for the n-omino fences, n = 6..15.   usage: run.py [--controls] [--find] [n ...]

For the target T = optimum + 1 of each n:
  step 1  multisets.cpp lists all multisets of vectors that could reach T (paper, Sections 2-4);
  step 2  check.cpp excludes every one of them with the multipliers in certificates/ (paper, Section 5);
  and the multisets in the certificate must be exactly those of step 1.
--controls  also T = optimum: there the method must NOT exclude everything, because a fence with this area exists.
--find      search the multipliers again (find_multipliers.cpp) instead of using certificates/.
Needs g++ with C++20; n = 15 uses about 2 GB (limit: 5 GB)."""
import os, re, resource, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD = os.path.join(HERE, "build")
# optimum, and two parameters of step 1 that influence only its speed (width of the core, budget for dropping options; in cells)
OPTIMUM = {6: (1597, 60, 60), 7: (19733, 400, 400), 8: (279378, 3000, 3000), 9: (4010382, 3000, 3000), 10: (60946897, 3000, 3000),
           11: (935299524, 2500, 2500), 12: (14634455888, 1000, 300), 13: (229946898210, 1000, 300),
           14: (3637981626331, 60000, 20000), 15: (57696722580881, 300000, 100000)}
PIECES = {6: 35, 7: 108, 8: 369, 9: 1285, 10: 4655, 11: 17073, 12: 63600, 13: 238591, 14: 901971, 15: 3426576}   # OEIS A000105


def run(*cmd, ok=(0,)):
    limit = lambda: resource.setrlimit(resource.RLIMIT_AS, (5 << 30, 5 << 30))
    r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, cwd=BUILD, preexec_fn=limit)
    if r.returncode not in ok:
        sys.exit(f"FAILED (exit code {r.returncode}): {' '.join(map(str, cmd))}\n{r.stdout}{r.stderr}")
    return r


def build():
    os.makedirs(BUILD, exist_ok=True)
    for p in ("multisets", "check", "find_multipliers"):
        run("g++", "-O2", "-std=c++20", "-pthread", "-o", p, f"../{p}.cpp")


def multisets(n, T):
    _, width, budget = OPTIMUM[n]
    out = f"multisets-{n}-{T}.txt"
    log = run("./multisets", n, T, f"../reference/n{n}.txt", out, width, budget).stdout
    lines = open(os.path.join(BUILD, out)).read().splitlines()
    if int(re.search(r": (\d+) free polyominoes", log)[1]) != PIECES[n] or lines[-1] != f"DONE {len(lines) - 1}":
        sys.exit(f"FAILED: step 1 for n={n}\n{log}")
    return out, lines[:-1]


def main():
    find, controls = "--find" in sys.argv, "--controls" in sys.argv
    for n in [int(a) for a in sys.argv[1:] if a.isdigit()] or list(OPTIMUM):
        A = OPTIMUM[n][0]
        t0 = time.time()
        out, listed = multisets(n, A + 1)
        t1 = time.time()
        cert = f"../certificates/n{n}.txt"
        if find:
            cert = f"certificate-{n}.txt"
            run("./find_multipliers", out, A + 1, cert)
        certified = [l[2:] for l in open(os.path.join(BUILD, cert)) if l.startswith("M ")]
        if sorted(l.strip() for l in certified) != sorted(listed):
            sys.exit(f"FAILED: the certificate for n={n} does not contain exactly the multisets of step 1")
        t2 = time.time()
        r = run("./check", cert, A + 1)
        if "ALL EXCLUDED" not in r.stdout or "NOT" in r.stdout:
            sys.exit(f"FAILED: {r.stdout}")
        print(f"n={n:2}: no fence with area >= {A + 1}   [{len(listed)} multisets, all excluded; step 1: {t1 - t0:.2f} s, step 2: {time.time() - t2:.2f} s]", flush=True)
        if controls:
            out, listed = multisets(n, A)
            run("./find_multipliers", out, A, f"control-{n}.txt", 300)
            r = run("./check", f"control-{n}.txt", A, ok=(1,))      # exit code 1: not all excluded
            print(f"      control: area {A} is not excluded ({re.search(r"(\d+) excluded", r.stdout)[1]} of {len(listed)} multisets excluded)", flush=True)
    print("ALL UPPER BOUNDS CONFIRMED")


if __name__ == "__main__":
    build()
    main()
