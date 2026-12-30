"""Shared helpers: published numbers of polyominoes, pass/fail bookkeeping."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
def _read(name):
    return {int(l.split()[0]): int(l.split()[1]) for l in open(os.path.join(HERE, "data", name)) if l.strip() and l[0] != "#"}
a = _read("b001168.txt")      # fixed polyominoes, n <= 70
A = _read("b000105.txt")      # free polyominoes,  n <= 59
_fail = []
def need(ok, text):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    if not ok: _fail.append(text)
def finish():
    print("ALL CHECKS PASSED" if not _fail else "%d CHECK(S) FAILED" % len(_fail))
    sys.exit(1 if _fail else 0)
