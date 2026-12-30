#!/usr/bin/env python3
"""Table "Scaling of the deviations" from the output of mc.cpp.  The chains are not part of this folder (6 MB); they were made with
    mc n seed 20 samples burn-in m<n>_<seed>.txt   for (n, seed, samples, burn-in) = (50,1,40000,300) (100,1,40000,300) (200,1,30000,300)
    (400,1,20000,300) (800,1,12000,400) (800,2,12000,400) (1600,2,7000,500)          about one hour on two cores
Errors: batch means with 20 batches (one standard error); integrated autocorrelation time of the length and of the difference of the widths.
4 pi Psi/mu^2: the body is optimised on one half of the data and evaluated on the other half.
Usage: mc_table.py DIRECTORY [tab-mc.tex]    (row n = 500: constants from refvec500.py)"""
import glob, gzip, os, re, sys
import numpy as np
from psi import psi, g_of
def load(f):
    L = [l.split() for l in (gzip.open(f, "rt") if f.endswith("gz") else open(f))]
    return np.array([[float(x) for x in l[:14]] for l in L]), [np.array(l[15:], float).reshape(-1, 2) / 2 for l in L]
def tau(x):
    x = x - x.mean(); n = len(x); f = np.fft.rfft(x, 2 * n); a = np.fft.irfft(f * np.conj(f))[:n]; a /= a[0]; t = .5
    for k in range(1, n):
        t += a[k]
        if k >= 6 * t: break
    return t
def ratio(a, b, k=20):
    P = np.array([x.mean() for x in np.array_split(a, k)]); Q = np.array([x.mean() for x in np.array_split(b, k)]); r = P.mean() / Q.mean()
    return r, (P - r * Q).std(ddof=1) / k**.5 / Q.mean()
show = lambda z, d: f"{z[0]:.{d}f}({z[1]:.{d}f})"
if __name__ == "__main__":
    if len(sys.argv) < 2: sys.exit(__doc__)
    rows = [(500, r"500&13384863&--&79.069(0.004)&1.19(0.02)&-2.27(0.02)&--&$\ge0.99992$")]
    for n in (50, 100, 200, 400, 800, 1600):
        T = [load(f) for f in sorted(glob.glob(os.path.join(sys.argv[1], "m%d_*.txt*" % n)))]
        if not T: print("no data for n =", n); continue
        t = max(max(tau(np.sqrt(a[:, 0])), tau(a[:, 4] - a[:, 13])) for a, _ in T); a = np.vstack([a for a, _ in T]); Fr = [f for _, F in T for f in F]
        l = np.sqrt(a[:, 0]) / 2; mu = ratio(l, np.ones(len(l))); N = len(l); h = N // 2; d = np.empty(N)
        c = [ratio(l * (np.cos(k * a[:, 1]) + np.cos(k * a[:, 2])) / 2, l) for k in (4, 8)]; w = ratio(a[:, 4] - a[:, 13], a[:, 13])
        for fit, test in ((slice(0, h), slice(h, N)), (slice(h, N), slice(0, h))):
            r = psi([(1, [tuple(z) for z in f]) for f in Fr[fit]], it=200, tol=1e-5); m, C = r["m"], r["C"]; s = np.sqrt((m * g_of(C, m)).sum() / 16)
            d[test] = [g_of(C, m, f).max() / 8 / s for f in Fr[test]]
        x, e = ratio(d, l); m1 = ratio(np.array([f.sum(1).max() for f in Fr]), l); m8 = ratio(2**.5 * np.array([f[:, 0].max() for f in Fr]), l)
        th = np.degrees((a[:, 1] + a[:, 2]) / 2); miss = [(mu[0] * np.pi / 36 * (1 - 9 * z), mu[0] * np.pi / 4 * y) for z, y in (ratio(l * s_, l) for s_ in (th < 5, th >= 40))]
        rows.append((n, f"{n}&{N}&{t:.1f}&{show(mu, 2)}&" + "&".join(show((p * mu[0], q * mu[0]), 2) for p, q in c) + f"&{show((100 * w[0], 100 * w[1]), 2)}&{np.pi * x * x:.5f}({2 * np.pi * x * e:.5f})"))
        print(rows[-1][1], "| mu_1/mu", show(m1, 4), " sqrt2 mu_inf/mu", show(m8, 4), " missing mass * mu, first and last bin", show(miss[0], 2), show(miss[1], 2), flush=True)
    if len(sys.argv) > 2:
        body = "\\\\\n".join(re.sub(r"&-(\d[\d.]*)", r"&$-\1$", r) for _, r in sorted(rows))
        open(sys.argv[2], "w").write("\\small\\setlength{\\tabcolsep}{5pt}\\begin{tabular}{rrrlllll}\\toprule\n$n$&samples&$t_{\\rm int}$&$\\mu$&$\\mu\\hat\\nu_n(4)$&$\\mu\\hat\\nu_n(8)$&$100(\\frac{\\bar w_0}{\\bar w_{45}}-1)$&$4\\pi\\Psi_n/\\mu^2$\\\\\\midrule\n" + body + "\\\\\\bottomrule\\end{tabular}\n")
