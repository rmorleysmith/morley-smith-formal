"""S68: the forced-zero counts of E_i^a x E_rho^b (TauTrack/Zeta12/ForcedZeros.lean, ForcedTotal.lean).

1. A direct mirror of `forcedZeros a b n t4` (block enumeration), exact integers, and the closed
   formula `forcedTotal_eq` (Vandermonde collapse over all odd degrees), compared for a, b <= 7.
2. The mixed sign law `bbSignMixed` against PARI's root number of the Rankin-Selberg L-function
   f_{psi_i^j} (x) f_{psi_rho^l}, for every pair with j + l odd, j + l <= 9 (twenty pairs; analytic,
   printed with the functional-equation check, as in zeta12_beilinson_bloch.py).
Usage: zeta12_forced_zeros.py [--signs]
"""
import os
import sys
from math import comb


def wI(j):
    return 1 if j % 8 in (1, 3) else -1


def wR(t4, j):
    return 1 if j % 12 in ((1, 7, 9) if t4 else (1, 3, 7)) else -1


def mixed(j, l):
    s = (-1) ** max(j + 1, l + 1)
    return s if j % 2 else -s * (1 if l % 3 == 0 else -1)


def tP(n):
    return comb(n + 1, 2)


def tM(n):
    return comb(n, 2)


def forced(a, b, n, t4=False):
    tot = 0
    for r in range(n + 1):
        for s in range(n + 1 - r):
            for u in range(n + 1 - r - s):
                v = n - r - s - u
                m = comb(a, r) * comb(a, s) * comb(b, u) * comb(b, v)
                if s < r and v < u and mixed(r - s, u - v) == -1:
                    tot += m
                if s < r and u == v and wI(r - s) == -1:
                    tot += m
                if r == s and v < u:
                    c = comb(b, u) * comb(b, v)
                    tot += (tP(comb(a, r)) * (wR(t4, u - v) == -1)
                            + tM(comb(a, r)) * (wR(not t4, u - v) == -1)) * c
    return tot


def closed(a, b, t4=False):
    Ai = sum(comb(2 * a, a + j) for j in range(1, a + 1) if j % 2 and wI(j) == -1)
    Ar = lambda t: sum(comb(2 * b, b + l) for l in range(1, b + 1) if l % 2 and wR(t, l) == -1)
    M = sum(comb(2 * a, a + j) * comb(2 * b, b + l) for j in range(1, a + 1)
            for l in range(1, b + 1) if (j + l) % 2 and mixed(j, l) == -1)
    TP = sum(tP(comb(a, r)) for r in range(a + 1))
    TM = sum(tM(comb(a, r)) for r in range(a + 1))
    assert 2 * TP == comb(2 * a, a) + 2 ** a and 2 * TM + 2 ** a == comb(2 * a, a)
    return comb(2 * b, b) * Ai + TP * Ar(t4) + TM * Ar(not t4) + M


for a in range(8):
    for b in range(8):
        for t4 in (False, True):
            tot = sum(forced(a, b, n, t4) for n in range(1, 2 * a + 2 * b + 1, 2))
            assert tot == closed(a, b, t4), (a, b, t4)
    assert all(forced(a, b, 3) == a * comb(b, 2) + comb(a, 2) * b for b in range(8))
assert closed(3, 3) == 192 and closed(3, 3, True) == 200 and closed(4, 4) == 3696
print("closed formula = degree-by-degree count for a, b <= 7, both rows")
print("totals over Q, a = b = 0..7:", [closed(a, a) for a in range(8)])

if "--signs" in sys.argv:
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(6 * 10 ** 9)
    pari("default(realprecision, 30)")
    here = os.path.dirname(os.path.abspath(__file__))
    pari(f'read("{os.path.join(here, "zeta12_beilinson_bloch.gp")}")')
    Ei, Er = pari("ellinit([0,0,0,-1,0])"), pari("ellinit([0,0,1,0,0])")
    for tot in (3, 5, 7, 9):
        for j in range(1, tot):
            l = tot - j
            L = pari("tensL")(pari("cmform")(Ei, -4, j), pari("cmform")(Er, -3, l))
            w = float(pari.real(pari.lfunrootres(L)[2]))
            print(f"  (j,l) = ({j},{l}): formula {mixed(j, l):+d}, lfunrootres {w:+.6f}, "
                  f"feq 2^{int(pari.lfuncheckfeq(L))}", flush=True)
print("done")
