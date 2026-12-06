"""The Leech lattice as a frame: at rho it is not principal, at i it is (CS-FRAMES §11.21).

Frames at rho are hexagonal: integral G with G J G = 3J, G = J (mod 2), so det G = 3^g (§11.18). Frames at i are
Gaussian: G J G = J, so G is unimodular (§11.15). The Leech lattice is unimodular, so with a fixed-point-free w it
is never a hexagonal frame, while with a fixed-point-free i it is a Gaussian one (Beauville, arXiv:1112.2843,
Example 2).

Asserted (exact arithmetic only):
 (a) the complex Leech lattice from the ternary Golay code: N0 = {x in Z[w]^12 : x mod theta in C12} with
     norm (2/3)|x|^2 is the Niemeier lattice A2^12 (72 roots); its theta-neighbour along w = (-2, -2, 1^10)
     (times units = 1 mod theta) is even unimodular with 196560 minimal vectors and no roots: the Leech
     lattice, with w acting without fixed points; Aut(Lambda, w) has order 2690072985600 = 6|Suz|;
     the Riemann form E(x, y) = B(theta x, y) has elementary divisors 1^12 3^12, so the polarization has
     type (1^6, 3^6) and no unimodular Hermitian form exists on this Z[w]-lattice (det G = 3^12 would be
     needed); the 196560 minimal vectors fill 65520 classes of Lambda/theta Lambda = F_3^12, three each
     (v, wv, w^2 v);
 (b) the principal frames under Lambda: M = theta Lambda + C for a Lagrangian C of (Lambda/theta Lambda,
     E mod 3); every such M has no vector of norm 2 (M is inside Lambda), so none is realised; the Golay
     coordinates give one, C = image of Lambda cap theta Z[w]^12: det G_M = 3^12, det(E/3) = 1,
     1188 vectors of norm 4, |U(M)| = 169707392870400; another is K12 + K12: two Coxeter-Todd lattices glued
     along an anti-isometry of K12^*/K12 = F_3^6 give an even unimodular lattice with 196560 minimal vectors
     and no roots, so the Leech lattice contains K12 + K12 (w-stably, index 3^6);
 (c) the Borweins' identities a^3 = b^3 + c^3 and E4 = a^4 + 8 a c^3 (q-series to q^30; Sturm bound 2), with
     b^9 c^3 = 27 Delta from the eta quotients; so Theta_Leech = E4^3 - 720 Delta = (a^4 + 8ac^3)^3 - (80/3) b^9 c^3,
     and where a = 0 (the frame point tau0 = 1/2 + i/(2 sqrt3), §11.19) Theta_Leech = (80/3) c^12 while
     Theta_K12 = (4/3) c^6: Theta_Leech(tau0) = 15 Theta_K12(tau0)^2;
 (d) the Leech lattice at i: K = eps_S pi (pi a fixed-point-free involution of M24, S a dodecad with
     pi(S) = complement) has K^2 = -1, preserves the Leech lattice, and E(x, y) = B(Kx, y) is unimodular;
     U(Lambda, i) = Aut(G, E) has order 2012774400 = 8|G2(4)|; it has 7 orbits on the 2^24 characteristics
     (quadratic refinements of E mod 2): 8386560 odd and 262080, 1965600, 2016, 4193280, 1965600, 2080 even.
Printed (floats, never asserted): |theta|^2 on the even orbits in the ratio 2 : 1 : 1 : 1/2 : 0 : 0, computed as
signed lattice sums (Poisson, §11.19) over the 2^24 cosets of the product lattice sqrt2 (1+i) Z[i]^12; the odd
ones vanish; the Leech theta at the CM points (-720 Delta at tau0, 1008 Delta = (63/4) theta4^24 at i).
Run: python3 scripts/numerics/frames_leech.py   (about 4 minutes, 6 GB)
"""
import itertools
import time

import cypari2
import mpmath as mp
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

pari = cypari2.Pari()
pari.allocatemem(4 * 10 ** 9)
T0 = time.time()


def topari(M):
    r, c = M.shape
    return pari.matrix(r, c, [int(M[i, j]) for i in range(r) for j in range(c)])


def frompari(P, r, c):
    return np.array([[int(P[j][i]) for j in range(c)] for i in range(r)], dtype=object)


def blocks(n):
    I = np.eye(n, dtype=object); Z = 0 * I
    return np.block([[2 * I, -I], [-I, 2 * I]]), np.block([[Z, -I], [I, Z]])


def vec(coeffs):
    return np.array([c[0] for c in coeffs] + [c[1] for c in coeffs], dtype=object)


def emul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def hnf(gens):
    M = np.array(gens, dtype=object).T
    H = pari.mathnf(topari(M))
    return frompari(H, M.shape[0], len(H))


def snf(M):
    return sorted(int(abs(d)) for d in pari.matsnf(topari(M)))


def rank3(M):
    return int(pari.matrank(pari.Mod(1, 3) * topari(np.array(M, dtype=object))))


def autgroup(G, E):
    """Aut(G, E) via PARI qfauto on an LLL-reduced basis; generators returned in the original basis."""
    U = frompari(pari.qflll(topari(G)), G.shape[0], G.shape[0])
    Gr, Er = U.T.dot(G).dot(U), U.T.dot(E).dot(U)
    A = pari.qfauto([topari(Gr), topari(Er)])
    Um, Ui = sp.Matrix(U.tolist()), sp.Matrix(U.tolist()).inv()
    gens = []
    for T in A[1]:
        g = Um * sp.Matrix(frompari(T, G.shape[0], G.shape[0]).tolist()) * Ui
        gens.append(np.array(g.tolist(), dtype=object))
    return int(A[0]), gens


THETA = (1, 2)   # 1 + 2w = sqrt(-3)
n = 12
G0, J = blocks(n)

# ---------------- (a) the complex Leech lattice from the ternary Golay code ----------------
Agol = [[0, 1, 1, 1, 1, 1], [1, 0, 1, 2, 2, 1], [1, 1, 0, 1, 2, 2], [1, 2, 1, 0, 1, 2], [1, 2, 2, 1, 0, 1],
        [1, 1, 2, 2, 1, 0]]
Gen = [list(np.eye(6, dtype=int)[i]) + Agol[i] for i in range(6)]
golay = {tuple(int(x) for x in np.array(co).dot(np.array(Gen)) % 3) for co in itertools.product(range(3), repeat=6)}
wts = {}
for c in golay:
    wts[sum(1 for t in c if t)] = wts.get(sum(1 for t in c if t), 0) + 1
assert len(golay) == 729 and wts == {0: 1, 6: 264, 9: 440, 12: 24}
w12 = next(c for c in golay if all(c))
gol = {tuple((c[i] * (1 if w12[i] == 1 else -1)) % 3 for i in range(n)) for c in golay}   # monomially equivalent,
assert (1,) * 12 in gol                                                                        # all-ones a word
basis, cur = [], []
for c in sorted(gol):
    if rank3(np.array(cur + [list(c)])) > len(cur):
        cur.append(list(c)); basis.append(c)
    if len(basis) == 6:
        break
gens = [vec([(c[i], 0) for i in range(n)]) for c in basis]
for i in range(n):
    for u in [(1, 0), (0, 1)]:
        a = [(0, 0)] * n; a[i] = emul(THETA, u); gens.append(vec(a))
BN = hnf(gens)
GN = BN.T.dot(G0).dot(BN) // 3
assert int(pari.matdet(topari(GN))) == 1 and int(pari.qfminim(topari(GN), 2)[0]) == 72
TH = np.zeros((24, 24), dtype=object); W = np.zeros((24, 24), dtype=object)
for i in range(n):
    TH[i, i] = 1; TH[i, 12 + i] = -2; TH[12 + i, i] = 2; TH[12 + i, 12 + i] = -1
    W[i, 12 + i] = -1; W[12 + i, i] = 1; W[12 + i, 12 + i] = -1


def neighbour(wv):
    """{x in N0 : B(x, theta w) = 0 mod 3} + Z[w] w/theta, in coordinates X = 3x, Gram G0/27."""
    f = BN.T.dot(G0).dot(TH.dot(wv)); assert all(x % 3 == 0 for x in f); f = f // 3
    k = next(j for j in range(24) if f[j] % 3)
    z = []
    for j in range(24):
        e = np.zeros(24, dtype=object); e[j] = 1
        if j == k:
            e[j] = 3
        else:
            e[k] = (-f[j] * pow(int(f[k]), -1, 3)) % 3
        z.append(3 * BN.dot(e))
    z += [-TH.dot(wv), -W.dot(TH.dot(wv))]
    B3 = hnf(z)
    return B3, B3.T.dot(G0).dot(B3) // 27


wv = vec([(-2, 0), (-2, 0)] + [(1, 0)] * 10)
B3, GL = neighbour(wv)
assert (B3.T.dot(G0).dot(B3) % 27 == 0).all()
assert int(pari.matdet(topari(GL))) == 1 and all(GL[i, i] % 2 == 0 for i in range(24))
assert int(pari.qfminim(topari(GL), 2)[0]) == 0 and int(pari.qfminim(topari(GL), 4)[0]) == 196560
B3i = sp.Matrix(B3.tolist()).inv()


def inbasis(M):
    R = B3i * sp.Matrix(M.tolist()) * sp.Matrix(B3.tolist())
    assert all(x.is_integer for x in R)
    return np.array(R.tolist(), dtype=object)


Wb, Tb = inbasis(W), inbasis(TH)
I24 = np.eye(24, dtype=object)
assert (Wb.dot(Wb) + Wb + I24 == 0).all() and (Wb.T.dot(GL).dot(Wb) == GL).all()
EL = Tb.T.dot(GL)
assert (EL.T == -EL).all() and snf(EL) == [1] * 12 + [3] * 12
assert autgroup(GL, EL)[0] == 2690072985600 == 6 * 448345497600
# classes mod theta Lambda: phi(x) = (E x mod 3) on 12 independent rows
E3 = np.array(EL % 3, dtype=np.int64)
rows = []
for r in range(24):
    if rank3(E3[rows + [r]]) > len(rows):
        rows.append(r)
P3 = E3[rows]
assert len(rows) == 12 and ((P3.dot(np.array(Tb, dtype=np.int64)) % 3) == 0).all()
mv = pari.qfminim(topari(GL), 4)
X = np.array(frompari(mv[2], 24, int(mv[0]) // 2), dtype=np.int64).T
X = np.vstack([X, -X])
keys = ((X.dot(P3.T)) % 3).dot(3 ** np.arange(12))
_, cnt = np.unique(keys, return_counts=True)
assert len(cnt) == 65520 and (cnt == 3).all()
print("(a) complex Leech from the ternary Golay code: even unimodular, 196560 minimal vectors, no roots;"
      " |Aut(Lambda, w)| = 6|Suz|; E of type 1^12 3^12, so not a frame; 65520 classes mod theta, 3 each"
      "  [%.0fs]" % (time.time() - T0))

# ---------------- (b) principal frames under Lambda ----------------


def lat_intersect(A, Bm):
    K = pari.matkerint(topari(np.hstack([A, -Bm])))
    K = frompari(K, 48, len(K))
    g = A.dot(K[:24])
    return hnf([g[:, j] for j in range(g.shape[1])])


D1 = TH.dot(3 * np.eye(24, dtype=object))            # theta Z[w]^12 in X-coordinates
L1 = lat_intersect(B3, D1)
img = (P3.dot(np.array((B3i * sp.Matrix(L1.tolist())).tolist(), dtype=np.int64))) % 3
bmat = None
assert rank3(img) == 6
# isotropy for E mod 3: E(x, y) for x, y in L1
EL1 = np.array((B3i * sp.Matrix(L1.tolist())).tolist(), dtype=object)
assert (EL1.T.dot(EL).dot(EL1) % 3 == 0).all()
M = hnf([v for v in L1.T] + [v for v in TH.dot(B3).T])
CM = np.array((B3i * sp.Matrix(M.tolist())).tolist(), dtype=object)
GM = CM.T.dot(GL).dot(CM); EM = CM.T.dot(EL).dot(CM)
assert all(x % 3 == 0 for x in EM.flatten()); EM = EM // 3
assert abs(int(pari.matdet(topari(CM)))) == 3 ** 6
assert int(pari.matdet(topari(GM))) == 3 ** 12 and int(pari.matdet(topari(EM))) == 1
assert int(pari.qfminim(topari(GM), 2)[0]) == 0 and int(pari.qfminim(topari(GM), 4)[0]) == 1188
assert autgroup(GM, EM)[0] == 169707392870400
# K12 + K12 glued
Gs = np.array([
    [4, 2, -2, 2, 2, 0, 1, 2, -2, 2, 2, 0], [2, 4, 0, 0, 0, -2, 0, 1, 0, 2, 2, 0],
    [-2, 0, 4, -2, -2, -2, -2, 0, 1, -2, -2, 2], [2, 0, -2, 4, 2, 2, 2, 2, -2, 1, 0, 0],
    [2, 0, -2, 2, 4, 2, 2, 2, -2, 0, 1, 0], [0, -2, -2, 2, 2, 4, 2, 0, 0, 0, 0, -1],
    [1, 0, -2, 2, 2, 2, 4, 0, 0, 0, 0, 0], [2, 1, 0, 2, 2, 0, 0, 4, -2, 0, 0, 2],
    [-2, 0, 1, -2, -2, 0, 0, -2, 4, 0, 0, 0], [2, 2, -2, 1, 0, 0, 0, 0, 0, 4, 2, -2],
    [2, 2, -2, 0, 1, 0, 0, 0, 0, 2, 4, -2], [0, 0, 2, 0, 0, -1, 0, 2, 0, -2, -2, 4]], dtype=object)
_, J6 = blocks(6)
I12 = np.eye(12, dtype=object)
Wk = (J6.dot(Gs) - I12) // 2
Thk = 2 * Wk + I12
assert (Thk.dot(Thk) == -3 * I12).all()
cur, bv = Thk.copy(), []
for j in range(12):
    e = np.zeros((12, 1), dtype=object); e[j, 0] = 1
    if rank3(np.hstack([cur, e])) > rank3(cur):
        cur = np.hstack([cur, e]); bv.append(np.array([1 if i == j else 0 for i in range(12)], dtype=object))
assert len(bv) == 6
Qk = lambda y: (int(y.dot(Gs).dot(y)) // 2) % 3
bk = lambda y, z: int(y.dot(Gs).dot(z)) % 3
vecs = [sum(c * b for c, b in zip(co, bv)) for co in itertools.product(range(3), repeat=6)]
vecs = [np.array(v, dtype=object) for v in vecs]


def ortho(sgn, target, rnd):
    for _ in range(2000):
        ch = []
        for k in range(6):
            cands = [v for v in vecs if (sgn * Qk(v)) % 3 != 0 and all(bk(v, c) == 0 for c in ch)]
            if target is not None:
                cands = [v for v in cands if (sgn * Qk(v)) % 3 == target[k]]
            if not cands:
                break
            ch.append(cands[rnd.randrange(len(cands))])
        if len(ch) == 6:
            return ch
    return None


import random
e_ = ortho(1, None, random.Random(1))
f_ = ortho(-1, [Qk(v) for v in e_], random.Random(2))
Th2 = np.block([[Thk, 0 * Thk], [0 * Thk, Thk]]); W2 = np.block([[Wk, 0 * Wk], [0 * Wk, Wk]])
gens = [3 * I24[:, j] for j in range(24)]
for a_, b_ in zip(e_, f_):
    g = np.concatenate([a_, b_]); gens += [-Th2.dot(g), -Th2.dot(W2.dot(g))]
Hg = hnf(gens)
G2 = np.block([[Gs, 0 * Gs], [0 * Gs, Gs]])
Gg = Hg.T.dot(G2).dot(Hg); assert (Gg % 9 == 0).all(); Gg = Gg // 9
assert int(pari.matdet(topari(Gg))) == 1 and all(Gg[i, i] % 2 == 0 for i in range(24))
assert int(pari.qfminim(topari(Gg), 2)[0]) == 0 and int(pari.qfminim(topari(Gg), 4)[0]) == 196560
print("(b) principal frames theta Lambda + C: the Golay Lagrangian gives det 3^12, det(E/3) = 1, no norm 2,"
      " 1188 of norm 4, |U| = 169707392870400; K12 + K12 glued along F_3^6 is the Leech lattice  [%.0fs]"
      % (time.time() - T0))

# ---------------- (c) the Borweins' cubic identities and the Leech theta at tau0 ----------------
NQ = 31


def ser_mul(u, v):
    w = [0] * NQ
    for i, x in enumerate(u):
        if x:
            for j, y in enumerate(v[:NQ - i]):
                w[i + j] += x * y
    return w


def eta_prod(k, e):   # prod (1 - q^{kn})^e as a q-series (exponent e may be negative)
    s = [1] + [0] * (NQ - 1)
    for m in range(1, NQ):
        if k * m >= NQ:
            break
        f = [0] * NQ
        if e >= 0:
            f = [1] + [0] * (NQ - 1)
            for _ in range(e):
                g = [0] * NQ; g[0] = 1; g[k * m] = -1; f = ser_mul(f, g)
        else:
            f = [0] * NQ
            for t in range(0, NQ, k * m):
                f[t] = 1                                   # 1/(1 - q^{km})
            f0 = [1] + [0] * (NQ - 1)
            for _ in range(-e):
                f0 = ser_mul(f0, f)
            f = f0
        s = ser_mul(s, f)
    return s


a_ser = [0] * NQ
R = 10
for x in range(-R, R + 1):
    for y in range(-R, R + 1):
        m = x * x + x * y + y * y
        if m < NQ:
            a_ser[m] += 1
a3 = ser_mul(ser_mul(a_ser, a_ser), a_ser)
b3 = ser_mul(eta_prod(1, 9), eta_prod(3, -3))              # b^3 = eta(t)^9/eta(3t)^3 (q-powers cancel)
c3 = [0] + [27 * x for x in ser_mul(eta_prod(3, 9), eta_prod(1, -3))][:NQ - 1]   # c^3 = 27 q (...)
assert a3 == [x + y for x, y in zip(b3, c3)]
sig3 = lambda m: sum(d ** 3 for d in range(1, m + 1) if m % d == 0)
E4 = [1] + [240 * sig3(m) for m in range(1, NQ)]
assert E4 == [x + 8 * y for x, y in zip(ser_mul(a3, a_ser), ser_mul(a_ser, c3))]
Delta = [0] + eta_prod(1, 24)[:NQ - 1]
b9c3 = ser_mul(ser_mul(ser_mul(b3, b3), b3), c3)
assert b9c3 == [27 * x for x in Delta]
leech = [x - 720 * y for x, y in zip(ser_mul(ser_mul(E4, E4), E4), Delta)]
assert leech[:5] == [1, 0, 196560, 16773120, 398034000]
print("(c) a^3 = b^3 + c^3, E4 = a^4 + 8ac^3, b^9 c^3 = 27 Delta (to q^30): Theta_Leech = (a^4 + 8ac^3)^3"
      " - (80/3) b^9 c^3, so at a = 0: Theta_Leech = 15 Theta_K12^2")

# ---------------- (d) the Leech lattice at i ----------------
p23, INF = 23, 23
QR = {(x * x) % p23 for x in range(1, p23)}
inv = lambda x: pow(x, p23 - 2, p23)
mk = lambda f: Permutation([f(x) for x in range(24)])
alpha = mk(lambda x: INF if x == INF else (x + 1) % p23)
beta = mk(lambda x: INF if x == INF else (2 * x) % p23)
gamma = mk(lambda x: 0 if x == INF else (INF if x == 0 else (-inv(x)) % p23))
delta = mk(lambda x: x if x in (INF, 0) else ((pow(x, 3, p23) * inv(9)) % p23 if x in QR else (9 * pow(x, 3, p23)) % p23))
M24 = PermutationGroup([alpha, beta, gamma, delta])
bit = lambda S: sum(1 << i for i in S)
gb = []
for w_ in [bit({(x + t) % p23 for x in QR | {0}}) for t in range(23)] + [bit(range(24))]:
    for b_ in gb:
        w_ = min(w_, w_ ^ b_)
    if w_:
        gb.append(w_)
code = {0}
for b_ in gb:
    code |= {x ^ b_ for x in code}
assert len(code) == 4096
perm = [3, 23, 19, 0, 17, 20, 13, 12, 10, 21, 8, 14, 7, 6, 11, 18, 22, 4, 15, 2, 5, 9, 16, 1]
S = 0b11001100110000110101110
assert M24.contains(Permutation(perm)) and all(perm[perm[i]] == i != perm[i] for i in range(24))
assert S in code and bin(S).count("1") == 12 and bit({perm[i] for i in range(24) if S >> i & 1}) == (1 << 24) - 1 - S
inS = [(S >> i) & 1 for i in range(24)]
gens = [np.array([2 * ((b_ >> i) & 1) for i in range(24)], dtype=object) for b_ in gb]
for i in range(1, 24):
    v = np.zeros(24, dtype=object); v[i] = 4; v[0] = 4; gens.append(v)
v = np.zeros(24, dtype=object); v[0] = 8; gens.append(v)
gens.append(np.array([-3] + [1] * 23, dtype=object))
B = hnf(gens)                                        # Leech in y = 2x (TauCeti's x), norm |y|^2/8
G = B.T.dot(B); assert (G % 8 == 0).all(); G = G // 8
assert int(pari.matdet(topari(G))) == 1 and int(pari.qfminim(topari(G), 4)[0]) == 196560
Ky = np.zeros((24, 24), dtype=object)
for j in range(24):
    Ky[perm[j], j] = -1 if inS[perm[j]] else 1
assert (Ky.dot(Ky) == -I24).all()
Bi = sp.Matrix(B.tolist()).inv()
Kb = Bi * sp.Matrix(Ky.tolist()) * sp.Matrix(B.tolist())
assert all(x.is_integer for x in Kb)
Kb = np.array(Kb.tolist(), dtype=object)
assert (Kb.T.dot(G).dot(Kb) == G).all()
E = Kb.T.dot(G)
assert (E.T == -E).all() and int(pari.matdet(topari(E))) == 1
ordU, ugens = autgroup(G, E)
assert ordU == 2012774400 == 8 * 251596800
for g in ugens:
    assert (g.T.dot(G).dot(g) == G).all() and (g.T.dot(E).dot(g) == E).all()
print("(d) Leech with i = eps_S pi: K^2 = -1, E unimodular, |U(Lambda, i)| = 2012774400 = 8|G2(4)|  [%.0fs]"
      % (time.time() - T0))

# refinements q = q0 + E(., mu), q0 = sum_{i<j} a_i a_j E_ij on basis coordinates a
B64 = np.array(B, dtype=np.int64); E64 = np.array(E, dtype=np.int64)
Ginv = np.array(sp.Matrix(G.tolist()).inv().tolist(), dtype=np.int64)
Up = np.triu(E64 % 2, 1)
q0 = lambda A: (((A % 2).dot(Up) % 2) * (A % 2)).sum(-1) % 2


def coords(Y):
    T = Y.dot(B64); assert (T % 8 == 0).all()
    return (T // 8).dot(Ginv.T)


NN = 1 << 24
zeros = 0
for s in range(0, NN, 1 << 21):
    idx = np.arange(s, s + (1 << 21), dtype=np.int64)
    zeros += int((q0((idx[:, None] >> np.arange(24)) & 1) == 0).sum())
assert zeros == 2 ** 23 + 2 ** 11                     # Arf(q0) = 0: q0 + E(., mu) is even iff q0(mu) = 0
# orbits of U on characteristics: mu -> g mu + c_g
E2inv = np.array(sp.Matrix(E.tolist()).inv().tolist(), dtype=np.int64) % 2
idx = np.arange(NN, dtype=np.int64)
imgs = []
for g in ugens:
    g64 = np.array(g, dtype=np.int64)
    ginv = np.array(sp.Matrix(g.tolist()).inv().tolist(), dtype=np.int64)
    c = E2inv.dot(q0(ginv.T % 2)) % 2
    cols = [int(sum(int(g64[j, i] % 2) << j for j in range(24))) for i in range(24)]
    im = np.full(NN, int(sum(int(c[j]) << j for j in range(24))), dtype=np.int64)
    for i in range(24):
        im ^= ((idx >> i) & 1) * cols[i]
    imgs.append(im)
lab = idx.copy()
while True:
    old = lab.copy()
    for im in imgs:
        m_ = np.minimum(lab, lab[im]); np.minimum.at(m_, im, lab); lab = m_
    lab = lab[lab]; lab = lab[lab]
    if (lab == old).all():
        break
del imgs
reps, counts = np.unique(lab, return_counts=True)
del lab
par = q0((reps[:, None] >> np.arange(24)) & 1)
assert sorted(zip(par.tolist(), counts.tolist())) == sorted(
    [(1, 8386560), (0, 262080), (0, 1965600), (0, 2016), (0, 4193280), (0, 1965600), (0, 2080)])
print("    7 orbits on the 2^24 characteristics: odd 8386560; even 262080, 1965600, 2016, 4193280, 1965600,"
      " 2080  [%.0fs]" % (time.time() - T0))

# ---------------- printed: |theta|^2 on the orbits ----------------
pairs = [(j, perm[j]) for j in range(24) if inS[j]]       # z = y_j + i y_{pi j}: K acts as i
Jc = np.array([p_[0] for p_ in pairs]); Jpc = np.array([p_[1] for p_ in pairs])


def code_of(u, v):
    u0, v0 = u % 4, v % 4
    return u0 + 4 * v0 + 16 * ((((u - u0) // 4) + ((v - v0) // 4)) % 2)


REP = np.array([(c_ % 4, (c_ // 4) % 4 + 4 * (c_ // 16)) for c_ in range(32)], dtype=np.int64)
ADD = np.array([[code_of(REP[a_, 0] + REP[b_, 0], REP[a_, 1] + REP[b_, 1]) for b_ in range(32)] for a_ in range(32)],
               dtype=np.uint8)
keyf = lambda Cd: (Cd.astype(np.int64) << (5 * np.arange(12, dtype=np.int64))).sum(1)
H = np.zeros((1, 12), dtype=np.uint8)
for i in range(24):
    g = np.array([code_of(int(B64[Jc[k], i]), int(B64[Jpc[k], i])) for k in range(12)], dtype=np.uint8)
    keys = np.sort(keyf(H)); mult = [np.zeros(12, dtype=np.uint8)]; cur = g.copy()
    while True:
        kk = keyf(cur[None, :])[0]; pos = np.searchsorted(keys, kk)
        if pos < len(keys) and keys[pos] == kk:
            break
        mult.append(cur.copy()); cur = ADD[cur, g]
    if len(mult) > 1:
        H = np.concatenate([ADD[H, m_[None, :]] for m_ in mult])
assert len(H) == NN
H64 = H.astype(np.int64)
Q = np.zeros(NN, dtype=np.uint8)
for s in range(0, NN, 1 << 20):
    Y = np.zeros((min(NN, s + (1 << 20)) - s, 24), dtype=np.int64)
    Y[:, Jc] = REP[H64[s:s + len(Y)], 0]; Y[:, Jpc] = REP[H64[s:s + len(Y)], 1]
    Q[s:s + len(Y)] = q0(coords(Y))
Lk = np.zeros((12, 2), dtype=np.int64)
for k in range(12):
    for t, (du, dv) in enumerate([(4, 4), (4, -4)]):
        y = np.zeros(24, dtype=np.int64); y[Jc[k]] = du; y[Jpc[k]] = dv
        Lk[k, t] = q0(coords(y[None, :]))[0]
aa, bb = np.meshgrid(np.arange(-8, 9), np.arange(-8, 9), indexing="ij")
msk = (aa + bb) % 2 == 0
aa, bb = aa[msk], bb[msk]
up, vp, al, be = 4 * aa, 4 * bb, (aa + bb) // 2, (aa - bb) // 2


def Fsum(mu):
    """sum over Lambda of (-1)^{q0(l) + E(l, mu)} exp(-pi N(l)/2), split over the cosets of sqrt2 (1+i) Z[i]^12"""
    um, vm = mu[Jc], mu[Jpc]
    phi = np.zeros((12, 32), dtype=complex)
    for k in range(12):
        sg = (-1.0) ** ((al * Lk[k, 0] + be * Lk[k, 1]) % 2)
        e2 = (up * vm[k] - vp * um[k]) / 8.0
        for c_ in range(32):
            ux, vx = REP[c_]
            phi[k, c_] = (sg * np.exp(1j * np.pi * ((ux * vp - vx * up) / 8.0 + e2))
                          * np.exp(-np.pi / 2 * ((ux + up) ** 2 + (vx + vp) ** 2) / 8.0)).sum()
    num = (REP[H64, 0] * vm[None, :] - REP[H64, 1] * um[None, :]).sum(1)
    sign = 1.0 - 2.0 * ((Q.astype(np.int64) + num // 8) % 2)
    prod = np.ones(NN, dtype=complex)
    for k in range(12):
        prod *= phi[k][H64[:, k]]
    return (sign * prod).sum()


vals = []
for r, cnt_, p_ in zip(reps, counts, par):
    mu = B64.dot(np.array([(int(r) >> j) & 1 for j in range(24)], dtype=np.int64))
    vals.append((int(cnt_), int(p_), Fsum(mu)))
ref = max(abs(v[2]) for v in vals if v[0] == 1965600)
print("    |theta|^2 on the orbits, relative (Poisson sums; floats):")
for cnt_, p_, f in sorted(vals, key=lambda t: (t[1], -abs(t[2]))):
    print("      %8d %s  %.12f" % (cnt_, "odd " if p_ else "even", (f / ref).real), " imag %.1e" % (f / ref).imag)
mp.mp.dps = 30
eta = lambda t: mp.exp(2j * mp.pi * t / 24) * mp.qp(mp.exp(2j * mp.pi * t))
E4f = lambda t: 1 + 240 * mp.nsum(lambda k: k ** 3 * mp.exp(2j * mp.pi * t * k) / (1 - mp.exp(2j * mp.pi * t * k)), [1, mp.inf])
tau0 = mp.mpf(1) / 2 + 1j / (2 * mp.sqrt(3))
print("    Theta_Leech(tau0)/Delta(tau0) = %s;  Theta_Leech(i)/Delta(i) = %s;  Theta_Leech(i)/theta4(i)^24 = %s" % (
    mp.nstr((E4f(tau0) ** 3 - 720 * eta(tau0) ** 24) / eta(tau0) ** 24, 12),
    mp.nstr((E4f(1j) ** 3 - 720 * eta(1j) ** 24) / eta(1j) ** 24, 12),
    mp.nstr((E4f(1j) ** 3 - 720 * eta(1j) ** 24) / mp.jtheta(4, 0, mp.exp(-mp.pi)) ** 24, 12)))
print("done [%.0fs]" % (time.time() - T0))
