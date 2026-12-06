"""Frames at rho: the Eisenstein E8 and the Coxeter-Todd lattice K12 (CS-FRAMES §11.18, Lean Hub/HexFrames.lean).

At rho the base point rho*1 has real Gram matrix S = G0/sqrt3 with G0 = (2 -1; -1 2); a hexagonal frame is an
integral symmetric G with G J G = 3J and G = J (mod 2). Then W = (JG - 1)/2 is integral with W^2 + W + 1 = 0, and
(Z^{2g}, G, W) is a unimodular Hermitian Z[w]-lattice (G = Tr h, J = Tr(h/sqrt(-3)) up to sign): a principal
polarization on E_rho^g. Realised frames M G0 M^T (M in Sp(2g, Z)) are the standard lattice Z[w]^g.
Coordinates: y in Z^{2n} = (a_1..a_n | b_1..b_n) for x_i = a_i + b_i w; Tr h_std has Gram G0 (blocks), and
E_std(x, y) = Tr(h_std(x, y)/sqrt(-3)) has Gram J = (0 -1; 1 0) (Mathlib's J).

Asserted (exact arithmetic only):
 (a) the Eisenstein E8 = {x in Z[w]^4 : x mod theta in the tetracode}, h = h_std/3: G = Tr h is even unimodular
     with 240 roots; its Riemann form E' = E_std has elementary divisors (1,1,1,1,3,3,3,3): type (1, 1, 3, 3);
     every one of the 80 nonzero classes of E8/theta E8 holds exactly 3 roots, so each of the 40 principal
     Z[w]-overlattices E8 + theta^{-1}U (U a Lagrangian plane of theta^{-1}E8/E8 = F_3^4) has a vector of
     norm 1 and is Z[w]^4 by (b);
     the Lean certificate (e8Eis, e8EisBasis) agrees; Aut(E8, w) has order 155520 (Shephard-Todd G32);
 (b) Hermite: gamma_{2g}^{2g} < (16/3)^g for 2g = 2, 4, 6, 8 (gamma^{2g} = 4/3, 4, 64/3, 256), so a unimodular
     Hermitian Z[w]-lattice of rank <= 4 has a vector of norm 1 and is Z[w]^g (rank 5: Feit 1978);
 (c) K12 = {y in Z[w]^6 : all y_i congruent mod theta, sum y_i = 0 mod 3}, h = h_std/3: det G = 3^6, det E = 1,
     756 minimal vectors of norm 4, no vector of norm 2; the Lean frame k12Frame and its coordinates k12A/k12B:
     3 G = B^T G0 B, G J G = 3 J, G = J (mod 2), the congruences C B = 0 (mod 3); U(K12) = Aut(G, J) has
     order 39191040 (Mitchell's group, Shephard-Todd G34) and Aut(G) has order 78382080;
 (d) the period point Z = X + iY, Y = sqrt3 G22^{-1}, X = G12 G22^{-1}, lies in M_6(Q(sqrt(-3))) and every
     generator of U(K12), and w, fixes Z exactly;
 (e) K12/2K12 = 1 + 378 + 2016 + 1701 classes (norms 0, 4, 6, 8; 1, 2, 2, 12 vectors of least norm); U(K12)
     has orbits 1, 378, 1701 on the 2080 even characteristics; w fixes only the zero characteristic, which is
     q0 = h mod 2; the signed class sums (n4, n6, n8) are (378, -2016, 1701), (58, 32, -27), (-6, 32, 37) and
     1 + n4 + n6 + n8 = 64; Poisson at the self-dual point tau* = i/(2 sqrt3) makes the coset vector
     (T0, T4, T6, T8) an eigenvector of the Hadamard matrix (eigenvalue 64), i.e. T0 = 6 T4 + 32 T6 + 27 T8,
     and that is also the vanishing of the odd thetanulls; the vector (711, 39, 9, 7) satisfies it and gives
     |theta|^2 in the ratio 9216 : 3072 : 1024 = 1 : 1/3 : 1/9 on the orbits 1, 378, 1701;
     Theta_K12 = a^6 - (4/3) a^3 c^3 + (4/3) c^6 (Borwein's cubic a, c; Sturm bound 2, checked to q^9);
 (f) E8 (x) Z[w] in genus 8: G = (2C -1; -1 2C^{-1}) is a hexagonal frame with no vector of norm 2 and
     720 = 240 * 6 / 2 of norm 4 (root (x) unit).
 (g) the proof of 1 : 1/3 : 1/9 (Lean Hub/K12Theta.lean, CS-FRAMES §11.19): the Lean literals P, R = 2P^{-1}, Gen,
     T, D satisfy P^T M P = 2G (M = norm form of Z[w]^6), RP = PR = 2, P = Gen T and R Gen = 0 (mod 2), the parity
     certificate (G - 2J') + (G - 2J')^T = 4D + 4D^T; Gen spans Conway's hexacode; the signed weight enumerators
     are A^6 + 45A^2B^4 + 18B^6, A^6 + 5A^2B^4 - 6B^6, A^6 - 3A^2B^4 + 2B^6 and become -144, -48, -16 B^6 under
     A^2 = -3B^2; the Lean characteristics k12Char4, k12Char8 lie in the orbits 378, 1701; the sign identity
     behind frameTerm_eq_prod holds on 500 random vectors.
Printed cross-checks (floats, never asserted): the 2080 even theta constants at Z (about 50 s): no zeros,
|theta|^2 = (1, 1/3, 1/9) K on the orbits; the coset values T from them against (711, 39, 9, 7)/711;
Theta(tau* + 1/2)/Theta(4 tau*) = 1024/79 and Theta(tau*)/Theta(4 tau*) = 64 to 40 digits; a(tau0) = 0;
the cosets A, B at tau0 = 1/2 + i/(2 sqrt3): A^2 + 3B^2 = 0 and T(tau0)/T(2i/sqrt3) = 1 + sqrt(-3) to 40 digits.
"""
import itertools
import time
from fractions import Fraction

import cypari2
import mpmath as mp
import numpy as np
import sympy as sp

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
PI = np.pi


def topari(M):
    r, c = M.shape
    return pari.matrix(r, c, [int(M[i, j]) for i in range(r) for j in range(c)])


def frompari(P, r, c):
    return np.array([[int(P[j][i]) for j in range(c)] for i in range(r)], dtype=object)


def blocks(n):
    I = np.eye(n, dtype=object); Z = 0 * I
    return np.block([[2 * I, -I], [-I, 2 * I]]), np.block([[Z, -I], [I, Z]])


def vec(coeffs):  # list of (a, b) -> (a | b)
    return np.array([c[0] for c in coeffs] + [c[1] for c in coeffs], dtype=object)


def emul(x, y):  # (a + bw)(c + dw), w^2 = -1 - w
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def hnf(gens):
    M = np.array(gens, dtype=object).T
    H = pari.mathnf(topari(M))
    return frompari(H, M.shape[0], len(H))


def snf(M):
    return sorted(int(abs(d)) for d in pari.matsnf(topari(M)))


THETA = (1, 2)   # 1 + 2w = sqrt(-3)
UNITS = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]

# ---------------- (a) the Eisenstein E8 ----------------
G0_4, J_4 = blocks(4)
tgen = [(1, 0, 1, 1), (0, 1, 1, 2)]   # the tetracode [4, 2, 3] over F_3
code = {tuple((a * np.array(tgen[0]) + b * np.array(tgen[1])) % 3) for a in range(3) for b in range(3)}
assert len(code) == 9 and min(sum(1 for t in c if t) for c in code if any(c)) == 3
gens = [vec([(c[i], 0) for i in range(4)]) for c in code]
for i in range(4):
    for u in [(1, 0), (0, 1)]:
        a = [(0, 0)] * 4; a[i] = emul(THETA, u); gens.append(vec(a))
B8 = hnf(gens)
G8 = B8.T.dot(G0_4).dot(B8); assert all(x % 3 == 0 for x in G8.flatten()); G8 = G8 // 3
E8p = B8.T.dot(J_4).dot(B8)
assert all(G8[i, i] % 2 == 0 for i in range(8)) and int(pari.matdet(topari(G8))) == 1
roots8 = pari.qfminim(topari(G8), 2)
assert int(roots8[0]) == 240
assert snf(E8p) == [1, 1, 1, 1, 3, 3, 3, 3]
# classes of E8 mod theta E8: 80 nonzero classes, 3 roots (r, wr, w^2 r) in each
R8 = frompari(roots8[2], 8, len(roots8[2])); R8 = np.hstack([R8, -R8])
Y8 = B8.dot(R8)        # the roots in Z[w]^4 coordinates
thetaE8 = hnf([vec([emul(THETA, (int(B8[i, k]), int(B8[4 + i, k]))) for i in range(4)]) for k in range(8)])
TI = sp.Matrix(thetaE8.tolist()).inv()
by = {}
for k in range(Y8.shape[1]):
    by.setdefault(tuple(x % 1 for x in TI * sp.Matrix(list(Y8[:, k]))), []).append(k)
assert len(by) == 80 and all(len(v) == 3 for v in by.values())
# A principal Z[w]-overlattice L of E8 (for 3h) is E8 + theta^{-1}U with U a Lagrangian plane of
# theta^{-1}E8/E8 = F_3^4: there are (3^2 + 1)(3 + 1) = 40. U contains a nonzero class, which holds
# theta^{-1}r for a root r, of norm 3h = 1; so L = Z[w] + (rank 3) and L = Z[w]^4 by (b).
assert (3 ** 2 + 1) * (3 + 1) == 40
n1 = pari.qfminim(topari(G0_4), 2)
assert int(n1[0]) == 24   # the overlattice Z[w]^4 of the tetracode model: 24 vectors of norm 1
# Lean certificate
C = np.array([[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0],
              [0, -1, -1, 2, -1, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0],
              [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]], dtype=object)
W8 = np.array([[-1, -1, 1, 0, 0, 0, 1, -2], [0, -1, 1, -1, 1, 0, 1, -3], [-1, -1, 1, -1, 1, 0, 2, -4],
               [-1, -1, 2, -2, 1, 1, 2, -6], [0, -1, 1, -1, 0, 1, 2, -5], [0, 0, 1, -1, 0, 0, 2, -4],
               [0, 0, 0, 0, 0, 0, 1, -3], [0, 0, 0, 0, 0, 0, 1, -2]], dtype=object)
I8 = np.eye(8, dtype=object)
assert (W8.dot(W8) + W8 + I8 == 0).all() and (W8.T.dot(C).dot(W8) == C).all()
A8 = C.dot(2 * W8 + I8)
assert (A8.T == -A8).all() and snf(A8) == [1, 1, 1, 1, 3, 3, 3, 3]
assert int(pari.qfauto([topari(C), topari(A8)])[0]) == 155520
print("(a) Eisenstein E8: even unimodular, 240 roots; Riemann form of type (1,1,3,3); 80 classes mod theta,"
      " 3 roots each, so each of the 40 principal overlattices has a vector of norm 1; |Aut(E8, w)| = 155520 (G32)")

# ---------------- (b) Hermite ----------------
gam = {2: Fraction(4, 3), 4: Fraction(4), 6: Fraction(64, 3), 8: Fraction(256)}
for n, v in gam.items():
    assert v < Fraction(16, 3) ** (n // 2)
print("(b) gamma_{2g}^{2g} < (16/3)^g for 2g <= 8: every principal frame at rho with g <= 4 is realised")

# ---------------- (c) K12 ----------------
G0, J = blocks(6)
gens = [vec([(1, 0)] * 6), vec([(0, 1)] * 6)]
for i in range(6):
    for j in range(6):
        if i != j:
            for u in [(1, 0), (0, 1)]:
                a = [(0, 0)] * 6; tu = emul(THETA, u); a[i] = tu; a[j] = (-tu[0], -tu[1]); gens.append(vec(a))
    for u in [(3, 0), (0, 3)]:
        a = [(0, 0)] * 6; a[i] = u; gens.append(vec(a))
BK = hnf(gens)
GK = BK.T.dot(G0).dot(BK); assert all(x % 3 == 0 for x in GK.flatten()); GK = GK // 3
EK = BK.T.dot(J).dot(BK); assert all(x % 3 == 0 for x in EK.flatten()); EK = EK // 3
assert int(pari.matdet(topari(GK))) == 3 ** 6 and int(pari.matdet(topari(EK))) == 1
mk = pari.qfminim(topari(GK), 4)
assert int(mk[0]) == 756 and int(mk[1]) == 4
# the Lean frame
Gs = np.array([
    [4, 2, -2, 2, 2, 0, 1, 2, -2, 2, 2, 0], [2, 4, 0, 0, 0, -2, 0, 1, 0, 2, 2, 0],
    [-2, 0, 4, -2, -2, -2, -2, 0, 1, -2, -2, 2], [2, 0, -2, 4, 2, 2, 2, 2, -2, 1, 0, 0],
    [2, 0, -2, 2, 4, 2, 2, 2, -2, 0, 1, 0], [0, -2, -2, 2, 2, 4, 2, 0, 0, 0, 0, -1],
    [1, 0, -2, 2, 2, 2, 4, 0, 0, 0, 0, 0], [2, 1, 0, 2, 2, 0, 0, 4, -2, 0, 0, 2],
    [-2, 0, 1, -2, -2, 0, 0, -2, 4, 0, 0, 0], [2, 2, -2, 1, 0, 0, 0, 0, 0, 4, 2, -2],
    [2, 2, -2, 0, 1, 0, 0, 0, 0, 2, 4, -2], [0, 0, 2, 0, 0, -1, 0, 2, 0, -2, -2, 4]], dtype=object)
Bk = np.array([
    [0, -1, 0, 0, 2, 1, 0, 1, -1, -1, 0, 0], [0, -1, 0, 2, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 2], [0, -1, -2, 0, 0, 1, 0, -1, 0, 1, 1, -2],
    [2, 1, 0, 0, 0, -1, -1, 1, -1, 1, 1, 0], [1, 0, -1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 1, 1, 0, 0, 0, -1, 1, 0], [0, -1, 0, 1, 0, 1, 0, 0, 0, 1, -1, 0],
    [0, -1, 0, 0, 0, -1, 0, 0, -1, -1, -1, 1], [0, -1, -1, 0, 0, 1, 0, -1, -1, 0, 0, -1],
    [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [2, 1, -2, 2, 2, 1, 2, 1, -1, 1, 1, 0]], dtype=object)
I12 = np.eye(12, dtype=object)
assert (3 * Gs == Bk.T.dot(G0).dot(Bk)).all() and (Bk.T.dot(J).dot(Bk) == 3 * J).all()
assert (Gs.T == Gs).all() and (Gs.dot(J).dot(Gs) == 3 * J).all() and ((Gs - J) % 2 == 0).all()
# congruences: a_i + b_i - a_0 - b_0 (i = 1..5), sum a, sum b, all = 0 mod 3 on the image of Bk
Cc = []
for i in range(1, 6):
    r = [0] * 12; r[i] += 1; r[6 + i] += 1; r[0] -= 1; r[6] -= 1; Cc.append(r)
Cc.append([1] * 6 + [0] * 6); Cc.append([0] * 6 + [1] * 6)
assert (np.array(Cc, dtype=object).dot(Bk) % 3 == 0).all()
# Bk spans K12 (index 3^6 in Z[w]^6, same HNF)
assert (hnf([Bk[:, k] for k in range(12)]) == BK).all()
assert int(pari.qfminim(topari(Gs), 2)[0]) == 0
UK = pari.qfauto([topari(Gs), topari(J)])
assert int(UK[0]) == 39191040 and int(pari.qfauto(topari(Gs))[0]) == 78382080
ugens = [frompari(T, 12, 12) for T in UK[1]]
Wk = (J.dot(Gs) - I12) // 2
assert (Wk.dot(Wk) + Wk + I12 == 0).all() and (Wk.T.dot(Gs).dot(Wk) == Gs).all() and (Wk.T.dot(J).dot(Wk) == J).all()
print("(c) K12: det G = 3^6, det E = 1, 756 minimal vectors of norm 4, none of norm 2; Lean frame checked;"
      " |U(K12)| = 39191040 (G34), |Aut| = 78382080")

# ---------------- (d) the period point ----------------
Gm = sp.Matrix(Gs.tolist())
G22i = Gm[6:, 6:].inv()
Xs = Gm[:6, 6:] * G22i
Ys = sp.sqrt(3) * G22i
assert Xs == Xs.T and all(G22i[:k, :k].det() > 0 for k in range(1, 7))
Zs = Xs + sp.I * Ys
Jm = sp.Matrix(J.tolist())
for T in ugens + [Wk]:
    gm = Jm * sp.Matrix(T.tolist()) * (-Jm)
    A_, B_, C_, D_ = gm[:6, :6], gm[:6, 6:], gm[6:, :6], gm[6:, 6:]
    assert sp.simplify(A_ * Zs + B_ - Zs * (C_ * Zs + D_)) == sp.zeros(6, 6)
print("(d) Z = X + iY in M_6(Q(sqrt(-3))); the generators of U(K12) and w fix Z exactly")
print("    X =", Xs.tolist())
print("    Y/sqrt3 =", G22i.tolist())


# ---------------- (e) characteristics, classes, signs ----------------
def even_chars(g):
    return [(a, b) for a in itertools.product((0, 1), repeat=g) for b in itertools.product((0, 1), repeat=g)
            if sum(x * y for x, y in zip(a, b)) % 2 == 0]


def char_act(gm, m):
    A_, B_, C_, D_ = gm[:6, :6], gm[:6, 6:], gm[6:, :6], gm[6:, 6:]
    a = np.array(m[0]); b = np.array(m[1])
    na = (D_ @ a - C_ @ b + np.diag(C_ @ D_.T)) % 2
    nb = (-B_ @ a + A_ @ b + np.diag(A_ @ B_.T)) % 2
    return tuple(int(x) for x in na), tuple(int(x) for x in nb)


chars = even_chars(6)
assert len(chars) == 2080
Ji = J.astype(int)
gams = [Ji @ T.astype(int) @ (-Ji) for T in ugens]
rem, orbits = set(chars), []
while rem:
    x0 = rem.pop(); orb = [x0]; st = [x0]
    while st:
        x = st.pop()
        for gm in gams:
            y = char_act(gm, x)
            if y in rem:
                rem.remove(y); orb.append(y); st.append(y)
    orbits.append(orb)
orbits.sort(key=len)
assert [len(o) for o in orbits] == [1, 378, 1701]
gW = Ji @ Wk.astype(int) @ (-Ji)
assert [sum(char_act(gW, m) == m for m in o) for o in orbits] == [1, 0, 0]
assert orbits[0] == [((0,) * 6, (0,) * 6)] and all(Gs[i, i] % 4 == 0 for i in range(12))
Gi = Gs.astype(int)
vs = pari.qfminim(topari(Gs), 8)
V = np.array([[int(vs[2][j][i]) for i in range(12)] for j in range(len(vs[2]))]); V = np.vstack([V, -V])
nr = np.einsum('ni,ij,nj->n', V, Gi, V)
least = {(0,) * 12: (0, 1)}
for v, n in zip(V, nr):
    c = tuple(v % 2); m0, k = least.get(c, (99, 0))
    least[c] = (n, 1) if n < m0 else ((m0, k + 1) if n == m0 else (m0, k))
kinds = {}
for c, (n, k) in least.items():
    kinds.setdefault((int(n), k), []).append(np.array(c))
assert len(least) == 4096 and {k: len(v) for k, v in kinds.items()} == {(0, 1): 1, (4, 2): 378, (6, 2): 2016, (8, 12): 1701}
K4, K6, K8 = kinds[(4, 2)], kinds[(6, 2)], kinds[(8, 12)]


def qm(m, c):
    a, b = np.array(m[0]), np.array(m[1])
    return int(c[:6] @ c[6:] + a @ c[6:] + b @ c[:6]) % 2


sig = []
for o in orbits:
    vals = {tuple(sum((-1) ** qm(m, c) for c in Kk) for Kk in (K4, K6, K8)) for m in o[:60]}
    assert len(vals) == 1
    (s,) = vals; assert 1 + sum(s) == 64; sig.append(s)
assert sig == [(378, -2016, 1701), (58, 32, -27), (-6, 32, 37)]
Hk = []
for Kd in ([np.zeros(12, int)], K4, K6, K8):
    rows = {tuple(int(sum((-1) ** int(d @ Gi @ c % 2) for c in Kk)) for Kk in ([np.zeros(12, int)], K4, K6, K8))
            for d in Kd[:40]}
    assert len(rows) == 1; Hk.append(list(rows)[0])
assert Hk == [(1, 378, 2016, 1701), (1, 58, -32, -27), (1, -6, 32, -27), (1, -6, -32, 37)]
Hs = sp.Matrix(Hk)
ev = {e: len(v) for e, _, v in Hs.eigenvects()}
assert ev == {64: 3, -64: 1}
odd = sp.Matrix([[1, -6, -32, -27]])          # odd characteristics: d of norm 6, sign eps_c (+, +, -, +)
assert odd * sp.Matrix([6, 1, 0, 0]) == odd * sp.Matrix([32, 0, 1, 0]) == odd * sp.Matrix([27, 0, 0, 1]) == sp.zeros(1, 1)
T = [Fraction(711), Fraction(39), Fraction(9), Fraction(7)]
assert T[0] == 6 * T[1] + 32 * T[2] + 27 * T[3]
mags = [T[0] + s[0] * T[1] + s[1] * T[2] + s[2] * T[3] for s in sig]
assert mags == [9216, 3072, 1024] and [m / mags[0] for m in mags] == [1, Fraction(1, 3), Fraction(1, 9)]
assert Fraction(9216, 711) == Fraction(1024, 79)
# Theta_K12 = a^6 - (4/3) a^3 c^3 + (4/3) c^6 as q-series (exact integers to q^9)
N = 10
a = [0] * N
for m in range(-8, 9):
    for n in range(-8, 9):
        k = m * m + m * n + n * n
        if k < N:
            a[k] += 1


def mul(u, v):
    w = [0] * N
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            if i + j < N:
                w[i + j] += x * y
    return w


eta3 = [0] * N   # prod (1 - q^{3n})^9 / (1 - q^n)^3, then c^3 = 27 q * that
P = [1] + [0] * (N - 1)
for n in range(1, N):
    f = [0] * N; f[0] = 1
    if 3 * n < N:
        f[3 * n] = -1
    for _ in range(9):
        P = mul(P, f)
    g = [1 if i % n == 0 else 0 for i in range(N)]   # 1/(1 - q^n)
    for _ in range(3):
        P = mul(P, g)
c3 = [0] + [27 * x for x in P[:N - 1]]
a3 = mul(mul(a, a), a)
theta = [Fraction(x) + Fraction(-4, 3) * y + Fraction(4, 3) * z for x, y, z in zip(mul(a3, a3), mul(a3, c3), mul(c3, c3))]
cnt = [0] * N
VV = pari.qfminim(topari(Gs), 2 * (N - 1))
for j in range(len(VV[2])):
    v = np.array([int(VV[2][j][i]) for i in range(12)])
    cnt[int(v @ Gi @ v) // 2] += 2
cnt[0] = 1
assert theta == [Fraction(x) for x in cnt], (theta, cnt)
print("(e) K12/2K12 = 1 + 378 + 2016 + 1701; orbits 1, 378, 1701 on even characteristics (w fixes only [0, 0]);")
print("    signed sums (378,-2016,1701), (58,32,-27), (-6,32,37); Hadamard eigenvalue 64 on a 3-dim space:")
print("    T0 = 6 T4 + 32 T6 + 27 T8 (= odd thetanulls vanish); T = (711, 39, 9, 7) gives |theta|^2 = 1 : 1/3 : 1/9")
print("    Theta_K12 = a^6 - (4/3) a^3 c^3 + (4/3) c^6 to q^9:", [int(x) for x in theta])

# ---------------- (f) E8 (x) Z[w] in genus 8 ----------------
Ci = np.array(sp.Matrix(C.tolist()).inv().tolist(), dtype=object)
G16 = np.block([[2 * C, -I8], [-I8, 2 * Ci]])
Z8 = 0 * I8; J16 = np.block([[Z8, -I8], [I8, Z8]])
assert (G16.dot(J16).dot(G16) == 3 * J16).all() and ((G16 - J16) % 2 == 0).all()
assert int(pari.qfminim(topari(G16), 2)[0]) == 0 and int(pari.qfminim(topari(G16), 4)[0]) == 240 * 6 // 2
print("(f) E8 (x) Z[w]: a hexagonal frame in genus 8 with no vector of norm 2 (720 = 240 * 6 / 2 of norm 4)")

# ---------------- (g) the proof of 1 : 1/3 : 1/9 (Lean Hub/K12Theta.lean) ----------------
# P: Z^12 -> Z[w]^6 (row (i, j) = coefficient of w^j in x_i, flattened 2i + j), R = 2 P^{-1}; hexGen = Gen (12 x 6, F_2),
# P = Gen T (mod 2); D = parity certificate; the same literals as hexP12, hexR12, hexGen12, hexT12, hexD12.
hxP = np.array([
    [0, 0, 1, 0, 0, -1, 0, 1, 0, -1, -1, 2],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    [1, 0, -1, 1, 2, 1, 1, 1, -1, 0, 0, 0],
    [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    [-1, 0, 1, -1, 0, 0, -1, 0, 1, 0, 0, 0],
    [-1, -2, 0, 0, 0, 1, 0, -1, 0, -1, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 1, -1, 0, -1, -1, 0, -1, -1, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, -1, 0, 0, 1, -1, 1, 0, 0, 0],
    [-1, 0, 0, -1, 0, 0, 1, -1, 1, -1, 0, 0]], dtype=object)
hxR = np.array([
    [0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 1, -1],
    [0, -1, 1, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 1, -1],
    [0, 1, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 1, -1, 0, -1, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
    [0, 1, 1, 0, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 1, -1],
    [0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0]], dtype=object)
hxGen = np.array([
    [1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1],
    [1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, 1],
    [1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 0, 1],
    [0, 1, 1, 1, 1, 0],
    [1, 1, 1, 0, 0, 1]], dtype=object)
hxT = np.array([
    [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0],
    [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0]], dtype=object)
hxD = np.array([
    [1, 1, -1, 1, 1, 0, 0, 1, -1, 1, 1, 0],
    [0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0],
    [0, 0, 1, -1, -1, -1, -1, 0, 0, -1, -1, 1],
    [0, 0, 0, 1, 1, 1, 1, 1, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, 1, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]], dtype=object)
hxM = np.zeros((12, 12), dtype=object)
for i in range(6):
    hxM[2 * i:2 * i + 2, 2 * i:2 * i + 2] = [[2, -1], [-1, 2]]
hxJ = np.zeros((12, 12), dtype=object); hxJ[:6, 6:] = I12[:6, :6]          # charJ = fromBlocks 0 1 0 0
hxSw = hxJ + hxJ.T                                                         # charSwap
assert (hxP.T.dot(hxM).dot(hxP) == 2 * Gs).all()                          # hexP_gram
assert (hxR.dot(hxP) == 2 * I12).all() and (hxP.dot(hxR) == 2 * I12).all() # hexR_mul_hexP, hexP_mul_hexR
assert ((hxP - hxGen.dot(hxT)) % 2 == 0).all() and (hxR.dot(hxGen) % 2 == 0).all()
assert ((Gs - 2 * hxJ) + (Gs - 2 * hxJ).T == 4 * hxD + (4 * hxD).T).all()  # k12Frame_parity_cert


def f4mul(x, y):  # F_4 = Z[w]/2, (a + bw)(c + dw), w^2 = 1 + w
    return ((x[0] * y[0] + x[1] * y[1]) % 2, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % 2)


o_, z_, w_, w2_ = (1, 0), (0, 0), (0, 1), (1, 1)
conway = [[o_, z_, z_, o_, w2_, w_], [z_, o_, z_, o_, w_, w2_], [z_, z_, o_, o_, o_, o_]]   # Conway's hexacode
H6 = set()
for cs in itertools.product([z_, o_, w_, w2_], repeat=3):
    v = [z_] * 6
    for c, row in zip(cs, conway):
        v = [((p[0] + q[0]) % 2, (p[1] + q[1]) % 2) for p, q in zip(v, [f4mul(c, r) for r in row])]
    H6.add(tuple(b for x in v for b in x))
assert H6 == {tuple(int(x) for x in hxGen.dot(np.array(s)) % 2) for s in itertools.product((0, 1), repeat=6)}
assert len(H6) == 64


def enum(supp):  # signed weight enumerator: (number of zero coordinates) -> signed count
    e = {}
    for c in H6:
        k = sum(1 for i in range(6) if c[2 * i] == c[2 * i + 1] == 0)
        e[k] = e.get(k, 0) + (-1) ** sum(c[2 * i + 1] for i in supp)
    return e


assert enum([]) == {6: 1, 2: 45, 0: 18} and enum([0]) == {6: 1, 2: 5, 0: -6} and enum([0, 1]) == {6: 1, 2: -3, 0: 2}
hxm4 = np.array([0] * 11 + [1], dtype=object)
hxm8 = np.array([1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0], dtype=object)
hxr8 = np.array([1, 1, -1, 0, 0, 0, -1, 0, 1, -1, -2, 0], dtype=object)
assert hxm4.dot(Gs).dot(hxm4) == 4 and hxr8.dot(Gs).dot(hxr8) == 8 and ((hxr8 - hxm8) % 2 == 0).all()
assert hxm4[:6].dot(hxm4[6:]) == 0 and hxm8[:6].dot(hxm8[6:]) == 2
ch = lambda m: (tuple(int(x) for x in m[:6]), tuple(int(x) for x in m[6:]))
assert ch(hxm4) in orbits[1] and ch(hxm8) in orbits[2]


def hxU(supp):
    u = np.zeros(12, dtype=object)
    for i in supp:
        u[2 * i + 1] = 1
    return u


hxv = {}
for nm, m, supp in (('0', np.zeros(12, dtype=object), []), ('4', hxm4, [0]), ('8', hxm8, [0, 1])):
    w = hxP.T.dot(hxU(supp)) - hxSw.T.dot(m)
    assert (w % 2 == 0).all(); hxv[nm] = w // 2                             # k12Cert0, k12Cert4, k12Cert8
assert list(hxv['4']) == [0, 0, 0, 0, 0, -1] + [0] * 6 and list(hxv['8']) == [0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0]
rng = np.random.default_rng(1)
for _ in range(500):   # sum |x_i|^2 = G[l], and (-1)^(sum |x_i|^2 / 2 - charExp + sum_{i in S} b_i) = 1
    l = rng.integers(-4, 5, 12).astype(object); x = hxP.dot(l)
    Q = sum(x[2 * i] ** 2 - x[2 * i] * x[2 * i + 1] + x[2 * i + 1] ** 2 for i in range(6))
    assert Q == l.dot(Gs).dot(l)
    for nm, m, supp in (('0', np.zeros(12, dtype=object), []), ('4', hxm4, [0]), ('8', hxm8, [0, 1])):
        ce = l[:6].dot(l[6:]) + m[:6].dot(l[6:]) + m[6:].dot(l[:6])
        assert Q - 2 * ce + 2 * sum(x[2 * i + 1] for i in supp) == 4 * (l.dot(hxD).dot(l) + hxv[nm].dot(l))
sA, sB = sp.symbols('A B')
hxF = [sum(n * sA ** k * sB ** (6 - k) for k, n in enum(s).items()) for s in ([], [0], [0, 1])]
hxF = [sp.expand(f.subs(sA ** 6, -27 * sB ** 6).subs(sA ** 2, -3 * sB ** 2)) for f in hxF]   # A^2 = -3 B^2
assert hxF == [-144 * sB ** 6, -48 * sB ** 6, -16 * sB ** 6]
print("(g) hexacode model of K12 (Lean certificates hexP_gram, hexR_mul_hexP, hexP_mod_two, k12Frame_parity_cert,")
print("    k12Cert0/4/8 agree); signed enumerators A^6 + 45A^2B^4 + 18B^6, A^6 + 5A^2B^4 - 6B^6, A^6 - 3A^2B^4 + 2B^6;")
print("    with A^2 = -3B^2 they are -144, -48, -16 B^6: 1 : 1/3 : 1/9; Lean characteristics in the orbits 378, 1701")

# ---------------- printed cross-checks ----------------
Gf = Gs.astype(float)
Y = np.sqrt(3) * np.linalg.inv(Gf[6:, 6:]); X = Gf[:6, 6:] @ np.linalg.inv(Gf[6:, 6:]); Z = X + 1j * Y
TT = 44 / PI
Up = pari.qflllgram(pari.matrix(6, 6, [float(Y[i, j]) for i in range(6) for j in range(6)]))
U = np.array([[int(Up[j][i]) for j in range(6)] for i in range(6)])
Yr = U.T @ Y @ U
bnd = [int(np.floor(np.sqrt((TT + 3) * np.linalg.inv(Yr)[i, i]))) + 1 for i in range(6)]
mgrid = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(6, -1).T
pts = mgrid @ U.T
t0 = time.time()
th = {}
for a_ in itertools.product((0, 1), repeat=6):
    v = pts + np.array(a_) / 2
    sel = np.einsum('ni,ij,nj->n', v, Y, v) <= TT
    v = v[sel]; n = pts[sel]
    t = np.exp(1j * PI * np.einsum('ni,ij,nj->n', v, Z, v))
    cl = (n & 1) @ (1 << np.arange(6))
    S = np.bincount(cl, weights=t.real, minlength=64) + 1j * np.bincount(cl, weights=t.imag, minlength=64)
    for b_ in itertools.product((0, 1), repeat=6):
        ab = sum(x * y for x, y in zip(a_, b_))
        if ab % 2:
            continue
        bb = sum(b_[k] << k for k in range(6))
        sg = np.array([1 - 2 * (bin(c & bb).count('1') % 2) for c in range(64)])
        th[(a_, b_)] = (1j ** ab) * np.sum(sg * S)
mx = max(abs(x) for x in th.values())
print(f"    theta constants ({time.time() - t0:.0f} s): min |theta|/max = {min(abs(x) for x in th.values()) / mx:.6f}")
pref = np.sqrt(2 ** 6 * np.linalg.det(Y))
K0 = abs(th[orbits[0][0]]) ** 2 * pref
for o, r in zip(orbits, ["1", "1/3", "1/9"]):
    vals = np.array([abs(th[m]) ** 2 * pref / K0 for m in o])
    print(f"    orbit {len(o):4d}: |theta|^2 / |theta_0|^2 in [{vals.min():.15f}, {vals.max():.15f}]  ({r})")
W2 = lambda n: np.exp(-PI * n / (2 * np.sqrt(3)))
VV4 = pari.qfminim(topari(Gs), 16)
n4 = np.array([int(np.array([int(VV4[2][j][i]) for i in range(12)]) @ Gi @ np.array([int(VV4[2][j][i]) for i in range(12)])) for j in range(len(VV4[2]))])
T0n = 1 + 2 * np.sum(W2(4 * n4))
A = np.array([[1, *s] for s in sig] + [[1, 0, 0, 0]], float)
Kv = [np.mean([abs(th[m]) ** 2 for m in o]) * pref for o in orbits]
tn = np.linalg.solve(A, np.array(Kv + [T0n]))
print("    coset values T/T0 from the thetas:", tn / tn[0], " (711, 39, 9, 7)/711 =", np.array([711, 39, 9, 7]) / 711)
mp.mp.dps = 40


def thK(t):
    b = mp.eta(t) ** 3 / mp.eta(3 * t); cc = 3 * mp.eta(3 * t) ** 3 / mp.eta(t); a3_ = b ** 3 + cc ** 3
    return a3_ ** 2 - mp.mpf(4) / 3 * a3_ * cc ** 3 + mp.mpf(4) / 3 * cc ** 6, a3_


ts = mp.mpc(0, 1) / (2 * mp.sqrt(3))
r1 = thK(ts + mp.mpf(1) / 2)[0] / thK(4 * ts)[0]
r2 = thK(ts)[0] / thK(4 * ts)[0]
print(f"    Theta(tau*+1/2)/Theta(4tau*) = {mp.nstr(r1.real, 35)} (1024/79 = {mp.nstr(mp.mpf(1024) / 79, 35)})")
print(f"    Theta(tau*)/Theta(4tau*) = {mp.nstr(r2.real, 35)};  |a(tau0)^3| = {mp.nstr(abs(thK(ts + mp.mpf(1) / 2)[1]), 3)}")


def cosets(t, n=40):   # T(t) = sum over Z[w] of exp(pi i t |x|^2), split by x mod 2: zero coset and the rest
    a0 = b0 = 0
    for m in range(-n, n + 1):
        for k in range(-n, n + 1):
            e = mp.exp(mp.pi * 1j * t * (m * m - m * k + k * k))
            if m % 2 == 0 and k % 2 == 0:
                a0 += e
            else:
                b0 += e
    return a0, b0


tau0 = mp.mpf(1) / 2 + 1j / (2 * mp.sqrt(3))
A0, rest = cosets(tau0)
B0 = rest / 3
T1 = sum(cosets(2j / mp.sqrt(3)))
print(f"    A = {mp.nstr(A0, 20)}, B = {mp.nstr(B0, 20)}, |A^2 + 3B^2| = {mp.nstr(abs(A0 ** 2 + 3 * B0 ** 2), 3)};"
      f" A - T(2i/sqrt3) = {mp.nstr(abs(A0 - T1), 3)}; T(tau0)/T(2i/sqrt3) = {mp.nstr((A0 + 3 * B0) / T1, 20)}")
