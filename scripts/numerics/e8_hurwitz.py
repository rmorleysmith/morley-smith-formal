"""Hurwitz quaternions on E8, on the simple roots (Lean: TauTrack/Hub/E8Hurwitz.lean; CS-FRAMES §11.22).

C is Mathlib's Cartan matrix CartanMatrix.E 8. I is the complex structure of the E8 frame
(SiegelCayley.e8Gauss, Varley's fourfold). The script recomputes the integer matrices used in Lean and
asserts, in exact integer arithmetic:
 (a) the 240 roots (closure of the simple roots under the simple reflections);
 (b) J: among the isometries J of E8 with J^2 = -1 and JI = -IJ (found by fixing a Z[I]-basis of roots
     and searching their images among the roots) there are 144, and 24 of them make (1 + I + J + IJ)/2
     integral (the Hurwitz condition); the J of the Lean file is one of the 24;
 (c) E8 = O e1 + O e2 for the roots e1, e2 of the Lean file (O = Z w + Z I + Z J + Z K, w = (1+I+J+IJ)/2):
     the eight vectors q e_s form a Z-basis;
 (d) the commutant of O in Aut(E8) (isometries commuting with I and J) has order 1920 = |W(D5)| as an
     order; 140 of its elements square to -1 and 12 square to +1 (including +-1); the c of the Lean file
     (e8Biq) is one of the 140;
 (e) on E8 + E8 with the diagonal action, the commutant contains the commutant of E8 in each summand and
     the swap; its order 1920^2 * 2 is the PARI count of CS-FRAMES §11.22 (not recomputed here).
About 20 s. Standard library plus numpy.
"""
import itertools

import numpy as np

E = np.eye(8, dtype=int)
C = np.zeros((8, 8), dtype=int)
for a in range(8):
    for b in range(8):
        if a == b:
            C[a, b] = 2
        elif (a, b) in [(0, 2), (2, 0), (1, 3), (3, 1)] or (2 <= a and a + 1 == b) or (2 <= b and b + 1 == a):
            C[a, b] = -1

I = np.array([[1, -1, -1, 0, 1, 0, 1, -2], [1, -1, 0, -1, 2, -1, 2, -3], [2, -2, -1, -1, 3, -1, 2, -3],
              [2, -2, -1, -2, 5, -2, 3, -5], [2, -1, -1, -2, 4, -2, 3, -4], [1, -1, -1, -1, 3, -2, 3, -3],
              [1, -1, -1, 0, 2, -2, 2, -2], [1, 0, -1, 0, 1, -1, 1, -1]])
J = np.array([[-1, 0, 2, -1, 1, -1, 0, -1], [-1, 1, 3, -2, 1, -1, -1, 0], [-2, 1, 4, -3, 2, -1, -1, -1],
              [-3, 2, 6, -4, 2, -1, -2, -1], [-2, 2, 4, -3, 2, -1, -2, -1], [-1, 2, 3, -3, 2, -1, -1, -1],
              [-1, 1, 2, -2, 2, -1, -1, 0], [0, 0, 1, -1, 1, 0, -1, 0]])
c_lean = np.array([[0, 0, 0, -1, 1, 1, -2, 2], [0, 0, 0, -1, 2, 0, -3, 3], [0, 0, 0, -2, 3, 1, -4, 3],
                   [0, 0, 0, -3, 5, 0, -5, 5], [0, 1, 0, -3, 4, 0, -4, 4], [-1, 1, 0, -2, 3, 0, -3, 3],
                   [-1, 1, 1, -2, 2, 0, -2, 2], [-1, 0, 1, -1, 1, 0, -1, 1]])
e1 = np.array([0, 0, 0, 1, 1, 1, 1, 1])
e2 = np.array([1, 1, 1, 2, 1, 1, 0, 0])


def B(x, y):
    return int(x @ C @ y)


def int_inverse(M):
    """Inverse of a unimodular integer matrix by exact Gaussian elimination over the rationals."""
    from fractions import Fraction
    n = len(M)
    A = [[Fraction(int(M[r][s])) for s in range(n)] + [Fraction(int(r == s)) for s in range(n)] for r in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [v / p for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [a - f * b for a, b in zip(A[r], A[col])]
    inv = [[A[r][n + s] for s in range(n)] for r in range(n)]
    if any(v.denominator != 1 for row in inv for v in row):
        return None
    return np.array([[int(v) for v in row] for row in inv], dtype=int)


assert (I @ I == -E).all() and (I.T @ C @ I == C).all()

# (a) roots
roots = {tuple(E[a]) for a in range(8)}
frontier = list(roots)
while frontier:
    new = []
    for r in frontier:
        r = np.array(r)
        for a in range(8):
            t = tuple(r - B(r, E[a]) * E[a])
            if t not in roots:
                roots.add(t)
                new.append(t)
    frontier = new
R = sorted(roots)
R = [np.array(r) for r in R]
assert len(R) == 240 and all(B(r, r) == 2 for r in R)

# (b) all J anticommuting with I: fix a Z[I]-basis of roots b1..b4 and search their images
basis = None
for combo in itertools.combinations(range(240), 4):
    bs = [R[k] for k in combo]
    M = np.array(bs + [I @ b for b in bs]).T
    if int_inverse(M) is not None:
        basis = bs
        break
Mb = np.array(basis + [I @ b for b in basis]).T
Mbinv = int_inverse(Mb)
G0 = [[B(basis[s], basis[t]) for t in range(4)] for s in range(4)]
G1 = [[B(basis[s], I @ basis[t]) for t in range(4)] for s in range(4)]
Js = []


def search(cs):
    k = len(cs)
    if k == 4:
        Jc = np.array(cs + [-(I @ x) for x in cs]).T @ Mbinv
        if (Jc.T @ C @ Jc == C).all() and (Jc @ Jc == -E).all() and (Jc @ I == -(I @ Jc)).all():
            Js.append(Jc)
        return
    for x in R:
        if B(x, -(I @ x)) != G1[k][k]:
            continue
        if all(B(cs[t], x) == G0[t][k] and B(cs[t], -(I @ x)) == G1[t][k] and B(x, -(I @ cs[t])) == G1[k][t]
               for t in range(k)):
            search(cs + [x])


search([])
hurwitz = [Jc for Jc in Js if ((E + I + Jc + I @ Jc) % 2 == 0).all()]
assert len(Js) == 144 and len(hurwitz) == 24
assert any((Jc == J).all() for Jc in hurwitz)
K = I @ J
W = (E + I + J + K) // 2
assert ((E + I + J + K) % 2 == 0).all()

# (c) E8 = O e1 + O e2
gens = [W, I, J, K]
F = np.array([g @ e1 for g in gens] + [g @ e2 for g in gens]).T
Finv = int_inverse(F)
assert Finv is not None and (F @ Finv == E).all()

# (d) the commutant of O in Aut(E8): c(q e_s) = q d_s with d_s roots
comm = []
for d1 in R:
    for d2 in R:
        cm = np.array([g @ d1 for g in gens] + [g @ d2 for g in gens]).T @ Finv
        if (cm.T @ C @ cm == C).all() and (cm @ I == I @ cm).all() and (cm @ J == J @ cm).all():
            comm.append(cm)
sq_minus = [cm for cm in comm if (cm @ cm == -E).all()]
sq_plus = [cm for cm in comm if (cm @ cm == E).all()]
assert len(comm) == 1920 and len(sq_minus) == 140 and len(sq_plus) == 12
assert any((cm == c_lean).all() for cm in sq_minus)

print("(a) 240 roots")
print("(b) 144 J with J^2 = -1, JI = -IJ, J an isometry; 24 Hurwitz-integral; the Lean J is one")
print("(c) E8 = O e1 + O e2 (unimodular frame)")
print("(d) commutant of O in Aut(E8): order 1920; 140 with c^2 = -1, 12 with c^2 = +1; the Lean c is one")
