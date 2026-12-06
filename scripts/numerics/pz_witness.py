"""Explicit witness for Popa-Zagier's period relation (A) at n = 2, in TauCeti's conventions:
(1 - S) xi - T_inf (1 - S) = (1 - T) y, with S, T acting on the left and the right S in
T_inf (1 - S) by right multiplication.  Matrices modulo sign."""
import importlib.util, io, contextlib
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("ha", "hecke_adjoint.py")
ha = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(ha)
def mul(A, B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def neg(A): return tuple(tuple(-x for x in r) for r in A)
def canon(A):
    flat = [A[0][0], A[0][1], A[1][0], A[1][1]]
    first = next(x for x in flat if x != 0)
    return A if first > 0 else neg(A)
S = ((0, -1), (1, 0)); T = ((1, 1), (0, 1))
def add(d, A, c):
    A = canon(A); d[A] = d.get(A, F(0)) + c
    if d[A] == 0: del d[A]
xi = {}
for c, M in ha.element(2): add(xi, M, c)
print("xi:", xi)
Tinf = [((2, 0), (0, 1)), ((1, 0), (0, 2)), ((1, 1), (0, 2))]
L = {}
for A, c in xi.items():
    add(L, A, c); add(L, mul(S, A), -c)
for A in Tinf:
    add(L, A, F(-1)); add(L, mul(A, S), F(1))
print("LHS (1-S)xi - Tinf(1-S):", L)
# orbits of left T: T^k A = (a + k c, b + k d; c, d).  Group terms by orbit.
def orbit_key(A):
    (a, b), (c, d) = A
    # canonical: reduce (a, b) by multiples of (c, d) mod sign; for c != 0 use a mod |c|
    best = None
    for k in range(-50, 51):
        B = canon(((a + k*c, b + k*d), (c, d)))
        key = (abs(B[0][0]) + abs(B[0][1]), B)
        if best is None or key < best: best = key
    return best[1]
orbits = {}
for A, c in L.items(): orbits.setdefault(orbit_key(A), []).append((A, c))
y = {}
for key, terms in orbits.items():
    tot = sum(c for _, c in terms)
    print("orbit", key, "terms", terms, "sum", tot)
    assert tot == 0
    # write each term A = T^k key (up to sign); sum_A c_A [T^{k_A} key] = (1 - T) y:
    # with y = sum_A c_A * (-(1 + T + ... + T^{k_A - 1}) key) for k_A > 0, etc.
    for A, c in terms:
        (a, b), (cc, d) = A
        kA = None
        for k in range(-50, 51):
            if canon(((key[0][0] + k*key[1][0], key[0][1] + k*key[1][1]), key[1])) == A or \
               canon(((key[0][0] + k*key[1][0], key[0][1] + k*key[1][1]), (key[1][0], key[1][1]))) == A:
                kA = k; break
        if kA is None:
            # second row may differ by sign: A = -T^k key
            for k in range(-50, 51):
                B = ((key[0][0] + k*key[1][0], key[0][1] + k*key[1][1]), key[1])
                if canon(B) == A: kA = k; break
        assert kA is not None, (A, key)
        # T^k key - key = -(1 - T)(key + T key + ... + T^{k-1} key) for k > 0
        if kA > 0:
            for i in range(kA):
                add(y, ((key[0][0] + i*key[1][0], key[0][1] + i*key[1][1]), key[1]), -c)
        elif kA < 0:
            for i in range(kA, 0):
                add(y, ((key[0][0] + i*key[1][0], key[0][1] + i*key[1][1]), key[1]), c)
print("y:", y, " terms:", len(y))
# verify (1 - T) y == L
R = {}
for A, c in y.items():
    add(R, A, c); add(R, mul(T, A), -c)
print("check (1-T)y == LHS:", R == L)
