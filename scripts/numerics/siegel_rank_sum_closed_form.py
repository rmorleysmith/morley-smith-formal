#!/usr/bin/env python3
"""S65: closed form of the rank sums P_A(X) = sum_{S in Sym_n(F_p)} e(<A, S>/p) X^{rank S}.

Run with python3.  Every check asserts.  <A, S> = sum A_ij S_ij, Q_A(v) = sum A_ij v_i v_j.

R1  the border sum: for every symmetric S' (size m), with M in Sym_2 and N in F_p^{m x 2},
      G(S') = sum_{M, N} e(M_01/p) X^{rank [[M, N^t], [N, S']]} = (1 - X)(1 + pX)(pX)^{rank S'}
    (p = 2, 3, 5; every S' for small m).
R2  hence the hyperbolic step P_{H + A'}(X) = (1 - X)(1 + pX) P_{A'}(pX) for every A' (degenerate
    included, every p including 2), H = x_1 x_2.
R3  the isotropic expansion P_A(X) = sum_{U totally singular} p^{d(d+1)/2} X^d prod_{i < n-d}(1 - p^i X)
    for every A (p = 2, 3; n <= 3).
R4  closed form at good p: with Witt index w and anisotropic kernel A_0 (dim 0, 1, 2),
      P_A(X) = prod_{i < w} (1 - p^i X)(1 + p^{i+1} X) * P_{A_0}(p^w X),
    P_{A_0} = 1, 1 - Y, (1 - Y)(1 - pY), equals Katsurada's
      (1 - X) prod_{i <= n/2} (1 - p^{2i} X^2) / (1 - chi p^{n/2} X)   (n <= 4, p = 3, 5).
R5  the quadric from c_1: #{v != 0 : Q_A(v) = 0} = p^{n-1} - 1 + eps (p - 1) p^{n/2 - 1} (n even),
    p^{n-1} - 1 (n odd), with eps the sign of the ladder; at p = 2 eps is the Kronecker symbol
    (D/2) of D = (-1)^{n/2} det(A + A^t) (n = 2, 4; p = 2, 3, 5).
"""
import itertools
import random
from math import cos, sin, pi

import sympy as sp

X = sp.symbols('X')


def rank_mod(M, p):
    M = [list(r) for r in M]
    n, m = len(M), len(M[0]) if M else 0
    rank, rows = 0, list(range(n))
    for col in range(m):
        piv = next((i for i in rows if M[i][col] % p), None)
        if piv is None:
            continue
        rows.remove(piv)
        inv = pow(M[piv][col], -1, p)
        for i in rows:
            f = M[i][col] * inv % p
            M[i] = [(a - f * b) % p for a, b in zip(M[i], M[piv])]
        rank += 1
    return rank


def sym_mats(n, p):
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    for vals in itertools.product(range(p), repeat=len(idx)):
        S = [[0] * n for _ in range(n)]
        for (i, j), v in zip(idx, vals):
            S[i][j] = S[j][i] = v
        yield S


def e(t, p):
    return complex(cos(2 * pi * t / p), sin(2 * pi * t / p))


def rnd(z):
    v = round(z.real)
    assert abs(z - v) < 1e-6, z
    return v


def poly_from(coeffs):
    return sp.expand(sum(c * X ** j for j, c in enumerate(coeffs)))


def P(A, p):
    n = len(A)
    c = [0j] * (n + 1)
    for S in sym_mats(n, p):
        t = sum(A[i][j] * S[i][j] for i in range(n) for j in range(n))
        c[rank_mod(S, p)] += e(t % p, p)
    return poly_from([rnd(z) for z in c])


# R1: the border sum
for p in (2, 3, 5):
    for m in ((0, 1, 2) if p < 5 else (0, 1)):
        for Sp in sym_mats(m, p):
            c = [0j] * (m + 3)
            for a, b, cc in itertools.product(range(p), repeat=3):
                for N in itertools.product(range(p), repeat=2 * m):
                    u, w = N[:m], N[m:]
                    S = [[a, b] + list(u), [b, cc] + list(w)] + [[u[i], w[i]] + Sp[i] for i in range(m)]
                    c[rank_mod(S, p)] += e(b, p)
            G = poly_from([rnd(z) for z in c])
            r = rank_mod(Sp, p) if m else 0
            assert sp.expand(G - (1 - X) * (1 + p * X) * (p * X) ** r) == 0, (p, Sp, G)
print("R1 border sum G(S') = (1 - X)(1 + pX)(pX)^{rank S'}  (p = 2, 3, 5)  [ok]")

# R2: hyperbolic step, random A' including degenerate ones
random.seed(65)
for p in (2, 3):
    for m in (1, 2):
        for _ in range(6):
            Ap = [[random.randrange(p) for _ in range(m)] for _ in range(m)]
            A = [[0, 1] + [0] * m, [0, 0] + [0] * m] + [[0, 0] + Ap[i] for i in range(m)]
            lhs = P(A, p)
            rhs = sp.expand((1 - X) * (1 + p * X) * P(Ap, p).subs(X, p * X))
            assert sp.expand(lhs - rhs) == 0, (p, Ap, lhs, rhs)
print("R2 hyperbolic step P_{H+A'}(X) = (1 - X)(1 + pX) P_{A'}(pX)  (p = 2, 3; A' random)  [ok]")


# R3: isotropic expansion
def subspaces(n, p):
    """all subspaces of F_p^n, by reduced row echelon bases"""
    seen = set()
    out = []
    for d in range(n + 1):
        for vecs in itertools.product(itertools.product(range(p), repeat=n), repeat=d):
            if rank_mod(vecs, p) != d if d else False:
                continue
            span = set()
            for coef in itertools.product(range(p), repeat=d):
                span.add(tuple(sum(cf * v[i] for cf, v in zip(coef, vecs)) % p for i in range(n)))
            key = frozenset(span)
            if key not in seen:
                seen.add(key)
                out.append((d, key))
    return out


for p in (2, 3):
    for n in (1, 2, 3):
        subs = subspaces(n, p)
        for _ in range(4):
            A = [[random.randrange(p) for _ in range(n)] for _ in range(n)]
            Q = lambda v: sum(A[i][j] * v[i] * v[j] for i in range(n) for j in range(n)) % p
            rhs = 0
            for d, U in subs:
                if all(Q(v) == 0 for v in U):
                    rhs += p ** (d * (d + 1) // 2) * X ** d * sp.prod([1 - p ** i * X for i in range(n - d)])
            assert sp.expand(P(A, p) - rhs) == 0, (p, A)
print("R3 isotropic expansion P_A = sum_U p^{d(d+1)/2} X^d prod (1 - p^i X)  (p = 2, 3; n <= 3)  [ok]")


# R4: closed form at good p against Katsurada
def katsurada(n, chi, p):
    num = (1 - X) * sp.prod([1 - p ** (2 * i) * X ** 2 for i in range(1, n // 2 + 1)])
    return sp.expand(sp.cancel(num / (1 - chi * p ** (n // 2) * X))) if n % 2 == 0 else sp.expand(num)


def witt_form(w, a0, p):
    """P for H^w + A_0, A_0 of dim a0 (0, 1, or 2 anisotropic)"""
    Y = p ** w * X
    base = {0: 1, 1: 1 - Y, 2: (1 - Y) * (1 - p * Y)}[a0]
    return sp.expand(sp.prod([(1 - p ** i * X) * (1 + p ** (i + 1) * X) for i in range(w)]) * base)


for p in (3, 5):
    for n in ((1, 2, 3, 4) if p == 3 else (1, 2, 3)):
        for _ in range(4):
            while True:
                A = [[random.randrange(p) for _ in range(n)] for _ in range(n)]
                At = sp.Matrix(n, n, lambda i, j: A[i][j] + A[j][i])
                if int(At.det()) % p:
                    break
            d = int(At.det())
            chi = int(sp.jacobi_symbol(((-1) ** (n // 2) * d) % p, p)) if n % 2 == 0 else 0
            lhs = P(A, p)
            assert sp.expand(lhs - katsurada(n, chi, p)) == 0, (p, A)
            if n % 2:
                assert sp.expand(lhs - witt_form(n // 2, 1, p)) == 0
            elif chi == 1:
                assert sp.expand(lhs - witt_form(n // 2, 0, p)) == 0
            else:
                assert sp.expand(lhs - witt_form(n // 2 - 1, 2, p)) == 0
print("R4 good p: P_A = prod_{i<w}(1 - p^i X)(1 + p^{i+1} X) P_{A_0}(p^w X) = Katsurada  (n <= 4)  [ok]")


# R5: points of the quadric from c_1, and the sign at p = 2
def kron2(D):
    return 1 if D % 8 in (1, 7) else -1


for p in (2, 3, 5):
    for n in ((2, 4) if p < 5 else (2,)):
        for _ in range(4):
            while True:
                A = [[random.randrange(p) for _ in range(n)] for _ in range(n)]
                D = (-1) ** (n // 2) * int(sp.Matrix(n, n, lambda i, j: A[i][j] + A[j][i]).det())
                if D % p:
                    break
            c1 = sp.Poly(P(A, p), X).coeff_monomial(X)
            eps = sp.Rational(c1 + 1, p ** (n // 2))
            assert eps in (1, -1)
            Z = sum(1 for v in itertools.product(range(p), repeat=n) if any(v)
                    and sum(A[i][j] * v[i] * v[j] for i in range(n) for j in range(n)) % p == 0)
            assert Z == p ** (n - 1) - 1 + eps * (p - 1) * p ** (n // 2 - 1), (p, A, Z, eps)
            chi = kron2(D) if p == 2 else int(sp.jacobi_symbol(D % p, p))
            assert eps == chi, (p, A, D, eps)
print("R5 quadric count from c_1; eps = (D/p), Kronecker (D/2) at p = 2  (n = 2, 4)  [ok]")
