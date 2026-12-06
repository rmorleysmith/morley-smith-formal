#!/usr/bin/env python3
"""S65: degree-n prime powers of the Siegel series collapse to F_p at good primes.

Run with python3.  Every check asserts.  About 19 minutes (the n = 3 level-9 brute force).

For a coefficient matrix A (Q_A(v) = sum A_ij v_i v_j; A~ = A + A^t, the even Gram matrix "2T") and
q = p^r, put
    W(r, m) = sum_{S in Sym_n(Z/p^r), |S (Z/p^r)^n| = p^m} e(<A, S>/p^r),   <A, S> = sum A_ij S_ij.
|S (Z/p^r)^n| is Siegel's nu(S/p^r), so c_j = W(j, j) is the coefficient of X^j in the local
Siegel series b_p(T, X).

C1  W(2, m) = W(1, m) for every m when p does not divide det A~ (n = 1, 2, 3; p = 3, 5), and the
    equality can fail at bad p.
C2  so c_j = sum_{S in Sym_n(F_p), rank S = j} e(<A, S>/p); against Katsurada's good factor
    (1 - X) prod_{i <= n/2} (1 - p^{2i} X^2) / (1 - chi p^{n/2} X) for n = 1..4.
C3  sum_j c_j = 0 (the factor 1 - X in every degree).
"""
import itertools
from math import cos, sin, pi

import sympy as sp


def e(t, q):
    return complex(cos(2 * pi * t / q), sin(2 * pi * t / q))


def rnd(z):
    v = round(z.real)
    assert abs(z - v) < 1e-6, z
    return v


def sym_mats(n, q):
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    for vals in itertools.product(range(q), repeat=len(idx)):
        S = [[0] * n for _ in range(n)]
        for (i, j), v in zip(idx, vals):
            S[i][j] = S[j][i] = v
        yield S


def image_size(S, q):
    n = len(S)
    img = set()
    for x in itertools.product(range(q), repeat=n):
        img.add(tuple(sum(S[i][j] * x[j] for j in range(n)) % q for i in range(n)))
    return len(img)


def logp(N, p):
    m = 0
    while N > 1:
        assert N % p == 0
        N //= p
        m += 1
    return m


def W_all(A, p, r):
    n = len(A)
    q = p ** r
    out = {}
    for S in sym_mats(n, q):
        m = logp(image_size(S, q), p)
        t = sum(A[i][j] * S[i][j] for i in range(n) for j in range(n))
        out[m] = out.get(m, 0) + e(t % q, q)
    return {m: rnd(v) for m, v in out.items()}


def detAt(A):
    n = len(A)
    return int(sp.Matrix(n, n, lambda i, j: A[i][j] + A[j][i]).det())


def chi_of(A, p):
    n = len(A)
    if n % 2:
        return 0
    d = (-1) ** (n // 2) * detAt(A)
    return int(sp.jacobi_symbol(d % p, p)) if d % p else 0


def katsurada(n, chi, p):
    X = sp.symbols('X')
    num = (1 - X) * sp.prod([1 - p ** (2 * i) * X ** 2 for i in range(1, n // 2 + 1)])
    f = sp.cancel(num / (1 - chi * p ** (n // 2) * X)) if n % 2 == 0 else num
    poly = sp.Poly(sp.expand(f), X)
    return [int(poly.coeff_monomial(X ** i)) for i in range(n + 1)]


# coefficient matrices, upper triangular (A_ij for i <= j), Q_A = sum_{i <= j} A_ij v_i v_j
CASES = {
    1: [[[1]], [[2]]],
    2: [[[1, 1], [0, 1]], [[1, 0], [0, 1]], [[1, 1], [0, 2]], [[1, 0], [0, 3]]],
    3: [[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 1, 0], [0, 1, 1], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 3]]],
}

bad_seen = False
for n, As in CASES.items():
    for A in As:
        for p in ((3, 5) if n <= 2 else (3,)):
            W1 = W_all(A, p, 1)
            W2 = W_all(A, p, 2)
            good = detAt(A) % p != 0
            if good:
                for m in set(W1) | set(W2):
                    assert W1.get(m, 0) == W2.get(m, 0), (n, A, p, m, W1, W2)
                c = [W1.get(j, 0) for j in range(n + 1)]
                assert c == katsurada(n, chi_of(A, p), p), (n, A, p, c, katsurada(n, chi_of(A, p), p))
                assert sum(c) == 0
            else:
                if any(W1.get(m, 0) != W2.get(m, 0) for m in set(W1) | set(W2)):
                    bad_seen = True
assert bad_seen
print("C1, C2, C3 (n = 1, 2, 3): W(2, m) = W(1, m) at good p; c_j = rank-j sums over F_p = Katsurada; "
      "sum_j c_j = 0; the collapse fails at some bad p  [ok]")

# C2 at n = 4 (rank sums over Sym_4(F_3) only; level 2 is out of reach by brute force)
for A in ([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [0, 0, 0, 1]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]):
    p = 3
    if detAt(A) % p == 0:
        continue
    q = p
    c = [0] * 5
    for S in sym_mats(4, q):
        M = [row[:] for row in S]
        # rank mod p by elimination
        rank = 0
        rows = list(range(4))
        for col in range(4):
            piv = next((i for i in rows if M[i][col] % p), None)
            if piv is None:
                continue
            rows.remove(piv)
            inv = pow(M[piv][col], -1, p)
            for i in rows:
                f = M[i][col] * inv % p
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[piv])]
            rank += 1
        t = sum(A[i][j] * S[i][j] for i in range(4) for j in range(4))
        c[rank] += e(t % p, p)
    c = [rnd(x) for x in c]
    assert c == katsurada(4, chi_of(A, p), p), (A, c, katsurada(4, chi_of(A, p), p))
    assert sum(c) == 0
print("C2 (n = 4, p = 3): rank sums over Sym_4(F_3) = Katsurada's good factor  [ok]")
