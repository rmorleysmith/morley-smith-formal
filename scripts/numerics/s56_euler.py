#!/usr/bin/env python3
"""S56: the Euler factors of the rungs at i (TauTrack/LatticeLadder/AtIEulerFactors.lean, LatticeLadder/AtIEulerProduct.lean).

c_j(N) = sum of alpha^j over the primary Gaussian integers alpha = -m + 2k i of norm N
(m^2 + 4k^2 = N, m = 2k - 1 mod 4); rung4 j N = 2 c_j(N).  Exact integers; every check asserts.
"""
from fractions import Fraction
from math import gcd, isqrt

def fibre(N):
    out = []
    for m in range(-isqrt(N), isqrt(N) + 1):
        r = N - m * m
        if r % 4:
            continue
        k = isqrt(r // 4)
        if 4 * k * k != r:
            continue
        for kk in {k, -k}:
            if (m + 1 - 2 * kk) % 4 == 0:
                out.append((m, kk))
    return out

def cpow(a, b, j):
    x, y = 1, 0
    for _ in range(j):
        x, y = x * a - y * b, x * b + y * a
    return x, y

def c(j, N):
    re = im = 0
    for (m, k) in fibre(N):
        x, y = cpow(-m, 2 * k, j)
        re += x; im += y
    assert im == 0
    return re

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))

J = range(0, 9)
# (ONE) c_j(1) = 1
for j in J:
    assert c(j, 1) == 1
# (TWO) c_j(2^e) = 0
for j in J:
    for e in range(1, 8):
        assert c(j, 2 ** e) == 0
# (INERT) c_j(p^{2e}) = (-p)^{ej}, c_j(p^{2e+1}) = 0, the fibre of p^{2e} is the point (-p)^e
for p in (3, 7, 11, 19):
    for e in range(0, 4):
        f = fibre(p ** (2 * e))
        assert len(f) == 1 and (-f[0][0], 2 * f[0][1]) == ((-p) ** e, 0)
        assert fibre(p ** (2 * e + 1)) == []
        for j in J:
            assert c(j, p ** (2 * e)) == (-p) ** (e * j)
            assert c(j, p ** (2 * e + 1)) == 0
# (SPLIT) e + 1 points over p^e; c_j(p^{e+2}) = c_j(p) c_j(p^{e+1}) - p^j c_j(p^e)
for p in (5, 13, 17, 29, 37):
    for e in range(0, 5):
        assert len(fibre(p ** e)) == e + 1
    for j in J:
        for e in range(0, 3):
            assert c(j, p ** (e + 2)) == c(j, p) * c(j, p ** (e + 1)) - p ** j * c(j, p ** e)
# (MUL) multiplicative on coprime arguments
for j in J:
    for M in range(1, 40):
        for N in range(1, 40):
            if gcd(M, N) == 1:
                assert c(j, M * N) == c(j, M) * c(j, N)
# (BOUND) |c_j(n)|^2 <= (2n+1)^4 n^j  (the crude bound of rungCoeff_summable)
for j in J:
    for n in range(1, 200):
        assert c(j, n) ** 2 <= (2 * n + 1) ** 4 * n ** j
# (EULER) a finite Euler product, exactly: over n = 3^a 5^b 13^d with a, b, d <= 3,
# sum c_j(n) / n^s = product of the three local sums (s = 7, rational arithmetic)
for j in (1, 2, 4):
    s = 7
    lhs = sum(Fraction(c(j, 3**a * 5**b * 13**d), (3**a * 5**b * 13**d) ** s)
              for a in range(4) for b in range(4) for d in range(4))
    rhs = Fraction(1)
    for p in (3, 5, 13):
        rhs *= sum(Fraction(c(j, p**e), p ** (e * s)) for e in range(4))
    assert lhs == rhs
# (LOCAL) the closed local factor at a split prime, as a power series identity to order 6:
# (1 - c_j(p) T + p^j T^2) * sum_e c_j(p^e) T^e = 1
for p in (5, 13):
    for j in J:
        co = [c(j, p ** e) for e in range(7)]
        for e in range(7):
            v = co[e] - (c(j, p) * co[e - 1] if e >= 1 else 0) + (p ** j * co[e - 2] if e >= 2 else 0)
            assert v == (1 if e == 0 else 0)
print("s56_euler: all checks pass")
