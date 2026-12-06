#!/usr/bin/env python3
"""S56 stage 6 (bridge 1): numerical checks for the inputs of BSD for 27a3, y^2 + y = x^3.

Asserting. Checks, with f = eta(3z)^2 eta(9z)^2 = sum c_n q^n:
 (T)  the finite data proved in Lean: #E(F_5) = 6, #E(F_7) = 9; Tate's algorithm at 3 after
      (u, r, s, t) = (1, -1, 0, 1): a = (0, -3, 3, 3, -3), type II.
 (M)  c_p = p + 1 - #E(F_p) for the primes p < 300 (the Lean theorem modularity_curve27).
 (H)  the input `hecke`: c is multiplicative, c(p^(e+2)) = c(p) c(p^(e+1)) - p c(p^e) for p != 3,
      and c(3^e) = 0 (the last is proved in Lean), for all indices below the bound.
 (P)  the input `realPeriod`: Omega = 2 * int_{x0}^oo dx / sqrt(4x^3 + 1) = sqrt(3) Gamma(1/3)^3 / (2 pi).
 (L)  the input `centralValue`: L(f, 1) = sqrt(3) Gamma(1/3)^3 / (18 pi), computed as
      2 * sum c_n / n * exp(-2 pi n / sqrt(27)); this formula needs root number +1, checked
      as f(i/(27y)) = 27 y^2 f(iy) at three points.
 (B)  hence Omega = 9 L(f, 1): Omega * 1 * 1 * 1 / 3^2 with torsion 3, Tamagawa product 1, Sha 1.
"""
from mpmath import mp, mpf, gamma, pi, sqrt, quad, exp, inf

mp.dps = 40
B = 3000

# q-expansion of q * prod (1 - q^{3n})^2 (1 - q^{9n})^2
c = [0] * (B + 1)
ser = [0] * (B + 1)
ser[0] = 1
for m in (3, 9):
    for _ in range(2):
        n = m
        while n <= B:
            for i in range(B, n - 1, -1):
                ser[i] -= ser[i - n]
            n += m
for i in range(B):
    c[i + 1] = ser[i]

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def count(p):
    return 1 + sum(1 for x in range(p) for y in range(p) if (y * y + y - x ** 3) % p == 0)

# (T)
assert count(5) == 6 and count(7) == 9
r, t = -1, 1
a1, a2, a3, a4, a6 = 0, 3 * r, 2 * t + 1, 3 * r * r, r ** 3 - t * t - t
assert (a1, a2, a3, a4, a6) == (0, -3, 3, 3, -3)
b2 = a1 * a1 + 4 * a2
assert b2 % 3 == 0 and a3 % 3 == 0 and a4 % 3 == 0 and a6 % 3 == 0 and a6 % 9 != 0

# (M)
for p in range(2, 300):
    if is_prime(p) and p != 3:
        assert c[p] == p + 1 - count(p), p
assert c[3] == 0

# (H)
from math import gcd
for m in range(1, 55):
    for n in range(1, B // m + 1):
        if gcd(m, n) == 1:
            assert c[m * n] == c[m] * c[n], (m, n)
for p in range(2, 55):
    if is_prime(p) and p != 3:
        e = 0
        while p ** (e + 2) <= B:
            assert c[p ** (e + 2)] == c[p] * c[p ** (e + 1)] - p * c[p ** e], (p, e)
            e += 1
e = 1
while 3 ** e <= B:
    assert c[3 ** e] == 0
    e += 1

# (P)
x0 = -(mpf(1) / 4) ** (mpf(1) / 3)
omega = 2 * quad(lambda u: 2 / sqrt(4 * (x0 + u * u) ** 3 + 1) * u, [0, 1, 10, inf])
closed = sqrt(3) * gamma(mpf(1) / 3) ** 3 / (2 * pi)
assert abs(omega - closed) < mpf(10) ** (-18), (omega, closed)

# (L)
N = 27
L1 = 2 * sum(mpf(c[n]) / n * exp(-2 * pi * n / sqrt(N)) for n in range(1, 400))
f = lambda y: sum(c[n] * exp(-2 * pi * n * y) for n in range(1, 400))
for y in (mpf(1) / 4, mpf(1) / 5, mpf(3) / 10):
    # the Fricke relation f(i/(27y)) = 27 y^2 f(iy): root number +1, which is what the formula for L1 uses
    assert abs(f(1 / (N * y)) - N * y * y * f(y)) < mpf(10) ** (-25), y
closedL = sqrt(3) * gamma(mpf(1) / 3) ** 3 / (18 * pi)
assert abs(L1 - closedL) < mpf(10) ** (-30), (L1, closedL)

# (B)
assert abs(omega - 9 * L1) < mpf(10) ** (-18)
print("Omega    =", mp.nstr(omega, 25))
print("L(f, 1)  =", mp.nstr(L1, 25))
print("s56_bsd27: all checks pass")
