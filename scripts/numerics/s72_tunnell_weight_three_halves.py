"""S72 P2 stage 4, calibration (exact integers): Tunnell's weight-3/2 forms at level 128.

g1 = eta(8z) eta(16z) theta(2z),  g2 = eta(8z) eta(16z) theta(4z),  theta(z) = sum q^{s^2}.
A(n) = #{2x^2 + y^2 + 8z^2 = n},  B(n) = #{2x^2 + y^2 + 32z^2 = n}  (ternary theta series).
Checks, for odd n < BOUND, which integer relation a1(n) = alpha*A(n) + beta*B(n) holds,
and the series identity g1 = (theta(z) - theta(4z)) theta(2z) (theta(8z) - c theta(32z)).
Calibration only: these are Tunnell's (1983) forms; nothing here is a new result.
"""
import itertools, sys
from fractions import Fraction

BOUND = 400

def theta(m, B=BOUND):
    t = [0] * B
    s = 0
    while m * s * s < B:
        t[m * s * s] += 1 if s == 0 else 2
        s += 1
    return t

def mul(a, b, B=BOUND):
    c = [0] * B
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[: B - i]):
                if y:
                    c[i + j] += x * y
    return c

def eta_prod(B=BOUND):
    # q * prod (1 - q^{8n}) (1 - q^{16n})
    p = [0] * B
    p[1] = 1
    for d in (8, 16):
        n = 1
        while d * n < B:
            new = p[:]
            for i in range(B - d * n):
                new[i + d * n] -= p[i]
            p = new
            n += 1
    return p

def count(form, n):
    a, b, c = form
    r = int(n ** 0.5) + 1
    return sum(1 for x in range(-r, r + 1) for y in range(-r, r + 1) for z in range(-r, r + 1)
               if a * x * x + b * y * y + c * z * z == n)

e = eta_prod()
g1 = mul(e, theta(2))
g2 = mul(e, theta(4))
A = mul(mul(theta(1), theta(2)), theta(8))
Bq = mul(mul(theta(1), theta(2)), theta(32))
for n in range(1, 60):
    assert A[n] == count((2, 1, 8), n) and Bq[n] == count((2, 1, 32), n)
assert all(g1[n] == 0 for n in range(0, BOUND, 2)), "g1 has only odd exponents"

# solve a1(n) = alpha A(n) + beta B(n) on odd n
odd = [n for n in range(1, BOUND, 2)]
sol = None
for n1, n2 in itertools.combinations(odd, 2):
    det = A[n1] * Bq[n2] - A[n2] * Bq[n1]
    if det:
        alpha = Fraction(g1[n1] * Bq[n2] - g1[n2] * Bq[n1], det)
        beta = Fraction(A[n1] * g1[n2] - A[n2] * g1[n1], det)
        sol = (alpha, beta)
        break
alpha, beta = sol
ok = all(g1[n] == alpha * A[n] + beta * Bq[n] for n in odd)
print(f"a1(n) = {alpha} A(n) + {beta} B(n) for all odd n < {BOUND}: {ok}")

# the same identity as a product of theta series: y odd <=> n odd, so the odd part of
# theta(z)theta(2z)theta(m z) is (theta(z) - theta(4z)) theta(2z) theta(m z)
odd_theta = [x - y for x, y in zip(theta(1), theta(4))]
rhs = mul(mul(odd_theta, theta(2)), [Fraction(y) - Fraction(x, 2) for x, y in zip(theta(8), theta(32))])
print(f"g1 == (theta(z) - theta(4z)) theta(2z) (theta(32z) - theta(8z)/2) up to q^{BOUND}: "
      f"{all(g1[n] == rhs[n] for n in range(BOUND))}")

# Tunnell's criterion data for small odd squarefree n
def squarefree(n):
    return all(n % (p * p) for p in range(2, int(n ** 0.5) + 1))
congruent_known = {5, 7, 13, 15, 21, 23, 29, 31, 37, 39, 41, 47}
print("n  A(n)  B(n)  A == 2B  a1(n)")
for n in range(1, 50, 2):
    if squarefree(n):
        print(n, A[n], Bq[n], A[n] == 2 * Bq[n], g1[n], "(congruent)" if n in congruent_known else "")
print("g2 = eta(8z)eta(16z)theta(4z), exponents = 1 mod 4, first terms:", [(n, g2[n]) for n in range(0, 40) if g2[n]])

# Shimura lift with t = 1 (weight 3/2, lambda = 1, trivial character), from memory of Shimura (1973):
# A(n) = sum_{d | n} (-1/d) a1(n^2/d^2). Compare with eta(4z)^2 eta(8z)^2 (y^2 = x^3 - x, S54).
BIG = 40 * 40 + 1
e_big = [0] * BIG
e_big[1] = 1
for d, pw in ((4, 2), (8, 2)):
    for _ in range(pw):
        n = 1
        while d * n < BIG:
            new = e_big[:]
            for i in range(BIG - d * n):
                new[i + d * n] -= e_big[i]
            e_big = new
            n += 1
g1_big = mul(eta_prod(BIG), theta(2, BIG), BIG)
def chi4(d):
    return 0 if d % 2 == 0 else (1 if d % 4 == 1 else -1)
shim = {}
for n in range(1, 40):
    shim[n] = sum(chi4(d) * g1_big[(n // d) ** 2] for d in range(1, n + 1) if n % d == 0)
print("Shimura lift (t = 1) of g1 vs eta(4z)^2 eta(8z)^2, n < 40:",
      all(shim[n] == e_big[n] for n in range(1, 40)))
print("first terms:", [(n, shim[n], e_big[n]) for n in range(1, 20) if shim[n] or e_big[n]])

# The forms proved in Lean (Siegel/TunnellSeries.lean): the weight-one identity
#   eta(8z)eta(16z) = (theta(z) - theta(4z)) (theta(32z) - theta(8z)/2)
# and, for odd n and m = 1, 2, 2 c_m(n) = 2 #{x^2 + 2m y^2 + 32 z^2 = n} - #{x^2 + 2m y^2 + 8 z^2 = n},
# c_m the coefficients of eta(8z)eta(16z)theta(2mz).
half = [Fraction(y) - Fraction(x, 2) for x, y in zip(theta(8), theta(32))]
assert all(e[n] == v for n, v in enumerate(mul(odd_theta, half))), "weight-one identity"
for m, g in ((1, g1), (2, g2)):
    T8 = mul(mul(theta(1), theta(2 * m)), theta(8))
    T32 = mul(mul(theta(1), theta(2 * m)), theta(32))
    assert all(2 * g[n] == 2 * T32[n] - T8[n] for n in range(1, BOUND, 2)), m
print(f"weight-one identity and the Lean coefficient statements for m = 1, 2 hold up to q^{BOUND}")
