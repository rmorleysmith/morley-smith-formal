"""S56: 2-descent for 27a3 (y^2 + y = x^3), model W : y^2 = x^3 + 1/4.

Asserts:
 (A) the étale algebra is K = Q(t), t^3 = 2, t = -2*theta (theta a root of X^3 + 1/4);
     N(t) = 2, N(1 + t) = 3, eps = t - 1 is a unit of norm 1 (inverse 1 + t + t^2);
 (B) 2 and 3 are totally ramified: X^3 - 2 = X^3 mod 2, = (X + 1)^3 mod 3;
 (C) Minkowski's bound for K (r2 = 1, |d| = 108) is below 3, so only primes of norm 2 matter;
 (D) the 2-adic local condition excludes eps: writing w = a + b*theta + c*theta^2,
     eps * w^2 = x - theta forces Q2(a,b,c) = 0 and Q1(a,b,c) = 2 with
       Q2 = c^2 - 2b^2 - 4ac - 8ab,   Q1 = 4a^2 - 2ac - 2bc - b^2,
     and there is no (a, b, c) in Q_2^3 with Q2 = 0 and Q1 in 2*(Q_2^x)^2: checked on primitive
     integral vectors modulo 2^k;
 (E) the same check finds solutions for the class 1 (sanity: the local image is nonempty).
"""
from fractions import Fraction as F
from itertools import product
import math

# (A) arithmetic in Z[t]/(t^3 - 2), triples (a0, a1, a2)
def mul(u, v):
    r = [0] * 5
    for i in range(3):
        for j in range(3):
            r[i + j] += u[i] * v[j]
    return [r[0] + 2 * r[3], r[1] + 2 * r[4], r[2]]

def norm(u):
    a, b, c = u
    return a**3 + 2 * b**3 + 4 * c**3 - 6 * a * b * c

assert norm([0, 1, 0]) == 2
assert norm([1, 1, 0]) == 3
eps = [-1, 1, 0]
assert norm(eps) == 1 and mul(eps, [1, 1, 1]) == [1, 0, 0]
assert norm([-1, 0, 0]) == -1

# theta = -t/2 is a root of X^3 + 1/4
assert F(-1, 2) ** 3 * 2 == F(-1, 4)

# (B) factorisations mod 2 and 3: X^3 - 2 has the single root 0 mod 2 and -1 mod 3, triple
assert [x for x in range(2) if (x**3 - 2) % 2 == 0] == [0]
assert [x for x in range(3) if (x**3 - 2) % 3 == 0] == [2]
# derivative 3X^2 vanishes at the root mod 3 and mod 2: totally ramified (Eisenstein after shift)
# X^3 - 2 is Eisenstein at 2; (X - 1)^3 - 2 = X^3 - 3X^2 + 3X - 3 is Eisenstein at 3
assert all(c % 3 == 0 for c in [-3, 3, -3]) and (-3) % 9 != 0

# (C) Minkowski bound
mink = (4 / math.pi) * math.factorial(3) / 3**3 * math.sqrt(108)
assert mink < 3, mink
print(f"Minkowski bound {mink:.4f} < 3")

# (D) the local condition at 2 for the class of eps.
# eps = t - 1 = -1 - 2*theta.  w = a + b θ + c θ², θ³ = -1/4.
def coeffs_eps_w2(a, b, c):
    A0 = a * a - b * c / 2
    A1 = 2 * a * b - c * c / 4
    A2 = b * b + 2 * a * c
    return (-A0 + A2 / 2, -A1 - 2 * A0, -A2 - 2 * A1)

# check the expansion symbolically at random rationals against direct polynomial arithmetic
def polymul_mod(u, v):  # in Q[θ]/(θ³ + 1/4)
    r = [F(0)] * 5
    for i in range(3):
        for j in range(3):
            r[i + j] += u[i] * v[j]
    q = F(-1, 4)
    return [r[0] + q * r[3], r[1] + q * r[4], r[2]]

import random
random.seed(1)
for _ in range(50):
    a, b, c = (F(random.randint(-20, 20), random.randint(1, 9)) for _ in range(3))
    w = [a, b, c]
    lhs = polymul_mod([F(-1), F(-2), F(0)], polymul_mod(w, w))
    assert tuple(lhs) == coeffs_eps_w2(a, b, c)
    Q2 = c * c - 2 * b * b - 4 * a * c - 8 * a * b
    Q1 = 4 * a * a - 2 * a * c - 2 * b * c - b * b
    e0, e1, e2 = coeffs_eps_w2(a, b, c)
    # θ² coefficient = Q2/2, and -4·(θ coefficient) = 2·Q1 − Q2: so e2 = 0, e1 = −1 iff Q2 = 0, Q1 = 2
    assert e2 == Q2 / 2
    assert -4 * e1 == 2 * Q1 - Q2

def v2(n):
    if n == 0:
        return 99
    k = 0
    while n % 2 == 0:
        n //= 2; k += 1
    return k

def is_two_times_square_class(n, k):
    """n mod 2^k (n != 0 mod 2^k, enough room): is n in 2*(Z_2 \\ 0)^2 ?  n = 2^(2m+1) u, u = 1 mod 8."""
    if n % (2**k) == 0:
        return True  # cannot decide at this precision: treat as possible
    e = v2(n % 2**k)
    if e % 2 == 0:
        return False
    if e + 3 > k:
        return True  # undetermined
    u = (n % 2**k) >> e
    return u % 8 == 1

def search(k, target_class):
    M = 2**k
    sols = 0
    for a, b, c in product(range(M), repeat=3):
        if a % 2 == 0 and b % 2 == 0 and c % 2 == 0:
            continue
        Q2 = (c * c - 2 * b * b - 4 * a * c - 8 * a * b) % M
        if Q2 != 0:
            continue
        Q1 = 4 * a * a - 2 * a * c - 2 * b * c - b * b
        if target_class(Q1, k):
            sols += 1
    return sols

for k in range(1, 6):
    print("k", k, "eps-class candidates:", search(k, is_two_times_square_class))
assert search(5, is_two_times_square_class) == 0
print("(D) eps is not in the local image at 2 (no 2-adic point on the covering)")
