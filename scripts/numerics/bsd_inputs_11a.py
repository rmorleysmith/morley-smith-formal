"""The inputs of `birchSwinnertonDyer_11a1` (S48 stage 12), checked as Lean states them.

E: y^2 + y = x^3 - x^2 - 10x - 20 (11a1; TauCeti's `curve11a2`), f = eta(z)^2 eta(11z)^2 (`newform11`).

Asserts:
A. Modularity, in the coefficient form of `BSDInputs11.modularity`, at every prime p < 400: the coefficient of
   Mathlib's `LFunction` (p + 1 - #E(F_p) at good p; 1 at p = 11, where the reduction is split multiplicative) equals
   the p-th coefficient of the eta product. Also a_0 = 0 on both sides, and multiplicativity at n = 6, 10, 12, 22.
B. The reduction at 11 is split multiplicative: one singular point mod 11, a node whose two tangent slopes lie in F_11.
C. The Manin-constant input `maninConstant`, with Omega computed independently from TauCeti's definition
   `realPeriod = 2 * integral over {Psi2Sq > 0} of dx / sqrt(Psi2Sq)`, Psi2Sq = 4x^3 + b2 x^2 + 2 b4 x + b6:
   Omega = 5 L(f, 1) to 40 digits, with L(f, 1) = 2 sum a_n/n exp(-2 pi n / sqrt 11) (root number +1).
D. The Eisenstein congruence a_p = 1 + p (mod 5) for p != 11, p < 400, i.e. 5 | #E(F_p) (Lean has the form
   a(n) = sigma*(n) mod 5, `newform11_modEq_sigmaStar`).
E. tau(n) = a_n (mod 11) for n < 400, where tau is the coefficient of Delta = eta^24 (Lean: stage 7(a)).

Exact integer arithmetic for A, B, D, E; mpmath at 60 digits for C.
"""

from mpmath import mp, mpf, sqrt, exp, pi, quad, inf, polyroots, findroot, nstr

N = 400


def eta_product(exps, n_max):
    """q-expansion coefficients, up to q^(n_max - 1), of prod_m (1 - q^(m k))^e over (k, e) in exps, times q^shift
    handled by the caller."""
    c = [0] * n_max
    c[0] = 1
    for k, e in exps:
        for _ in range(e):
            for m in range(1, n_max):
                step = m * k
                if step >= n_max:
                    break
                for i in range(n_max - 1, step - 1, -1):
                    c[i] -= c[i - step]
    return c


# f = q prod (1 - q^n)^2 (1 - q^{11 n})^2
g = eta_product([(1, 2), (11, 2)], N)
a = [0] + g[: N - 1]  # a[n] = coefficient of q^n
assert a[1] == 1 and a[2] == -2 and a[3] == -1 and a[5] == 1 and a[11] == 1

# Delta = q prod (1 - q^n)^24
h = eta_product([(1, 24)], N)
tau = [0] + h[: N - 1]
assert tau[2] == -24 and tau[3] == 252 and tau[11] == 534612


def primes(n):
    s = [True] * n
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, n, i):
                s[j] = False
    return [i for i in range(n) if s[i]]


def count_points(p):
    """#E(F_p), including the point at infinity."""
    sq = [0] * p
    for y in range(p):
        sq[(y * y + y) % p] += 1
    return 1 + sum(sq[(x ** 3 - x ** 2 - 10 * x - 20) % p] for x in range(p))


# A. modularity at primes
for p in primes(N):
    if p == 11:
        lf = 1  # split multiplicative: local polynomial 1 - T
    else:
        lf = p + 1 - count_points(p)
    assert lf == a[p], (p, lf, a[p])
assert a[0] == 0
for m, n in [(2, 3), (2, 5), (3, 4), (2, 11)]:
    assert a[m * n] == a[m] * a[n]
print("A. a_p(E) = a_p(f) for all %d primes p < %d; a_0 = 0; multiplicative at 6, 10, 12, 22" % (len(primes(N)), N))

# B. reduction at 11: y^2 + y = x^3 - x^2 - 10x - 20 mod 11
p = 11
F = lambda x, y: (y * y + y - (x ** 3 - x ** 2 - 10 * x - 20)) % p
Fx = lambda x, y: (-(3 * x * x - 2 * x - 10)) % p
Fy = lambda x, y: (2 * y + 1) % p
sing = [(x, y) for x in range(p) for y in range(p) if F(x, y) == 0 and Fx(x, y) == 0 and Fy(x, y) == 0]
assert len(sing) == 1
x0, y0 = sing[0]
# Hessian quadratic form at the node: F = Y^2 + Y - (X^3 - X^2 - 10X - 20); second-order part in (u, v) = (X - x0, Y - y0)
# is v^2 - (3 x0 - 1) u^2; the tangents are v = +-s u with s^2 = 3 x0 - 1 mod 11.
c2 = (3 * x0 - 1) % p
assert c2 != 0 and any((s * s - c2) % p == 0 for s in range(p))
print("B. one singular point mod 11, (%d, %d); a node with tangent slopes in F_11: split multiplicative" % (x0, y0))

# C. Omega from TauCeti's definition against 5 L(f, 1)
mp.dps = 60
a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
b2 = a1 * a1 + 4 * a2
b4 = 2 * a4 + a1 * a3
b6 = a3 * a3 + 4 * a6
psi = lambda x: 4 * x ** 3 + b2 * x ** 2 + 2 * b4 * x + b6
roots = polyroots([4, b2, 2 * b4, b6], maxsteps=200, extraprec=200)
real_roots = [r.real for r in roots if abs(r.imag) < mpf(10) ** -40]
assert len(real_roots) == 1  # Delta < 0: E(R) has one component, {Psi2Sq > 0} = (e1, oo)
e1 = findroot(psi, mpf(real_roots[0]))
dpsi = lambda x: 12 * x ** 2 + 2 * b2 * x + 2 * b4


def integrand(t):
    # x = e1 + t^2 removes the square-root singularity at e1; psi(e1 + t^2)/t^2 = dpsi(e1) + (12 e1 + b2) t^2 + 4 t^4
    return 2 / sqrt(dpsi(e1) + (12 * e1 + b2) * t * t + 4 * t ** 4)


Omega = 2 * quad(integrand, [0, 1, 2, 4, 8, inf], maxdegree=10)
L1 = 2 * sum(mpf(a[n]) / n * exp(-2 * pi * n / sqrt(11)) for n in range(1, N))
assert abs(Omega - 5 * L1) < mpf(10) ** -40, (Omega, 5 * L1)
print("C. Omega = 2 int dx/sqrt(Psi2Sq) = %s = 5 L(f, 1), L(f, 1) = %s (to 1e-40)" % (nstr(Omega, 25), nstr(L1, 25)))

# D. Eisenstein congruence
for p in primes(N):
    if p != 11:
        assert (a[p] - 1 - p) % 5 == 0
        assert count_points(p) % 5 == 0
print("D. a_p = 1 + p (mod 5) and 5 | #E(F_p) for every prime p < %d, p != 11" % N)

# E. tau(n) = a_n mod 11
assert all((tau[n] - a[n]) % 11 == 0 for n in range(N))
print("E. tau(n) = a_n (mod 11) for 0 <= n < %d" % N)
