"""Eta quotients as Dirichlet polynomials P_r(s) = sum r_d d^{-s} (S69, 1 Dec 2026). Exact checks.

1. log eta^r (without the q^{ord} prefactor) has q-coefficients a_n = -sum_{d|n} r_d sigma_{-1}(n/d),
   i.e. the Dirichlet series of log eta^r is -P_r(s) zeta(s) zeta(s+1)  (Mellin shadow).
2. Weight = P_r(0)/2, order at oo = P_r(-1)/24, order at 0 (Ligozat, width-normalised by N) = N P_r(1)/24,
   character numerator prod d^{r_d}; Fricke reflection P_{r(N/.)}(s) = N^{-s} P_r(-s).
3. zeta(-1) zeta(0) = 1/24.
"""
from fractions import Fraction as F
from sympy import divisors, divisor_sigma, zeta, Rational

FORMS = {  # name: (N, {d: r_d}, weight)
    "Delta": (1, {1: 24}, 12),
    "eta11 (11a)": (11, {1: 2, 11: 2}, 2),
    "f2 = eta(2z)^3 eta(6z)^3": (12, {2: 3, 6: 3}, 3),
    "eta(4z)^6": (16, {4: 6}, 3),
    "eta(3z)^8": (9, {3: 8}, 4),
    "eta(3z)^2 eta(9z)^2 (27a)": (27, {3: 2, 9: 2}, 2),
    "E = eta(3z)^2 eta(12z)^2/eta(6z)": (12, {3: 2, 12: 2, 6: -1}, None),
    "theta = eta(2z)^5/(eta(z)^2 eta(4z)^2)": (4, {2: 5, 1: -2, 4: -2}, None),
}

def P(r, s):
    return sum(F(rd) * F(d) ** (-s) for d, rd in r.items())

def logcoeffs(r, M):
    # exact log of prod_d prod_m (1 - q^{dm})^{r_d}: sum_d r_d * sum_m log(1-q^{dm})
    a = [F(0)] * (M + 1)
    for d, rd in r.items():
        for m in range(1, M // d + 1):  # log(1-q^{dm}) = -sum_j q^{dmj}/j
            for j in range(1, M // (d * m) + 1):
                a[d * m * j] -= F(rd, j)
    return a

M = 60
for name, (N, r, k) in FORMS.items():
    a = logcoeffs(r, M)
    for n in range(1, M + 1):
        pred = -sum(F(r.get(d, 0)) * F(int(divisor_sigma(n // d, 1)), n // d) for d in divisors(n))
        assert a[n] == pred, (name, n)
    if k is not None:
        assert P(r, 0) == 2 * k, name
    assert P(r, -1) == sum(d * rd for d, rd in r.items())
    assert N * P(r, 1) == sum(F(N, d) * rd for d, rd in r.items())
    fr = {N // d: rd for d, rd in r.items()}
    for s in (-2, -1, 0, 1, 2):
        assert P(fr, s) == F(N) ** (-s) * P(r, -s), name
    print(f"{name:42s} N={N:3d}  P(0)={P(r,0)}  ord_oo=P(-1)/24={P(r,-1)/24}  "
          f"ord_0=N*P(1)/24={N*P(r,1)/24}")
assert zeta(-1) * zeta(0) == Rational(1, 24)
print("all exact checks pass; zeta(-1)zeta(0) = 1/24")
