"""Integer cross-check for TauTrack/Siegel/PhiFourteen.lean at p = 2.

phi_{10,1} = eta^18 theta_1(tau, z)^2 (normalised by c(3) = 1), phi_{14,1} = phi_{10,1} E_4,
c14(N) = sum_m c10(N - 4m) e4(m). Lean proves T(p) chi_14 = (c14(3p^2) + (-3/p) p^12 + p^12 + p^13) chi_14;
here the p = 2 value is compared with the weight-26 newform Delta * E_4^2 * E_6 (a_2 = -48),
and the weight-10 case with Delta * E_6 (a_2 = -528). Exact integers only.
"""
from collections import defaultdict

PREC = 6  # q-exponents up to this


def series_mul(a, b, prec=PREC):
    c = [0] * (prec + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j <= prec:
                c[i + j] += x * y
    return c


def eta_prod(power, prec=PREC):
    """prod_{k>=1} (1 - q^k)^power as a list of coefficients."""
    s = [1] + [0] * prec
    for k in range(1, prec + 1):
        f = [0] * (prec + 1)
        f[0] = 1
        f[k] = -1
        for _ in range(power):
            s = series_mul(s, f, prec)
    return s


def sigma(n, k):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


E4 = [1] + [240 * sigma(n, 3) for n in range(1, PREC + 1)]
E6 = [1] + [-504 * sigma(n, 5) for n in range(1, PREC + 1)]
DELTA = [0] + eta_prod(24, PREC - 1)

# phi_{10,1}: eta^18 theta_1^2 = q^{3/4} P(q) * sum_{a,b odd} (-1)^{(a-1)/2+(b-1)/2} q^{(a^2+b^2)/8} zeta^{(a+b)/2}
P = eta_prod(18, PREC)
coef = defaultdict(int)  # (n, r) -> coefficient, unnormalised
for a in range(-11, 12, 2):
    for b in range(-11, 12, 2):
        e8 = 6 + a * a + b * b
        assert e8 % 8 == 0
        n0 = e8 // 8
        sign = (-1) ** (((a - 1) // 2 + (b - 1) // 2) % 2)
        r = (a + b) // 2
        for k, pk in enumerate(P):
            if n0 + k <= PREC:
                coef[(n0 + k, r)] += sign * pk
scale = coef[(1, 1)]
c10 = {}
for (n, r), v in coef.items():
    D = 4 * n - r * r
    assert v % scale == 0
    if n <= 3:
        if D in c10:
            assert c10[D] == v // scale, (D, c10[D], v // scale)
        c10[D] = v // scale
for D in range(-40, 1):
    assert c10.get(D, 0) == 0
assert c10[3] == 1 and c10[4] == -2 and c10[7] == -16 and c10[8] == 36
assert c10[11] == 99 and c10[12] == -272


def c14(N):
    return sum(c10.get(N - 4 * m, 0) * E4[m] for m in range(0, N // 4 + 1))


assert c14(3) == 1
assert c14(12) == 4048

kron_m3_2 = -1  # (-3/2): 2 is inert in Q(sqrt(-3))
# weight 10 / 18
a2_18 = c10[12] + kron_m3_2 * 2 ** 8
assert a2_18 == series_mul(DELTA, E6)[2] == -528
# weight 14 / 26
a2_26 = c14(12) + kron_m3_2 * 2 ** 12
f26 = series_mul(series_mul(DELTA, E4), series_mul(E4, E6))
assert a2_26 == f26[2] == -48
lam2 = a2_26 + 2 ** 12 + 2 ** 13
assert lam2 == 12240
print("c10:", {D: c10[D] for D in sorted(c10) if 0 < D <= 12})
print("c14(12) =", c14(12), " a_2(f_26) =", a2_26, " lambda_2(chi_14) =", lam2)
