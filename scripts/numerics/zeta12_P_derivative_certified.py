"""Certify L'(P, 2) != 0 for the motive P = Ind_K^Q psi, K = Q(zeta_12), with ball arithmetic.

Usage: zeta12_P_derivative_certified.py [P | M]
  P (default): the relative of M on y^12 = x(1 - x)^2 (S68 C2d), psi = Phi1 o N_1 * Phi2 o N_2.
  M: the first mixed forced zero f_{psi_i} (x) f_{psi_rho^2} in H^3(E_i x E_rho^2) (S68, CS-GKS-TRIPLE),
     psi_M = psi_i o N_1 * psi_rho^2 o N_2 with psi_i, psi_rho the characters of 32a2 and 27a3
     (normalised primary; matched to ellap below), conductor 864^2. The functional equation of
     L(M, s) with sign -1 is classical (Hecke; Rankin-Selberg) and enters as a named input; the theta
     check below tests it numerically. Infinity type (3,1,2,0): the same gamma factor as P.

S68 option 1(c) / CS-GKS-TRIPLE C2c. Together with the Lean theorem Lambda_psi(2) = 0
(TauTrack/PsiRankinSelberg/PsiLSeries.lean, completedRS_two_eq_zero) this makes the analytic rank of P exactly 1.

Conventions are those of TauTrack/PsiRankinSelberg/RankinL.lean (completedRS_eq, completedRS_four_sub):
  Lambda(t) = A^t Gamma(t) Gamma(t-1) L(psi, t) (up to a constant), A = 144 / (4 pi^2) = 36 / pi^2,
  Lambda(4 - t) = -Lambda(t).
psi is the Lean psiElt: psi((pi)) = Phi1(N_1 pi) Phi2(N_2 pi) (HeckeSplit.Phi1/Phi2 with w = e(1/24)),
zero on ideals not prime to 6.

Mellin: Gamma(t) Gamma(t-1) = int_0^oo f(x) x^t dx/x with f(x) = 2 x^{-1/2} K_1(2 sqrt x).
Theta(y) = sum a_n f(n y / A); the functional equation gives Theta(1/y) = -y^4 Theta(y)
(checked numerically below at y = 1.1, 1.25, a non-circular test of the gamma factor, A and a_n),
and then
  Lambda'(2) = 2 sum_n a_n Kern(n / A),   Kern(x0) = int_1^oo f(x0 y) y log y dy.
Rigorous ingredients (all in Arb balls, python-flint):
  * a_n exactly from prime ideals: psi values as balls from exact integer coordinates;
  * Kern by acb.integral on [1, Y] plus an explicit tail bound, using that e^z K_1(z) decreases;
  * the tail n > M by |a_n| <= d_4(n) n^{3/2} <= 8 n^3 and Gamma(6, u) <= 6 u^5 e^{-u} (u >= 5),
    summed by an integral (the summand decreases).
Output: Lambda'(2) as a ball, and L'(psi, 2) = Lambda'(2) / A^2 (Gamma(2) Gamma(1) = 1).
"""
import math
import sys

from flint import acb, arb, ctx

MOTIVE = sys.argv[1] if len(sys.argv) > 1 else "P"
assert MOTIVE in ("P", "M")

ctx.prec = 200
M = 2500 if MOTIVE == "P" else 16000      # coefficients n <= M
W = (acb(0, arb.pi()) / 12).exp()      # e(1/24)

LOG9 = [0, 0, 4, 6, 1, 7, 2, 3, 5]
LOG4 = [0, 0, 1, 2]


def normI(c):
    c0, c1, c2, c3 = c
    return (c0**2 + c0*c2 - c1**2 - c1*c3 + c2**2 - c3**2, c0*c1 + 2*c0*c3 - c1*c2 + c2*c3)


def normRho(c):
    c0, c1, c2, c3 = c
    d = 2*c0*c2 - c1**2 - 2*c1*c3 + c2**2
    return (c0**2 + 2*c1*c3 - c2**2 + c3**2 + d, d)


def normC(c):
    a, b = normI(c)
    return a*a + b*b


def gal5(c): return (c[0] + c[2], -c[1], -c[2], c[1] + c[3])
def gal7(c): return (c[0], -c[1], c[2], -c[3])
def gal11(c): return (c[0] + c[2], c[1], -c[2], -c[1] - c[3])


def phi1(a, b):
    e = 12 * (b % 2) + 3 * LOG9[(a % 3) + 3 * (b % 3)]
    return W**e * (a - b * W**6)


def phi2(c, d):
    e = 8 * LOG4[(c % 2) + 2 * (d % 2)]
    return W**e * (c + d * W**8)**2


def psi_i(a, b):
    """psi_i((a + bi)) = the associate A + Bi with A odd, B even, A + B = 1 mod 4 (32a2)."""
    for (A, B) in ((a, b), (-b, a), (-a, -b), (b, -a)):
        if A % 2 == 1 and B % 2 == 0 and (A + B) % 4 == 1:
            return acb(A) + B * W**6
    raise ValueError


def psi_rho(c, d):
    """psi_rho((c + d omega)) = the associate x + y omega = 1 mod 3 (27a3)."""
    for (ux, uy) in ((1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)):
        x = ux * c - uy * d
        y = ux * d + uy * c - uy * d
        if x % 3 == 1 and y % 3 == 0:
            return acb(x) + y * W**8
    raise ValueError


def psi(c):
    assert math.gcd(normC(c), 6) == 1
    if MOTIVE == "P":
        return phi1(*normI(c)) * phi2(*normRho(c))
    return psi_i(*normI(c)) * psi_rho(*normRho(c)) ** 2


def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]


# ---- generators of the prime ideals above p >= 5 -------------------------------------------------
B = 9 if MOTIVE == "P" else 14
byNorm = {}
r = range(-B, B + 1)
for c0 in r:
    for c1 in r:
        for c2 in r:
            for c3 in r:
                c = (c0, c1, c2, c3)
                v = normC(c)
                if 0 < v <= M and v not in byNorm:
                    byNorm[v] = c


def two_squares(p, form):
    for b in range(0, int(math.isqrt(p)) + 2):
        for a in range(0, int(math.isqrt(p + 3 * b * b)) + 2):
            if form(a, b) == p:
                return a, b
    raise ValueError(p)


local = {}       # p -> list of (psi value, residue degree f)
for p in primes(M):
    if p < 5:
        continue
    if p % 12 == 1:
        c = byNorm[p]
        local[p] = [(psi(g), 1) for g in (c, gal5(c), gal7(c), gal11(c))]
    else:
        if p * p > M:
            continue                                  # no n <= M sees these primes
        if p % 12 == 5:                               # a + b i, i = zeta^3
            a, b = two_squares(p, lambda a, b: a*a + b*b)
            c = (a, 0, 0, b); other = gal7
        elif p % 12 == 7:                             # a + b omega, omega = zeta^4 = zeta^2 - 1
            a, b = two_squares(p, lambda a, b: a*a - a*b + b*b)
            c = (a - b, 0, b, 0); other = gal5
        else:                                         # a + b sqrt3, sqrt3 = 2 zeta - zeta^3
            a, b = two_squares(p, lambda a, b: abs(a*a - 3*b*b))
            c = (a, 2*b, 0, -b); other = gal5
        assert normC(c) == p * p, (p, c)
        local[p] = [(psi(g), 2) for g in (c, other(c))]

# sanity: the primes above p are distinct ideals, so the psi values are N^{3/2} in size
for p, fs in local.items():
    for v, f in fs:
        assert abs(abs(v) - arb(p) ** (arb(3 * f) / 2)) < arb(10) ** -40

# ---- Dirichlet coefficients a_n, n <= M, from the Euler product -----------------------------------
a = [acb(0)] * (M + 1)
a[1] = acb(1)
for p, fs in sorted(local.items()):
    for v, f in fs:
        q = p ** f
        # multiply by (1 - v T^q)^{-1}: b[n] = a[n] + v b[n / q]
        b = [acb(0)] * (M + 1)
        for n in range(1, M + 1):
            s = a[n]
            if n % q == 0:
                s += v * b[n // q]
            b[n] = s
        a = b

maxim = max(abs(a[n].imag).upper() for n in range(1, M + 1))
print(f"max |Im a_n| (n <= {M}) <= {maxim}")

# ---- kernel ----------------------------------------------------------------------------------------
# A = sqrt(conductor) / (2 pi)^2: conductor 144^2 for P, 864^2 for M
A = (arb(144) if MOTIVE == "P" else arb(864)) / (4 * arb.pi() ** 2)
print(f"motive {MOTIVE}")


def f_arb(x):
    return 2 * x.rsqrt() * (2 * x.sqrt()).bessel_k(1)


def kern(x0):
    """int_1^oo f(x0 y) y log y dy, with a rigorous tail beyond Y."""
    Y = max(arb(2), (arb(1600) / x0).upper())              # x0 Y >= 1600, so e^{-2 sqrt} < e^{-80}
    Y = arb(math.ceil(float(Y)))
    x0c = acb(x0)

    def g(y, analytic):
        if analytic and not (y.real > 0):
            return acb("nan")
        z = x0c * y
        return 2 / z.sqrt() * (2 * z.sqrt()).bessel_k(1) * y * y.log()

    main = acb.integral(g, 1, Y, rel_tol=arb(2) ** -120)
    # tail: f(x) <= C(X) e^{-2 sqrt x} for x >= X = x0 Y, C(X) = 2 X^{-1/2} K_1(2 sqrt X) e^{2 sqrt X};
    # y log y <= y^2; int_Y^oo y^2 e^{-2 sqrt(x0 y)} dy = Gamma(6, U) / (32 x0^3), U = 2 sqrt(x0 Y).
    X = x0 * Y
    C = 2 * X.rsqrt() * (2 * X.sqrt()).bessel_k(1) * (2 * X.sqrt()).exp()
    U = 2 * X.sqrt()
    gam6 = (-U).exp() * sum(arb(120) / math.factorial(k) * U ** k for k in range(6))
    tail = C * gam6 / (32 * x0 ** 3)
    return main + acb(arb(0, tail.upper()), arb(0, tail.upper()))


# ---- check the functional equation on theta, Theta(1/y) = -y^4 Theta(y) ---------------------------
def theta(y):
    return sum(a[n] * f_arb(arb(n) * y / A) for n in range(1, M + 1) if a[n] != 0)


for y in (arb("1.1"), arb("1.25")):
    lhs = theta(1 / y); rhs = -y ** 4 * theta(y)
    print(f"theta check y = {float(y.mid()):.2f}: Theta(1/y) = {lhs.real.mid().str(15)}, "
          f"-y^4 Theta(y) = {rhs.real.mid().str(15)}, |diff| <= {abs(lhs - rhs).upper().str(3)}")

# ---- Lambda'(2) -------------------------------------------------------------------------------------
S = acb(0)
for n in range(1, M + 1):
    if a[n] != 0:
        S += a[n] * kern(arb(n) / A)
# tail n > M: |a_n Kern(n/A)| <= 8 n^3 * C(M/A) Gamma(6, u_n) / (32 (n/A)^3) <= (A^3/4) C 6 u^5 e^{-u};
# sum over n > M <= int_M^oo dt = (A^3/4) C * 3 A Gamma(7, U_M), U_M = 2 sqrt(M/A)  (summand decreasing)
XM = arb(M) / A
CM = 2 * XM.rsqrt() * (2 * XM.sqrt()).bessel_k(1) * (2 * XM.sqrt()).exp()
UM = 2 * XM.sqrt()
gam7 = (-UM).exp() * sum(arb(720) / math.factorial(k) * UM ** k for k in range(7))
ntail = (A ** 3 / 4) * CM * 3 * A * gam7
assert UM > 5
Lp = 2 * S
Lp = Lp + acb(arb(0, 2 * ntail.upper()), arb(0, 2 * ntail.upper()))
print(f"n-tail bound: {ntail.upper().str(5)}")
print(f"Lambda'(2) = {Lp.real.str(25)}  (imaginary part {Lp.imag.str(5)})")
Lprime = Lp / A ** 2
print(f"L'(psi, 2) = {Lprime.real.str(25)}")
assert Lp.real > 0
print(f"certified: Lambda'(2) > 0, hence L'({MOTIVE}, 2) != 0; with Lambda(2) = 0 the order at s = 2 is 1")
