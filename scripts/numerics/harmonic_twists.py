"""S42 stage 3(a): harmonic twists of the Epstein zeta function of Z[i] are Hecke L-functions.

For k >= 0 put Z_k(s) = sum' alpha^k N(alpha)^-s over the non-zero Gaussian integers (alpha^k is a
harmonic polynomial of degree k in the coordinates). The four units multiply alpha^k by i^(mk), so
Z_k = 0 unless 4 | k, and then Z_k(s) = 4 L(chi_k, s), where chi_k((alpha)) = alpha^k is an unramified
Hecke character of Q(i) of infinity type z^k [Groessencharakter], and
L(chi_k, s) = sum_n a_n n^-s, a_n = (1/4) sum_{N alpha = n} alpha^k.

Asserts (exact integer arithmetic unless a precision is given):
A. sum_{N alpha = n} alpha^k = 0 for 4 not dividing k (k <= 12, n <= 400).
B. k = 4, 8, 12: a_n is an integer, multiplicative, a_2 = (-4)^(k/4), a_p = 0 for p = 3 mod 4,
   a_p = pi^k + conj(pi)^k for p = pi conj(pi), and a_{p^2} = a_p^2 - chi_-4(p) p^k: the Hecke
   relations of a newform of weight k + 1, level 4, character chi_-4 (a CM form).
C. psi(alpha) = lambda(alpha) alpha^2 (S41 stage 3; lambda = +1, -1, 0 on (odd, even), (even, odd),
   same parity). (1/4) sum psi(alpha) = coefficients of eta(4z)^6. psi^2 and psi^4 are chi_4 and
   chi_8 with the Euler factor at 1 + i removed:
     L(psi^2, s) = (1 + 4 * 2^-s) L(chi_4, s),   L(psi^4, s) = (1 - 16 * 2^-s) L(chi_8, s).
D. Hurwitz (1899): sum' alpha^(-4n) = (2 varpi)^(4n) E_n / (4n)!, E_1, E_2, E_3 = 1/10, 3/10,
   567/130, to 45 digits (left side = 2 zeta(4n) E_{4n}(i), q-series at q = e^(-2 pi)), and by direct
   lattice sums at lower precision. This is Z_{4n}(4n) = 4 L(chi_{4n}, 4n).
E. L(chi_4, s) at the critical points s = 1, 2, 3, 4, to 45 digits:
     varpi^4/(10 pi^3), varpi^4/(12 pi^2), varpi^4/(24 pi), varpi^4/60.
   Computed from f(-1/(4z)) = (-2iz)^5 f(z) for f = sum a_n q^n (sign checked numerically).
   Hence L(psi^2, 3) = (3/2) L(chi_4, 3) = varpi^4 / (16 pi) = 0.9403..., which is not zero.
F. Rankin mean square (floating point, statistical): sum_{n <= x} a_n(eta(4z)^6)^2 / x^3 is within
   1% of varpi^4 / (48 pi^2) at x = 20000 and 60000, as S41 stage 7 and E predict.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import exp, factorial, gcd, isqrt, pi as PI_F

N = 400

def is_prime(n): return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
def chi_m4(n): return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
def gpow(x, y, k):                                      # (x + iy)^k as a pair of integers
    re, im = 1, 0
    for _ in range(k):
        re, im = re * x - im * y, re * y + im * x
    return re, im
def gauss_of_norm(n):
    r = isqrt(n)
    return [(x, y) for x in range(-r, r + 1) for y in range(-r, r + 1) if x * x + y * y == n]
POINTS = {n: gauss_of_norm(n) for n in range(1, N + 1)}

# ---------------------------------------------------------------- A. unit averaging
def harmonic_sum(k):
    out = []
    for n in range(1, N + 1):
        re = im = 0
        for (x, y) in POINTS[n]:
            a, b = gpow(x, y, k)
            re += a; im += b
        out.append((re, im))
    return out
SUMS = {k: harmonic_sum(k) for k in range(1, 13)}
for k in range(1, 13):
    if k % 4:
        assert all(v == (0, 0) for v in SUMS[k]), k
    else:
        assert all(im == 0 and re % 4 == 0 for re, im in SUMS[k]), k
print(f"A. sum over N(alpha) = n of alpha^k vanishes unless 4 | k (k <= 12, n <= {N})")

# ---------------------------------------------------------------- B. the Hecke eigenforms
A_COEF = {k: [0] + [re // 4 for re, _ in SUMS[k]] for k in (4, 8, 12)}
for k, a in A_COEF.items():
    assert a[1] == 1 and a[2] == (-4) ** (k // 4)
    for m in range(1, N + 1):
        for n in range(1, N // m + 1):
            if gcd(m, n) == 1:
                assert a[m * n] == a[m] * a[n], (k, m, n)
    for p in range(3, N + 1):
        if not is_prime(p):
            continue
        if p % 4 == 3:
            assert a[p] == 0
        else:
            x, y = next((x, y) for (x, y) in POINTS[p] if x > 0 and y > 0)
            assert a[p] == 2 * gpow(x, y, k)[0]
        if p * p <= N:
            assert a[p * p] == a[p] ** 2 - chi_m4(p) * p ** k, (k, p)
print(f"B. k = 4, 8, 12: a_n multiplicative with the Hecke relations of weight k + 1 (n <= {N}); "
      f"k = 4: a_1.. = {A_COEF[4][1:11]}")

# ---------------------------------------------------------------- C. psi and its powers
def lam(x, y): return 0 if (x + y) % 2 == 0 else (1 if y % 2 == 0 else -1)
def psi_power_coeff(j):
    out = [0]
    for n in range(1, N + 1):
        re = im = 0
        for (x, y) in POINTS[n]:
            a, b = gpow(x, y, 2 * j)
            s = lam(x, y) ** j
            re += s * a; im += s * b
        assert im == 0 and re % 4 == 0
        out.append(re // 4)
    return out
PSI = {j: psi_power_coeff(j) for j in (1, 2, 3, 4)}
M = N // 4
e = [0] * (M + 1); e[0] = 1
for _ in range(6):
    for n in range(1, M + 1):
        for i in range(M, n - 1, -1):
            e[i] -= e[i - n]
eta6 = [0] * (N + 1)
for n in range(1, N + 1):
    if n % 4 == 1:
        eta6[n] = e[(n - 1) // 4]
assert PSI[1] == eta6
for j, k, c in ((2, 4, 4), (4, 8, -16)):               # L(psi^j) = (1 + c 2^-s) L(chi_k)
    b, a = PSI[j], A_COEF[k]
    for n in range(1, N + 1):
        assert b[n] == a[n] + (c * a[n // 2] if n % 2 == 0 else 0), (j, n)
        assert n % 2 or b[n] == 0
for m in range(1, N + 1):
    for n in range(1, N // m + 1):
        if gcd(m, n) == 1:
            assert PSI[3][m * n] == PSI[3][m] * PSI[3][n]
print("C. (1/4) sum psi = eta(4z)^6;  L(psi^2, s) = (1 + 4*2^-s) L(chi_4, s);  "
      "L(psi^4, s) = (1 - 16*2^-s) L(chi_8, s);  psi^3 multiplicative")

# ---------------------------------------------------------------- high precision constants
getcontext().prec = 60
def agm(a, b):
    for _ in range(14):
        a, b = (a + b) / 2, (a * b).sqrt()
    return a
def compute_pi():
    a, b, t, p = D(1), 1 / D(2).sqrt(), D(1) / 4, D(1)
    for _ in range(9):
        an = (a + b) / 2
        b = (a * b).sqrt(); t -= p * (a - an) ** 2; a = an; p *= 2
    return (a + b) ** 2 / (4 * t)
PI = compute_pi()
VARPI = PI / agm(D(1), D(2).sqrt())
TOL = D(10) ** -45
def bernoulli(m):
    B = [Fraction(0)] * (m + 1); B[0] = Fraction(1)
    for n in range(1, m + 1):
        B[n] = -sum(Fraction(factorial(n + 1) // (factorial(k) * factorial(n + 1 - k))) * B[k]
                    for k in range(n)) / (n + 1)
    return B
BERN = bernoulli(12)
def dfrac(fr): return D(fr.numerator) / D(fr.denominator)

# ---------------------------------------------------------------- D. Hurwitz numbers
HURWITZ = {1: Fraction(1, 10), 2: Fraction(3, 10), 3: Fraction(567, 130)}
assert HURWITZ[2] == Fraction(3, 7) * Fraction(factorial(8), factorial(4) ** 2) * HURWITZ[1] ** 2
assert HURWITZ[3] == Fraction(18, 143) * Fraction(factorial(12), factorial(4) ** 3) * HURWITZ[1] ** 3
q = (-2 * PI).exp()
G = {}
for n, E in HURWITZ.items():
    k = 4 * n
    zeta_k = dfrac(abs(BERN[k])) * (2 * PI) ** k / (2 * factorial(k))
    eis = 1 - dfrac(Fraction(2 * k) / BERN[k]) * sum(
        sum(d ** (k - 1) for d in range(1, m + 1) if m % d == 0) * q ** m for m in range(1, 40))
    G[k] = 2 * zeta_k * eis
    assert abs(G[k] - (2 * VARPI) ** k * dfrac(E) / factorial(k)) < TOL, k
def lattice_sum(k, R):
    tot = 0j
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x or y:
                tot += complex(x, y) ** (-k)
    return tot
assert abs(lattice_sum(4, 300) - float(G[4])) < 1e-4
assert abs(lattice_sum(8, 60) - float(G[8])) < 1e-9 and abs(lattice_sum(12, 60) - float(G[12])) < 1e-9
print(f"D. Hurwitz: sum' alpha^-4, alpha^-8, alpha^-12 = (2 varpi)^(4n) E_n/(4n)!, "
      f"E = 1/10, 3/10, 567/130 (45 digits); sum' alpha^-4 = varpi^4/15 = {str(G[4])[:20]}")

# ---------------------------------------------------------------- E. critical values of L(chi_4, s)
a4 = A_COEF[4]
f = lambda y: sum(a4[n] * exp(-2 * PI_F * n * y) for n in range(1, 80))
assert abs(f(1 / (4 * 0.4)) / ((2 * 0.4) ** 5 * f(0.4)) - 1) < 1e-12        # Fricke sign +1
def gamma_inc(n, x):                                    # Gamma(n, x), n a positive integer
    s, term = D(0), D(1)
    for j in range(n):
        s += term; term = term * x / (j + 1)
    return factorial(n - 1) * (-x).exp() * s
def L_chi4(s):
    tot = D(0)
    for n in range(1, 80):
        if a4[n]:
            x = PI * n
            tot += a4[n] * ((2 * PI * n) ** (-s) * gamma_inc(s, x)
                            + D(2) ** (5 - 2 * s) * (2 * PI * n) ** (s - 5) * gamma_inc(5 - s, x))
    return (2 * PI) ** s / factorial(s - 1) * tot
RATIONAL = {1: Fraction(1, 10), 2: Fraction(1, 12), 3: Fraction(1, 24), 4: Fraction(1, 60)}
VALUES = {s: L_chi4(s) for s in (1, 2, 3, 4)}
for s, r in RATIONAL.items():
    assert abs(VALUES[s] - dfrac(r) * VARPI ** 4 / PI ** (4 - s)) < TOL, s
assert abs(4 * VALUES[4] - G[4]) < TOL                   # Z_4(4) = Hurwitz's sum
L_psi2_3 = D(3) / 2 * VALUES[3]
assert abs(L_psi2_3 - VARPI ** 4 / (16 * PI)) < TOL and L_psi2_3 > D("0.9")
print("E. L(chi_4, s), s = 1..4 = varpi^4/(10 pi^3), varpi^4/(12 pi^2), varpi^4/(24 pi), varpi^4/60 "
      "(45 digits)")
print(f"   L(psi^2, 3) = (3/2) L(chi_4, 3) = varpi^4/(16 pi) = {str(L_psi2_3)[:30]}  (not zero)")
# ---------------------------------------------------------------- F. Rankin's mean square
# S41 stage 7: the residue of sum a_n^2 n^-s at s = 3 (a_n the coefficients of eta(4z)^6) is
# L(psi^2, 3)/pi. With E this is varpi^4/(16 pi^2), so sum_{n <= x} a_n^2 ~ varpi^4/(48 pi^2) x^3.
# Statistical check (floating point): within 1% at x = 20000 and x = 60000.
X = 60000
a_eta = [0] * (X + 1)
rx = isqrt(X)
for x in range(-rx, rx + 1):
    for y in range(-rx, rx + 1):
        n = x * x + y * y
        if 0 < n <= X and (x + y) % 2:
            a_eta[n] += (1 if y % 2 == 0 else -1) * (x * x - y * y)      # Re psi(alpha)
assert all(v % 4 == 0 for v in a_eta)
a_eta = [v // 4 for v in a_eta]
assert a_eta[:N + 1] == eta6
target = float(VARPI ** 4 / (48 * PI ** 2))
S, ratios = 0, {}
for n in range(1, X + 1):
    S += a_eta[n] ** 2
    if n in (20000, 60000):
        ratios[n] = S / n ** 3 / target
assert all(abs(v - 1) < 0.01 for v in ratios.values()), ratios
print(f"F. Rankin: sum_(n <= x) a_n(eta(4z)^6)^2 / x^3 against varpi^4/(48 pi^2) = {target:.6f}: "
      f"ratio {ratios[20000]:.4f} at x = 20000, {ratios[60000]:.4f} at x = 60000")
print("all stage 3(a) assertions passed")
