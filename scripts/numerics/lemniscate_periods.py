"""S42 stage 4: periods. Critical values of the Hecke L-functions of Q(i) and the Kronecker limit.

varpi = pi / AGM(1, sqrt 2) = Gamma(1/4)^2 / (2 sqrt(2 pi)) = 2.62205755... (the lemniscate constant;
the real period of the elliptic curve C/Z[i] up to a factor 2).

Forms. For j >= 1 the Hecke characters of Q(i) of infinity type z^(2j):
  psi^j(alpha) = lambda(alpha) alpha^(2j) for j odd (lambda = +1, -1, 0 on (odd, even), (even, odd),
    same parity): a newform of weight k = 2j + 1, level 16, character chi_-4; psi = eta(4z)^6.
  chi_4j((alpha)) = alpha^(4j): a newform of weight k = 4j + 1, level 4, character chi_-4.
  psi^(2j) = chi_4j without the Euler factor at 1 + i: L(psi^(2j), s) = (1 - (-4)^j 2^-s) L(chi_4j, s).
Coefficients a_n = (1/4) sum_{N alpha = n} (character)(alpha), exact integers.

Asserts (Decimal, 80 digits; tolerance 1e-60 unless stated):
A. Constants: pi (Gauss-Legendre); varpi (AGM); Gamma(1/4) (Stirling, independent of the AGM) with
   Gamma(1/4)^2 = 2 varpi sqrt(2 pi); Euler's gamma (Euler-Maclaurin).
B. Root numbers: f(i/(N y)) = eps (sqrt(N) y)^k f(i y) with eps = +1 for all six forms (y = 0.37, 0.61).
C. Critical values. With Lambda(s) = (sqrt N / 2 pi)^s Gamma(s) L(s) = Lambda(k - s), for every
   critical integer 1 <= m <= k - 1:
     L(f, m) = r_m varpi^(k-1) / pi^(k-1-m),   r_m rational (the table RATIONALS),
   for psi, psi^3, psi^5, chi_4, chi_8, chi_12 (42 values). In particular L(eta(4z)^6, 1) = varpi^2/(4 pi),
   L(eta(4z)^6, 2) = varpi^2/8.
   Exact checks on the rationals: (sqrt N / 2)^m (m - 1)! r_m is symmetric under m -> k - m (the
   functional equation with gamma factor Gamma_C(s)); at the edge m = 4j, r = 2^(4j) E_j / (4 (4j)!)
   with Hurwitz's E_1, E_2, E_3 = 1/10, 3/10, 567/130.
   Then L(psi^2, m), L(psi^4, m), L(psi^6, m) as rational multiples through the Euler factor.
D. Chowla-Selberg and Kronecker at z = i.
   eta(i) = e^(-pi/12) prod (1 - e^(-2 pi n)) equals Gamma(1/4) / (2 pi^(3/4)); equivalently
   eta(i)^4 = varpi^2 / (2 pi^2); so the completed values Lambda(eta(4z)^6, 1) = Lambda(eta(4z)^6, 2)
   = (2/pi) L(eta(4z)^6, 1) are both eta(i)^4 = 0.3483009824... Delta(i) = eta(i)^24 = varpi^12 / (64 pi^12), E_4(i) = 3 varpi^4 / pi^4,
   E_4(i)^3 = 1728 Delta(i) (j(i) = 1728).
   E*(z, s) = pi^-s Gamma(s) sum'_{(m,n)} y^s / |m z + n|^(2s). At z = i, from the theta integral
   E*(i, s) = 1/(s-1) - 1/s + int_1^oo (theta(t) - 1)(t^(s-1) + t^-s) dt, theta(t) = sum_{Z[i]} e^(-pi t|a|^2),
   the constant term at s = 1 is C = int_1^oo (theta(t) - 1)(1 + 1/t) dt - 1 (exponential integrals,
   two methods). Kronecker's first limit formula: C = gamma - log(4 pi) - log(y |eta(z)|^4) at
   z = i; with Chowla-Selberg, C = gamma - log(2 varpi^2 / pi) = -0.8991...
"""
from decimal import Decimal as D, getcontext, localcontext
from fractions import Fraction
from math import factorial, isqrt

getcontext().prec = 80
TOL = D(10) ** -60

# ---------------------------------------------------------------- A. constants
def agm(a, b):
    for _ in range(16):
        a, b = (a + b) / 2, (a * b).sqrt()
    return a
def compute_pi():
    a, b, t, p = D(1), 1 / D(2).sqrt(), D(1) / 4, D(1)
    for _ in range(10):
        an = (a + b) / 2
        b = (a * b).sqrt(); t -= p * (a - an) ** 2; a = an; p *= 2
    return (a + b) ** 2 / (4 * t)
def bernoulli(m):
    B = [Fraction(0)] * (m + 1); B[0] = Fraction(1)
    for n in range(1, m + 1):
        B[n] = -sum(Fraction(factorial(n + 1) // (factorial(k) * factorial(n + 1 - k))) * B[k]
                    for k in range(n)) / (n + 1)
    return B
def dfrac(fr): return D(fr.numerator) / D(fr.denominator)
PI = compute_pi()
VARPI = PI / agm(D(1), D(2).sqrt())
BERN = bernoulli(80)
assert str(PI).startswith("3.14159265358979323846264338327950288419716939937510")
assert str(VARPI).startswith("2.62205755429211981046483958989111941368275495143162")

def log_gamma(z):                                       # Stirling after shifting z up by 60
    shift = D(1)
    for k in range(60):
        shift *= z + k
    w = z + 60
    s = (w - D(1) / 2) * w.ln() - w + (2 * PI).ln() / 2
    for k in range(1, 40):
        s += dfrac(BERN[2 * k]) / (2 * k * (2 * k - 1) * w ** (2 * k - 1))
    return s - shift.ln()
GAMMA14 = log_gamma(D(1) / 4).exp()
assert abs(GAMMA14 ** 2 - 2 * VARPI * (2 * PI).sqrt()) < TOL
assert abs(log_gamma(D(1) / 2).exp() - PI.sqrt()) < TOL          # Gamma(1/2) = sqrt(pi)

def euler_gamma():
    n = 60
    s = sum(D(1) / k for k in range(1, n + 1)) - D(n).ln() - D(1) / (2 * n)
    for k in range(1, 35):
        s += dfrac(BERN[2 * k]) / (2 * k * D(n) ** (2 * k))
    return s
GAMMA = euler_gamma()
assert str(GAMMA).startswith("0.57721566490153286060651209008240243104215933593992")
print(f"A. varpi = {str(VARPI)[:32]};  Gamma(1/4) = {str(GAMMA14)[:32]} (Stirling) and "
      "Gamma(1/4)^2 = 2 varpi sqrt(2 pi)")

# ---------------------------------------------------------------- the forms
NMAX = 260
def gpow(x, y, k):
    re, im = 1, 0
    for _ in range(k):
        re, im = re * x - im * y, re * y + im * x
    return re, im
def lam(x, y): return 0 if (x + y) % 2 == 0 else (1 if y % 2 == 0 else -1)
def coefficients(kind, j):
    A, B = [0] * (NMAX + 1), [0] * (NMAX + 1)
    r = isqrt(NMAX)
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            n = x * x + y * y
            if 0 < n <= NMAX:
                c = lam(x, y) if kind == "psi" else 1
                re, im = gpow(x, y, 2 * j if kind == "psi" else 4 * j)
                A[n] += c * re; B[n] += c * im
    assert all(v % 4 == 0 for v in A) and not any(B)    # integral and real
    return [v // 4 for v in A]
FORMS = {   # name: (coefficients, level N, weight k)
    "psi":    (coefficients("psi", 1), 16, 3),
    "psi^3":  (coefficients("psi", 3), 16, 7),
    "psi^5":  (coefficients("psi", 5), 16, 11),
    "chi_4":  (coefficients("chi", 1), 4, 5),
    "chi_8":  (coefficients("chi", 2), 4, 9),
    "chi_12": (coefficients("chi", 3), 4, 13),
}
assert FORMS["psi"][0][1:14] == [1, 0, 0, 0, -6, 0, 0, 0, 9, 0, 0, 0, 10]      # eta(4z)^6
assert FORMS["chi_4"][0][1:6] == [1, -4, 0, 16, -14]

# ---------------------------------------------------------------- B. root numbers
def f_at(a, y): return sum(a[n] * (-2 * PI * n * y).exp() for n in range(1, NMAX + 1) if a[n])
for name, (a, N, k) in FORMS.items():
    for y in (D("0.37"), D("0.61")):
        eps = f_at(a, 1 / (N * y)) / ((D(N).sqrt() * y) ** k * f_at(a, y))
        assert abs(eps - 1) < D(10) ** -40, (name, eps)
print("B. root number +1 for psi, psi^3, psi^5 (level 16) and chi_4, chi_8, chi_12 (level 4)")

# ---------------------------------------------------------------- C. critical values
def gamma_inc(n, x):                                    # Gamma(n, x), n a positive integer
    s, term = D(0), D(1)
    for j in range(n):
        s += term; term = term * x / (j + 1)
    return factorial(n - 1) * (-x).exp() * s
def L_value(a, N, k, m):                                # from Lambda(m) = Lambda(k - m), root number 1
    rN, tot = D(N).sqrt(), D(0)
    for n in range(1, NMAX + 1):
        if a[n]:
            x = 2 * PI * n / rN
            tot += a[n] * ((rN / (2 * PI * n)) ** m * gamma_inc(m, x)
                           + (rN / (2 * PI * n)) ** (k - m) * gamma_inc(k - m, x))
    return tot * (2 * PI / rN) ** m / factorial(m - 1)
F = Fraction
RATIONALS = {
    "psi":    [F(1, 4), F(1, 8)],
    "psi^3":  [F(12), F(2), F(1, 4), F(1, 24), F(1, 96), F(1, 320)],
    "psi^5":  [F(12096), F(1056), F(52), F(2), F(1, 12), F(1, 120), F(1, 480), F(13, 20160),
               F(11, 53760), F(1, 15360)],
    "chi_4":  [F(1, 10), F(1, 12), F(1, 24), F(1, 60)],
    "chi_8":  [F(12, 5), F(8, 7), F(1, 3), F(1, 12), F(1, 48), F(1, 180), F(1, 630), F(1, 2100)],
    "chi_12": [F(24192, 65), F(1152, 11), F(16), F(16, 9), F(1, 6), F(1, 60), F(1, 360),
               F(1, 1260), F(1, 3780), F(1, 11340), F(1, 34650), F(1, 107250)],
}
VALUES = {}
for name, (a, N, k) in FORMS.items():
    rs = RATIONALS[name]
    assert len(rs) == k - 1
    for m in range(1, k):
        v = L_value(a, N, k, m)
        VALUES[name, m] = v
        assert abs(v - dfrac(rs[m - 1]) * VARPI ** (k - 1) / PI ** (k - 1 - m)) < TOL, (name, m)
    # the functional equation with gamma factor Gamma_C(s), on the rationals (exact)
    half = {16: 2, 4: 1}[N]                             # sqrt(N) / 2
    sym = [F(half) ** m * factorial(m - 1) * rs[m - 1] for m in range(1, k)]
    assert sym == sym[::-1], name
# Hurwitz at the edge: L(chi_4j, 4j) = 2^(4j) E_j / (4 (4j)!) varpi^(4j)
for j, E in ((1, F(1, 10)), (2, F(3, 10)), (3, F(567, 130))):
    assert RATIONALS[f"chi_{4 * j}"][4 * j - 1] == F(2 ** (4 * j)) * E / (4 * factorial(4 * j))
assert abs(VALUES["psi", 1] - VARPI ** 2 / (4 * PI)) < TOL and abs(VALUES["psi", 2] - VARPI ** 2 / 8) < TOL
# the even powers of psi through the Euler factor at 1 + i
EVEN = {}
for j in (1, 2, 3):
    for m in range(1, 4 * j + 1):
        EVEN[2 * j, m] = (1 - F((-4) ** j, 2 ** m)) * RATIONALS[f"chi_{4 * j}"][m - 1]
assert EVEN[2, 3] == F(1, 16) and EVEN[2, 1] == F(3, 10) and EVEN[4, 4] == 0   # L(psi^4, 4) = 0
print("C. 42 critical values L(f, m) = r varpi^(k-1) / pi^(k-1-m), r rational, to 60 digits:")
for name in FORMS:
    print(f"   {name:7s} " + ", ".join(str(r) for r in RATIONALS[name]))
print("   L(eta(4z)^6, 1) = varpi^2/(4 pi), L(eta(4z)^6, 2) = varpi^2/8; symmetric under m -> k - m; "
      "edges are Hurwitz's numbers")
print("   psi^2: " + ", ".join(str(EVEN[2, m]) for m in range(1, 5))
      + ";  psi^4: " + ", ".join(str(EVEN[4, m]) for m in range(1, 9)))

# ---------------------------------------------------------------- D. Chowla-Selberg and Kronecker
Q = (-2 * PI).exp()
ETA_I = (-PI / 12).exp()
qn = Q
for n in range(1, 60):
    ETA_I *= 1 - qn; qn *= Q
assert abs(ETA_I - GAMMA14 / (2 * PI ** (D(3) / 4))) < TOL          # Chowla-Selberg for Q(i)
assert abs(ETA_I ** 4 - VARPI ** 2 / (2 * PI ** 2)) < TOL
# the completed critical values of eta(4z)^6, Lambda(m) = (2/pi)^m Gamma(m) L(m), are both eta(i)^4
LAMBDA_PSI = [(2 / PI) ** m * factorial(m - 1) * VALUES["psi", m] for m in (1, 2)]
assert all(abs(v - ETA_I ** 4) < TOL for v in LAMBDA_PSI)
DELTA_I = ETA_I ** 24
assert abs(DELTA_I - VARPI ** 12 / (64 * PI ** 12)) < TOL * DELTA_I
def sigma3(n): return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)
E4_I = 1 + 240 * sum(sigma3(n) * Q ** n for n in range(1, 40))
assert abs(E4_I - 3 * VARPI ** 4 / PI ** 4) < TOL
assert abs(E4_I ** 3 / DELTA_I - 1728) < D(10) ** -50                  # j(i) = 1728

def e1_cf(x, terms=3000):                               # E_1(x) by its continued fraction
    t = x + 2 * terms + 1
    for k in range(terms, 0, -1):
        t = x + 2 * k - 1 - D(k * k) / t
    return (-x).exp() / t
def e1_series(x):                                       # E_1(x) = -gamma - ln x - sum (-x)^k/(k k!)
    with localcontext() as ctx:
        ctx.prec = 200
        s, term, k = D(0), D(1), 1
        while True:
            term = term * (-x) / k
            s += term / k
            if abs(term) < D(10) ** -120 and k > x:
                break
            k += 1
        return -GAMMA - x.ln() - s
for x in (PI, 2 * PI, 5 * PI):
    assert abs(e1_cf(x) - e1_series(x)) < TOL
def r2(n): return sum(1 for a in range(-isqrt(n), isqrt(n) + 1)
                      for b in range(-isqrt(n), isqrt(n) + 1) if a * a + b * b == n)
I1 = sum(r2(n) * ((-PI * n).exp() / (PI * n) + e1_cf(PI * n)) for n in range(1, 50) if r2(n))
C = I1 - 1                                              # constant term of E*(i, s) at s = 1
assert abs(C - (GAMMA - (4 * PI).ln() - 4 * ETA_I.ln())) < TOL      # Kronecker's limit formula
assert abs(C - (GAMMA - (2 * VARPI ** 2 / PI).ln())) < TOL
print(f"D. eta(i) = {str(ETA_I)[:22]} = Gamma(1/4)/(2 pi^(3/4)), eta(i)^4 = varpi^2/(2 pi^2) = "
      f"Lambda(eta(4z)^6, 1) = Lambda(eta(4z)^6, 2) = {str(ETA_I ** 4)[:14]}; E_4(i)^3 = 1728 Delta(i)")
print(f"   E*(i, s) = 1/(s - 1) + C + O(s - 1), C = gamma - log(4 pi |eta(i)|^4) = "
      f"gamma - log(2 varpi^2/pi) = {str(C)[:22]}")
print("all stage 4 assertions passed")
