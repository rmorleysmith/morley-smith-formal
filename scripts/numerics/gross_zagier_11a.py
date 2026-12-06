r"""Gross-Zagier on the four Heegner points of 11a1, numerically (S48 stage 8(a), 26 Nov 2026). Needs mpmath.

E = 11a1, f = eta(z)^2 eta(11z)^2 = sum a_n q^n. For D = -7, -8, -19, -43 (class number 1, 11 split) stage 1 found
the Heegner point P_D in E(Q(sqrt D)) and the rational point R_D on the twist
    W_D : V^2 = U^3 - 4D U^2 - 160 D^2 U - 1264 D^3,
the image of Q_D = P_D - conj(P_D):  R_D = (36, 484), (-28, 968), (1065/4, 33517/8), (769209/16, 675794317/64).

Objects computed here (35 digits):
- (f, f) = int_{Gamma_0(11)\H} |f|^2 dx dy = covolume(Lambda)/(4 pi^2), Lambda = Z Omega + Z omega2 the lattice of
  2 pi i int f (Lean: peterssonInnerCosets_eta11Form, the Riemann bilinear relation; the map X_0(11) -> E has
  degree 1).
- L(f, 1) = 2 sum a_n/n exp(-2 pi n/sqrt 11) = Omega/5.
- L'(f_D, 1) = 2 sum a_n chi_D(n)/n E_1(2 pi n/(|D| sqrt 11)), f_D the twist by chi_D (level 11 D^2, root number -1).
- hhat(R_D): the canonical height, hhat(R) = lim h(x(2^n R))/4^n with h(a/b) = log max(|a|, |b|). Computed as
      hhat(R) = h(x(R)) + sum_k 4^-(k+1) (mu_oo(x(2^k R)) - log g_k),
  mu_oo(x) = log max(|phi(x)|, |psi(x)|) - 4 log max(|x|, 1) from the duplication formula x(2R) = phi(x)/psi(x), in
  real arithmetic, and g_k the cancellation in that formula, a product of powers of the primes dividing 2 Delta,
  found by iterating modulo high powers of those primes.

Asserts:
A. Each R_D lies on W_D (exact).
B. The height: for each D, hhat agrees with h(x(2^n R))/4^n computed exactly, n = 6, within 4^-6 * 12; and
   hhat(2R) = 4 hhat(R) to 1e-28 (2R computed exactly).
C. **L(f, 1) L'(f_D, 1) sqrt|D| = 8 pi^2 (f, f) * hhat(R_D) / 2** for the four D, to 1e-25 relative.
   Since hhat(P_D) = hhat(Q_D)/4 = hhat(R_D)/4 (absolute heights), this is
       L'(E/K, 1) = (8 pi^2 (f, f) / sqrt|D|) * 2 hhat(P_D),      K = Q(sqrt D), L(E/K, s) = L(f, s) L(f_D, s),
   the Gross-Zagier formula with u = 1, h = 1 and the height over K equal to twice the absolute height
   ([memory] for the theorem and its normalisation; the script asserts the numbers).
D. The same statement, rearranged with 4 pi^2 (f, f) = Omega Im(omega2) and L(f, 1) = Omega/5:
   **L'(f_D, 1) = (5/2) Omega_D hhat(R_D)**, Omega_D = 2 Im(omega2)/sqrt|D| (to 1e-25). The 5 is Omega/L(f, 1), the
   order of the torsion point.
"""
from fractions import Fraction as Fr
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, e1, nstr

mp.dps = 45
N = 2700
P = [0] * (N + 1); P[0] = 1
for m in range(1, N + 1):
    for step in (m, 11 * m):
        if step > N:
            continue
        for _ in range(2):
            for i in range(N, step - 1, -1):
                P[i] -= P[i - step]
a = [0] + P[:N]
assert a[1:8] == [1, -2, -1, 2, 1, 2, -2]

# --- periods and (f, f)
def phi(tau, terms=260):
    q = exp(2j * pi * tau); s = mpc(0); qn = mpc(1)
    for n in range(1, terms + 1):
        qn *= q; s += a[n] * qn / n
    return s
L1 = 2 * sum(a[n] / mpf(n) * exp(-2 * pi * n / sqrt(11)) for n in range(1, 200))
Om = 5 * L1
g = (3, 1, 11, 4)
w2 = phi(mpc(g[0], 1) / g[2]) - phi(mpc(-g[3], 1) / g[2])
assert abs(w2.real - Om / 2) < mpf(10) ** -35 and w2.imag > 0
ff = Om * w2.imag / (4 * pi ** 2)
print("L(f, 1) = %s, Omega = %s, Im omega2 = %s, (f, f) = %s" % (nstr(L1, 25), nstr(Om, 25), nstr(w2.imag, 25), nstr(ff, 25)))

# --- the Kronecker symbol chi_D for a fundamental discriminant D < 0
def chi(D, n):
    if gcd(D, n) != 1:
        return 0
    s = 1
    m = n
    while m % 2 == 0:
        m //= 2
        s *= 1 if D % 8 == 1 else -1                  # D odd here (D = 1 mod 4); D = 1 or 5 mod 8
    # Jacobi symbol (D / m), m odd positive
    aa, bb, t = D % m, m, 1
    while aa:
        while aa % 2 == 0:
            aa //= 2
            if bb % 8 in (3, 5):
                t = -t
        aa, bb = bb, aa
        if aa % 4 == 3 and bb % 4 == 3:
            t = -t
        aa %= bb
    return s * t if bb == 1 else 0

def Lprime_twist(D):
    c = 2 * pi / (abs(D) * sqrt(11))
    s = mpf(0)
    for n in range(1, N + 1):
        x = chi(D, n) * a[n]
        if x:
            s += mpf(x) / n * e1(c * n)
    assert e1(c * N) < mpf(10) ** -40                  # the tail
    return 2 * s

# --- canonical heights on y^2 = x^3 + a2 x^2 + a4 x + a6
def dup_polys(a2, a4, a6):
    b2, b4, b6 = 4 * a2, 2 * a4, 4 * a6
    b8 = 4 * a2 * a6 - a4 * a4
    Phi = lambda A, Dn: A ** 4 - b4 * A * A * Dn * Dn - 2 * b6 * A * Dn ** 3 - b8 * Dn ** 4
    Psi = lambda A, Dn: 4 * A ** 3 * Dn + b2 * A * A * Dn * Dn + 2 * b4 * A * Dn ** 3 + b6 * Dn ** 4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return Phi, Psi, disc

def prime_factors(n):
    n = abs(n); out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out

def hhat(coefs, x, K=75):
    Phi, Psi, disc = dup_polys(*coefs)
    A0, D0 = x.numerator, x.denominator
    h0 = log(mpf(max(abs(A0), abs(D0))))
    # archimedean part: iterate the point (A : D) in real arithmetic, normalised to max = 1
    arch = []
    A, Dn = mpf(A0), mpf(D0)
    for k in range(K):
        mx = max(abs(A), abs(Dn)); A, Dn = A / mx, Dn / mx
        f1, f2 = Phi(A, Dn), Psi(A, Dn)
        arch.append(log(max(abs(f1), abs(f2))))
        A, Dn = f1, f2
    # non-archimedean part: valuations of gcd(Phi, Psi) at the primes dividing 2 disc
    nonarch = [mpf(0)] * K
    for p in sorted(set(prime_factors(2 * disc))):
        M = 6 * K + 40
        mod = p ** M
        A, Dn = A0 % mod, D0 % mod
        for k in range(K):
            f1, f2 = Phi(A, Dn) % mod, Psi(A, Dn) % mod
            v = 0
            while f1 % p == 0 and f2 % p == 0:
                assert mod > p ** 8, "precision exhausted"
                f1 //= p; f2 //= p; mod //= p; v += 1
            nonarch[k] += v * log(mpf(p))
            A, Dn = f1 % mod, f2 % mod
    return h0 + sum((arch[k] - nonarch[k]) / mpf(4) ** (k + 1) for k in range(K))

def double_exact(coefs, x):
    Phi, Psi, _ = dup_polys(*coefs)
    return Fr(Phi(x.numerator, x.denominator), Psi(x.numerator, x.denominator))

POINTS = {-7: (Fr(36), Fr(484)), -8: (Fr(-28), Fr(968)),
          -19: (Fr(1065, 4), Fr(33517, 8)), -43: (Fr(769209, 16), Fr(675794317, 64))}
rho = {}
for D, (U, V) in POINTS.items():
    coefs = (-4 * D, -160 * D * D, -1264 * D ** 3)
    assert V * V == U ** 3 + coefs[0] * U * U + coefs[1] * U + coefs[2]                 # A
    hh = hhat(coefs, U)
    x = U
    for _ in range(6):
        x = double_exact(coefs, x)
    naive = log(mpf(max(abs(x.numerator), abs(x.denominator)))) / mpf(4) ** 6
    assert abs(naive - hh) < 12 / mpf(4) ** 6, (D, naive, hh)                           # B
    h2 = hhat(coefs, double_exact(coefs, U))
    assert abs(h2 - 4 * hh) < mpf(10) ** -28, (D, h2, 4 * hh)
    Lp = Lprime_twist(D)
    lhs = L1 * Lp * sqrt(-D)
    rho[D] = lhs / (8 * pi ** 2 * ff * hh)
    omD = 2 * w2.imag / sqrt(-D)
    print("D = %d: hhat(R_D) = %s, L'(f_D, 1) = %s, ratio = %s, L'/(Omega_D hhat) = %s"
          % (D, nstr(hh, 25), nstr(Lp, 25), nstr(rho[D], 28), nstr(Lp / (omD * hh), 20)))
bsd = {}
for D, (U, V) in POINTS.items():
    coefs = (-4 * D, -160 * D * D, -1264 * D ** 3)
    bsd[D] = Lprime_twist(D) / (2 * w2.imag / sqrt(-D) * hhat(coefs, U))
for D in POINTS:
    assert abs(rho[D] - mpf(1) / 2) < mpf(10) ** -25, (D, rho[D])                       # C
    assert abs(bsd[D] - mpf(5) / 2) < mpf(10) ** -25, (D, bsd[D])                       # D
print("C. L(f, 1) L'(f_D, 1) sqrt|D| = 8 pi^2 (f, f) hhat(R_D) / 2 for D = -7, -8, -19, -43 (to 1e-25)")
print("D. L'(f_D, 1) = (5/2) Omega_D hhat(R_D), Omega_D = 2 Im(omega2)/sqrt|D| (to 1e-25)")
print("\nall assertions passed")
