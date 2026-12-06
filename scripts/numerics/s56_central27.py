#!/usr/bin/env python3
"""S56, step D: the central value L(f, 1) = Omega/9 for f = eta(3z)^2 eta(9z)^2 (27a3).

Checks, to 30 digits (mpmath; the three quadratures with endpoint singularities to 15), every intermediate identity of docs/batches/S56-central-value-27.md:
 (L)   L(f,1) = 2 sum c(n)/n exp(-2 pi n/sqrt 27)            (Fricke fold, root number +1)
 (OM)  Omega = sqrt3 Gamma(1/3)^3/(2 pi),  L = Omega/9
 (LAT) c(N) = sum of alpha over alpha = 1 mod 3 of norm N in Z[omega]   (rung 1 = 2c)
 (KR)  L = (1/3) (zeta(1/3; Z[omega]) - 2 pi/(3 sqrt3))
         = pi/(3 sqrt3) + (4 pi/3) sum_{n>=1} q^n sin(2 pi n/3)/(1-q^n),  q = -exp(-pi sqrt3)
 (E2)  E_2(rho) = 2 sqrt3/pi   (the corrected G_2 of the hexagonal lattice vanishes)
 (DIV) wp(1/3)^3 = g3, wp'(1/3)^2 = 3 g3 for Z[omega];  L = -wp(1/3)^2/(3 wp'(1/3)) = g3^(1/6)/(3 sqrt3)
 (G3)  Omega^6 = 27 g3(Z[omega]):  the period lattice of y^2 = 4x^3 + 1 is (Omega/sqrt(-3)) Z[omega]
 (FER) L = (1/3) int_0^1 (1-X^3)^(-2/3) dX = B(1/3,1/3)/9
 (PAR) X = b/a, Y = c/a (cubic theta functions at q):  X^3 + Y^3 = 1,
       q dX/dq = -(1/3) b c X... precisely  q dX/dq = -Y^2 * eta(z)^2 eta(3z)^2
 (TH)  L = L(1, chi_-3) * Theta_hex(rho) = pi/(3 sqrt3) * a(q), and Theta_hex(rho) = Gamma(1/3)^3/(2 pi^2)
 (BOM) B(1/3,1/3) = Omega
 (I32) the twin at i: L(eta(4z)^2 eta(8z)^2, 1) = B(1/4,1/2)/8 = varpi/4 (lemniscate)
"""
from mpmath import mp, mpf, pi, sqrt, gamma, exp, sin, cos, quad, beta, inf, cot, mpc, fabs
def fsum_(f, rng, terms=400):
    return sum(f(n) for n in range(1, terms + 1))
mp.dps = 40
TOL = mpf(10) ** (-30)
def close(a, b, name, tol=TOL):
    assert fabs(a - b) < tol * max(1, fabs(a)), (name, a, b)
    print(f"({name}) ok  {mp.nstr(a, 30)}")

NT = 400
def eta_prod_coeffs(parts, shift, nt=NT):
    # coefficients of q^shift * prod over (d, r) of prod_n (1 - q^{dn})^r
    c = [0] * nt; c[0] = 1
    for d, r in parts:
        for _ in range(abs(r)):
            if r > 0:
                for n in range(d, nt, d):
                    for i in range(nt - 1, n - 1, -1): c[i] -= c[i - n]
            else:
                for n in range(d, nt, d):
                    for i in range(n, nt): c[i] += c[i - n]
    return [0] * shift + c[: nt - shift]
c27 = eta_prod_coeffs([(3, 2), (9, 2)], 1)

# (LAT)
lat = [0] * 200
R = 30
for a in range(-R, R + 1):
    for b in range(-R, R + 1):
        if (a - 1) % 3 == 0 and b % 3 == 0:          # alpha = a + b*omega = 1 mod 3
            N = a * a - a * b + b * b
            if N < 200: lat[N] += 2 * a - b           # alpha + conj(alpha)
assert all(lat[N] == 2 * c27[N] for N in range(200)); print("(LAT) ok  rung 1 = 2c, N < 200")

# (L), (OM)
L = 2 * sum(mpf(c27[n]) / n * exp(-2 * pi * n / sqrt(27)) for n in range(1, NT))
Om = sqrt(3) * gamma(mpf(1) / 3) ** 3 / (2 * pi)
close(L, Om / 9, "L=Om/9")
close(Om, 2 * quad(lambda x: 1 / sqrt(4 * x ** 3 + 1), [-mpf(2) ** (-mpf(2) / 3), 0, 1, inf]), "OM (quadrature, 15 digits)", mpf(10) ** (-15))

# (KR), (E2)
q = -exp(-pi * sqrt(3))
E2 = 1 - 24 * fsum_(lambda n: n * q ** n / (1 - q ** n), None)
close(E2, 2 * sqrt(3) / pi, "E2(rho)")
G2 = pi ** 2 / 3 * E2
def zeta_w(z):   # Weierstrass zeta of Z + Z rho
    return G2 * z + pi * cot(pi * z) + 4 * pi * fsum_(lambda n: q ** n * sin(2 * pi * n * z) / (1 - q ** n), None)
z0 = mpf(1) / 3
close((zeta_w(z0) - 2 * pi / (3 * sqrt(3))) / 3, L, "KR")
close(pi / (3 * sqrt(3)) + 4 * pi / 3 * fsum_(lambda n: q ** n * sin(2 * pi * n / 3) / (1 - q ** n), None), L, "KR-rows")

# (DIV), (G3)
E6 = 1 - 504 * fsum_(lambda n: n ** 5 * q ** n / (1 - q ** n), None)
from mpmath import zeta as rz
g3 = 140 * 2 * rz(6) * E6
E4 = 1 + 240 * fsum_(lambda n: n ** 3 * q ** n / (1 - q ** n), None)
assert fabs(E4) < TOL; print("(E4(rho)=0) ok")
def wp(z):   # -zeta'
    h = mpf(10) ** (-12)
    return -(pi ** 2) * 0 + (-G2 + pi ** 2 / sin(pi * z) ** 2 - 8 * pi ** 2 * fsum_(lambda n: n * q ** n * cos(2 * pi * n * z) / (1 - q ** n), None))
def wpp(z):
    return -2 * pi ** 3 * cos(pi * z) / sin(pi * z) ** 3 + 16 * pi ** 3 * fsum_(lambda n: n * n * q ** n * sin(2 * pi * n * z) / (1 - q ** n), None)
X0, Y0 = wp(z0), wpp(z0)
close(Y0 ** 2, 4 * X0 ** 3 - g3, "wp'^2=4wp^3-g3")
close(X0 ** 3, g3, "wp(1/3)^3=g3")
close(Y0 ** 2, 3 * g3, "wp'(1/3)^2=3g3")
assert Y0 < 0
close(-X0 ** 2 / (3 * Y0), L, "L=-wp^2/(3wp')")
close(g3 ** (mpf(1) / 6) / (3 * sqrt(3)), L, "L=g3^(1/6)/(3sqrt3)")
close(Om ** 6, 27 * g3, "Om^6=27g3")

# (FER)
close(quad(lambda X: (1 - X ** 3) ** (-mpf(2) / 3), [0, 1]) / 3, L, "FER (quadrature, 15 digits)", mpf(10) ** (-15))
close(beta(mpf(1) / 3, mpf(1) / 3) / 9, L, "B(1/3,1/3)/9")

# (PAR): series in x; a = thetaHex, b = P^3/P3, c = 3 x^(1/3) P3^3/P; check on values at x = exp(-2 pi t)
def P(x): return mp.qp(x)
def a_(x): return 1 + 6 * fsum_(lambda n: x ** n / (1 + x ** n + x ** (2 * n)), None)
def b_(x): return P(x) ** 3 / P(x ** 3)
def c_(x): return 3 * x ** (mpf(1) / 3) * P(x ** 3) ** 3 / P(x)
for t in [mpf("0.3"), mpf("0.11"), mpf(1)]:
    x = exp(-2 * pi * t)
    A, B, C = a_(x), b_(x), c_(x)
    close(A ** 3, B ** 3 + C ** 3, f"cubic t={t}")
    h = mpf(10) ** (-15)
    dX = (b_(x * (1 + h)) / a_(x * (1 + h)) - b_(x * (1 - h)) / a_(x * (1 - h))) / (2 * h)   # x d/dx (b/a)
    eta2 = x ** (mpf(1) / 3) * P(x) ** 2 * P(x ** 3) ** 2            # eta(z)^2 eta(3z)^2
    assert fabs(dX + (C / A) ** 2 * eta2) < mpf(10) ** (-20), (t, dX, -(C / A) ** 2 * eta2)
print("(PAR) ok  x d/dx (b/a) = -(c/a)^2 eta(z)^2 eta(3z)^2 at three points")
# endpoints and the Fricke point: b/a -> 1 at x -> 0, b = c at x = exp(-2 pi/sqrt 3)
xF = exp(-2 * pi / sqrt(3)); close(b_(xF), c_(xF), "b=c at the Fricke point")
close(2 * quad(lambda X: (1 - X ** 3) ** (-mpf(2) / 3), [mpf(2) ** (-mpf(1) / 3), 1]) / 3, L, "FER-fold (quadrature, 15 digits)", mpf(10) ** (-15))

# (TH), (BOM)
aq = 1 + 6 * fsum_(lambda n: q ** n / (1 + q ** n + q ** (2 * n)), None)
close(pi / (3 * sqrt(3)) * aq, L, "TH: L=L(1,chi)*Theta_hex(rho)")
close(aq, gamma(mpf(1) / 3) ** 3 / (2 * pi ** 2), "Theta_hex(rho)=Gamma(1/3)^3/(2pi^2)")
close(beta(mpf(1) / 3, mpf(1) / 3), Om, "BOM: B(1/3,1/3)=Omega")

# (I32) the twin at i
c32 = eta_prod_coeffs([(4, 2), (8, 2)], 1)
L32 = 2 * sum(mpf(c32[n]) / n * exp(-2 * pi * n / sqrt(32)) for n in range(1, NT))
close(L32, beta(mpf(1) / 4, mpf(1) / 2) / 8, "I32: L=B(1/4,1/2)/8")
print("s56_central27: all checks pass")
