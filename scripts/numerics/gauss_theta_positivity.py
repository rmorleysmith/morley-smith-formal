"""S42 stage 3(c): L(psi^2, 3) != 0 from the positivity of a theta series.

theta_4(t) = sum_{alpha in Z[i]} alpha^4 e^(-pi t |alpha|^2) = sum_n A(n) e^(-pi n t),
N_4(t)     = sum_{alpha in Z[i]} |alpha|^4 e^(-pi t |alpha|^2),
Lambda_4(s) = int_0^oo t^(s-1) theta_4(t) dt = pi^-s Gamma(s) * 4 L(chi_4, s)   (Re s > 3 for the
series; the integral converges for every s).

The Lean file tau-track/TauTrack/HeckeCharacters/GaussNonvanishingReal.lean proves Re theta_4(t) > 0 for all t > 0,
hence Lambda_4(sigma) > 0 for real sigma, hence L(psi^2, 3) != 0. This script checks every step
numerically.

Asserts:
A. N_4(1) = 0.2029880903..., and N_4(1) <= (25/4) e^-pi < 8 e^-pi (0.2700870, 0.3457113).
B. The steps of the Lean proof of A: n^2 <= 4^(n-1) for integers 1 <= n <= 200; e^pi >= 20;
   n^2 e^(-pi n) <= e^-pi 5^-(n-1) for integers n (and it FAILS at n = 3/2, so integrality is used);
   the term at a + bi != 0 is at most 5 e^-pi 5^-(|a|+|b|) for |a|, |b| <= 30;
   sum_{a in Z} 5^-|a| = 3/2 (exact partial sums), so the bound sums to 5 (9/4 - 1) e^-pi.
C. A(n) is a real integer (A(1), A(2), A(4), A(5) = 4, -16, 64, -56). On a grid of 400 values of
   t in [0.05, 20]: theta_4(t) > 0; 8 e^(-pi t) <= theta_4(t) + N_4(t); for t >= 1,
   N_4(t) <= e^(-pi (t-1)) N_4(1) and theta_4(t) >= e^(-pi (t-1)) (8 e^-pi - N_4(1));
   theta_4(1/t) = t^5 theta_4(t) for 1/4 <= t <= 4 (floating point, relative error 1e-8).
D. Lambda_4(3) = int_1^oo (t^2 + t) theta_4(t) dt (exact termwise integrals, 45 digits)
   = varpi^4 / (3 pi^4) = pi^-3 Gamma(3) * 4 L(chi_4, 3), with L(chi_4, 3) = varpi^4 / (24 pi).
   Completed L(psi^2, 3): (1 + 4/8) Lambda_4(3) = varpi^4 / (2 pi^4) = 0.2426...
   Lambda_4(sigma) > 0 for sigma = -6, -5.5, ..., 11 (Simpson's rule), with its minimum at the
   central point sigma = 5/2.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import exp, factorial, isqrt, pi, sqrt

R = 14                                                   # e^(-pi * 196) is far below 1e-250
PAIRS = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]

# ---------------------------------------------------------------- A. the number N_4(1)
def N4(t): return sum((a * a + b * b) ** 2 * exp(-pi * t * (a * a + b * b)) for a, b in PAIRS)
N41 = N4(1.0)
assert abs(N41 - 0.20298809032052956) < 1e-14
assert N41 <= 25 / 4 * exp(-pi) < 8 * exp(-pi)
print(f"A. N_4(1) = {N41:.10f} <= (25/4) e^-pi = {25 / 4 * exp(-pi):.7f} < 8 e^-pi = "
      f"{8 * exp(-pi):.7f};  N_4(1) e^pi = {N41 * exp(pi):.5f}")

# ---------------------------------------------------------------- B. the steps of the Lean proof
assert all(n * n <= 4 ** (n - 1) for n in range(1, 201))
assert exp(pi) >= 20 and 2.718 ** 3 >= 20                # e^pi >= e^3 >= 2.718^3
assert all(n * n * exp(-pi * n) <= exp(-pi) * 5.0 ** -(n - 1) for n in range(1, 201))
assert 1.5 ** 2 * exp(-pi * 1.5) > exp(-pi) * 5.0 ** -0.5     # fails for the real number 3/2
for a in range(-30, 31):
    for b in range(-30, 31):
        n = a * a + b * b
        if n:
            assert n * n * exp(-pi * n) <= 5 * exp(-pi) * 5.0 ** -(abs(a) + abs(b)) * (1 + 1e-12)
partial = sum(Fraction(1, 5 ** abs(a)) for a in range(-40, 41))
assert Fraction(3, 2) - partial == Fraction(1, 2 * 5 ** 40)   # the tail of the geometric series
assert 5 * (Fraction(9, 4) - 1) == Fraction(25, 4)
print("B. n^2 <= 4^(n-1), e^pi >= 20, term(a + bi) <= 5 e^-pi 5^-(|a|+|b|), sum 5^-|a| = 3/2: "
      "the bound sums to (25/4) e^-pi")

# ---------------------------------------------------------------- C. positivity of theta_4
def gpow4(x, y):                                         # (x + iy)^4 as a pair of integers
    re, im = 1, 0
    for _ in range(4):
        re, im = re * x - im * y, re * y + im * x
    return re, im
NMAX = 2 * R * R
A = [0] * (NMAX + 1)
IMAG = [0] * (NMAX + 1)
for a, b in PAIRS:
    re, im = gpow4(a, b)
    A[a * a + b * b] += re
    IMAG[a * a + b * b] += im
assert not any(IMAG[: R * R + 1])                        # theta_4 is real
assert (A[1], A[2], A[4], A[5]) == (4, -16, 64, -56)
CUT = R * R                                              # complete shells only
def theta4(t): return sum(A[n] * exp(-pi * n * t) for n in range(1, CUT + 1) if A[n])
grid = [0.05 * 1.0151 ** j for j in range(400)]          # 0.05 ... 20
assert grid[-1] > 19.5
worst = 1e9
for t in grid:
    th = theta4(t) if t >= 0.2 else theta4(1 / t) / t ** 5   # small t through the inversion
    assert th > 0, t
    if t >= 0.2:
        assert 8 * exp(-pi * t) <= (th + N4(t)) * (1 + 1e-12), t
    if 0.25 <= t <= 4:                                   # the float sum at 1/t cancels beyond this
        assert abs(theta4(1 / t) - t ** 5 * th) <= 1e-8 * abs(theta4(1 / t)), t
    if t >= 1:
        assert N4(t) <= exp(-pi * (t - 1)) * N41 * (1 + 1e-12), t
        assert th >= exp(-pi * (t - 1)) * (8 * exp(-pi) - N41) * (1 - 1e-12), t
        worst = min(worst, th * exp(pi * t))
assert abs(theta4(1.0) - 0.1431910) < 1e-6
print(f"C. theta_4(t) > 0 on 400 points of [0.05, 20]; theta_4(1) = {theta4(1.0):.6f}; "
      f"min over t >= 1 of theta_4(t) e^(pi t) = {worst:.4f} (lower bound proved: "
      f"{8 - N41 * exp(pi):.4f})")

# ---------------------------------------------------------------- D. the completed L-function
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
def tail_integral(k, c):                                 # int_1^oo t^k e^(-c t) dt, k an integer
    return (-c).exp() * sum(D(factorial(k) // factorial(k - j)) / c ** (j + 1)
                            for j in range(k + 1))
lam3 = sum(A[n] * (tail_integral(2, PI * n) + tail_integral(1, PI * n))
           for n in range(1, 60) if A[n])
assert abs(lam3 - VARPI ** 4 / (3 * PI ** 4)) < TOL
L_chi4_3 = VARPI ** 4 / (24 * PI)                        # stage 3(a), part E
assert abs(lam3 - 2 * 4 * L_chi4_3 / PI ** 3) < TOL      # pi^-3 Gamma(3) Z_4(3), Z_4 = 4 L(chi_4)
completed_psi2_3 = (1 + D(4) / 8) * lam3
assert abs(completed_psi2_3 - VARPI ** 4 / (2 * PI ** 4)) < TOL and completed_psi2_3 > D("0.24")

def Lambda4(sigma, steps=6000, top=16.0):                # int_1^oo (t^(s-1) + t^(4-s)) theta_4 dt
    h = (top - 1.0) / steps
    f = lambda t: (t ** (sigma - 1) + t ** (4 - sigma)) * theta4(t)
    return h / 3 * (f(1.0) + f(top) + sum((4 if j % 2 else 2) * f(1.0 + j * h)
                                          for j in range(1, steps)))
assert abs(Lambda4(3.0) - float(lam3)) < 1e-10           # Simpson against the exact integrals
sigmas = [-6 + 0.5 * j for j in range(35)]               # -6, ..., 11
values = {s: Lambda4(s) for s in sigmas}
assert all(v > 0 for v in values.values())
assert min(values, key=values.get) == 2.5
assert all(abs(values[s] - values[5 - s]) < 1e-12 * values[s] for s in sigmas if 5 - s in values)
print(f"D. Lambda_4(3) = varpi^4/(3 pi^4) = {str(lam3)[:22]} (45 digits); completed L(psi^2, 3) = "
      f"varpi^4/(2 pi^4) = {str(completed_psi2_3)[:12]}")
print(f"   Lambda_4(sigma) > 0 for sigma = -6, -5.5, ..., 11; minimum at the centre: "
      f"Lambda_4(5/2) = {values[2.5]:.10f}")
print("all stage 3(c) assertions passed")
