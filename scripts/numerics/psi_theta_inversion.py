"""S42 stage 3(b4): numerical check of the theta inversion and functional equation of L(psi, s).

psi((alpha)) = alpha^2 for alpha = 1 mod 2 (a odd, b even), the Hecke character of eta(4z)^6.
S(t) = sum_{a odd, b even} alpha^2 e^{-pi t |alpha|^2} = sum (a^2 - b^2) e^{-pi t (a^2 + b^2)} (the
imaginary parts 2ab cancel under b -> -b). Floating point, standard library.

Asserts:
A. S(t) = 8 (4t)^{-3} S(1/(4t)) for t in {0.2, 0.35, 0.5, 1, 1.7, 3} to relative 1e-12 (the Lean theorem
   psiTheta_inv); t = 1/2 is the fixed point; S(1) = S(1/4)/8.
B. f(t) = S(t/2) satisfies f(1/x) = x^3 f(x) (psiFE_feq).
C. Lambda(s) = int_0^inf f(t) t^{s-1} dt = int_1^inf f(t) (t^{s-1} + t^{2-s}) dt, evaluated at s = 1 and
   s = 2 by incomplete gamma functions, is the same number (Lambda(3 - s) = Lambda(s)), equal to
   varpi^2/pi^2; with Lambda(s) = 2^s pi^{-s} Gamma(s) Z_psi(s), Z_psi = 2 L(psi, s):
   L(psi, 1) = varpi^2/(4 pi), L(psi, 2) = varpi^2/8, so L(psi, 1) = (2/pi) L(psi, 2).
"""
import math

R = 40
PTS = [(a, b) for a in range(-R, R + 1) if a % 2 for b in range(-R, R + 1, 2)]   # a odd, b even


def S(t):
    return sum((a * a - b * b) * math.exp(-math.pi * t * (a * a + b * b)) for a, b in PTS)


# A. theta inversion
for t in (0.2, 0.35, 0.5, 1.0, 1.7, 3.0):
    lhs, rhs = S(t), 8 * (4 * t) ** -3 * S(1 / (4 * t))
    assert abs(lhs - rhs) <= 1e-12 * max(1.0, abs(lhs)), (t, lhs, rhs)
assert abs(S(1.0) - S(0.25) / 8) < 1e-14

# B. the self-dual pair
f = lambda t: S(t / 2)
for x in (0.4, 0.9, 1.3, 2.5):
    assert abs(f(1 / x) - x ** 3 * f(x)) <= 1e-11 * max(1.0, abs(f(1 / x))), x

# C. Lambda(1) = Lambda(2) = varpi^2/pi^2.
def upper_gamma(s, x):                      # Gamma(s, x) for s = 1, 2
    return math.exp(-x) if s == 1 else (1 + x) * math.exp(-x)


def Lam(s):
    tot = 0.0
    for a, b in PTS:
        N = a * a + b * b
        y = math.pi * N / 2
        tot += (a * a - b * b) * (y ** -s * upper_gamma(s, y) + y ** -(3 - s) * upper_gamma(3 - s, y))
    return tot


def agm(x, y):
    for _ in range(40):
        x, y = (x + y) / 2, math.sqrt(x * y)
    return x


varpi = math.pi / agm(1.0, math.sqrt(2.0))
L1, L2 = Lam(1), Lam(2)
assert abs(L1 - L2) < 1e-14
assert abs(L1 - varpi ** 2 / math.pi ** 2) < 1e-13, (L1, varpi ** 2 / math.pi ** 2)
Lpsi1 = L1 / (2 * (2 / math.pi) * math.gamma(1))          # Lambda = 2^s pi^-s Gamma(s) * 2 L
Lpsi2 = L2 / (2 * (2 / math.pi) ** 2 * math.gamma(2))
assert abs(Lpsi1 - varpi ** 2 / (4 * math.pi)) < 1e-13
assert abs(Lpsi2 - varpi ** 2 / 8) < 1e-13
assert abs(Lpsi1 - 2 / math.pi * Lpsi2) < 1e-13

print("A. S(t) = 8(4t)^-3 S(1/(4t)): S(1) = %.15f, S(1/4)/8 = %.15f, S(1/2) = %.15f"
      % (S(1.0), S(0.25) / 8, S(0.5)))
print("C. Lambda(1) = %.15f = Lambda(2) = %.15f = varpi^2/pi^2 = %.15f" % (L1, L2, varpi ** 2 / math.pi ** 2))
print("   L(psi,1) = %.15f = varpi^2/(4 pi); L(psi,2) = %.15f = varpi^2/8" % (Lpsi1, Lpsi2))
print("all assertions passed")
