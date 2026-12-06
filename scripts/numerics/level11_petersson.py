"""Level-11 Rankin-Selberg numerics for f = eta(z)^2 eta(11z)^2 (curve 11a1).

Checks:
 1. Fricke: f(-1/z) = -(z^2/11) f(z/11).
 2. The trace weight G(z) = y^2 (|f(z)|^2 + (1/121) sum_{j<11} |f((z+j)/11)|^2) is
    SL(2,Z)-invariant (spot checks at T and S).
 3. <f,f>_{Gamma0(11)} = int_D G dmu (D the level-one fundamental domain).
 4. 4 pi^2 <f,f> = area of the period lattice of 11a1 (degree-1 parametrization).
 5. Residue of sum a_n^2 n^-s at s = 2 equals 4 pi <f,f> (smoothed partial sums).
"""
import mpmath as mp

mp.mp.dps = 30
NT = 400  # number of q-expansion terms

# q-expansion of eta(z)^2 eta(11z)^2 = q prod (1-q^n)^2 (1-q^{11n})^2
def coeffs(N):
    a = [0] * (N + 1)
    a[0] = 1
    poly = [0] * (N + 1)
    poly[0] = 1
    for n in range(1, N + 1):
        for e, mult in ((n, 2), (11 * n, 2)):
            if e > N:
                continue
            for _ in range(mult):
                for i in range(N, e - 1, -1):
                    poly[i] -= poly[i - e]
    # shift by q
    return [0] + poly[:N]

a = coeffs(NT)
assert a[1:12] == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1], a[1:12]

def f(z):
    q = mp.exp(2j * mp.pi * z)
    s = mp.mpc(0)
    qn = q
    for n in range(1, NT + 1):
        s += a[n] * qn
        qn *= q
        if abs(qn) < mp.mpf(10) ** (-40):
            break
    return s

# 1. Fricke
for z in (mp.mpc(0.1, 1.3), mp.mpc(-0.37, 0.8)):
    lhs = f(-1 / z)
    rhs = -(z ** 2 / 11) * f(z / 11)
    print("Fricke", mp.nstr(abs(lhs - rhs), 5), mp.nstr(abs(lhs), 8))

def G(z):
    y = z.imag
    s = abs(f(z)) ** 2 + sum(abs(f((z + j) / 11)) ** 2 for j in range(11)) / 121
    return y ** 2 * s

# 2. invariance
z = mp.mpc(0.23, 0.9)
print("G(z), G(z+1), G(-1/z):", mp.nstr(G(z), 15), mp.nstr(G(z + 1), 15), mp.nstr(G(-1 / z), 15))

# 3. <f,f> = int_D G dx dy / y^2
mp.mp.dps = 15
def inner(x):
    y0 = mp.sqrt(1 - x * x)
    return mp.quad(lambda y: G(mp.mpc(x, y)) / y ** 2, [y0, 2, 6, mp.inf])
pet = mp.quad(inner, [-0.5, 0, 0.5])
print("<f,f>_Gamma0(11) =", mp.nstr(pet, 12))

# 4. period lattice of y^2 + y = x^3 - x^2 - 10x - 20
mp.mp.dps = 30
a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
b2 = a1 ** 2 + 4 * a2
b4 = 2 * a4 + a1 * a3
b6 = a3 ** 2 + 4 * a6
# (2y + a1 x + a3)^2 = 4x^3 + b2 x^2 + 2 b4 x + b6
roots = mp.polyroots([4, b2, 2 * b4, b6])
print("roots", roots)
# one real root e1, complex pair (disc < 0, so E(R) is connected and the lattice is
# <Omega, Omega/2 + i Im(w2)>)
cub = lambda x: 4 * x ** 3 + b2 * x ** 2 + 2 * b4 * x + b6
e1 = mp.findroot(cub, 4.3)
Om = 2 * mp.quad(lambda t: 2 * t / mp.sqrt(cub(e1 + t * t)), [0, 1, mp.inf])
Im2 = mp.quad(lambda t: 2 * t / mp.sqrt(-cub(e1 - t * t)), [0, 1, 3, mp.inf])
area = Om * Im2
print("real period Omega =", Om, " Im w2 =", Im2)
print("lattice area =", area)
print("4 pi^2 <f,f> =", 4 * mp.pi ** 2 * pet)
print("difference =", mp.nstr(area - 4 * mp.pi ** 2 * pet, 5))

# 5. residue: sum a_n^2 n^-s ~ R/(s-2); smoothed: sum a_n^2 exp(-n/X) ~ R X^2 Gamma(2)
N2 = 6000
mp.mp.dps = 15
bigA = coeffs(N2)
for X in (150, 300, 600):
    S = mp.fsum(bigA[n] ** 2 / mp.mpf(n) ** 0 * mp.exp(-mp.mpf(n) / X) for n in range(1, N2 + 1))
    print("X =", X, "sum a_n^2 e^{-n/X} / X^2 =", mp.nstr(S / X ** 2, 10), " 4 pi <f,f> =", mp.nstr(4 * mp.pi * pet, 10))
