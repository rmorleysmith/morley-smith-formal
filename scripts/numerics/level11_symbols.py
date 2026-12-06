"""Manin symbols of f = eta(z)^2 eta(11z)^2 at level 11 (TauTrack/Manin/Level11Order.lean).

x_j = int_{-1/j}^{0} f(z) dz for j = 1..10 (the symbol of S T^j, bottom row (1 : j)),
x_0 = int_{i oo}^{0} f = -I,  x_oo = int_0^{i oo} f = I.
F(z) = sum a(n)/(2 pi i n) q^n is the primitive with F(i oo) = 0; F at a cusp a/c with 11 not
dividing c is F(0) + period(gamma) with gamma in Gamma0(11), gamma 0 = a/c, F(0) = -I.
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nint
mp.dps = 25
N = 3000

def coeffs(N):
    poly = [0] * (N + 1); poly[1] = 1
    for n in range(1, N + 1):
        for e in (n, n, 11 * n, 11 * n):
            if e > N: continue
            for i in range(N, e - 1, -1):
                poly[i] -= poly[i - e]
    return poly
a = coeffs(N)

def F(z):
    q = exp(2j * pi * z); s = mpc(0); qn = mpc(1)
    for n in range(1, N + 1):
        qn *= q
        if a[n]: s += a[n] / (2j * pi * n) * qn
    return s

def act(g, z):
    (A, B), (C, D) = g
    return (A * z + B) / (C * z + D)

L1 = 2 * sum(mpf(a[n]) / n * exp(-2 * pi * n / sqrt(11)) for n in range(1, 400))
I = L1 / (-2j * pi)

def egcd(x, y):
    if y == 0: return (x, 1, 0)
    g, u, v = egcd(y, x % y); return (g, v, u - (x // y) * v)

def F_cusp(num, den):
    # cusp num/den, gcd = 1, 11 does not divide den: gamma = (num, b; den, d) with 11 | ?
    # want gamma in Gamma0(11) with gamma 0 = num/den: gamma = (u, num; -11 w, den), u den + 11 w num = 1
    g, u, w = egcd(den, 11 * num)
    assert g == 1 or g == -1
    u, w = u * g, w * g
    gam = ((u, num), (-11 * w, den))
    (A, B), (C, D) = gam
    zz = mpc(-mpf(D) / C, mpf(1) / abs(C)) if C != 0 else mpc(0, 1)
    return -I + F(act(gam, zz)) - F(zz)

x = {}
for j in range(1, 11):
    x[j] = F_cusp(0, 1) - F_cusp(-1, j)
print("I =", I, " 5I =", 5 * I)
for j in range(1, 11):
    print(f"x_{j:2d} = {x[j]}   (x_j)/(5I/2) imag-part ratio = {x[j].imag / (5 * I.imag / 2)}")
for j in range(1, 11):
    s = x[j] + x[(-j) % 11]
    print(f"x_{j} + x_{(-j) % 11} = {s}   / 5I = {s / (5 * I)}")
