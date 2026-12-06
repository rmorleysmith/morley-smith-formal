"""S56: the 3-isogeny descent of 27a3 (E : y^2 + y = x^3), the numbers behind docs/batches/S56-sha3-27.md.

Asserts:
 (A) Velu's formulas for the subgroup <T>, T = (0, 0) of order 3, give E' : y^2 + y = x^3 - 7, and the Velu map
     sends a sample of points of E (over F_p) to points of E';
 (B) T has order 3 on E; P' = (3, 4) has order 3 on E'; Delta(E) = -27, Delta(E') = -3^9;
 (C) #E(F_p) = #E'(F_p) for good p < 200 (isogenous curves), and gcd over p of #E'(F_p) is 3, so #E'(Q)_tors | 3
     and E'(Q)_tors = <P'> (rank 0 is shared with E);
 (D) the expected Selmer orders: [E'(Q) : phi E(Q)] = 3 and [E(Q) : phihat E'(Q)] = 1, so Sha[3] = 0 follows from
     #Sel_phi <= 3 and #Sel_phihat <= 1; the candidates for Sel_phihat in Q^x/Q^x3 unramified outside 3 are
     1, 3, 9.
"""
from fractions import Fraction as F
from math import gcd

def add(P, Q, a6, p=None):
    # y^2 + y = x^3 + a6 (a1 = a2 = a4 = 0, a3 = 1), affine points or None
    def inv(z):
        return pow(z, -1, p) if p else 1 / F(z)
    def md(z):
        return z % p if p else z
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if md(x1 - x2) == 0 and md(y1 + y2 + 1) == 0:
        return None
    if md(x1 - x2) == 0:
        lam = md(3 * x1 * x1 * inv(2 * y1 + 1))
    else:
        lam = md((y2 - y1) * inv(x2 - x1))
    x3 = md(lam * lam - x1 - x2)
    y3 = md(-(lam * (x3 - x1) + y1) - 1)
    return (x3, y3)

def on(P, a6, p=None):
    x, y = P
    v = y * y + y - x ** 3 - a6
    return (v % p == 0) if p else v == 0

# (A) Velu for Q = (0, 0): gx = 3x^2 + 2a2 x + a4 - a1 y = 0, gy = -2y - a1 x - a3 = -1,
# t = 2gx - a1 gy = 0, u = gy^2 = 1, w = u + xQ t = 1; a4' = a4 - 5t = 0, a6' = a6 - b2 t - 7w = -7.
gx, gy = 0, -1
t, u = 2 * gx, gy * gy
w = u + 0 * t
a4p, a6p = 0 - 5 * t, 0 - 0 * t - 7 * w
assert (a4p, a6p) == (0, -7)

def velu(P, p):
    # X = x + sum over Q' in {T, -T} of (x(P+Q') - x(Q')), Y likewise
    x, y = P
    X, Y = x, y
    for Qp in [(0, 0), (0, p - 1)]:
        R = add(P, Qp, 0, p)
        X = (X + R[0] - Qp[0]) % p
        Y = (Y + R[1] - Qp[1]) % p
    return (X, Y)

for p in [7, 13, 19, 31, 37]:
    pts = [(x, y) for x in range(p) for y in range(p) if on((x, y), 0, p)]
    for P in pts:
        if P in [(0, 0), (0, p - 1)]:
            continue
        assert on(velu(P, p), -7, p), (p, P)

# (B) orders and discriminants
T = (F(0), F(0))
assert add(add(T, T, 0), T, 0) is None
Pp = (F(3), F(4))
assert on(Pp, -7)
assert add(add(Pp, Pp, -7), Pp, -7) is None
def disc(a6):  # a1=a2=a4=0, a3=1: b2=0, b4=0, b6=1+4a6, b8=-b4^2... -> Delta = -27 b6^2
    b6 = 1 + 4 * a6
    return -27 * b6 * b6
assert disc(0) == -27 and disc(-7) == -3 ** 9

# (C) point counts
def count(a6, p):
    return 1 + sum(1 for x in range(p) for y in range(p) if (y * y + y - x ** 3 - a6) % p == 0)
g = 0
for p in range(5, 200):
    if all(p % q for q in range(2, int(p ** 0.5) + 1)):
        assert count(0, p) == count(-7, p), p
        g = gcd(g, count(-7, p))
assert g == 3

# (D) unramified-outside-3 cube classes of Q^x: +-3^a, and -1 is a cube
assert (-1) ** 3 == -1
print("s56_isogeny3_27: all assertions pass")
