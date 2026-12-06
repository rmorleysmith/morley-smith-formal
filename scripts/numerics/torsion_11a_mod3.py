r"""The torsion of 11a1 and its reduction modulo 3 (S48 stage 12(b), 26 Nov 2026). Standard library, exact.

E : y^2 + y = x^3 - x^2 - 10x - 20. The Lean theorem (tau-track/TauTrack/BirchSwinnertonDyer/Torsion11.lean) is #E(Q)_tors = 5:
reduction modulo 3 is injective on torsion and #E(F_3) = 5; (5, 5) has order 5. This script records the numbers.

Asserts:
A. The affine points of E over F_3 are (1, 0), (1, 2), (2, 0), (2, 2): with the point at infinity, #E(F_3) = 5,
   so a_3 = 3 + 1 - 5 = -1, the coefficient of q^3 in eta(z)^2 eta(11z)^2.
B. The five rational torsion points O, P = (5, 5), 2P = (16, -61), 3P = (16, 60), 4P = (5, -6) lie on E
   (chord and tangent in exact rationals; 5P = O), and reduce modulo 3 to the five points of E(F_3), bijectively.
C. #E(F_p) is divisible by 5 for p = 2, 3, 5, 7, 13, 17, 19, 23 (the point of order 5 reduces injectively), and
   p + 1 - #E(F_p) is the coefficient a_p of the eta product.
D. (stage 12(c)) Delta = -11^5 and c4 = 496 from the b-invariants; Delta is a unit at p = 2, ..., 23 other than 11,
   c4 is a unit at 11, and 5^2 = 14 (mod 11): the numbers behind c_p = 1 for p != 11 and the split type I_5 at 11.
E. (stage 12(d)) The change of variables x = x' + 5, y = y' + 5 gives y^2 + 11y = x^3 + 14x^2 + 55x: it moves the
   torsion point (5, 5) to the origin, which modulo 11 is a node (b2 = 56 = 1) with tangents y = +-5x.
"""
from fractions import Fraction as Fr

def on_curve(x, y, mod=None):
    v = y * y + y - (x ** 3 - x * x - 10 * x - 20)
    return v % mod == 0 if mod else v == 0

# --- A
pts3 = [(x, y) for x in range(3) for y in range(3) if on_curve(x, y, 3)]
assert pts3 == [(1, 0), (1, 2), (2, 0), (2, 2)]
assert len(pts3) + 1 == 5 and 3 + 1 - (len(pts3) + 1) == -1

# --- the group law on y^2 + a3 y = x^3 + a2 x^2 + a4 x + a6 (a1 = 0)
A2, A3, A4 = Fr(-1), Fr(1), Fr(-10)
def neg(P):
    return None if P is None else (P[0], -P[1] - A3)
def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 + y2 + A3 == 0:
        return None
    lam = (3 * x1 * x1 + 2 * A2 * x1 + A4) / (2 * y1 + A3) if P == Q else (y2 - y1) / (x2 - x1)
    x3 = lam * lam - A2 - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1) - A3)

P = (Fr(5), Fr(5))
mult = [None, P]
for _ in range(4):
    mult.append(add(mult[-1], P))
assert mult[2] == (16, -61) and mult[3] == (16, 60) and mult[4] == (5, -6) and mult[5] is None
assert all(on_curve(*Q) for Q in mult[1:5])
red = [(int(Q[0]) % 3, int(Q[1]) % 3) for Q in mult[1:5]]
assert red == [(2, 2), (1, 2), (1, 0), (2, 0)] and sorted(red) == pts3            # B: a bijection

# --- C: the eta product
N = 30
c = [0] * (N + 1); c[0] = 1
for m in range(1, N + 1):
    for step in (m, 11 * m):
        if step > N:
            continue
        for _ in range(2):
            for i in range(N, step - 1, -1):
                c[i] -= c[i - step]
a = [0] + c[:N]
assert a[1:8] == [1, -2, -1, 2, 1, 2, -2]
counts = []
for p in (2, 3, 5, 7, 13, 17, 19, 23):
    n = 1 + sum(1 for x in range(p) for y in range(p) if on_curve(x, y, p))
    assert n % 5 == 0 and p + 1 - n == a[p], (p, n)
    counts.append(n)
assert counts == [5, 5, 5, 10, 10, 20, 20, 25]
# --- D: the invariants behind the Tamagawa numbers (stage 12(c))
a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
c4 = b2 * b2 - 24 * b4
assert disc == -11 ** 5 == -161051 and c4 == 496 == 2 ** 4 * 31
assert all(disc % p != 0 for p in (2, 3, 5, 7, 13, 17, 19, 23)) and c4 % 11 != 0
assert (5 * 5 - 14) % 11 == 0                                   # the tangent quadratic T^2 - 14 splits modulo 11
# --- E: the equation after x = x' + 5, y = y' + 5 (stage 12(d)): the torsion point (5, 5) goes to the origin
def shifted(x, y):                      # y^2 + 11 y - (x^3 + 14 x^2 + 55 x), the left side minus the right
    return y * y + 11 * y - (x ** 3 + 14 * x * x + 55 * x)
for x in range(-6, 7):
    for y in range(-6, 7):
        assert shifted(x, y) == (y + 5) ** 2 + (y + 5) - ((x + 5) ** 3 - (x + 5) ** 2 - 10 * (x + 5) - 20)
A1, A2s, A3s, A4s, A6s = 0, 14, 11, 55, 0
assert A3s % 11 == 0 and A4s % 11 == 0 and A6s == 0             # the origin is a singular point modulo 11
assert (A1 * A1 + 4 * A2s) % 11 == 1                            # b2 = 56 is a unit at 11: a node
assert (5 * 5 - A2s) % 11 == 0 and (5 * 5 - 3) % 11 == 0        # tangents y = +-5x: T^2 - 14 = T^2 - 3 has the root 5
print("A. E(F_3) = {O, (1,0), (1,2), (2,0), (2,2)}: 5 points, a_3 = -1")
print("B. O, (5,5), (16,-61), (16,60), (5,-6) reduce mod 3 to the five points of E(F_3)")
print("C. #E(F_p) = 5, 5, 5, 10, 10, 20, 20, 25 for p = 2, 3, 5, 7, 13, 17, 19, 23: divisible by 5; a_p matches")
print("D. Delta = -11^5, c4 = 496 (a unit at 11), 5^2 = 14 mod 11: good reduction away from 11, split I_5 at 11")
print("E. after x -> x + 5, y -> y + 5: y^2 + 11y = x^3 + 14x^2 + 55x; (5, 5) -> (0, 0), the node modulo 11")
print("\nall assertions passed")
