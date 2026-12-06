"""S51 stage 9(a): a complete 2-descent for 37a1, y^2 + y = x^3 - x, by exact arithmetic.

Completing the square, y' = y + 1/2 gives y'^2 = f(x) = x^3 - x + 1/4, and theta = 2r for a root r of f
satisfies g(theta) = theta^3 - 4 theta + 2 = 0 (TauCeti's `Cubic148`). The integral model is
Y^2 = X^3 - 16X + 16 (X = 4x, Y = 8y'), disc 2^8 * 37.

A. The models and discriminants: Delta = 37, disc f = 37/16, disc g = 148, disc(X^3 - 16X + 16) = 2^8 * 37.
B. The field K = Q(theta). g is Eisenstein at 2 and 148 = 2^2 * 37, so the index of Z[theta] divides 2 and is
   odd: O_K = Z[theta], d_K = 148. Three real places (disc > 0). Minkowski bound (3!/3^3) sqrt 148 < 3.
C. The prime above 2: N(theta) = -2, eta = 2/theta^3 = 15 - 2 theta - 4 theta^2 is a unit, (2) = (theta)^3.
   So (theta) is the only prime above 2, of norm 2, and the class number is 1.
D. The norm-valuation identity at 2: v_p(alpha) = v_2(N alpha) for alpha in Z[theta] (checked on a box).
   Hence a class of square norm has even valuation at p: the prime above 2 leaves S.
E. Units: -1, eps1 = theta - 1, eps2 = theta^2 - 3 (norms 1, 1). Their sign vectors at the three real roots are
   independent over F_2, and #U/U^2 = 2^3 (Dirichlet, r = 2, mu = {+-1}): they span U/U^2. Regulator > 0.
F. The levels of the descent. Unramified outside {2}: 16 = <-1, eps1, eps2, theta>. Even at p as well: 8.
   Square norm: 4 (TauCeti's count reaches 2 * #Sel <= 8). Positive at the smallest real root
   (TauCeti's RealPlace): 2, namely {1, eps2}.
G. The image of E(R) is {(+,+,+), (+,-,-)}: the real condition of F, checked on both components.
H. The points nP, P = (0, 0): mu(nP) = x - r has the class of eps2 for n odd and 1 for n even.
I. The 2-adic place: units of Z_2[theta] modulo (theta^7) = (8, 4 theta, 4 theta^2): 64 units, the squares among
   them; eps2 is not a 2-adic square, so mu(P) is nontrivial at 2 and the image of E(Q_2) (order 2) is
   {1, [eps2]}: the class of F satisfies the condition at 2 with no further cut.
J. Conclusion: Sel_2(37a1) = {1, [eps2]} = mu(<P>), so E(Q)/2E(Q) = Z/2, rank 1 and Sha[2] = 0.
K. The Lean certificate of stage 9(e)(ii): f(1/4) = 1/64 > 0 > -37/512 = f(3/8), so the middle real root e
   lies in [1/4, 3/8], and 0 - T has signs (+, -, -) at the three roots.

Needs mpmath (scripts/requirements.txt) for the real roots. Exits 0 on success.
"""
from fractions import Fraction as Fr
from itertools import product
import mpmath as mp

mp.mp.dps = 60

# ---------------------------------------------------------------- arithmetic in Z[theta], theta^3 = 4 theta - 2


def mul(a, b):
    """(a0 + a1 t + a2 t^2)(b0 + b1 t + b2 t^2) with t^3 = 4t - 2, t^4 = 4t^2 - 2t."""
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] += a[i] * b[j]
    c4, c3 = c[4], c[3]
    c[2] += 4 * c4
    c[1] += -2 * c4
    c[1] += 4 * c3
    c[0] += -2 * c3
    return (c[0], c[1], c[2])


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


T = (0, 1, 0)
T2 = (0, 0, 1)
ONE = (1, 0, 0)


def norm(a):
    cols = [mul(a, ONE), mul(a, T), mul(a, T2)]
    return det3([[cols[j][i] for j in range(3)] for i in range(3)])


def g(t):
    return t ** 3 - 4 * t + 2


ROOTS = sorted(mp.re(z) for z in mp.polyroots([1, 0, -4, 2], maxsteps=200, extraprec=200))


def sigma(a, t):
    return a[0] + a[1] * t + a[2] * t ** 2


def signs(a):
    return tuple(1 if sigma(a, t) > 0 else -1 for t in ROOTS)


def sqrt_in_K(a):
    """A square root of a in Z[theta] if there is one (Z[theta] = O_K, so a root of an integral square is
    integral): solve the Vandermonde system for each choice of signs and test exactly."""
    vals = [sigma(a, t) for t in ROOTS]
    if any(v <= 0 for v in vals):
        return None
    V = mp.matrix([[1, t, t ** 2] for t in ROOTS])
    for s in product((1, -1), repeat=3):
        rhs = mp.matrix([s[i] * mp.sqrt(vals[i]) for i in range(3)])
        x = mp.lu_solve(V, rhs)
        w = tuple(int(mp.nint(x[i])) for i in range(3))
        if mul(w, w) == tuple(a):
            return w
    return None


def is_square_K(a):
    return sqrt_in_K(a) is not None


def neg(a):
    return tuple(-x for x in a)


def scal(k, a):
    return tuple(k * x for x in a)


def v2(n):
    n = abs(n)
    assert n != 0
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def vp(a):
    """The valuation at p = (theta) of a nonzero a in Z[theta]: a/theta = a (4 - theta^2)/2."""
    assert a != (0, 0, 0)
    k = 0
    while True:
        b = mul(a, (4, 0, -1))
        if any(x % 2 for x in b):
            return k
        a = tuple(x // 2 for x in b)
        k += 1


# ---------------------------------------------------------------- A. models
# 37a1: a1 = 0, a2 = 0, a3 = 1, a4 = -1, a6 = 0
b2, b4, b6, b8 = 0, -2, 1, -1
Delta = -b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
assert Delta == 37


def disc_cubic(p, q, r, s):
    """Discriminant of p x^3 + q x^2 + r x + s."""
    return q * q * r * r - 4 * p * r ** 3 - 4 * q ** 3 * s - 27 * p * p * s * s + 18 * p * q * r * s


assert disc_cubic(1, 0, -1, Fr(1, 4)) == Fr(37, 16)            # f = x^3 - x + 1/4
assert disc_cubic(1, 0, -4, 2) == 148                          # g = 8 f(theta / 2)
assert disc_cubic(1, 0, -16, 16) == 2 ** 8 * 37                # the integral model
for x in [Fr(k, 7) for k in range(-20, 21)]:
    assert 8 * (x ** 3 - x + Fr(1, 4)) == g(2 * x)              # theta = 2x
    assert 64 * (x ** 3 - x + Fr(1, 4)) == (4 * x) ** 3 - 16 * (4 * x) + 16
print("A. 37a1: Delta = 37; y'^2 = x^3 - x + 1/4 (disc 37/16); theta = 2x, theta^3 - 4 theta + 2 (disc 148);"
      " Y^2 = X^3 - 16X + 16 (disc 2^8 * 37)")

# ---------------------------------------------------------------- B. the field
assert all(g(k) != 0 for k in (-2, -1, 1, 2))                  # no rational root: irreducible
# Eisenstein at 2: 2 | 0, -4, 2 and 4 does not divide 2. Index^2 divides 148 = 2^2 * 37: index | 2, odd.
assert 148 == 2 ** 2 * 37
assert len(ROOTS) == 3 and all(abs(g(t)) < mp.mpf(10) ** -50 for t in ROOTS)
minkowski = mp.mpf(6) / 27 * mp.sqrt(148)
assert minkowski < 3
print("B. O_K = Z[theta], d_K = 148, real roots %s; Minkowski bound %s < 3"
      % ([mp.nstr(t, 10) for t in ROOTS], mp.nstr(minkowski, 6)))

# ---------------------------------------------------------------- C. the prime above 2
assert norm(T) == -2
ETA = (15, -2, -4)
assert mul(ETA, mul(T, mul(T, T))) == (2, 0, 0)                 # eta theta^3 = 2
assert norm(ETA) in (1, -1)
print("C. N(theta) = -2; 2 = eta theta^3 with eta = 15 - 2 theta - 4 theta^2, N(eta) = %d: (2) = (theta)^3,"
      " class number 1" % norm(ETA))

# ---------------------------------------------------------------- D. v_p = v_2 o N
box = [a for a in product(range(-6, 7), repeat=3) if a != (0, 0, 0)]
for a in box:
    assert vp(a) == v2(norm(a))
print("D. v_p(alpha) = v_2(N alpha) on all %d nonzero alpha in [-6, 6]^3: a class of square norm is even at p"
      % len(box))

# ---------------------------------------------------------------- E. units
EPS1 = (-1, 1, 0)                                               # theta - 1
EPS2 = (-3, 0, 1)                                               # theta^2 - 3
assert norm(EPS1) == 1 and norm(EPS2) == 1 and norm((-1, 0, 0)) == -1
sv = {"-1": signs((-1, 0, 0)), "eps1": signs(EPS1), "eps2": signs(EPS2)}
assert sv == {"-1": (-1, -1, -1), "eps1": (-1, -1, 1), "eps2": (1, -1, -1)}


def f2rank(vectors):
    rows = [[1 if s < 0 else 0 for s in v] for v in vectors]
    rank, col = 0, 0
    rows = [r[:] for r in rows]
    for col in range(3):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                rows[i] = [(x + y) % 2 for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


assert f2rank(list(sv.values())) == 3
reg = abs(mp.det(mp.matrix([[mp.log(abs(sigma(e, t))) for t in ROOTS[:2]] for e in (EPS1, EPS2)])))
assert reg > 1
print("E. eps1 = theta - 1, eps2 = theta^2 - 3: norms 1, 1; signs -1 %s, eps1 %s, eps2 %s, independent over F_2;"
      " regulator of <eps1, eps2> = %s" % (sv["-1"], sv["eps1"], sv["eps2"], mp.nstr(reg, 12)))

# ---------------------------------------------------------------- F. the levels
GENS = [("-1", (-1, 0, 0)), ("eps1", EPS1), ("eps2", EPS2), ("theta", T)]


def elt(e):
    a = ONE
    for (name, x), k in zip(GENS, e):
        if k:
            a = mul(a, x)
    return a


def norm_class_trivial(n):
    """n in Q^x is a square times 1: positive with even 2-adic valuation and square odd part."""
    if n <= 0:
        return False
    m = n // 2 ** v2(n)
    r = int(mp.sqrt(m))
    return v2(n) % 2 == 0 and r * r == m


level1 = list(product((0, 1), repeat=4))
level1b = [e for e in level1 if e[3] == 0]                      # even at p
level2 = [e for e in level1 if norm_class_trivial(norm(elt(e)))]
level3 = [e for e in level2 if signs(elt(e))[0] == 1]
assert len(level1) == 16 and len(level1b) == 8
assert all(e[3] == 0 for e in level2)                           # D in action: square norm forces even at p
assert sorted(level2) == sorted([(0, a, b, 0) for a in (0, 1) for b in (0, 1)])
assert sorted(level3) == [(0, 0, 0, 0), (0, 0, 1, 0)]
# the 16 representatives are distinct square classes: no nonempty product is a square in K
for e in level1:
    if any(e):
        assert not is_square_K(elt(e))
print("F. unramified outside {2}: %d; even at p: %d; square norm: %d (TauCeti: 2 #Sel <= 8); positive at the"
      " smallest root: %d = {1, eps2}" % (len(level1), len(level1b), len(level2), len(level3)))

# ---------------------------------------------------------------- G. the image of E(R)
r = [t / 2 for t in ROOTS]
fR = lambda x: x ** 3 - x + mp.mpf(1) / 4
seen = set()
for k in range(1, 200):
    for x in (r[0] + (r[1] - r[0]) * k / 200, r[2] + k * mp.mpf(1) / 20):
        assert fR(x) >= 0
        seen.add(tuple(1 if x - ri > 0 else -1 for ri in r))
assert seen == {(1, 1, 1), (1, -1, -1)}
print("G. E(R) has two components; the signs of x - r_i on them: %s = square norm and positive at the smallest"
      " root" % sorted(seen))

# ---------------------------------------------------------------- H. the points nP


def ec_add(P, Q):
    """y^2 + y = x^3 - x over Q; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 + y2 + 1 == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 - 1) / (2 * y1 + 1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam - x1 - x2
    y3 = -lam * x3 - nu - 1
    return (x3, y3)


P = (Fr(0), Fr(0))
reps = {e: elt(e) for e in level1}


def class_of(x):
    """The class of x - r = (2x - theta)/2, x = a/d^2, as a representative exponent vector:
    (2x - theta)/2 is 2 (2a - d^2 theta) modulo squares."""
    a, d2 = x.numerator, x.denominator
    d = int(mp.sqrt(d2))
    assert d * d == d2
    alpha = (4 * a, -2 * d2, 0)
    hits = [e for e, rep in reps.items() if is_square_K(mul(alpha, rep))]
    assert len(hits) == 1
    return hits[0]


Q, got = None, []
for n in range(1, 9):
    Q = ec_add(Q, P)
    assert Q is not None and Q[1] ** 2 + Q[1] == Q[0] ** 3 - Q[0]
    got.append(class_of(Q[0]))
assert got == [(0, 0, 1, 0), (0, 0, 0, 0)] * 4
print("H. mu(nP) for n = 1..8: eps2, 1, eps2, 1, ...: the class of P is eps2 (x(8P) has %d digits)"
      % len(str(Q[0].numerator)))

# ---------------------------------------------------------------- I. the 2-adic place
# (theta^7) = (4 theta): as a lattice it is spanned by 8, 4 theta, 4 theta^2, index 128.


def red7(a):
    return (a[0] % 8, a[1] % 4, a[2] % 4)


assert red7(mul((0, 4, 0), (0, 1, 0))) == (0, 0, 0) and red7(mul((0, 4, 0), T2)) == (0, 0, 0)
units7 = [a for a in product(range(8), range(4), range(4)) if a[0] % 2 == 1]
assert len(units7) == 64
squares7 = {red7(mul(w, w)) for w in units7}
# a unit of Z_2[theta] is a square iff it is a square modulo 4 pi = theta^7 (e = 3)
assert red7(EPS2) not in squares7
cls = {}
for u in units7:
    key = min(red7(mul(u, s)) for s in squares7)
    cls[key] = 1
print("I. modulo theta^7: 64 units, %d square residues, %d unit classes modulo squares; eps2 is not a 2-adic"
      " square: the image of E(Q_2) is {1, [eps2]}" % (len(squares7), len(cls)))

# ---------------------------------------------------------------- J
print("J. Sel_2(37a1) = {1, [eps2]} = mu(<(0, 0)>): rank 1 and Sha[2] = 0; with stage 8, E(Q) = Z")

# ---------------------------------------------------------------- K. the Lean certificate of stage 9(e)(ii)
# `exists_middle_root_curve37Model`: f(1/4) > 0 > f(3/8), so f has a root e in [1/4, 3/8], and
# `two_nsmul_ne_point37`: mu(0, 1/2) = [0 - T] has value 0 - e < 0 at e, so it is not a square.


def f37(x):
    return x ** 3 - x + Fr(1, 4)


assert f37(Fr(1, 4)) == Fr(1, 64) and f37(Fr(3, 8)) == Fr(-37, 512)
r_roots = sorted(t / 2 for t in ROOTS)                           # the roots of f are theta / 2
assert all(abs(f37(0) + r ** 3 - r) < mp.mpf(10) ** -50 for r in r_roots)
e_mid = r_roots[1]
assert mp.mpf(1) / 4 < e_mid < mp.mpf(3) / 8                    # 1/4, 3/8 are exact in binary
assert tuple(1 if -r > 0 else -1 for r in r_roots) == (1, -1, -1)  # the signs of 0 - T
print("K. f(1/4) = 1/64, f(3/8) = -37/512; the middle root e = %s lies in [1/4, 3/8]; 0 - T has signs"
      " (+, -, -) at the roots %s: (0, 1/2) is not in 2E(Q)" % (mp.nstr(e_mid, 12),
                                                            [mp.nstr(r, 8) for r in r_roots]))
print("all assertions passed")
