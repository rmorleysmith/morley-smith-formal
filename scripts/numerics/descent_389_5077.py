"""S51 stage 9(d)(i): complete 2-descents for 389a1 and 5077a1 by exact arithmetic.

For y^2 + y = x^3 + a2 x^2 + a4 x + a6, completing the square (y' = y + 1/2) gives y'^2 = f(x) =
x^3 + a2 x^2 + a4 x + a6 + 1/4, and theta = 2x satisfies g(theta) = 8 f(theta / 2), a monic integral cubic:

    389a1   y^2 + y = x^3 + x^2 - 2x      g = theta^3 + 2 theta^2 - 8 theta + 2    disc g = 4 * 389
    5077a1  y^2 + y = x^3 - 7x + 6        g = theta^3 - 28 theta + 50              disc g = 4 * 5077

The descent map sends P = (x, y) to the class of x - r = (2x - theta)/2, that is of
alpha_P = 2(2x - theta), in K^x / K^x2 with K = Q(theta). Its kernel is 2E(Q) (E(Q)[2] = 0: g is irreducible).

A. The curves: Delta = 389 and 5077 (both prime), the models y'^2 = f(x) and theta = 2x.
B. The fields: g irreducible, Eisenstein at 2, disc g = 4q with q prime, so O_K = Z[theta] and d_K = disc g.
   Three real roots, bracketed in rational arithmetic. Minkowski bound (2/9) sqrt(d_K): 8.77 and 31.67.
C. The prime above 2: (2) = p2^3 with p2 = (theta) (389) and p2 = (theta - 2) (5077), and
   v_p2 = v_2 o N on a box (total ramification: square norm forces even valuation at p2).
D. The class groups, by Kummer-Dedekind and explicit elements:
   K_1556: every prime of norm <= 8.77 is principal (a generator found), so h = 1.
   K_20308: p5 = (5, theta); p5^2 = (theta / (theta - 2)) is principal. The 13 primes of norm <= 31.67 are
   placed in <[p5]> one at a time, each by an element u with (u) = P * (primes already placed), from the
   804 elements of [-10, 10]^3 whose ideals factor over those primes. So Cl = <[p5]> and h <= 2.
E. The points: 389a1 (-1, 1), (0, 0); 5077a1 (-2, 3), (-1, 3), (0, 2). Each alpha_P has norm 16 (2y + 1)^2,
   even valuation at every prime of K (factorised exactly), and sign vector (+,+,+) or (+,-,-) at the three
   real roots (exact). The 2^r classes of products are distinct: each nonempty product is a non-square,
   certified by a degree-one prime at which it is a quadratic non-residue.
F. h(K_20308) = 2: if h were odd, every class of A(empty, 2) of square norm would be a unit class of norm 1, and
   there are at most 4 of those (Dirichlet: U = {+-1} x Z^2), against the 8 point classes. With D, h = 2.
G. Units: two norm-1 units (from a box and from quotients of elements with equal ideals); with -1 they give the
   8 classes of U/U^2 (non-residue certificates). On U the sign map to {+-1}^3 has image +-(+,+,+), +-(+,-,-)
   (order 4) in both fields, so h+ = 2h: Cl+ = Z/2 and (Z/2)^2 (p5^2 has a totally positive generator).
   For 37a1's field the sign map is onto and Cl+ = 1, which is why the real cut there removes a class.
   On the three rungs, dim Sel_2 = 1 + rk_2 Cl+(K) (an observation, recorded in the ledger).
H. The class of each point: 389a1, both point classes are unit classes; 5077a1, the class of (0, 2) is
   -2 theta, with (-2 theta) = (p2^2 p5)^2 and [p2^2 p5] = [p5] the nontrivial class: the point sees Cl[2].
I. Conclusion. With Sel_2 <= A(empty, 2) cap ker N (TauCeti's `selmerGroup₂_le_selmerGroupA`, S the place
   above 2, and the parity at 2 of stage 9(b); the local images at 389 and 5077 are unramified because those
   primes divide disc f exactly once) and #(A(empty, 2) cap ker N) = 4 #Cl[2]:
   #Sel_2(389a1) <= 4 and #Sel_2(5077a1) <= 8. The point classes fill these groups, so
   rank 389a1 = 2, rank 5077a1 = 3, Sel_2 = mu(E(Q)) and Sha[2] = 0 for both.

Needs mpmath (scripts/requirements.txt; only to locate square roots, which are then checked
exactly, and for printing). Exits 0 on success.
"""
from fractions import Fraction as Fr
from itertools import product, combinations
import mpmath as mp

mp.mp.dps = 50

ONE, T, T2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def disc_monic(a, b, c):
    """Discriminant of x^3 + a x^2 + b x + c."""
    return a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * c - 27 * c * c + 18 * a * b * c


def is_prime(n):
    if n < 2:
        return False
    k = 2
    while k * k <= n:
        if n % k == 0:
            return False
        k += 1
    return True


def vp_int(n, p):
    n = abs(n)
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def factor_int(n):
    n, out, k = abs(n), {}, 2
    while k * k <= n:
        while n % k == 0:
            out[k] = out.get(k, 0) + 1
            n //= k
        k += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


PRIMES = [p for p in range(3, 3000) if is_prime(p)]


class Cubic:
    """K = Q(theta), g(theta) = theta^3 + a theta^2 + b theta + c = 0, elements as triples in the basis
    1, theta, theta^2 (integral: O_K = Z[theta] is asserted in block B)."""

    def __init__(self, name, a, b, c):
        self.name, self.a, self.b, self.c = name, a, b, c
        self.disc = disc_monic(a, b, c)
        self.br = self.brackets()
        self.roots_mp = [(mp.mpf(l.numerator) / l.denominator + mp.mpf(u.numerator) / u.denominator) / 2
                         for l, u in self.br]
        self._primes = {}

    # ---------------- arithmetic
    def g(self, x):
        return x ** 3 + self.a * x ** 2 + self.b * x + self.c

    def dg(self, x):
        return 3 * x ** 2 + 2 * self.a * x + self.b

    def mul(self, u, v):
        a, b, c = self.a, self.b, self.c
        w = [0] * 5
        for i in range(3):
            for j in range(3):
                w[i + j] += u[i] * v[j]
        # theta^4 = (a^2 - b) theta^2 + (ab - c) theta + ac;  theta^3 = -a theta^2 - b theta - c
        w[2] += (a * a - b) * w[4]
        w[1] += (a * b - c) * w[4]
        w[0] += a * c * w[4]
        w[2] += -a * w[3]
        w[1] += -b * w[3]
        w[0] += -c * w[3]
        return (w[0], w[1], w[2])

    def prod(self, xs):
        r = ONE
        for x in xs:
            r = self.mul(r, x)
        return r

    def matrix(self, u):
        cols = [self.mul(u, e) for e in (ONE, T, T2)]
        return [[cols[j][i] for j in range(3)] for i in range(3)]

    def norm(self, u):
        return det3(self.matrix(u))

    def div(self, u, v):
        """u / v as a triple of Fractions (solve M_v w = u by Cramer)."""
        M = self.matrix(v)
        d = det3(M)
        assert d != 0
        out = []
        for k in range(3):
            Mk = [row[:] for row in M]
            for i in range(3):
                Mk[i][k] = u[i]
            out.append(Fr(det3(Mk), d))
        return tuple(out)

    @staticmethod
    def ev(u, x):
        return u[0] + u[1] * x + u[2] * x * x

    # ---------------- the real places, exactly
    def brackets(self):
        B = 1 + max(abs(self.a), abs(self.b), abs(self.c))
        pts = [Fr(k, 8) for k in range(-8 * B, 8 * B + 1)]
        found = []
        for l, u in zip(pts, pts[1:]):
            assert self.g(l) != 0
            if self.g(l) * self.g(u) < 0:
                found.append((l, u))
        assert len(found) == 3
        out = []
        for l, u in found:
            for _ in range(130):
                m = (l + u) / 2
                gm = self.g(m)
                assert gm != 0
                if self.g(l) * gm < 0:
                    u = m
                else:
                    l = m
            out.append((l, u))
        return out

    def signs(self, u):
        """Signs of u at the three real roots (increasing), exact: on [l, r], |u(x) - u(l)| <= (r - l) D."""
        out = []
        for l, r in self.br:
            D = abs(u[1]) + abs(u[2]) * (abs(l) + abs(r))
            ul = self.ev(u, l)
            assert abs(ul) > (r - l) * D
            out.append(1 if ul > 0 else -1)
        return tuple(out)

    # ---------------- squares
    def sqrt(self, u):
        """An exact square root of u in Z[theta], or None (located numerically, verified exactly)."""
        if any(s < 0 for s in self.signs(u)):
            return None
        vals = [self.ev(u, t) for t in self.roots_mp]
        V = mp.matrix([[1, t, t * t] for t in self.roots_mp])
        for s in product((1, -1), repeat=3):
            x = mp.lu_solve(V, mp.matrix([s[i] * mp.sqrt(vals[i]) for i in range(3)]))
            w = tuple(int(mp.nint(x[i])) for i in range(3))
            if self.mul(w, w) == tuple(u):
                return w
        return None

    def simple_roots_mod(self, p):
        return [r for r in range(p) if self.g(r) % p == 0 and self.dg(r) % p != 0]

    def nonsquare_witness(self, u):
        """(p, r): r a simple root of g mod p with u(r) a quadratic non-residue mod p. Then u is not a square
        in O_K = Z[theta] (the map Z[theta] -> F_p, theta -> r, is a ring map), hence not in K."""
        for p in PRIMES:
            if self.disc % p == 0:
                continue
            for r in self.simple_roots_mod(p):
                v = self.ev(u, r) % p
                if v and pow(v, (p - 1) // 2, p) == p - 1:
                    return (p, r)
        return None

    # ---------------- prime ideals (Kummer-Dedekind, O_K = Z[theta])
    def primes_above(self, p):
        """List of prime ideals above p as dicts: key, p, f, e, root (f = 1) or poly (f = 2)."""
        if p in self._primes:
            return self._primes[p]
        roots = [r for r in range(p) if self.g(r) % p == 0]
        out = []
        if p == 2:
            assert self.a % 2 == 0 and self.b % 2 == 0 and self.c % 2 == 0 and self.c % 4 != 0  # Eisenstein
            out = [dict(key=(2, 1, 0), p=2, f=1, e=3, root=0)]
        elif not roots:
            out = [dict(key=(p, 3), p=p, f=3, e=1)]
        else:
            simple = [r for r in roots if self.dg(r) % p != 0]
            multiple = [r for r in roots if self.dg(r) % p == 0]
            if len(simple) == 3:
                out = [dict(key=(p, 1, r), p=p, f=1, e=1, root=r) for r in simple]
            elif len(simple) == 1 and not multiple:
                r = simple[0]
                # g = (x - r)(x^2 + s x + t) mod p
                s = (self.a + r) % p
                t = (self.b + r * s) % p
                assert (self.c + r * t) % p == 0
                out = [dict(key=(p, 1, r), p=p, f=1, e=1, root=r),
                       dict(key=(p, 2, s, t), p=p, f=2, e=1, poly=(s, t))]
            elif len(simple) == 1 and len(multiple) == 1:
                assert self.disc % p == 0 and self.disc % (p * p) != 0
                out = [dict(key=(p, 1, multiple[0]), p=p, f=1, e=2, root=multiple[0]),
                       dict(key=(p, 1, simple[0]), p=p, f=1, e=1, root=simple[0])]
            else:
                raise AssertionError("unexpected factorisation mod %d" % p)
        assert sum(P["e"] * P["f"] for P in out) == 3
        self._primes[p] = out
        return out

    def hensel(self, r, p, k):
        """The p-adic root of g congruent to the simple root r, modulo p^k."""
        m, x = p, r % p
        while m < p ** k:
            m = min(m * m, p ** k)
            x = (x - self.g(x) * pow(self.dg(x), -1, m)) % m
        assert self.g(x) % p ** k == 0
        return x

    def factor(self, u):
        """The factorisation of the ideal (u), u != 0 in Z[theta], as {key: exponent} (exponents > 0)."""
        n = self.norm(u)
        assert n != 0
        out = {}
        for p, k in factor_int(n).items():
            Ps = self.primes_above(p)
            vals = {}
            simple_lin = [P for P in Ps if P["f"] == 1 and P["e"] == 1]
            for P in simple_lin:
                K = k + 2
                x = self.hensel(P["root"], p, K)
                v = vp_int(self.ev(u, x) % p ** K or p ** K, p)
                assert v < K
                vals[P["key"]] = v
            rest = [P for P in Ps if P not in simple_lin]
            if rest:
                assert len(rest) == 1
                P = rest[0]
                left = k - sum(vals.values())
                assert left % P["f"] == 0
                vals[P["key"]] = left // P["f"]
            assert sum(vals[P["key"]] * P["f"] for P in Ps) == k
            out.update({key: v for key, v in vals.items() if v})
        return out


# ---------------------------------------------------------------- A. the curves


def invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


CURVES = {
    "389a1": dict(ainv=(0, 1, 1, -2, 0), q=389, gabc=(2, -8, 2), points=[(-1, 1), (0, 0)]),
    "5077a1": dict(ainv=(0, 0, 1, -7, 6), q=5077, gabc=(0, -28, 50), points=[(-2, 3), (-1, 3), (0, 2)]),
}

for name, C in CURVES.items():
    a1, a2, a3, a4, a6 = C["ainv"]
    assert invariants(*C["ainv"]) == C["q"] and is_prime(C["q"])
    f = (Fr(a2), Fr(a4), Fr(a6) + Fr(1, 4))                      # f = x^3 + a2 x^2 + a4 x + a6 + 1/4
    assert disc_monic(*f) == Fr(C["q"], 16)
    ga, gb, gc = C["gabc"]
    assert (ga, gb, gc) == (2 * f[0], 4 * f[1], 8 * f[2])        # g(theta) = 8 f(theta / 2)
    for x in [Fr(k, 5) for k in range(-15, 16)]:
        lhs = 8 * (x ** 3 + f[0] * x ** 2 + f[1] * x + f[2])
        assert lhs == (2 * x) ** 3 + ga * (2 * x) ** 2 + gb * (2 * x) + gc
    assert disc_monic(ga, gb, gc) == 4 * C["q"]
    for (x, y) in C["points"]:
        assert y * y + y == x ** 3 + a2 * x * x + a4 * x + a6
print("A. 389a1: Delta = 389, disc f = 389/16; 5077a1: Delta = 5077, disc f = 5077/16 (both prime);"
      " theta = 2x gives g = theta^3 + 2 theta^2 - 8 theta + 2 and theta^3 - 28 theta + 50; the points lie on"
      " the curves")

# ---------------------------------------------------------------- B. the fields
FIELDS = {name: Cubic("K_%d" % (4 * C["q"]), *C["gabc"]) for name, C in CURVES.items()}
for name, K in FIELDS.items():
    q = CURVES[name]["q"]
    assert all(K.g(d) != 0 for d in range(-abs(K.c), abs(K.c) + 1) if d != 0 and K.c % d == 0)
    assert K.c % 2 == 0 and K.a % 2 == 0 and K.b % 2 == 0 and K.c % 4 != 0      # Eisenstein at 2
    # index^2 divides disc = 4q; Eisenstein makes the index odd, and q is squarefree: index 1
    assert K.disc == 4 * q and K.disc > 0
    # associativity and the relation theta^3 = -a theta^2 - b theta - c
    assert K.mul(T, T2) == (-K.c, -K.b, -K.a)
    for u, v, w in [((1, 2, -1), (3, 0, 5), (-2, 7, 1)), ((0, 1, 1), (4, -3, 2), (1, 1, 1))]:
        assert K.mul(K.mul(u, v), w) == K.mul(u, K.mul(v, w)) and K.mul(u, v) == K.mul(v, u)
    for t in K.roots_mp:
        assert abs(K.g(t)) < mp.mpf(10) ** -30
M_BOUND = {}
for name, K in FIELDS.items():
    # Minkowski for a totally real cubic: N <= (3!/3^3) sqrt(d) iff 81 N^2 <= 4 d
    M_BOUND[name] = max(N for N in range(1, 100) if 81 * N * N <= 4 * K.disc)
assert M_BOUND == {"389a1": 8, "5077a1": 31}
print("B. O_K = Z[theta]: d = 1556 and 20308; real roots %s and %s; Minkowski (2/9) sqrt d = %s, %s:"
      " prime ideals of norm <= 8 and <= 31 generate the class groups"
      % ([mp.nstr(t, 8) for t in FIELDS["389a1"].roots_mp], [mp.nstr(t, 8) for t in FIELDS["5077a1"].roots_mp],
         mp.nstr(mp.mpf(2) / 9 * mp.sqrt(1556), 6), mp.nstr(mp.mpf(2) / 9 * mp.sqrt(20308), 6)))

# ---------------------------------------------------------------- C. the prime above 2
PI2 = {"389a1": T, "5077a1": (-2, 1, 0)}
for name, K in FIELDS.items():
    pi = PI2[name]
    assert K.norm(pi) == -2
    eta = K.div((2, 0, 0), K.prod([pi, pi, pi]))
    assert all(x.denominator == 1 for x in eta)
    eta = tuple(int(x) for x in eta)
    assert K.norm(eta) in (1, -1)                                 # 2 = eta pi^3
    assert K.factor(pi) == {(2, 1, 0): 1} and K.factor((2, 0, 0)) == {(2, 1, 0): 3}
    for u in product(range(-4, 5), repeat=3):
        if u != (0, 0, 0):
            assert K.factor(u).get((2, 1, 0), 0) == vp_int(K.norm(u), 2)
print("C. (2) = p2^3, p2 = (theta) in K_1556 and (theta - 2) in K_20308 (norm -2, 2 = unit * pi^3);"
      " v_p2 = v_2 o N on a box: square norm forces even valuation at p2")

# ---------------------------------------------------------------- D. class groups


def small_elements(K, B):
    out = {}
    for u in product(range(-B, B + 1), repeat=3):
        if u == (0, 0, 0):
            continue
        n = abs(K.norm(u))
        if n <= 5 * 31:
            out.setdefault(n, []).append(u)
    return out


def primes_up_to_norm(K, M):
    out = []
    for p in range(2, M + 1):
        if is_prime(p):
            out += [P for P in K.primes_above(p) if p ** P["f"] <= M]
    return out


CL = {}
# K_1556: every prime of norm <= 8 principal
K = FIELDS["389a1"]
small = small_elements(K, 6)
gens1556 = {}
for P in primes_up_to_norm(K, M_BOUND["389a1"]):
    Nm = P["p"] ** P["f"]
    hit = next(u for u in small.get(Nm, []) if K.factor(u) == {P["key"]: 1})
    gens1556[P["key"]] = hit
assert set(gens1556) == {(2, 1, 0), (3, 1, 1)}                   # 5 and 7 are inert, 3 = p3 q9 (norm 9 > 8)
assert [P["f"] for P in K.primes_above(5)] == [3] and [P["f"] for P in K.primes_above(7)] == [3]
CL["389a1"] = 1
print("D. K_1556: primes of norm <= 8 are p2 = (%s), p3 = (%s) (5 and 7 inert): h = 1"
      % (gens1556[(2, 1, 0)], gens1556[(3, 1, 1)]))

# K_20308: p5 = (5, theta); p5^2 principal; every prime of norm <= 31 principal or ~ p5
K = FIELDS["5077a1"]
P5 = (5, 1, 0)
assert [P["key"] for P in K.primes_above(5)] == [P5, (5, 2, 0, 2)]  # g = theta (theta^2 + 2) mod 5
beta = K.div(T, (-2, 1, 0))                                          # theta / (theta - 2)
assert all(x.denominator == 1 for x in beta)
beta = tuple(int(x) for x in beta)
assert K.norm(beta) == 25 and K.factor(beta) == {P5: 2}
assert K.factor(T) == {(2, 1, 0): 1, P5: 2}                          # (theta) = p2 p5^2
FB = primes_up_to_norm(K, M_BOUND["5077a1"])
FB_KEYS = [P["key"] for P in FB]
FB_P = sorted({P["p"] for P in FB})
assert len(FB_KEYS) == 13


def smooth_relations(K, B):
    """All (u, (u)) with u in [-B, B]^3 and (u) supported on the factor base."""
    out = []
    for u in product(range(-B, B + 1), repeat=3):
        if u == (0, 0, 0):
            continue
        m = abs(K.norm(u))
        for p in FB_P:
            while m % p == 0:
                m //= p
        if m == 1:
            fac = K.factor(u)
            if all(k in FB_KEYS for k in fac):
                out.append((u, fac))
    return out


RELS = smooth_relations(K, 10)
# Closure: [P] = [p5]^c(P), c in Z/2, deduced from a relation (u) = P * (primes already placed). Since
# [p5]^2 = 1 the exponents only matter modulo 2.
label, witness = {P5: 1}, {P5: None}
changed = True
while changed:
    changed = False
    for u, fac in RELS:
        unknown = [k for k in fac if k not in label]
        if len(unknown) == 1 and fac[unknown[0]] == 1:
            k = unknown[0]
            label[k] = sum(e * label[q] for q, e in fac.items() if q != k) % 2
            witness[k] = u
            changed = True
assert set(label) == set(FB_KEYS)                                    # Cl = <[p5]>, h <= 2
# consistency: every relation found has even total label (as it must if [p5] has order 2)
assert all(sum(e * label[q] for q, e in fac.items()) % 2 == 0 for _, fac in RELS)
n_odd = sum(label.values())
print("D. K_20308: p5 = (5, theta), p5^2 = (%s) = (theta / (theta - 2)); %d relations in [-10, 10]^3 place all"
      " 13 primes of norm <= 31 in <[p5]> (%d in the class of p5; e.g. p17 by %s, p31 by %s): Cl = <[p5]>,"
      " h <= 2" % (beta, len(RELS), n_odd, witness[(17, 1, 9)], witness[(31, 1, 9)]))

# ---------------------------------------------------------------- E. the points
CLASSES = {}
for name, C in CURVES.items():
    K = FIELDS[name]
    alphas = []
    for (x, y) in C["points"]:
        al = (4 * x, -2, 0)                                       # 2 (2x - theta)
        assert K.norm(al) == 16 * (2 * y + 1) ** 2
        fac = K.factor(al)
        assert all(v % 2 == 0 for v in fac.values())
        s = K.signs(al)
        assert s in ((1, 1, 1), (1, -1, -1))
        alphas.append(al)
    reps = {}
    for e in product((0, 1), repeat=len(alphas)):
        el = K.prod([al for al, k in zip(alphas, e) if k])
        if any(e):
            assert K.nonsquare_witness(el) is not None
        reps[e] = el
    # distinct classes: the quotient of two products is a product times a square, so non-square of every
    # nonempty product is exactly distinctness of the 2^r classes
    CLASSES[name] = (alphas, reps)
    print("E. %s: points %s; alpha_P = 2(2x - theta) has norm 16(2y+1)^2 = %s, factorisations %s, signs %s;"
          " the %d product classes are distinct (non-residue certificates)"
          % (name, C["points"], [K.norm(a) for a in alphas], [K.factor(a) for a in alphas],
             [K.signs(a) for a in alphas], len(reps)))

# ---------------------------------------------------------------- F. h(K_20308) = 2
# If h were odd: (alpha) = a^2 with a principal, alpha = u gamma^2, N u = 1. The norm-1 units modulo squares
# form a group of order at most 4 (U = {+-1} x Z^2, N(-1) = -1). Eight distinct classes exclude this.
assert len(CLASSES["5077a1"][1]) == 8 > 4
CL["5077a1"] = 2
print("F. h(K_20308) is even (8 point classes in A(empty, 2) cap ker N against <= 4 norm-1 unit classes);"
      " with D, h = 2")

# ---------------------------------------------------------------- G. units and the narrow class number
def unit_candidates(K, rels):
    """Norm-1 units: from a box, and as quotients u/v of elements with the same factorisation."""
    out = {u for u in product(range(-6, 7), repeat=3) if K.norm(u) == 1 and u != ONE}
    by_fac = {}
    for u, fac in rels:
        by_fac.setdefault(tuple(sorted(fac.items())), []).append(u)
    for us in by_fac.values():
        for v in us[1:4]:
            w = K.div(v, us[0])
            assert all(x.denominator == 1 for x in w)               # same ideal: the quotient is a unit
            w = tuple(int(x) for x in w)
            w = w if K.norm(w) == 1 else tuple(-x for x in w)
            assert K.norm(w) == 1
            if w != ONE:
                out.add(w)
    return sorted(out, key=lambda w: max(map(abs, w)))[:80]


UNITS = {}
for name, K in FIELDS.items():
    cand = unit_candidates(K, RELS if name == "5077a1" else [])
    found = None
    for e1, e2 in combinations(cand, 2):
        basis = [(-1, 0, 0), e1, e2]
        ok = True
        for e in product((0, 1), repeat=3):
            if any(e) and K.nonsquare_witness(K.prod([b for b, k in zip(basis, e) if k])) is None:
                ok = False
                break
        if ok:
            found = (e1, e2)
            break
    assert found is not None
    UNITS[name] = found
    basis = [(-1, 0, 0), *found]
    images = {tuple(a * b * c for a, b, c in zip(*[K.signs(x) if k else (1, 1, 1)
                                                    for x, k in zip(basis, e)]))
              for e in product((0, 1), repeat=3)}
    # sign map on U/U^2: image of order 4, namely +-(+,+,+) and +-(+,-,-), the signs E(R) allows, times -1
    assert images == {(1, 1, 1), (1, -1, -1), (-1, -1, -1), (-1, 1, 1)}
    print("G. %s: units %s, %s (norm 1); with -1 they span U/U^2 (order 8); the sign map on U has image"
          " +-(+,+,+), +-(+,-,-) of order 4: totally positive non-square units exist, h+ = h * 8/4 = %d"
          % (K.name, found[0], found[1], 2 * CL[name]))
# The narrow class group. 1 -> {+-1}^3 / sign(U) -> Cl+ -> Cl -> 1. K_1556: Cl+ = Z/2. K_20308: Cl+ has
# order 4 and p5^2 = (beta) with beta totally positive, so [p5]+ has order 2 and the sequence splits.
assert FIELDS["5077a1"].signs(beta) == (1, 1, 1)
# Across the rungs (37a1 from descent_37a.py: sign map onto, Cl+ = 1): dim Sel_2 = 1 + rk_2 Cl+(K).
print("G. Cl+(K_148) = 1, Cl+(K_1556) = Z/2, Cl+(K_20308) = (Z/2)^2 (beta = theta/(theta - 2) is totally"
      " positive): dim Sel_2 = 1 + rk_2 Cl+ on 37a1, 389a1, 5077a1 (1, 2, 3)")

# ---------------------------------------------------------------- H. the class of each point
for name, C in CURVES.items():
    K = FIELDS[name]
    alphas, reps = CLASSES[name]
    basis = [(-1, 0, 0), *UNITS[name]]
    unit_classes = {e: K.prod([b for b, k in zip(basis, e) if k]) for e in product((0, 1), repeat=3)}
    norm1 = {e: u for e, u in unit_classes.items() if K.norm(u) == 1}
    assert len(norm1) == 4
    desc = []
    for (x, y), al in zip(C["points"], alphas):
        hits = [e for e, u in norm1.items() if K.sqrt(K.mul(al, u)) is not None]
        if name == "389a1":
            assert len(hits) == 1
            desc.append("unit class %s" % (hits,))
        else:
            if (x, y) == (0, 2):
                assert al == (0, -2, 0) and hits == []
                fac = K.factor(al)
                assert fac == {(2, 1, 0): 4, P5: 2}               # (-2 theta) = (p2^2 p5)^2, [p2^2 p5] = [p5]
                desc.append("-2 theta = (p2^2 p5)^2, the nontrivial class of Cl[2]")
            elif hits:
                assert len(hits) == 1
                desc.append("unit class %s" % (hits,))
            else:
                hits2 = [e for e, u in norm1.items() if K.sqrt(K.prod([al, u, (0, -2, 0)])) is not None]
                assert len(hits2) == 1
                desc.append("unit class %s times [-2 theta]" % (hits2,))
    # every class of A(empty, 2) cap ker N is a point class: count
    total = 4 * (1 if name == "389a1" else 2)
    assert len(reps) == total
    print("H. %s: %s; the %d point classes are all of A(empty, 2) cap ker N (= 4 #Cl[2])"
          % (name, "; ".join("%s: %s" % (P, d) for P, d in zip(C["points"], desc)), total))

# ---------------------------------------------------------------- I. conclusion
print("I. #Sel_2(389a1) <= 4 = #mu(E(Q)) and #Sel_2(5077a1) <= 8 = #mu(E(Q)): rank 389a1 = 2, rank 5077a1 = 3,"
      " Sel_2 = E(Q)/2E(Q) and Sha[2] = 0 for both")
# ---------------------------------------------------------------- J. the Lean certificate for h(K_20308) <= 2
# TauTrack/Descent/Cubic20308.lean places every prime of norm <= 31 in {1, [Q]}, Q the prime of norm 5,
# using only linear elements a + b theta, whose norm is N(a, b) = a^3 - 28ab^2 - 50b^3.  Each row:
# (p, z = theta mod p, a, b, N(J)) with a + bz = 0 mod p and |N(a + b theta)| = p N(J).
g = lambda c: c**3 - 28 * c + 50
lnorm = lambda a, b: a**3 - 28 * a * b * b - 50 * b**3
assert all(lnorm(a, -1) == g(a) for a in range(-50, 51))            # N(a - theta) = g(a)
LEAN_ROWS = [(2, 0, -2, 1, 1), (7, 3, 3, -1, 1), (7, 5, 5, -1, 5), (7, 6, -5, 2, 5),
             (11, 10, -15, 7, 5), (13, 8, -5, -1, 5), (17, 9, -11, 5, 7), (23, 1, 1, -1, 1),
             (29, 11, -15, 4, 5), (31, 9, 13, 2, 11)]
roots = {p: [z for z in range(p) if g(z) % p == 0] for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)}
assert roots[3] == [] and roots[19] == [] and roots[5] == [0]                # 3, 19 inert; theta = 0 at Q
assert sorted((p, z) for p, z, *_ in LEAN_ROWS) == sorted((p, z) for p, zs in roots.items()
                                                           for z in zs if p != 5)
for p, z, a, b, m in LEAN_ROWS:
    assert (a + b * z) % p == 0 and abs(lnorm(a, b)) == p * m
assert all(q in (1, 5, 7, 11) for *_, q in LEAN_ROWS)                      # cofactors already placed
assert lnorm(5, -1) == 35 and 35 % 25 != 0                                 # Q is the only prime of norm 5
assert lnorm(0, 1) == -50 and lnorm(-2, 1) == -2                           # (theta) = (theta - 2) Q^2
assert 2 * 142.51 / 9 < 32 and 142.51**2 > 20308                           # Minkowski: N(I) <= 31
print("J. Lean certificate for h(K_20308) <= 2: the %d rows (p, z, a + b theta, N(J)) %s all check;"
      " (5 - theta) has norm 35, (theta) = (theta - 2) Q^2" % (len(LEAN_ROWS), LEAN_ROWS))
print("all assertions passed")
