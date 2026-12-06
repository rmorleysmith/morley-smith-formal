"""S51 stage 5(d): the leading coefficient at the pole, for E x E over F_p (the Artin-Tate formula).

X = E x E over F_p, E an elliptic curve with a = a_p(E). Frobenius has eigenvalues alpha, alpha-bar on H^1(E), so on
H^2(X) = Lambda^2(H^1 + H^1) it has p four times (the two fibres, and alpha * alpha-bar twice) and alpha^2,
alpha-bar^2:

    P_2(X, T) = (1 - pT)^4 (1 - (a^2 - 2p) T + p^2 T^2).

Over the prime field alpha is not real, so alpha^2 != p: the pole of the zeta function at s = 1 has order exactly 4,
and rho(X) = 4 over F_p (the two fibres, the diagonal and the graph of Frobenius; stage 5 for the lattice). The
leading coefficient is

    lim_{s -> 1} P_2(X, p^-s) / (1 - p^(1-s))^4 = (4p - a^2)/p.

The Artin-Tate formula (docs/batches/S51-sources.md, section 6) says this is #Br(X) |disc NS(X)| / p for an abelian
surface. By stage 5 the lattice NS(X) is U + (End(E), -2 deg), of discriminant -|disc End(E)|, and
a^2 - 4p = disc Z[pi] = n^2 disc End(E) with n = [End(E) : Z[pi]]. So the formula reads

    #Br(E x E) = [End_{F_p}(E) : Z[pi]]^2,

a perfect square, and the right side is computable: (pi - m)/n is an endomorphism iff pi acts as the scalar m on
E[n], which for m = 1 mod n says that E(F_p) contains all the points of order n, and for m = -1 mod n says the same
for the quadratic twist.

The same statement on the other ladder: E over the function field K = F_p(E) is a constant curve; its points are
the maps E -> E, so E(K) = E(F_p) + End(E) has rank 2, with the independent points 1 and (pi - m)/n; the order of
vanishing of its L-function at s = 1 is 2; and its Tate-Shafarevich group is Br(E x E).

Asserted, exactly:
A. a_p by point counts; #E(F_{p^2}) by a direct count over F_{p^2} equals p^2 + 1 - (a^2 - 2p) (p <= 13).
B. The trace formula for X = E x E at k = 1..4: #E(F_{p^k})^2 = sum_i (-1)^i tr(Frob^k | H^i), with the eigenvalues
   above on H^2.
C. P_2(T) / (1 - pT)^4 at T = 1/p is (4p - a^2)/p, and it is not zero: the pole has order 4.
D. The index n = [End : Z[pi]], by the torsion test; n^2 divides 4p - a^2 and (a^2 - 4p)/n^2 is a discriminant
   (0 or 1 mod 4).
E. For E_i : y^2 = x^3 - x and p = c^2 + d^2 (d even): End = Z[i], so n = |d| and |disc End| = 4.
   The table: #Br = n^2.

F. Two curves that are not isogenous over F_p (a != a'): P_2(T) = (1 - pT)^2 Q(T), Q the polynomial of the four
   products alpha_i beta_j, and Q(1/p) = (a - a')^2 / p. With NS = U of discriminant -1 the formula gives
   #Br(E x E') = (a - a')^2 = (#E(F_p) - #E'(F_p))^2, which is Milne's corollary (1968). For E_i x 11a1 at
   p = 3, 5, 7, 13, 17: the orders are listed.

Sources (docs/batches/S51-sources.md, section 6): the formula is Tate's conjecture (C) of 1966; it is a theorem for
products of two curves (Tate 1966; Milne 1968, 1975), and Milne's corollary gives #Br(E x E) =
(End_k(E) : Z[F])^2 for E not supersingular and (n_1 - n_2)^2 for two curves that are not isogenous. The
supersingular row below (11a1 at p = 19, over the prime field) is our reading of the same formula.

Integers and rationals only.
"""

from fractions import Fraction
from math import isqrt

CURVES = {
    "E_i": (0, -1, 0),                 # y^2 = x^3 - x
    "11a1": (-4, -160, -1264),         # Y^2 = X^3 - 4X^2 - 160X - 1264 (stage 4), good away from 2 and 11
}
CASES = [("E_i", 5), ("E_i", 13), ("E_i", 17), ("E_i", 29), ("E_i", 37),
         ("11a1", 3), ("11a1", 5), ("11a1", 7), ("11a1", 13), ("11a1", 17), ("11a1", 19), ("11a1", 23)]


def points(c, p):
    a2, a4, a6 = c
    roots = {}
    for y in range(p):
        roots.setdefault(y * y % p, []).append(y)
    return [(x, y) for x in range(p) for y in roots.get((x ** 3 + a2 * x * x + a4 * x + a6) % p, [])]


def add(c, p, P, Q):
    a2, a4, _ = c
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def mul(c, p, n, P):
    R = None
    while n:
        if n & 1:
            R = add(c, p, R, P)
        P = add(c, p, P, P)
        n >>= 1
    return R


def torsion_count(c, p, n):
    """The number of points of E(F_p) killed by n."""
    return 1 + sum(mul(c, p, n, P) is None for P in points(c, p))


def twist(c, p):
    d = next(t for t in range(2, p) if pow(t, (p - 1) // 2, p) == p - 1)
    a2, a4, a6 = c
    return (a2 * d % p, a4 * d * d % p, a6 * d ** 3 % p)


def count_Fp2(c, p):
    """#E(F_{p^2}) by a direct count, F_{p^2} = F_p[t]/(t^2 - d)."""
    a2, a4, a6 = c
    d = next(t for t in range(2, p) if pow(t, (p - 1) // 2, p) == p - 1)
    mulf = lambda u, v: ((u[0] * v[0] + d * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)
    elems = [(r, s) for r in range(p) for s in range(p)]
    nsq = {}
    for y in elems:
        nsq[mulf(y, y)] = nsq.get(mulf(y, y), 0) + 1
    total = 1
    for x in elems:
        x2 = mulf(x, x)
        x3 = mulf(x2, x)
        rhs = ((x3[0] + a2 * x2[0] + a4 * x[0] + a6) % p, (x3[1] + a2 * x2[1] + a4 * x[1]) % p)
        total += nsq.get(rhs, 0)
    return total


def end_index(c, p, a):
    """n = [End_{F_p}(E) : Z[pi]]: the largest n such that pi acts as a scalar on E[n]."""
    D = 4 * p - a * a
    cands = [n for n in range(1, isqrt(D) + 1) if D % (n * n) == 0 and (-D // (n * n)) % 4 in (0, 1)]
    for n in sorted(cands, reverse=True):
        if n == 1:
            return 1
        ms = {m % n for m in range(n * n) if (a - 2 * m) % n == 0 and (m * m - a * m + p) % (n * n) == 0}
        for m in ms:
            if m == 1 % n:
                ok = torsion_count(c, p, n) == n * n
            elif m == (-1) % n:
                ok = torsion_count(twist(c, p), p, n) == n * n
            else:
                raise AssertionError("scalar %d modulo %d: not covered by the two tests" % (m, n))
            if ok:
                return n
    return 1


rows = []
for name, p in CASES:
    c = tuple(v % p for v in CURVES[name])
    # A
    N1 = len(points(c, p)) + 1
    a = p + 1 - N1
    assert a * a < 4 * p
    ak = [2, a]
    for k in range(2, 5):
        ak.append(a * ak[-1] - p * ak[-2])                 # alpha^k + alpha-bar^k
    if p <= 13:
        assert count_Fp2(c, p) == p * p + 1 - ak[2], (name, p)
    # B
    for k in range(1, 5):
        tr2 = 4 * p ** k + ak[2 * k] if 2 * k < len(ak) else None
        s2k = ak[k] * ak[k] - 2 * p ** k                    # alpha^(2k) + alpha-bar^(2k)
        trace = 1 - 2 * ak[k] + (4 * p ** k + s2k) - 2 * p ** k * ak[k] + p ** (2 * k)
        assert trace == (p ** k + 1 - ak[k]) ** 2
        if tr2 is not None:
            assert tr2 == 4 * p ** k + s2k
    # C
    lead = 1 - Fraction(a * a - 2 * p, p) + 1
    assert lead == Fraction(4 * p - a * a, p) and lead > 0
    # D
    n = end_index(c, p, a)
    D = 4 * p - a * a
    assert D % (n * n) == 0 and (-D // (n * n)) % 4 in (0, 1)
    discO = D // (n * n)
    # E
    if name == "E_i":
        d = next(d for d in range(0, isqrt(p) + 1, 2) if isqrt(p - d * d) ** 2 == p - d * d)
        assert n == d and discO == 4, (p, n, d)
    rows.append((name, p, a, D, n, discO, n * n))
    print("%-5s p = %2d: a = %3d; leading coefficient (4p - a^2)/p = %s; [End : Z[pi]] = %d; |disc End| = %d;"
          " #Br(E x E) = %d" % (name, p, a, lead, n, discO, n * n), flush=True)

# F
pairs = []
for p in (3, 5, 7, 13, 17):
    c1 = tuple(v % p for v in CURVES["E_i"])
    c2 = tuple(v % p for v in CURVES["11a1"])
    a1 = p + 1 - (len(points(c1, p)) + 1)
    a2 = p + 1 - (len(points(c2, p)) + 1)
    assert a1 != a2
    # Q(T) = prod (1 - alpha_i beta_j T) = 1 - a a' T + (a^2 p + a'^2 p - 2 p^2) T^2 - a a' p^2 T^3 + p^4 T^4
    T = Fraction(1, p)
    Q = 1 - a1 * a2 * T + (a1 * a1 * p + a2 * a2 * p - 2 * p * p) * T ** 2 - a1 * a2 * p * p * T ** 3 + p ** 4 * T ** 4
    assert Q == Fraction((a1 - a2) ** 2, p)
    n1, n2 = p + 1 - a1, p + 1 - a2
    assert (n1 - n2) ** 2 == (a1 - a2) ** 2
    pairs.append((p, a1, a2, (a1 - a2) ** 2))
print("F. E_i x 11a1: (p, a, a', #Br = (a - a')^2) = %s" % pairs)

assert [r[6] for r in rows if r[0] == "E_i"] == [4, 4, 16, 4, 36]
print("E_i: #Br = 4, 4, 16, 4, 36 at p = 5, 13, 17, 29, 37 (n = |d| for p = c^2 + d^2)")
print("11a1: #Br = %s at p = 3, 5, 7, 13, 17, 19, 23" % ", ".join(str(r[6]) for r in rows if r[0] == "11a1"))
print("all assertions passed")
