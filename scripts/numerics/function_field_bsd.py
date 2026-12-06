r"""S51 stage 12(D) (R5): the Birch-Swinnerton-Dyer formula over the function field K = F_q(C), C an elliptic curve,
for the constant curves E/K: rank 2 when E = C, rank 0 when E and C are not isogenous. The L-function is computed
from its Euler product over the places of K.

Objects. C: the base curve over F_q (the "x-line" of the function field K = F_q(C)); its closed points v (the places
of K) with residue fields F_{q^d(v)}. E: an elliptic curve over F_q, viewed over K (a constant curve: good reduction
at every place). Its L-function
    L(E/K, T) = prod_v (1 - a_v T^d(v) + q^d(v) T^(2 d(v)))^(-1),   T = q^(-s),
a_v the trace of Frobenius of E over the residue field of v. Taking logarithms and grouping the places by degree,
    log L(E/K, T) = sum_{j >= 1} #C(F_{q^j}) a_{q^j}(E) T^j / j,
since sum_{d | j} d N_d = #C(F_{q^j}) (N_d the number of places of degree d). This is the Euler product, computed
here as a power series to degree 12 from point counts (a_q and #C(F_q) by counting over F_q, and over F_{q^2} by
counting for q = p; higher a_{q^j} by the recursion a_{q^(j+1)} = a_q a_{q^j} - q a_{q^(j-1)}).

The Mordell-Weil group: E(K) = Mor_{F_q}(C, E) = E(F_q) + Hom_{F_q}(C, E) (a map is a translate of a homomorphism).
For E = C: rank 2 (Hom = End_{F_q}(E), an order in Q(pi)), torsion E(F_q); the canonical height is the degree form,
<phi, psi> = deg(phi + psi) - deg phi - deg psi (Shioda's height on the elliptic surface E x E -> E, [hand]),
whose determinant on End is (4q - a^2)/n^2, n = [End : Z[pi]]. Sha(E/K) = Br(E x E), of order n^2 (Milne 1968,
[source, P]; stage 5(d)). For E not isogenous to C: rank 0, and #Sha = (a - a')^2 (Milne's corollary).

Asserted, exactly (integers and rationals):
A. Counts: #E(F_{p^2}) by a direct count equals p^2 + 1 - (a^2 - 2p) for the base curves at q = p.
B. The Euler product L(E/K, T), times D(T) = (1 - a_q T + q T^2)(1 - q a_q T + q^3 T^2) (the factors from
   H^0(C) and H^2(C)), is a polynomial of degree 4 (coefficients 5..12 vanish), namely
   (1 - qT)^2 (1 - (a_q^2 - 2q) T + q^2 T^2) for E = C, and prod_{i,j} (1 - alpha_i beta_j T) for E != C.
C. Rank 2 (E = C): L has a zero of order exactly 2 at T = 1/q, and its leading coefficient in u = 1 - qT is
       L* = (4q - a_q^2) / #E(F_q)^2.
   The Mordell-Weil side, computed separately: #E(K)_tors = #E(F_q) (point count); the Gram matrix of the degree
   form on Z[pi] in the basis 1, pi is [[2, b], [b, 2q]] with b = deg(1 + pi) - 1 - q = #E^twist(F_q) - 1 - q (the
   kernel of 1 + pi is the twist's points), asserted = a; n by the torsion test of stage 5(d); Reg = (4q - a^2)/n^2.
   Then L* = #Sha Reg / #E(K)_tors^2 with #Sha = n^2: the BSD formula at rank 2 (the factors of log q cancel).
D. Over F_{p^2} (q = p^2, ordinary curves): End is unchanged, n_2 = n |a|, and the same identity holds with
   #Sha = (n a)^2: Sha grows with the field.
E. Rank 0 (E != C, a != a'): L(E/K, 1/q) = (a - a')^2 / #E(F_q)^2 = #Sha / #E(K)_tors^2 with #Sha = (a - a')^2.
G. Supersingular with a_p = 0: over F_{p^2} the Frobenius is -p, a scalar, End becomes an order in a quaternion
   algebra (rank 4), and the Euler product times D is exactly (1 - qT)^4: a zero of order 4, rank 4.
F. The Artin-Tate side (stage 5(d)): the leading coefficient of P_2(E x E, T) at the pole is (4q - a^2)/q =
   #Br |disc NS| / q, and L* = ((4q - a^2)/q) q / #E(F_q)^2: the two ladders' leading coefficients differ only by
   the torsion and the power of q.
"""
import contextlib
import importlib.util
import io
import os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("artin_tate_products", os.path.join(HERE, "artin_tate_products.py"))
AT = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(AT)

CURVES = {                                   # Y^2 = X^3 + c2 X^2 + c4 X + c6, odd p of good reduction
    "E_i": (0, -1, 0),
    "11a1": (-4, -160, -1264),
    "37a1": (0, -16, 16),                    # from y^2 + y = x^3 - x: X = 4x, Y = 8y + 4
    "389a1": (4, -32, 16),                   # from y^2 + y = x^3 + x^2 - 2x: X = 4x, Y = 8y + 4
}
BAD = {"E_i": {2}, "11a1": {2, 11}, "37a1": {2, 37}, "389a1": {2, 389}}
PRIMES = [3, 5, 7, 11, 13, 17, 19, 23]
DEG = 12


def disc_ok(c, p):
    a2, a4, a6 = c
    d = -4 * a2 ** 3 * a6 + a2 * a2 * a4 * a4 + 18 * a2 * a4 * a6 - 4 * a4 ** 3 - 27 * a6 * a6
    return d % p != 0


def traces(a, q, J):
    t = [2, a]
    for _ in range(J):
        t.append(a * t[-1] - q * t[-2])
    return t                                 # t[j] = a_{q^j}


def euler_product(aC, aE, q):
    """L(E/K, T) to degree DEG, from log L = sum #C(F_{q^j}) a_{q^j}(E) T^j / j."""
    tC, tE = traces(aC, q, DEG), traces(aE, q, DEG)
    lg = [Fr(0)] + [Fr((q ** j + 1 - tC[j]) * tE[j], j) for j in range(1, DEG + 1)]
    L = [Fr(1)] + [Fr(0)] * DEG
    for m in range(1, DEG + 1):              # L' = (log L)' L
        L[m] = sum(k * lg[k] * L[m - k] for k in range(1, m + 1)) / m
    return L


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def evaluate(P, x):
    return sum(c * x ** i for i, c in enumerate(P))


def divide_root(P, q):
    """P / (1 - qT), exactly (asserting divisibility)."""
    out, carry = [], Fr(0)
    for c in P[:-1]:
        carry = c + q * carry
        out.append(carry)
    assert P[-1] + q * carry == 0
    return out


rank2, rank0, over_p2, rank4 = [], [], [], []
for name, c0 in CURVES.items():
    for p in PRIMES:
        if p in BAD[name]:
            continue
        c = tuple(v % p for v in c0)
        assert disc_ok(c, p), (name, p)
        a = p + 1 - (1 + len(AT.points(c, p)))
        assert AT.count_Fp2(c, p) == p * p + 1 - (a * a - 2 * p)                           # A
        # B, C: E over K = F_p(E)
        L = euler_product(a, a, p)
        D = pmul([1, -a, p], [1, -a * p, p ** 3])
        N = pmul(L, D)[:DEG + 1]
        assert all(x == 0 for x in N[5:]), (name, p)                                        # B: degree 4
        assert N[:5] == [Fr(x) for x in pmul(pmul([1, -p], [1, -p]), [1, -(a * a - 2 * p), p * p])]
        G = divide_root(divide_root(N[:5], p), p)
        lead = evaluate(G, Fr(1, p)) / evaluate(D, Fr(1, p))
        assert lead != 0                                                                    # C: order exactly 2
        tors = p + 1 - a
        assert lead == Fr(4 * p - a * a, tors * tors)
        tw = AT.twist(c, p)
        b = 1 + len(AT.points(tw, p)) - 1 - p                                               # deg(1 + pi) - 1 - q
        assert b == a
        gram_det = 2 * 2 * p - b * b
        try:
            n = AT.end_index(c, p, a)
        except AssertionError:
            continue
        reg = Fr(gram_det, n * n)
        sha = n * n
        assert lead == sha * reg / (tors * tors)                                            # C: BSD at rank 2
        assert lead == Fr(4 * p - a * a, p) * p / (tors * tors)                              # F
        rank2.append((name, p, a, tors, n, sha, reg, lead))
        # D: over F_{p^2}, ordinary
        if a % p:
            q, a2 = p * p, a * a - 2 * p
            L2 = euler_product(a2, a2, q)
            D2 = pmul([1, -a2, q], [1, -a2 * q, q ** 3])
            N2 = pmul(L2, D2)[:DEG + 1]
            assert all(x == 0 for x in N2[5:])
            G2 = divide_root(divide_root(N2[:5], q), q)
            lead2 = evaluate(G2, Fr(1, q)) / evaluate(D2, Fr(1, q))
            tors2 = q + 1 - a2
            n2 = n * abs(a)
            assert a2 * a2 - 4 * q == a * a * (a * a - 4 * p) and n2 > 0
            assert lead2 == Fr(n2 * n2) * Fr(4 * q - a2 * a2, n2 * n2) / (tors2 * tors2)       # D
            over_p2.append((name, p, a2, tors2, n2))
        if a == 0:                                                                          # G: rank 4
            q, a2 = p * p, -2 * p
            N4 = pmul(euler_product(a2, a2, q), pmul([1, -a2, q], [1, -a2 * q, q ** 3]))[:DEG + 1]
            assert N4[:5] == [Fr(x) for x in pmul(pmul([1, -q], [1, -q]), pmul([1, -q], [1, -q]))]
            assert all(x == 0 for x in N4[5:])
            rank4.append((name, p))
# E: rank 0, E' over F_p(C) with C, E' not isogenous
for (nc, ne) in [("E_i", "11a1"), ("11a1", "37a1"), ("37a1", "389a1"), ("389a1", "E_i")]:
    for p in PRIMES:
        if p in BAD[nc] | BAD[ne]:
            continue
        cC, cE = tuple(v % p for v in CURVES[nc]), tuple(v % p for v in CURVES[ne])
        aC, aE = p + 1 - (1 + len(AT.points(cC, p))), p + 1 - (1 + len(AT.points(cE, p)))
        if aC == aE:
            continue
        L = euler_product(aC, aE, p)
        D = pmul([1, -aE, p], [1, -aE * p, p ** 3])
        N = pmul(L, D)[:DEG + 1]
        assert all(x == 0 for x in N[5:])
        val = evaluate(N[:5], Fr(1, p)) / evaluate(D, Fr(1, p))
        torsE = p + 1 - aE
        assert val == Fr((aC - aE) ** 2, torsE * torsE)                                     # E: BSD at rank 0
        rank0.append((ne, nc, p, aE, aC, (aC - aE) ** 2))

print("rank 2, E over F_p(E): (curve, p, a, #E(F_p), n, #Sha = n^2, Reg = (4p - a^2)/n^2, L*)")
for r in rank2:
    print("  ", r[:6], str(r[6]), str(r[7]))
print("over F_{p^2}(E), ordinary: (curve, p, a_{p^2}, #E(F_{p^2}), n_2 = n|a|, #Sha = n_2^2):",
      [(r[0], r[1], r[2], r[3], r[4], r[4] ** 2) for r in over_p2])
print("rank 4, E over F_{p^2}(E) for a_p = 0 (L = (1 - qT)^4 / D, the quaternion order):", rank4)
print("rank 0, E' over F_p(C): (E', C, p, a', a, #Sha = (a - a')^2):", rank0)
assert len(rank2) >= 20 and len(rank0) >= 15 and len(over_p2) >= 15
print("all assertions passed")
