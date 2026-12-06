"""S42 stage 8: the Fermat quartic fourfold Y : x0^4 + ... + x5^4 = 0 in P^5, explained.

Built on part E of s42_evidence.py (imported): the 960 planes {x_a = z1 x_b, x_c = z2 x_d, x_e = z3 x_f}
(a matching of {0..5} into three pairs, z_i^4 = -1), encoded over F_17, and common_dim(P, R), the dimension
of the intersection of the two planes as linear 3-spaces (3: equal, 2: a line, 1: a point, 0: disjoint).

A (stage 8(a)). The intersection numbers, a second way.
   1. Chern classes: for a plane P in a smooth hypersurface Y_d of degree d in P^5,
      c(N_{P/Y}) = (1 + h)^3 / (1 + d h), so P.P = c_2 = d^2 - 3d + 3;  for planes meeting along a line l,
      the excess bundle T_Y|_l / T_{P^3}|_l gives P.P' = (6 - d) - 4 = 2 - d.
      d = 4: 7 and -2. d = 3: 3 and -1, the values for cubic fourfolds.
   2. From the planes alone: the linear section Y n {x_a = z1 x_b, x_c = z2 x_d} is the union of the 4 planes
      with x_e = z x_f, so H^2 = P_1 + P_2 + P_3 + P_4 (720 such groups). Imposing H^2 . P = deg P = 1 for every
      plane P and every group gives three linear equations in the unknown values v_k of an intersection of
      common dimension k; with v_0 = 0 (disjoint planes) the only solution is v = (0, 1, -2, 7).
      Also: H^2 . H^2 = 4 = deg Y, and the sum of all 960 planes is 240 H^2.
B (stage 8(b)). The Galois character (142, 0, 42, 0), a second way.
   The characters of mu_4^6 / mu_4 for Y are a in {1,2,3}^6 with sum = 0 mod 4 (183 of them): levels 2, 3, 4
   occur 21, 141, 21 times. Level 3 is type (2,2). Weil: for p = 1 mod 4,
     #Y(F_p) = 1 + p + p^2 + p^3 + p^4 + sum_a j(a),  j(a) = g(chi^a1) ... g(chi^a6) / p,
   computed exactly from Jacobi sums (all 183 terms, all p = 1 mod 4 below 200, against the point count).
   For the 141 characters of level 3:  j(a) = p^2 (2/p)^{n_1(a)},  n_1(a) = the number of entries equal to 1.
   So Frobenius at p = 5 mod 8 (which acts on Q(zeta_8) as zeta_8 -> zeta_8^5, fixing i) acts on the class of
   a by (-1)^{n_1(a)}: it is defined over Q(i) iff n_1(a) is even (91 = 1 + 90 characters: shapes (2^6) and
   (1^2 3^2 2^2)), and over Q(zeta_8) otherwise (50 = 30 + 20: shapes (1 3 2^4) and (1^3 3^3)).
   For p = 3 mod 4, x^4 and x^2 take the same values: Y(F_p) is a non-split quadric, #Y = 1 + p + p^3 + p^4, and
   the one Frobenius-fixed character (2,2,2,2,2,2) has eigenvalue -p^2 (all others are swapped in pairs a, -a).
   Hence, with the class h^2,
     t(k) = 1 + chi_-4(k) + [k = 1 mod 4] sum over the other 140 of chi_8(k)^{n_1(a)} = (142, 0, 42, 0),
   which is the character computed geometrically from the planes in s42_evidence.py, part E.
C (stage 8(c)). The signs s = 21, 9. For the 21 characters of level 2 (type (3,1)):
     j(a) = p pi^2 (2/p)^{n_1(a)},  and for level 4 the conjugate p pibar^2 (2/p)^{n_3(a)},
   pi = -chi(-1) J(chi, chi) primary (stage 6(b)). So the 15 characters of shape (1^4 2^2) carry psi and the
   6 of shape (1^5 3) carry psi chi_8, and s(p) = 15 + 6 (2/p) = 21 (p = 1 mod 8), 9 (p = 5 mod 8).
D (stage 8(d)). L(H^4(Y), s) = zeta(s-2)^46 L(s-2, chi_-4)^46 L(s-2, chi_8)^25 L(s-2, chi_-8)^25
                             * L(eta(4z)^6, s-1)^15 L(eta(4z)^6 (x) chi_8, s-1)^6,
   as an identity of Euler factors (multisets of the 184 Frobenius eigenvalues) at every odd p < 1000.
   p = 1 mod 4: eigenvalues p^2 (the class h^2) and the 183 Jacobi-sum terms j(a), against the right side
   built from p = a^2 + b^2 (psi(pi) = pi^2, pi primary) without Jacobi sums. p = 3 mod 4: Frobenius swaps
   the eigenlines a, -a; Frob^2 acts on each by the Jacobi-sum term over F_(p^2), which is p^4 for all 183
   (exact, one pass over F_(p^2)); the fixed line (2,...,2) has eigenvalue g(eta)^6/p = -p^2. Pole order at
   s = 3: 46 over Q, 92 over Q(i), 142 over Q(zeta_8) (characters trivial on Gal(Q(zeta_8)/K)).
E (stage 8(e)). The plane lattice L (rank 142) has elementary divisors 1^100 2^2 4^4 8^30 16^4 32^2 and
   discriminant 2^126 (Aljovin-Movasati-Villaflor, Table 1): the 2-adic part by a Smith normal form of the
   960 x 960 Gram matrix over Z/2^8 (rows packed into integers), the odd part 1 because det(L) divides the
   determinant of every rank-142 principal minor and two such minors have coprime odd parts.
"""
import contextlib
import io
import os
import runpy
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
with contextlib.redirect_stdout(io.StringIO()):
    E = runpy.run_path(os.path.join(HERE, "s42_evidence.py"))   # part E, with its own assertions
planes, keys, common_dim, GEO_TRACE = E["planes"], E["keys"], E["common_dim"], E["trace"]
count_points = E["count_points"]
assert len(planes) == 960 and GEO_TRACE == {1: 142, 3: 0, 5: 42, 7: 0}

# ---------------------------------------------------------------- A1. Chern classes
def chern_planes(d):                                  # (1 + h)^3 / (1 + d h) to order h^2, on a plane
    num = [1, 3, 3]                                   # (1 + h)^3 truncated
    inv = [1, -d, d * d]                              # 1 / (1 + d h)
    c = [sum(num[i] * inv[k - i] for i in range(k + 1)) for k in range(3)]
    self_int = c[2]                                   # c_2(N_{P/Y})
    line_int = (6 - d) - 4                            # c_1(T_Y|l) - c_1(T_{P^3}|l)
    return self_int, line_int
assert chern_planes(4) == (7, -2) and chern_planes(3) == (3, -1)
assert all(chern_planes(d)[0] == d * d - 3 * d + 3 for d in range(1, 10))

# ---------------------------------------------------------------- A2. from the planes alone
group_of = {}
for idx, (mi, z) in enumerate(keys):
    for free in range(3):
        group_of.setdefault((mi, free, tuple(z[k] for k in range(3) if k != free)), []).append(idx)
groups = list(group_of.values())
assert len(groups) == 720 and all(len(g) == 4 for g in groups)
assert all(common_dim(planes[a], planes[b]) == 2 for g in groups for a in g for b in g if a != b)
patterns = Counter()
for g in groups:
    for P in range(960):
        patterns[tuple(sorted(common_dim(planes[P], planes[q]) for q in g))] += 1
assert set(patterns) == {(0, 0, 0, 1), (1, 1, 1, 2), (2, 2, 2, 3)}
# equations sum v_k = 1 over each pattern; with v_0 = 0:
v = {0: Fraction(0)}
v[1] = 1 - 3 * v[0]                                   # (0, 0, 0, 1)
v[2] = 1 - 3 * v[1]                                   # (1, 1, 1, 2)
v[3] = 1 - 3 * v[2]                                   # (2, 2, 2, 3)
assert v == {0: 0, 1: 1, 2: -2, 3: 7}
assert all(sum(v[k] for k in pat) == 1 for pat in patterns)
assert 4 * v[3] + 12 * v[2] == 4                      # (P1 + ... + P4)^2 = H^2 . H^2 = deg Y
# for each choice of the free pair the 240 groups partition the 960 planes: sum of all planes = 240 H^2
for free in range(3):
    part = [g for key, g in group_of.items() if key[1] == free]
    assert len(part) == 240 and sorted(P for g in part for P in g) == list(range(960))
print("A. P.P = c_2((1+h)^3/(1+dh)) = d^2 - 3d + 3 = 7, P.P' = (6 - d) - 4 = -2 (d = 4; cubic: 3, -1); "
      "and from H^2 = sum of 4 planes (720 groups), H^2.P = 1 forces (v_0, v_1, v_2, v_3) = (0, 1, -2, 7); "
      "sum of all planes = 240 H^2")

# ---------------------------------------------------------------- B. characters and Jacobi sums
def is_prime(n): return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
IPOW = [(1, 0), (0, 1), (-1, 0), (0, -1)]
def gmul(u, w): return (u[0] * w[0] - u[1] * w[1], u[0] * w[1] + u[1] * w[0])
def primitive_root(p):
    fac = [q for q in range(2, p) if (p - 1) % q == 0 and is_prime(q)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fac))
CH6 = [a for a in product((1, 2, 3), repeat=6) if sum(a) % 4 == 0]
def level(a): return sum(a) // 4
assert Counter(level(a) for a in CH6) == {2: 21, 3: 141, 4: 21}
LEVEL3 = [a for a in CH6 if level(a) == 3]
def shape(a): return tuple(sorted(a))
SHAPES = Counter(shape(a) for a in LEVEL3)
assert SHAPES == {(2, 2, 2, 2, 2, 2): 1, (1, 2, 2, 2, 2, 3): 30, (1, 1, 2, 2, 3, 3): 90, (1, 1, 1, 3, 3, 3): 20}
def weil_terms(p):                                    # {a: j(a)} for p = 1 mod 4, exact in Z[i]
    g = primitive_root(p); ind = [0] * p; x = 1
    for k in range(p - 1):
        ind[x] = k; x = x * g % p
    J = {}
    for r in (1, 2, 3):
        for s in (1, 2, 3):
            c = [0, 0, 0, 0]
            for t in range(2, p):
                c[(r * ind[t] + s * ind[(1 - t) % p]) % 4] += 1
            J[r, s] = (c[0] - c[2], c[1] - c[3])
    def j_of(a):
        coef, cur = (1, 0), None
        for r in a:                                   # g(r) g(s) = J(r, s) g(r + s), or chi^r(-1) p
            if cur is None:
                cur = r; continue
            if (cur + r) % 4:
                coef = gmul(coef, J[cur, r]); cur = (cur + r) % 4
            else:
                coef = gmul(gmul(coef, IPOW[(cur * ind[p - 1]) % 4]), (p, 0)); cur = None
        assert cur is None and coef[0] % p == 0 and coef[1] % p == 0
        return (coef[0] // p, coef[1] // p)
    return {a: j_of(a) for a in CH6}
def legendre2(p): return 1 if p % 8 in (1, 7) else -1
checked = 0
for p in [q for q in range(5, 200) if is_prime(q) and q % 4 == 1]:
    js = weil_terms(p)
    total = sum(v[0] for v in js.values())
    assert all(v[1] == 0 for v in [js[a] for a in LEVEL3])
    assert count_points(p) == 1 + p + p ** 2 + p ** 3 + p ** 4 + total, p     # Weil, all 183 terms
    sumim = sum(v[1] for v in js.values())
    assert sumim == 0
    for a in LEVEL3:
        assert js[a] == (p * p * legendre2(p) ** a.count(1), 0), (p, a)
    checked += 1
for p in [q for q in range(3, 200) if is_prime(q) and q % 4 == 3]:
    assert count_points(p) == 1 + p + p ** 3 + p ** 4, p                    # the non-split quadric
def chi_m4(k): return {1: 1, 3: -1, 5: 1, 7: -1}[k]
def chi_8(k): return {1: 1, 3: -1, 5: -1, 7: 1}[k]
others = [a for a in LEVEL3 if a != (2,) * 6]
t = {k: 1 + chi_m4(k) + (sum(chi_8(k) ** a.count(1) for a in others) if k % 4 == 1 else 0)
     for k in (1, 3, 5, 7)}
assert t == GEO_TRACE == {1: 142, 3: 0, 5: 42, 7: 0}
over_Qi = 1 + sum(1 for a in LEVEL3 if a.count(1) % 2 == 0)
assert over_Qi == 92 and (t[1] + t[5]) // 2 == 92 and sum(t.values()) // 4 == 46
print(f"B. 183 characters (levels 2, 3, 4: 21, 141, 21); #Y(F_p) = 1 + p + ... + p^4 + sum j(a) exactly "
      f"({checked} primes p = 1 mod 4 < 200); level 3: j(a) = p^2 (2/p)^(number of 1s)")
print("   shapes (2^6) 1, (1 2^4 3) 30, (1^2 2^2 3^2) 90, (1^3 3^3) 20: classes over Q(i) for an even number "
      "of 1s (1 + 90 = 91), over Q(zeta_8) otherwise (30 + 20 = 50)")
print("   t(k) = 1 + chi_-4(k) + [k = 1 mod 4] sum chi_8(k)^(n_1) = (142, 0, 42, 0) = the plane-lattice "
      "character; 46 / 92 / 142 classes over Q / Q(i) / Q(zeta_8)")

# ---------------------------------------------------------------- C. the signs s(p) = 21, 9
LEVEL2 = [a for a in CH6 if level(a) == 2]
LEVEL4 = [a for a in CH6 if level(a) == 4]
assert Counter(shape(a) for a in LEVEL2) == {(1, 1, 1, 1, 2, 2): 15, (1, 1, 1, 1, 1, 3): 6}
def jacobi_11(p):                                     # J(chi, chi) for the quartic character with chi(g) = i
    g = primitive_root(p); ind = [0] * p; x = 1
    for k in range(p - 1):
        ind[x] = k; x = x * g % p
    c = [0, 0, 0, 0]
    for t in range(2, p):
        c[(ind[t] + ind[(1 - t) % p]) % 4] += 1
    return (c[0] - c[2], c[1] - c[3])
for p in [q for q in range(5, 200) if is_prime(q) and q % 4 == 1]:
    js = weil_terms(p)
    J = jacobi_11(p); pi2 = gmul(J, J); pibar2 = (pi2[0], -pi2[1])
    for a in LEVEL2:
        assert js[a] == gmul((p * legendre2(p) ** a.count(1), 0), pi2), (p, a)
    for a in LEVEL4:
        assert js[a] == gmul((p * legendre2(p) ** a.count(3), 0), pibar2), (p, a)
    s_p = sum(legendre2(p) ** a.count(1) for a in LEVEL2)
    assert s_p == {1: 21, 5: 9}[p % 8]
print("C. type (3,1): j(a) = p pi^2 (2/p)^(number of 1s), type (1,3) the conjugate: the 15 characters "
      "(1^4 2^2) carry psi, the 6 characters (1^5 3) carry psi chi_8; s(p) = 15 + 6 (2/p) = 21, 9")

# ---------------------------------------------------------------- D. Euler factors and pole orders
def primary_pi(p):                                    # p = pi pibar, pi = a + bi primary (a odd, b even, a + b = 1 mod 4)
    for b in range(0, isqrt(p) + 1, 2):
        a2 = p - b * b; a = isqrt(a2)
        if a * a == a2 and a % 2:
            for aa, bb in ((a, b), (-a, b), (a, -b), (-a, -b)):
                if (aa + bb) % 4 == 1:
                    return (aa, bb)
    raise AssertionError(p)
def jacobi_fp2(p):                                    # all J(chi^r, chi^s) over F_{p^2}, p = 3 mod 4, t^2 = -1
    q = p * p
    def mul(u, w): return ((u[0] * w[0] - u[1] * w[1]) % p, (u[0] * w[1] + u[1] * w[0]) % p)
    def power(u, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    n = q - 1
    fac = [r for r in range(2, isqrt(n) + 2) if n % r == 0 and is_prime(r)]
    m = n
    for r in fac:
        while m % r == 0:
            m //= r
    if m > 1:
        fac.append(m)
    g = next((a, b) for a in range(p) for b in range(1, p)
             if all(power((a, b), n // r) != (1, 0) for r in fac))
    ci = bytearray(q)                                 # chi-index (exponent mod 4) of a + b t at a + b p
    x0, x1 = 1, 0; g0, g1 = g
    for k in range(n):
        ci[x0 + x1 * p] = k & 3
        x0, x1 = (x0 * g0 - x1 * g1) % p, (x0 * g1 + x1 * g0) % p
    assert (x0, x1) == (1, 0)
    joint = [[0] * 4 for _ in range(4)]
    for idx in range(q):
        a0, a1 = idx % p, idx // p
        if (a0, a1) in ((0, 0), (1, 0)):
            continue
        y = (1 - a0) % p + ((-a1) % p) * p
        joint[ci[idx]][ci[y]] += 1
    J = {}
    for r in (1, 2, 3):
        for s_ in (1, 2, 3):
            re = im = 0
            for u in range(4):
                for v in range(4):
                    w = IPOW[(r * u + s_ * v) % 4]
                    re += joint[u][v] * w[0]; im += joint[u][v] * w[1]
            J[r, s_] = (re, im)
    chim1 = ci[(p - 1) + 0 * p]
    return J, chim1
def weil_terms_q(J, chim1, q):
    def j_of(a):
        coef, cur = (1, 0), None
        for r in a:
            if cur is None:
                cur = r; continue
            if (cur + r) % 4:
                coef = gmul(coef, J[cur, r]); cur = (cur + r) % 4
            else:
                coef = gmul(gmul(coef, IPOW[(cur * chim1) % 4]), (q, 0)); cur = None
        assert cur is None and coef[0] % q == 0 and coef[1] % q == 0
        return (coef[0] // q, coef[1] // q)
    return {a: j_of(a) for a in CH6}
# multiplicities of the Galois representation H^4(Y) over Q (from B and C)
MULT = {"1": 46, "chi_-4": 46, "chi_8": 25, "chi_-8": 25}
CHAR = {"1": lambda p: 1, "chi_-4": lambda p: 1 if p % 4 == 1 else -1,
        "chi_8": legendre2, "chi_-8": lambda p: (1 if p % 4 == 1 else -1) * legendre2(p)}
N_PSI, N_PSI8 = 15, 6
n1, n3 = 0, 0
for p in [q for q in range(3, 1000) if is_prime(q)]:
    rhs = Counter()
    for name, mlt in MULT.items():                    # zeta(s-2)^46 L(s-2, chi_-4)^46 L(s-2, chi_8)^25 L(s-2, chi_-8)^25
        rhs[(CHAR[name](p) * p * p, 0)] += mlt
    if p % 4 == 1:
        a, b = primary_pi(p); pi = (a, b)
        psi_pi, psi_pibar = gmul(pi, pi), gmul((a, -b), (a, -b))    # psi(pi) = pi^2 for primary pi
        for e, cnt in ((1, N_PSI), (legendre2(p), N_PSI8)):         # L(eta(4z)^6, s-1)^15 L(eta(4z)^6 x chi_8, s-1)^6
            rhs[(e * p * psi_pi[0], e * p * psi_pi[1])] += cnt
            rhs[(e * p * psi_pibar[0], e * p * psi_pibar[1])] += cnt
        js = weil_terms(p)
        lhs = Counter(js.values()); lhs[(p * p, 0)] += 1           # the class h^2
        n1 += 1
    else:
        for cnt in (N_PSI, N_PSI8):                   # inert p: a_p = 0, det = -p^2: eigenvalues +-p, twisted: +-p^2
            rhs[(p * p, 0)] += cnt; rhs[(-p * p, 0)] += cnt
        J, chim1 = jacobi_fp2(p)
        assert chim1 % 4 == 0                         # chi(-1) = 1: chi is trivial on F_p^x
        jq = weil_terms_q(J, chim1, p * p)
        assert all(v == (p ** 4, 0) for v in jq.values()), p        # Frob^2 = p^4 on every eigenline
        lhs = Counter({(p * p, 0): 1, (-p * p, 0): 1})              # h^2, and (2,...,2) with g(eta)^6/p = -p^2
        pairs = {frozenset((a, tuple((-x) % 4 for x in a))) for a in CH6 if a != (2,) * 6}
        assert len(pairs) == 91
        for _ in pairs:                               # Frob swaps a, -a: roots of 1 - p^4 X^2
            lhs[(p * p, 0)] += 1; lhs[(-p * p, 0)] += 1
        n3 += 1
    assert sum(rhs.values()) == sum(lhs.values()) == 184
    assert lhs == rhs, p
# pole order at s = 3 over K with Galois group H <= (Z/8)^x: multiplicities of characters trivial on H
def pole_order(H): return sum(m for name, m in MULT.items() if all(CHAR[name](k) == 1 for k in H))
POLES = {"Q": pole_order((1, 3, 5, 7)), "Q(i)": pole_order((1, 5)), "Q(zeta_8)": pole_order((1,))}
assert POLES == {"Q": 46, "Q(i)": 92, "Q(zeta_8)": 142}
print(f"D. L(H^4(Y), s) = zeta(s-2)^46 L(s-2, chi_-4)^46 L(s-2, chi_8)^25 L(s-2, chi_-8)^25 "
      f"L(eta(4z)^6, s-1)^15 L(eta(4z)^6 x chi_8, s-1)^6: Euler factors equal (degree 184) at all "
      f"{n1 + n3} odd primes < 1000 ({n3} with F_(p^2) Jacobi sums)")
print(f"   pole order at s = 3: {POLES['Q']} / {POLES['Q(i)']} / {POLES['Q(zeta_8)']} over Q / Q(i) / Q(zeta_8)")

# ---------------------------------------------------------------- E. the discriminant of the plane lattice
# L = the Z-span of the 960 planes (rank 142, positive definite). With A : Z^960 -> L onto and M the Gram
# matrix of a basis of L, the plane Gram matrix is G = A^T M A and A^T is split injective, so the non-zero
# elementary divisors of G are those of M.
G = E["G"]
NP = 960
# (1) the 2-adic elementary divisors: Smith normal form over Z/2^8 with rows packed into one integer each
K, W = 8, 17                                          # 8-bit entries in 17-bit fields (room for products)
MOD = 1 << K
MASK_K = sum((MOD - 1) << (W * j) for j in range(NP))
ONES = sum(1 << (W * j) for j in range(NP))
def low_bits(v): return sum(((1 << (v + 1)) - 1) << (W * j) for j in range(NP))
rows = [sum((G[i][j] % MOD) << (W * j) for j in range(NP)) for i in range(NP)]
vals = []
for v in range(K):
    probe = low_bits(v)                               # an entry has valuation <= v iff one of its bits 0..v is set
    while True:
        r_idx = next((i for i, r in enumerate(rows) if r & probe), None)
        if r_idx is None:
            break
        r = rows.pop(r_idx)
        x = r & probe
        jcol = ((x & -x).bit_length() - 1) // W
        a = (r >> (W * jcol)) & (MOD - 1)
        assert a % (1 << v) == 0 and (a >> v) % 2 == 1
        uinv = pow(a >> v, -1, MOD)
        vals.append(v)
        for i, srow in enumerate(rows):
            c = (srow >> (W * jcol)) & (MOD - 1)
            if c:
                f = ((c >> v) * uinv) % MOD           # c is divisible by 2^v: v is the least valuation left
                fp = (f * r) & MASK_K
                rows[i] = (srow + ((fp ^ MASK_K) + ONES)) & MASK_K
assert all(r == 0 for r in rows)                      # everything left is 0 mod 2^8
assert len(vals) == 142                               # so all 142 non-zero divisors have valuation < 8
VALS = Counter(vals)
assert VALS == {0: 100, 1: 2, 2: 4, 3: 30, 4: 4, 5: 2}  # 1^100 2^2 4^4 8^30 16^4 32^2
assert sum(vals) == 126
# (2) the odd part: det(L) divides det G[B, B] for every set B of 142 planes independent over Q;
#     two such minors with coprime odd parts show that det(L) is a power of 2
PM = (1 << 61) - 1
def greedy_basis(order):
    piv, basis = [], []
    for i in order:
        vv = [x % PM for x in G[i]]
        for c, rr in piv:
            f = vv[c]
            if f:
                vv = [(x - f * y) % PM for x, y in zip(vv, rr)]
        c = next((c for c, x in enumerate(vv) if x), None)
        if c is not None:
            inv = pow(vv[c], PM - 2, PM); piv.append((c, [x * inv % PM for x in vv])); basis.append(i)
            if len(basis) == 142:
                break
    return basis
def bareiss_det(Mx):
    Mx = [row[:] for row in Mx]; n = len(Mx); sign, prev = 1, 1
    for k in range(n - 1):
        if Mx[k][k] == 0:
            sw = next(i for i in range(k + 1, n) if Mx[i][k])
            Mx[k], Mx[sw] = Mx[sw], Mx[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                Mx[i][j] = (Mx[i][j] * Mx[k][k] - Mx[i][k] * Mx[k][j]) // prev
        prev = Mx[k][k]
    return sign * Mx[n - 1][n - 1]
def odd_part(nn):
    while nn % 2 == 0:
        nn //= 2
    return nn
from math import gcd as _gcd
orders = [list(range(NP)), list(range(NP - 1, -1, -1)), [(7 * i) % NP for i in range(NP)]]
dets, g_odd = [], 0
for order in orders:
    Bs = greedy_basis(order)
    assert len(Bs) == 142
    d = bareiss_det([[G[i][j] for j in Bs] for i in Bs])
    assert d > 0
    dets.append(d)
    g_odd = _gcd(g_odd, odd_part(d))
    if g_odd == 1:
        break
assert g_odd == 1                                     # det(L) = 2^126 exactly
idx2 = dets[0] // (1 << 126)
from math import isqrt as _isqrt
assert dets[0] % (1 << 126) == 0 and _isqrt(idx2) ** 2 == idx2   # [L : L_B]^2 = det G[B,B] / det L
print(f"E. plane lattice: 2-adic elementary divisors 1^100 2^2 4^4 8^30 16^4 32^2 (Smith form over Z/2^8 of the "
      f"960 x 960 Gram matrix); odd part 1 (a rank-142 principal minor has determinant 2^{dets[0].bit_length() - 1}"
      f"{'' if len(dets) == 1 else ', with coprime odd parts across ' + str(len(dets)) + ' minors'}): det = 2^126; "
      f"that greedy basis has index {_isqrt(idx2)} in L")
print("all stage 8 assertions passed")
