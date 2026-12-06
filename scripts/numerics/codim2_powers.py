"""S51 stage 10(a) (T2): codimension 2 on E^n, the count, the span by products of divisors, and the pole at s = 3.

Set-up. H^1(E^n, Q) = V (x) Q^n with V = H^1(E, Q) = Q x + Q y (x_j, y_j the classes of the j-th factor), and
H^k(E^n) = Lambda^k (V (x) Q^n). The Hodge classes are the invariants of the Hodge group (special Mumford-Tate group)
Hg, acting diagonally ([source, S]: Hg(E^n) = Hg(E), Gordon's survey arXiv:alg-geom/9709030, section 1):
  * E without CM: Hg = SL(V), with Lie algebra spanned by e (y -> x) and f (x -> y);
  * E = E_i (y^2 = x^3 - x, CM by Z[i]): Hg = U(1), with Lie algebra spanned by J (x -> y, y -> -x).
Invariants of a connected group are the common kernel of its Lie algebra, acting on Lambda^k as derivations.

A. The counts, exact, from weight multiplicities. In Lambda^k the weight a - b (a classes x, b classes y, a + b = k)
   has multiplicity m_{a-b} = sum C(n, a) C(n, b). For SL_2 the invariants number m_0 - m_2; for U(1) they number m_0.
   At k = 2 (divisors): n(n + 1)/2 and n^2. At k = 4: C(n,2)^2 - n C(n,3) = n^2 (n^2 - 1)/12 (Tate's count) and C(n,2)^2.
   Odd k: none.
B. The span, by a squeeze. D_e, D_f, D_J are the derivations on Lambda^4 (integer matrices). Products w ^ w' of a
   basis of the divisor classes (the kernel on Lambda^2) are killed by the derivations (checked exactly, over Z). Over
   F_p (p = 2^31 - 1) the rank of the products equals the dimension of the kernel. Since the rank over F_p of an
   integer matrix is at most its rank over Q:
       count = rank_p(products) <= rank_Q(products) <= dim_Q(kernel) <= dim_p(kernel) = count,
   so over Q the products of divisors span the Hodge classes of H^4(E^n), and their dimension is the count of A
   (n = 1, ..., 6). This is the Hodge conjecture for H^4 of these varieties, a known theorem (Tankeev, Murasaki,
   Murty; [source, S] through Gordon's survey); the script only checks it at n <= 6.
C. Frobenius, exact. For a good prime p with a = a_p, Frobenius on H^1(E) has char. polynomial T^2 - aT + p, so on
   H^4(E^n) = Lambda^4 its trace is tr_p = [u^4] (1 + a u + p u^2)^n. Exactly (integers, every p < 10^5):
       tr_p = d0 p^2 + d2 p (a^2 - p) + d4 (a^4 - 3 a^2 p + p^2),
   with d0 = m_0 - m_2, d2 = m_2 - m_4, d4 = m_4 (at k = 4). So L(H^4(E^n), s) = zeta(s - 2)^d0 L(Sym^2 E, s - 1)^d2
   L(Sym^4 E, s)^d4 up to finitely many Euler factors ([hand]: the SL_2-decomposition of Lambda^4 (V (x) Q^n)),
   and the order of the pole at s = 3 is d0, given that L(Sym^2 E, 2) and L(Sym^4 E, 3) are finite and nonzero
   (the edge of the critical strip; Gelbart-Jacquet, Kim-Shahidi, [source, S]).
D. The means of tr_p / p^2 (numerical, primes 2 < p < 10^5): for 11a1 (no CM) they tend to d0 (Sato-Tate:
   E cos 2t = -1/2, E cos 4t = 0); for E_i over the primes p = 1 mod 4 to C(n,2)^2 (angles uniform), and over all
   primes to C(n,2)(C(n,2) + 1)/2, the classes defined over Q (at p = 3 mod 4, a_p = 0 and tr_p / p^2 = C(n,2)).
   Tolerances are five standard errors, with the variances of the limiting distributions:
   c2^2 + 2 c4^2 - 2 c2 c4 (Sato-Tate) and 2 c2^2 + 2 c4^2 (uniform), c2 = n C(n,3), c4 = C(n,4). These are
   statistical checks of theorems (Sato-Tate for 11a1: Barnet-Lamb, Geraghty, Harris, Taylor; Hecke for E_i), not proofs.

Needs numpy (scripts/requirements.txt). Exits 0 on success.
"""

from itertools import combinations
from math import comb, isqrt
import numpy as np

P_MOD = 2 ** 31 - 1


# ---------------------------------------------------------------- exterior algebra over Z
def basis(dim, k):
    return list(combinations(range(dim), k))


def sort_sign(seq):
    """(sign, sorted tuple) of a sequence of distinct indices; sign 0 if an index repeats."""
    if len(set(seq)) < len(seq):
        return 0, None
    s, arr = 1, list(seq)
    for i in range(len(arr)):
        for j in range(len(arr) - 1 - i):
            if arr[j] > arr[j + 1]:
                arr[j], arr[j + 1] = arr[j + 1], arr[j]
                s = -s
    return s, tuple(arr)


def derivation(A, dim, k):
    """The matrix (dict of columns) of the derivation of Lambda^k induced by the integer matrix A on Z^dim."""
    B = basis(dim, k)
    idx = {I: c for c, I in enumerate(B)}
    cols = []
    for I in B:
        out = {}
        for pos, i in enumerate(I):
            for j in range(dim):
                if A[j][i]:
                    s, J = sort_sign(I[:pos] + (j,) + I[pos + 1:])
                    if s:
                        out[idx[J]] = out.get(idx[J], 0) + s * A[j][i]
        cols.append({r: v for r, v in out.items() if v})
    return cols, B, idx


def wedge(u, v, Bu, Bv, idx):
    """u ^ v for u in Lambda^a, v in Lambda^b given as dicts {basis index: coefficient}."""
    out = {}
    for i, cu in u.items():
        for j, cv in v.items():
            s, K = sort_sign(Bu[i] + Bv[j])
            if s:
                out[idx[K]] = out.get(idx[K], 0) + s * cu * cv
    return {r: c for r, c in out.items() if c}


def apply(cols, vec):
    out = {}
    for c, x in vec.items():
        for r, v in cols[c].items():
            out[r] = out.get(r, 0) + v * x
    return {r: c for r, c in out.items() if c}


def rank_mod_p(rows, ncols):
    """Rank over F_p of an integer matrix given as a list of dict rows."""
    if not rows:
        return 0
    M = np.zeros((len(rows), ncols), dtype=np.int64)
    for i, r in enumerate(rows):
        for c, v in r.items():
            M[i, c] = v % P_MOD
    rank, r0 = 0, 0
    for c in range(ncols):
        nz = np.nonzero(M[r0:, c])[0]
        if len(nz) == 0:
            continue
        piv = r0 + nz[0]
        if piv != r0:
            M[[r0, piv]] = M[[piv, r0]]
        inv = pow(int(M[r0, c]), P_MOD - 2, P_MOD)
        M[r0] = (M[r0] * inv) % P_MOD
        below = M[r0 + 1:, c].copy()
        if below.any():
            M[r0 + 1:] = (M[r0 + 1:] - (below[:, None] * M[r0][None, :]) % P_MOD) % P_MOD
        r0 += 1
        rank += 1
        if r0 == len(rows):
            break
    return rank


def kernel_basis_exact(cols_list, dim_space):
    """An integer basis of the common kernel of integer derivations (dict columns), by exact elimination over Q."""
    from fractions import Fraction
    rows = []
    for cols in cols_list:
        for r in range(max((max(c) for c in cols if c), default=-1) + 1):
            row = {c: cols[c][r] for c in range(len(cols)) if r in cols[c]}
            if row:
                rows.append(row)
    # reduced row echelon form over Q
    M = [[Fraction(row.get(c, 0)) for c in range(dim_space)] for row in rows]
    pivots, r0 = [], 0
    for c in range(dim_space):
        piv = next((i for i in range(r0, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r0], M[piv] = M[piv], M[r0]
        pv = M[r0][c]
        M[r0] = [x / pv for x in M[r0]]
        for i in range(len(M)):
            if i != r0 and M[i][c] != 0:
                q = M[i][c]
                M[i] = [a - q * b for a, b in zip(M[i], M[r0])]
        pivots.append(c)
        r0 += 1
    free = [c for c in range(dim_space) if c not in pivots]
    out = []
    for f in free:
        vec = {f: Fraction(1)}
        for i, pc in enumerate(pivots):
            if M[i][f] != 0:
                vec[pc] = -M[i][f]
        den = 1
        for v in vec.values():
            den = den * v.denominator // np.gcd(den, v.denominator)
        out.append({c: int(v * den) for c, v in vec.items() if v})
    return out


def lie_matrices(n, cm):
    dim = 2 * n
    X = lambda j: 2 * j
    Y = lambda j: 2 * j + 1
    if not cm:
        e = [[0] * dim for _ in range(dim)]
        f = [[0] * dim for _ in range(dim)]
        for j in range(n):
            e[X(j)][Y(j)] = 1        # e: y_j -> x_j
            f[Y(j)][X(j)] = 1        # f: x_j -> y_j
        return [e, f]
    Jm = [[0] * dim for _ in range(dim)]
    for j in range(n):
        Jm[Y(j)][X(j)] = 1           # J: x_j -> y_j
        Jm[X(j)][Y(j)] = -1          #    y_j -> -x_j
    return [Jm]


# ---------------------------------------------------------------- A. the counts
def mult(n, k, w):
    return sum(comb(n, a) * comb(n, k - a) for a in range(k + 1) if a - (k - a) == w)


def count_sl2(n, k):
    return mult(n, k, 0) - mult(n, k, 2)


def count_u1(n, k):
    return mult(n, k, 0)


for n in range(1, 13):
    assert count_sl2(n, 2) == n * (n + 1) // 2 and count_u1(n, 2) == n * n
    assert count_sl2(n, 4) == comb(n, 2) ** 2 - n * comb(n, 3) == n * n * (n * n - 1) // 12
    assert count_u1(n, 4) == comb(n, 2) ** 2
    assert all(count_sl2(n, k) == 0 == count_u1(n, k) for k in range(1, 2 * n + 1, 2))
    assert count_sl2(n, 2 * n) == 1 == count_u1(n, 2 * n)                 # the class of a point
    assert all(count_sl2(n, k) == count_sl2(n, 2 * n - k) for k in range(2 * n + 1))  # hard Lefschetz shape
for n in range(1, 13):
    # every even degree 2k: the SL_2 count is the Narayana number N(n + 1, k + 1), and the totals are the Catalan
    # number C_{n+1} (no CM) and C(2n, n) (E_i). The same numbers count the spin singlets (resp. S_z = 0 states)
    # of 2k spin-1/2 fermions on n orbitals (the Weyl-Paldus formula at S = 0).
    for k in range(n + 1):
        num = comb(n + 1, k) * comb(n + 1, k + 1)
        assert num % (n + 1) == 0 and count_sl2(n, 2 * k) == num // (n + 1)
        assert count_u1(n, 2 * k) == comb(n, k) ** 2
    assert sum(count_sl2(n, 2 * k) for k in range(n + 1)) == comb(2 * n + 2, n + 1) // (n + 2)
    assert sum(count_u1(n, 2 * k) for k in range(n + 1)) == comb(2 * n, n)
TABLE = [(n, count_sl2(n, 2), count_sl2(n, 4), count_u1(n, 2), count_u1(n, 4)) for n in range(1, 7)]
assert [t[2] for t in TABLE] == [0, 1, 6, 20, 50, 105] and [t[4] for t in TABLE] == [0, 1, 9, 36, 100, 225]
print("A. dim Hdg^4(E^n), n = 1..6: no CM %s = n^2(n^2 - 1)/12; E_i %s = C(n,2)^2; divisors n(n+1)/2 and n^2"
      % ([t[2] for t in TABLE], [t[4] for t in TABLE]), flush=True)

# ---------------------------------------------------------------- B. the span by products of divisors
for cm in (False, True):
    for n in range(1, 7):
        dim = 2 * n
        L = lie_matrices(n, cm)
        D2 = [derivation(A, dim, 2) for A in L]
        D4 = [derivation(A, dim, 4) for A in L]
        B2, idx2 = D2[0][1], D2[0][2]
        B4, idx4 = D4[0][1], D4[0][2]
        divisors = kernel_basis_exact([d[0] for d in D2], len(B2))
        expect2 = count_u1(n, 2) if cm else count_sl2(n, 2)
        expect4 = count_u1(n, 4) if cm else count_sl2(n, 4)
        assert len(divisors) == expect2, (cm, n, len(divisors))
        prods = [wedge(divisors[i], divisors[j], B2, B2, idx4)
                 for i in range(len(divisors)) for j in range(i, len(divisors))]
        # products are Hodge: killed by every derivation, exactly over Z
        assert all(not apply(d[0], w) for d in D4 for w in prods)
        # the kernel over F_p
        rows = []
        for d in D4:
            cols = d[0]
            nr = len(B4)
            byrow = [dict() for _ in range(nr)]
            for c, col in enumerate(cols):
                for r, v in col.items():
                    byrow[r][c] = v
            rows += [r for r in byrow if r]
        ker_p = len(B4) - rank_mod_p(rows, len(B4))
        rk_p = rank_mod_p([w for w in prods if w], len(B4))
        assert ker_p == expect4 == rk_p, (cm, n, ker_p, expect4, rk_p)
    print("B. %s: for n = 1..6 the divisor classes have dimension %s, and their products span the Hodge classes of"
          " H^4, of dimension %s (squeezed between ranks over F_p and over Q)"
          % ("E_i (Hg = U(1))" if cm else "no CM (Hg = SL_2)",
             [count_u1(n, 2) if cm else count_sl2(n, 2) for n in range(1, 7)],
             [count_u1(n, 4) if cm else count_sl2(n, 4) for n in range(1, 7)]), flush=True)


# ---------------------------------------------------------------- C. Frobenius, exact
def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def ap_numpy(a, p):
    a1, a2, a3, a4, a6 = a
    x = np.arange(p, dtype=np.int64)
    x2 = x * x % p
    d = ((a1 * x + a3) ** 2 + 4 * (x2 * x + a2 * x2 + a4 * x + a6)) % p
    chi = np.full(p, -1, dtype=np.int64)
    chi[x2] = 1
    chi[0] = 0
    return -int(chi[d].sum())


def coeff_u4(a, p, n):
    """[u^4] (1 + a u + p u^2)^n, exactly."""
    poly = [1]
    for _ in range(n):
        new = [0] * (len(poly) + 2)
        for i, c in enumerate(poly):
            new[i] += c
            new[i + 1] += c * a
            new[i + 2] += c * p
        poly = new[:5]
    return poly[4] if len(poly) > 4 else 0


CURVES = {"11a1": ([0, -1, 1, -10, -20], 11), "E_i": ([0, 0, 0, -1, 0], 2)}
X = 10 ** 5
ps = [p for p in primes(X) if p > 2]
AP = {name: [ap_numpy(c, p) for p in ps] for name, (c, _) in CURVES.items()}
for name in CURVES:
    bad = CURVES[name][1]
    for n in range(1, 7):
        m0, m2, m4 = mult(n, 4, 0), mult(n, 4, 2), mult(n, 4, 4)
        d0, d2, d4 = m0 - m2, m2 - m4, m4
        assert d0 + 3 * d2 + 5 * d4 == comb(2 * n, 4)
        for p, a in zip(ps, AP[name]):
            if p == bad:
                continue
            assert a * a <= 4 * p                                          # Hasse
            t = coeff_u4(a, p, n)
            assert t == d0 * p * p + d2 * p * (a * a - p) + d4 * (a ** 4 - 3 * a * a * p + p * p)
assert all(a == 0 for p, a in zip(ps, AP["E_i"]) if p % 4 == 3)
print("C. tr(Frob_p | H^4(E^n)) = [u^4](1 + a_p u + p u^2)^n = d0 p^2 + d2 p (a_p^2 - p) + d4 (a_p^4 - 3a_p^2 p + p^2)"
      " at every good p < 10^5, for 11a1 and E_i, n = 1..6: L(H^4) = zeta(s-2)^d0 L(Sym^2, s-1)^d2 L(Sym^4, s)^d4",
      flush=True)

# ---------------------------------------------------------------- D. the means of tr_p / p^2
P = np.array(ps, dtype=np.float64)
for n in (3, 4, 5):
    c0, c2, c4 = comb(n, 2) ** 2, n * comb(n, 3), comb(n, 4)
    tests = [
        ("11a1, no CM", "11a1", P != 11, c0 - c2, c2 ** 2 + 2 * c4 ** 2 - 2 * c2 * c4),
        ("E_i, p = 1 mod 4", "E_i", P % 4 == 1, c0, 2 * c2 ** 2 + 2 * c4 ** 2),
        ("E_i, all p (classes over Q)", "E_i", P > 2, (c0 + comb(n, 2)) // 2, None),
    ]
    assert c0 - c2 + c4 == comb(n, 2) * (comb(n, 2) + 1) // 2
    out = []
    for label, name, mask, expected, var in tests:
        a = np.array(AP[name], dtype=np.float64)
        v = np.array([coeff_u4(int(x), int(p), n) for x, p in zip(AP[name], ps)], dtype=np.float64) / P ** 2
        m = int(mask.sum())
        mean = float(v[mask].mean())
        if var is None:   # half the primes contribute c0 on average (variance 2c2^2 + 2c4^2), half exactly C(n,2)
            var = (2 * c2 ** 2 + 2 * c4 ** 2) / 2 + (c0 - comb(n, 2)) ** 2 / 4
        tol = 5 * (var / m) ** 0.5
        assert abs(mean - expected) < tol, (label, n, mean, expected, tol)
        out.append("%s %.3f (expected %d, tol %.3f)" % (label, mean, expected, tol))
    print("D. n = %d: means of tr_p/p^2 over primes < 10^5: %s" % (n, "; ".join(out)), flush=True)
print("all assertions passed")
