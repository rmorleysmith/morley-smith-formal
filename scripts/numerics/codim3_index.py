"""S51 stage 10(c) (T2): codimension 3 on E^6, and the integral index of products of divisors in codimension 2.

Same set-up as codim2_powers.py (stage 10(a)): H^k(E^n) = Lambda^k(V (x) Q^n); Hodge classes = common kernel of the
Lie algebra of Hg (SL_2: e, f; E_i: J), acting by derivations; x_j, y_j an integral basis of H^1(E_j, Z), so
Lambda^k Z^{2n} = H^k(E^n, Z).

A. Every degree 2k <= n, n <= 6: products of k divisor classes span the Hodge classes over Q, by the squeeze
   rank_p(products) <= rank_Q(products) <= dim_Q(kernel) <= dim_p(kernel), p = 2^31 - 1. At (n, k) = (6, 3) the
   dimension is the Narayana number N(7, 4) = 175 (no CM) and C(6, 3)^2 = 400 (E_i).
B. Over Z, n = 2, 3, 4, degree 4: the integral Hodge classes Hdg^4_Z = kernel in Lambda^4 Z^{2n}, a saturated lattice.
   The divisor classes: the saturated kernel in degree 2 (= NS(E^n), Lefschetz (1,1)); its index is asserted to be 1.
   The index of the Z-span of products of divisors in Hdg^4_Z is the product of the elementary divisors of the
   generator matrix (since the products have full rank, their saturation is Hdg^4_Z). Then the same index after
   adding the divided squares D^2/2 of the divisor basis (integral, since D ^ D = 2 * sum_{i<j} d_i ^ d_j).
"""
import random
from itertools import combinations
from math import comb, gcd
import numpy as np

P_MOD = 2 ** 31 - 1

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



def kernel_rows(D):
    rows = []
    for d in D:
        cols = d[0]
        byrow = [dict() for _ in range(len(cols))]
        for c, col in enumerate(cols):
            for r, v in col.items():
                byrow[r][c] = v
        rows += [r for r in byrow if r]
    return rows


def elementary_divisor_product(vecs, N):
    """Product of the nonzero elementary divisors of the integer matrix with rows vecs (= index of the Z-span in its
    saturation), with its rank; exact, Python integers (Smith normal form by elimination)."""
    A = [[v.get(c, 0) for c in range(N)] for v in vecs]
    A = [r for r in A if any(r)]
    m = len(A)
    prod, t = 1, 0
    while True:
        # find the nonzero entry of least absolute value in the submatrix rows/cols >= t
        best = None
        for i in range(t, m):
            for j in range(t, N):
                a = A[i][j]
                if a and (best is None or abs(a) < best[0]):
                    best = (abs(a), i, j)
                    if best[0] == 1:
                        break
            if best and best[0] == 1:
                break
        if best is None:
            return prod, t
        _, i, j = best
        A[t], A[i] = A[i], A[t]
        for r in A:
            r[t], r[j] = r[j], r[t]
        while True:
            p = A[t][t]
            done = True
            for i in range(t + 1, m):
                q = A[i][t] // p
                if q:
                    A[i] = [a - q * b for a, b in zip(A[i], A[t])]
                if A[i][t]:
                    done = False
            for j in range(t + 1, N):
                q = A[t][j] // p
                if q:
                    for r in A:
                        r[j] -= q * r[t]
                if A[t][j]:
                    done = False
            if done:
                # divisibility of the rest by p (Smith form); if it fails, add the offending row and repeat
                bad = next(((i, j) for i in range(t + 1, m) for j in range(t + 1, N) if A[i][j] % p), None)
                if bad is None:
                    break
                A[t] = [a + b for a, b in zip(A[t], A[bad[0]])]
                continue
            # move the least nonzero entry of row t / column t to the pivot
            cand = [(abs(A[i][t]), i, t) for i in range(t, m) if A[i][t]] + \
                   [(abs(A[t][j]), t, j) for j in range(t, N) if A[t][j]]
            _, i, j = min(cand)
            A[t], A[i] = A[i], A[t]
            for r in A:
                r[t], r[j] = r[j], r[t]
        prod *= abs(A[t][t])
        t += 1


def narayana(n, k):
    return comb(n, k) * comb(n, k - 1) // n


# self-test of the index: Z(2,0) + Z(0,3) has index 6; Z(1,1) + Z(1,-1) has index 2; Z(2,4) has index 2
assert elementary_divisor_product([{0: 2}, {1: 3}], 2) == (6, 2)
assert elementary_divisor_product([{0: 1, 1: 1}, {0: 1, 1: -1}], 2) == (2, 2)
assert elementary_divisor_product([{0: 2, 1: 4}], 2) == (2, 1)
assert elementary_divisor_product([{0: 6, 1: 4}, {0: 4, 1: 6}, {0: 2, 1: 2}], 2) == (4, 2)

# ---------------------------------------------------------------- A. codimension k by products, n <= 6
random.seed(51)
for cm in (False, True):
    for n in range(1, 7):
        dim = 2 * n
        L = lie_matrices(n, cm)
        D2 = [derivation(A, dim, 2) for A in L]
        B2, idx2 = D2[0][1], D2[0][2]
        divisors = kernel_basis_exact([d[0] for d in D2], len(B2))
        prev, Bprev = divisors, B2
        for k in range(2, n // 2 + 1 + (n % 2 == 0 and False)):
            if 2 * k > n:
                break
            Dk = [derivation(A, dim, 2 * k) for A in L]
            Bk, idxk = Dk[0][1], Dk[0][2]
            expect = comb(n, k) ** 2 if cm else narayana(n + 1, k + 1)
            # all products of k divisors (multisets), from the products of k - 1 divisors
            prods = []
            if k == 2:
                pairs = [(i, j) for i in range(len(divisors)) for j in range(i, len(divisors))]
                prods = [wedge(divisors[i], divisors[j], B2, B2, idxk) for i, j in pairs]
            else:
                prods = [wedge(w, d, Bprev, B2, idxk) for w in prev for d in divisors]
            prods = [w for w in prods if w]
            assert all(not apply(d[0], w) for d in Dk for w in prods)       # Hodge, exactly over Z
            ker_p = len(Bk) - rank_mod_p(kernel_rows(Dk), len(Bk))
            # rank of the products over F_p, after a random projection to 2 * expect rows (keeps the lower bound)
            if len(prods) > 2 * expect:
                proj = []
                for _ in range(2 * expect):
                    acc = {}
                    for w in prods:
                        c = random.randrange(P_MOD)
                        for r, v in w.items():
                            acc[r] = (acc.get(r, 0) + c * v) % P_MOD
                    proj.append(acc)
                rows = proj
            else:
                rows = prods
            rk_p = rank_mod_p(rows, len(Bk))
            assert ker_p == expect == rk_p, (cm, n, k, ker_p, expect, rk_p)
            prev, Bprev = prods, Bk
            if (n, k) == (6, 3):
                print("A. %s: Hdg^6(E^6) has dimension %d, spanned by triple products of divisors (%d products)"
                      % ("E_i" if cm else "no CM", expect, len(prods)), flush=True)
    print("A. %s: products of k divisors span Hdg^{2k}(E^n) for every 2k <= n <= 6"
          % ("E_i" if cm else "no CM"), flush=True)
assert narayana(7, 4) == 175 and comb(6, 3) ** 2 == 400

# ---------------------------------------------------------------- B. the integral index in codimension 2
RESULT = {}
for cm in (False, True):
    for n in (2, 3, 4):
        dim = 2 * n
        L = lie_matrices(n, cm)
        D2 = [derivation(A, dim, 2) for A in L]
        D4 = [derivation(A, dim, 4) for A in L]
        B2, idx2 = D2[0][1], D2[0][2]
        B4, idx4 = D4[0][1], D4[0][2]
        divisors = kernel_basis_exact([d[0] for d in D2], len(B2))
        i2, r2 = elementary_divisor_product(divisors, len(B2))
        assert i2 == 1 and r2 == len(divisors)                   # a Z-basis of NS(E^n) (saturated)
        prods = [wedge(divisors[i], divisors[j], B2, B2, idx4)
                 for i in range(len(divisors)) for j in range(i, len(divisors))]
        ip, rp = elementary_divisor_product(prods, len(B4))
        expect = comb(n, 2) ** 2 if cm else n * n * (n * n - 1) // 12
        assert rp == expect
        halves = []
        for d in divisors:
            sq = wedge(d, d, B2, B2, idx4)
            assert all(v % 2 == 0 for v in sq.values())
            if sq:
                halves.append({r: v // 2 for r, v in sq.items()})
        ih, rh = elementary_divisor_product(prods + halves, len(B4))
        assert rh == expect
        assert ip == 1 and ih == 1                               # saturated: they span Hdg^4(E^n, Z)
        RESULT[(cm, n)] = (ip, ih)
print("B. index of the Z-span in Hdg^4(E^n, Z), (products of divisors, with D^2/2 added):",
      {("E_i" if cm else "noCM", n): v for (cm, n), v in RESULT.items()}, flush=True)
