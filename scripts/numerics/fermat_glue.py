"""S42 stage 7: gluing NS and T on the Fermat quartic; integral Hodge classes in T (x) T; the flux constant.

X : x0^4 + x1^4 + x2^4 + x3^4 = 0. The 48 lines and their intersection numbers come from S41's
fermat_quartic_ns.py (imported). Exact rational and integer arithmetic throughout.

Asserts:
A. The Z-span NS of the 48 lines: rank 20, signature (1, 19), even, det = -64, elementary divisors
   1^18 8^2; discriminant group A_NS = NS^v/NS = (Z/8)^2 with its quadratic form q_NS (values mod 2Z).
B. T: among all even positive definite binary forms of determinant 64, exactly one class has
   discriminant form isomorphic to -q_NS: T = diag(8, 8) (Nikulin's gluing condition). The
   anti-isometries A_T -> A_NS are counted.
C. The glue: H = NS + T + {(gamma(t), t)} for an anti-isometry gamma is even and unimodular of rank 22
   (det -1, signature (3, 19)): the K3 lattice. The automorphism sigma : x0 -> i x0 permutes the 48 lines;
   on A_NS it acts as gamma iota gamma^-1 for the CM rotation iota (e1 -> e2 -> -e1) of T, for a suitable
   gamma, and sigma_NS + iota then maps H to H: the Fermat automorphism glues across NS and T.
D. Hodge classes in T (x) T, identified with End(T_Q) (a (x) b -> (v -> (b.v) a), pairing tr(phi psi*)):
   the Hodge endomorphisms are m + n iota (m, n rational). The projection of H to T_Q is T^v = T/8.
   (i) integral Hodge classes lying in T (x) T: phi_T(T^v) in T, i.e. 8 | m, n: the lattice
       8 Z[iota], 1/2 G.G = 64 (m'^2 + n'^2): flux constant c = 64;
   (ii) T (x) T-components of integral Hodge classes of H (x) H: m, n in Z (id_T from the diagonal,
       iota from the graph of sigma): 1/2 G.G = m^2 + n^2: c = 1. Index 64 = |A_T|.
   With 1/2 G.G <= 24: lattice (i) has only G = 0; lattice (ii) has sum_{k <= 24} r_2(k) = 69 vectors.
"""
import contextlib
import importlib.util
import io
import os
from fractions import Fraction
from itertools import product
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("fqns", os.path.join(HERE, "fermat_quartic_ns.py"))
fqns = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(fqns)                       # S41 stage 1, with its own assertions
LINES, G48 = fqns.LINES, fqns.G                         # 48 lines, 48 x 48 intersection matrix
B, GB, coords = fqns.B, fqns.GB, fqns.coords            # a Q-basis of 20 lines, its Gram, coordinates

F = Fraction
def mat_mul(A, Bm): return [[sum(A[i][k] * Bm[k][j] for k in range(len(Bm))) for j in range(len(Bm[0]))]
                            for i in range(len(A))]
def transpose(A): return [list(r) for r in zip(*A)]
def inverse(A):
    n = len(A); M = [[F(x) for x in A[i]] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c]); M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]
def det(A):
    n = len(A); M = [[F(x) for x in r] for r in A]; d = F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c]), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d
def int_lattice_basis(rows):                            # Z-basis of the span of integer rows (HNF-style)
    rows = [r[:] for r in rows if any(r)]
    n = len(rows[0]); basis = []; col = 0
    while rows and col < n:
        nz = [r for r in rows if r[col]]
        if not nz:
            col += 1; continue
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            p = nz[0]
            new = [p]
            for r in nz[1:]:
                q = r[col] // p[col]
                r2 = [x - q * y for x, y in zip(r, p)]
                if r2[col]:
                    new.append(r2)
                elif any(r2):
                    rows.append(r2)
            rows = [r for r in rows if not r[col]] + new
            nz = [r for r in rows if r[col]]
        p = nz[0]; basis.append(p)
        rows = [r for r in rows if r is not p and any(r)]
        col += 1
    return basis
def rat_lattice_basis(vecs):                            # Z-basis of the span of rational vectors
    den = 1
    for v in vecs:
        for x in v:
            den = den * x.denominator // gcd(den, x.denominator)
    ib = int_lattice_basis([[int(x * den) for x in v] for v in vecs])
    return [[F(x, den) for x in r] for r in ib]
def smith_divisors(M):
    A = [[int(x) for x in r] for r in M]; m, n = len(A), len(A[0]); out = []; r = 0
    while r < min(m, n):
        piv = min(((i, j) for i in range(r, m) for j in range(r, n) if A[i][j]),
                  key=lambda ij: abs(A[ij[0]][ij[1]]), default=None)
        if piv is None:
            break
        i, j = piv; A[r], A[i] = A[i], A[r]
        for row in A:
            row[r], row[j] = row[j], row[r]
        while True:
            changed = False
            for i in range(r + 1, m):
                if A[i][r]:
                    q = A[i][r] // A[r][r]; A[i] = [x - q * y for x, y in zip(A[i], A[r])]
                    if A[i][r]:
                        A[r], A[i] = A[i], A[r]; changed = True
            for j in range(r + 1, n):
                if A[r][j]:
                    q = A[r][j] // A[r][r]
                    for row in A:
                        row[j] -= q * row[r]
                    if A[r][j]:
                        for row in A:
                            row[r], row[j] = row[j], row[r]
                        changed = True
            if not changed:
                bad = next(((i, j) for i in range(r + 1, m) for j in range(r + 1, n) if A[i][j] % A[r][r]), None)
                if bad is None:
                    break
                A[r] = [x + y for x, y in zip(A[r], A[bad[0]])]
        out.append(abs(A[r][r])); r += 1
    return out

# ---------------------------------------------------------------- A. NS = Z-span of the lines
line_vecs = [coords[j] for j in range(len(LINES))]      # rational coordinates in the basis B
NSB = rat_lattice_basis(line_vecs)                      # Z-basis, as rational vectors in B-coordinates
assert len(NSB) == 20
GNS = mat_mul(mat_mul(NSB, GB), transpose(NSB))
assert all(x.denominator == 1 for r in GNS for x in r)
GNS = [[int(x) for x in r] for r in GNS]
assert all(GNS[i][i] % 2 == 0 for i in range(20))       # even
assert det(GNS) == -64
assert sorted(smith_divisors(GNS)) == [1] * 18 + [8, 8]
# every line is an integral combination of the basis (so NSB spans exactly the lines)
INV_NSB = inverse(NSB)
for v in line_vecs:
    c = mat_mul([v], INV_NSB)[0]
    assert all(x.denominator == 1 for x in c)
# signature (1, 19): the hyperplane class (sum of 4 coplanar lines) has square 4 > 0, and the
# negative index is 19 (Sylvester, by LDL^T)
def inertia(A):
    n = len(A); M = [[F(x) for x in r] for r in A]; pos = neg = 0
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][r]), None)
        if piv is None:
            k = next(r for r in range(c + 1, n) if M[c][r])
            M[c] = [x + y for x, y in zip(M[c], M[k])]
            for row in M:
                row[c] += row[k]
            piv = c
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            for row in M:
                row[c], row[piv] = row[piv], row[c]
        d = M[c][c]
        pos += d > 0; neg += d < 0
        for r in range(c + 1, n):
            f = M[r][c] / d
            M[r] = [x - f * y for x, y in zip(M[r], M[c])]
        for r in range(c + 1, n):
            M[c][r] = F(0); M[r][c] = F(0)
    return pos, neg
assert inertia(GNS) == (1, 19)

GINV = inverse(GNS)
def disc_group(Gm, Ginv):                               # elements of L^v/L as rational vectors mod 1
    n = len(Gm)
    gens = [tuple(x % 1 for x in Ginv[i]) for i in range(n)]
    elems = {tuple(F(0) for _ in range(n))}
    frontier = list(elems)
    while frontier:
        new = []
        for e in frontier:
            for g in gens:
                s = tuple((a + b) % 1 for a, b in zip(e, g))
                if s not in elems:
                    elems.add(s); new.append(s)
        frontier = new
    return sorted(elems)
def qform(Gm, x): return sum(x[i] * Gm[i][j] * x[j] for i in range(len(x)) for j in range(len(x))) % 2
def bform(Gm, x, y): return sum(x[i] * Gm[i][j] * y[j] for i in range(len(x)) for j in range(len(x))) % 1
# NS^v elements in coordinates of the dual basis: x = Ginv y; work with x in L_Q coordinates
A_NS = disc_group(GNS, GINV)
assert len(A_NS) == 64
def order(x):
    k = 1
    while any((k * a) % 1 for a in x):
        k += 1
    return k
assert max(order(x) for x in A_NS) == 8 and sum(1 for x in A_NS if order(x) <= 2) == 4   # (Z/8)^2
print("A. NS = span of the 48 lines: rank 20, even, signature (1, 19), det -64, elementary divisors "
      "1^18 8^2, A_NS = (Z/8)^2")

# ---------------------------------------------------------------- B. T from the gluing condition
def iso_classes_anti(GT):
    """Anti-isometries (A_T, q_T) -> (A_NS, q_NS), sending a chosen basis of A_T."""
    GTI = inverse(GT)
    AT = disc_group(GT, GTI)
    if len(AT) != 64 or max(order(x) for x in AT) != 8:
        return AT, []
    g1 = next(x for x in AT if order(x) == 8)
    g2 = next(x for x in AT if order(x) == 8 and
              len({tuple((i * a + j * b) % 1 for a, b in zip(g1, x)) for i in range(8) for j in range(8)}) == 64)
    q1, q2, b12 = qform(GT, g1), qform(GT, g2), bform(GT, g1, g2)
    cand1 = [h for h in A_NS if order(h) == 8 and qform(GNS, h) == (-q1) % 2]
    cand2 = [h for h in A_NS if order(h) == 8 and qform(GNS, h) == (-q2) % 2]
    out = []
    for h1 in cand1:
        for h2 in cand2:
            if bform(GNS, h1, h2) == (-b12) % 1:
                span = {tuple((i * a + j * b) % 1 for a, b in zip(h1, h2)) for i in range(8) for j in range(8)}
                if len(span) == 64:
                    out.append((h1, h2))
    return AT, out, (g1, g2)
forms = []
for a in range(1, 33):
    for b in range(0, a + 1):
        for c in range(a, 65):
            if 4 * a * c - b * b == 64:
                forms.append([[2 * a, b], [b, 2 * c]])     # reduced even forms of det 64
matches = []
for GT in forms:
    res = iso_classes_anti(GT)
    if len(res) == 3 and res[1]:
        matches.append((GT, res))
assert len(matches) == 1 and matches[0][0] == [[8, 0], [0, 8]]
GT, (AT, ANTI, (g1, g2)) = matches[0]
print(f"B. of the {len(forms)} reduced even positive binary forms of det 64, only diag(8, 8) has "
      f"discriminant form -q_NS: T = diag(8, 8); {len(ANTI)} anti-isometries A_T -> A_NS on a basis")

# ---------------------------------------------------------------- C. the glue and the automorphism sigma
def overlattice(h1, h2):
    """Z-basis of NS + T + Z (h1, g1) + Z (h2, g2), vectors in NS_Q (+) T_Q coordinates (20 + 2)."""
    vecs = []
    for i in range(20):
        vecs.append([F(int(i == j)) for j in range(20)] + [F(0), F(0)])
    vecs.append([F(0)] * 20 + [F(1), F(0)]); vecs.append([F(0)] * 20 + [F(0), F(1)])
    vecs.append(list(h1) + list(g1)); vecs.append(list(h2) + list(g2))
    return rat_lattice_basis(vecs)
GBIG = [[GNS[i][j] if i < 20 and j < 20 else 0 for j in range(22)] for i in range(22)]
GBIG[20][20] = GBIG[21][21] = 8
def gram_of(basis): return mat_mul(mat_mul(basis, GBIG), transpose(basis))
# sigma: x0 -> i x0 sends the line (P, a, b) to (P, a + 2, b) (x0 is always the first coordinate of P)
perm = [LINES.index((P, (a + 2) % 8, b)) for (P, a, b) in LINES]
assert sorted(perm) == list(range(48))
assert all(G48[perm[s]][perm[t]] == G48[s][t] for s in range(48) for t in range(48))   # an isometry
# sigma on NS in the basis NSB: image of basis vector = integral combination of line images
line_int = [[int(x) for x in mat_mul([v], INV_NSB)[0]] for v in line_vecs]        # lines in NSB coords
# express each basis vector of NSB as an integral combination of lines (solve once)
L_mat = [[F(x) for x in r] for r in line_int]
# choose 20 lines whose integral coordinates form a unimodular matrix, else combine: use the
# Q-linear map sigma on NS_Q defined by lines, which is integral on NS since lines span NS
SIG = None
LB = [line_int[j] for j in B]                            # the 20 basis lines in NSB coordinates
LBinv = inverse(LB)
img = [line_int[perm[j]] for j in B]
SIG = mat_mul(LBinv, img)                               # rows: NSB-coordinates of sigma(NSB_i) ... (row convention)
# check on all lines: sigma(line_j) = line_perm(j), in row convention v -> v SIG
for j in range(48):
    assert mat_mul([line_int[j]], SIG)[0] == [F(x) for x in line_int[perm[j]]]
assert all(x.denominator == 1 for r in SIG for x in r)
SIGM = [[int(x) for x in r] for r in SIG]
def act_NS(x): return tuple(sum(x[i] * SIGM[i][j] for i in range(20)) % 1 for j in range(20))
IOTA = [[0, 1], [-1, 0]]                                 # row convention: e1 -> e2, e2 -> -e1
def act_T(t): return tuple(sum(t[i] * IOTA[i][j] for i in range(2)) % 1 for j in range(2))
def lin_comb(i, j, u, v): return tuple((i * a + j * b) % 1 for a, b in zip(u, v))
compatible = []
for h1, h2 in ANTI:
    def gamma(t):                                        # t = i g1 + j g2 -> i h1 + j h2
        for i in range(8):
            for j in range(8):
                if lin_comb(i, j, g1, g2) == t:
                    return lin_comb(i, j, h1, h2)
    for s in (1, 3):                                     # iota or iota^-1
        ok = True
        for t in (g1, g2):
            it = t
            for _ in range(s):
                it = act_T(it)
            if act_NS(gamma(t)) != gamma(it):
                ok = False
        if ok:
            compatible.append((h1, h2, s))
assert compatible
h1, h2, s = compatible[0]
H = overlattice(h1, h2)
GH = gram_of(H)
assert len(H) == 22 and all(x.denominator == 1 for r in GH for x in r)
GH = [[int(x) for x in r] for r in GH]
assert det(GH) == -1 and all(GH[i][i] % 2 == 0 for i in range(22)) and inertia(GH) == (3, 19)
# sigma_NS + iota^s maps H to H
SIG_BIG = [[F(SIGM[i][j]) if i < 20 and j < 20 else F(0) for j in range(22)] for i in range(22)]
IT = IOTA if s == 1 else [[0, -1], [1, 0]]
for i in range(2):
    for j in range(2):
        SIG_BIG[20 + i][20 + j] = F(IT[i][j])
HINV = inverse(H)
for v in H:
    w = mat_mul([v], SIG_BIG)[0]
    assert all(x.denominator == 1 for x in mat_mul([w], HINV)[0])
print(f"C. H = NS + T + glue: rank 22, even, det -1, signature (3, 19) (the K3 lattice); sigma : x0 -> i x0 "
      f"permutes the lines and, glued with iota{'' if s == 1 else '^-1'} on T, preserves H "
      f"({len(compatible)} compatible glue maps)")

# ---------------------------------------------------------------- D. Hodge classes in T (x) T
# projection of H to T_Q: the last two coordinates of a Z-basis of H span T^v = (1/8) Z^2
proj = rat_lattice_basis([v[20:] for v in H])
assert len(proj) == 2 and abs(det(proj)) == F(1, 64) and all((x * 8).denominator == 1 for v in proj for x in v)
def maps_into(m, n, src, tgt_den):                       # (m + n iota)(src) in (1/tgt_den) Z^2 ?
    M = [[m, n], [-n, m]]                                # row convention for m + n iota
    for v in src:
        w = [sum(v[i] * M[i][j] for i in range(2)) for j in range(2)]
        if any((x * tgt_den).denominator != 1 for x in w):
            return False
    return True
pure = [(m, n) for m in range(8) for n in range(8) if maps_into(m, n, proj, 1)]
assert pure == [(0, 0)]                                  # (i) only 8 Z[iota] maps T^v into T
def trace_form(m, n): return 2 * (m * m + n * n)         # tr(phi phi*) for phi = m + n iota
c_pure = trace_form(8, 0) // 2 // 1                      # 1/2 G.G at (m', n') = (1, 0) for phi = 8
c_proj = trace_form(1, 0) // 2
assert (c_pure, c_proj) == (64, 1)
short_proj = [(m, n) for m in range(-5, 6) for n in range(-5, 6) if c_proj * (m * m + n * n) <= 24]
short_pure = [(m, n) for m in range(-5, 6) for n in range(-5, 6) if c_pure * (m * m + n * n) <= 24]
R2 = {k: sum(1 for m in range(-5, 6) for n in range(-5, 6) if m * m + n * n == k) for k in range(25)}
assert len(short_proj) == sum(R2.values()) == 69 and short_pure == [(0, 0)]
norms = sorted({m * m + n * n for m, n in short_proj})
print("D. Hodge classes in T (x) T = End_Hdg(T) = Q(iota); projection of H to T_Q is T^v = T/8:")
print(f"   (i)  integral classes lying in T (x) T: 8 Z[iota], 1/2 G.G = 64 (m^2 + n^2), c = {c_pure}; "
      f"with 1/2 G.G <= 24 only G = 0")
print(f"   (ii) T (x) T-parts of integral Hodge classes: Z[iota] (id_T: diagonal, iota: graph of sigma), "
      f"1/2 G.G = m^2 + n^2, c = {c_proj}; {len(short_proj)} with 1/2 G.G <= 24, norms {norms}")
print("all stage 7 assertions passed")
