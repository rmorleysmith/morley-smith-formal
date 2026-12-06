"""S42 stage 6(c): Pham's polyhedron for the Fermat quartic, its homology, and the period of the 2-form.

U = {(u, v, t) in C^3 : u^4 + v^4 + t^4 = 1}, the affine part of the Fermat quartic surface
X : u^4 + v^4 + t^4 = w^4 (isomorphic to x^4 + y^4 + z^4 + w^4 = 0 over Q(zeta_8)). U retracts onto
Pham's polyhedron, the join mu_4 * mu_4 * mu_4: vertices (zeta^j, 0, 0), (0, zeta^j, 0), (0, 0, zeta^j);
a triangle for each (j1, j2, j3), the cell {(zeta^j1 s1^(1/4), zeta^j2 s2^(1/4), zeta^j3 s3^(1/4)) : s in the
standard simplex} (Pham 1965; Milnor's join description [memory]).

Asserts:
A. The complex has 12 vertices, 48 edges, 64 triangles. Smith normal forms of the boundary matrices:
   H_0 = Z, H_1 = 0, H_2 = Z^27 (no torsion); Euler characteristic 28 = 1 + 27.
B. The action of mu_4^3 (rotating the vertices of each factor): by the Hopf trace formula the character of
   H_2 is sum_i (-1)^i tr(g | C_i) - 1, and every character a in {1,2,3}^3 of mu_4^3 occurs exactly once,
   no character with some a_i = 0 occurs. Of the 27, the 21 with a1 + a2 + a3 != 0 mod 4 are the characters
   (a1, a2, a3, -(a1+a2+a3)) of H^2_prim(X) (stage 6(a)); the 6 with sum 0 are those of H^1 of the curve
   at infinity u^4 + v^4 + t^4 = 0 (genus 3): 27 = 21 + 6.
C. The holomorphic 2-form omega = du dv / t^3 has character (1,1,1) (it is the eigenform of type (2,0)), and
     int over the real cell of omega = (1/16) Gamma(1/4)^3 / Gamma(3/4) = varpi^2 / (2 sqrt 2),
   (a) to 50 digits from Stirling's Gamma and the AGM; (b) to 1e-11 by quadrature that never uses Gamma:
   with v = (1 - u^4)^(1/4) w the integral is int_0^1 (1 - u^4)^(-1/2) du * int_0^1 (1 - w^4)^(-3/4) dw, and
   tanh-sinh gives varpi/2 (the lemniscate arc) and varpi/sqrt 2 for the two factors. Over Pham's cycle gamma = (1 - g1)(1 - g2)(1 - g3) Delta, a closed
   chain (checked: its boundary is 0), the period is (1 - i)^3 varpi^2/(2 sqrt 2) = -zeta_8 varpi^2.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from itertools import product, combinations
from math import exp, sinh, cosh, pi, sqrt, factorial

# ---------------------------------------------------------------- A. the join and its homology
VERT = [(f, j) for f in range(3) for j in range(4)]                    # factor f, root zeta^j
EDGE = [((f, j), (g, k)) for f, g in combinations(range(3), 2) for j in range(4) for k in range(4)]
TRI = [((0, j1), (1, j2), (2, j3)) for j1, j2, j3 in product(range(4), repeat=3)]
assert (len(VERT), len(EDGE), len(TRI)) == (12, 48, 64)
VI = {v: i for i, v in enumerate(VERT)}
EI = {e: i for i, e in enumerate(EDGE)}
def d1():                                               # 12 x 48
    M = [[0] * len(EDGE) for _ in VERT]
    for c, (a, b) in enumerate(EDGE):
        M[VI[b]][c] += 1; M[VI[a]][c] -= 1
    return M
def d2():                                               # 48 x 64
    M = [[0] * len(TRI) for _ in EDGE]
    for c, (a, b, x) in enumerate(TRI):
        M[EI[(b, x)]][c] += 1; M[EI[(a, x)]][c] -= 1; M[EI[(a, b)]][c] += 1
    return M
def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
                          for i in range(len(A))]
D1, D2 = d1(), d2()
assert all(v == 0 for row in matmul(D1, D2) for v in row)            # d o d = 0

def smith_diagonal(M):                                  # elementary divisors of an integer matrix
    A = [row[:] for row in M]
    m, n = len(A), len(A[0])
    diag, r = [], 0
    while r < min(m, n):
        piv = None
        for i in range(r, m):
            for j in range(r, n):
                if A[i][j] and (piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]])):
                    piv = (i, j)
        if piv is None:
            break
        i, j = piv
        A[r], A[i] = A[i], A[r]
        for row in A:
            row[r], row[j] = row[j], row[r]
        done = False
        while not done:
            done = True
            for i in range(r + 1, m):                    # clear the column
                if A[i][r]:
                    q = A[i][r] // A[r][r]
                    A[i] = [x - q * y for x, y in zip(A[i], A[r])]
                    if A[i][r]:
                        A[r], A[i] = A[i], A[r]; done = False
            for j in range(r + 1, n):                    # clear the row
                if A[r][j]:
                    q = A[r][j] // A[r][r]
                    for row in A:
                        row[j] -= q * row[r]
                    if A[r][j]:
                        for row in A:
                            row[r], row[j] = row[j], row[r]
                        done = False
            if done:                                     # divisibility of the rest
                bad = next(((i, j) for i in range(r + 1, m) for j in range(r + 1, n)
                            if A[i][j] % A[r][r]), None)
                if bad:
                    A[r] = [x + y for x, y in zip(A[r], A[bad[0]])]; done = False
        diag.append(abs(A[r][r])); r += 1
    return diag
S1, S2 = smith_diagonal(D1), smith_diagonal(D2)
r1, r2 = len(S1), len(S2)
assert set(S1) == {1} and set(S2) == {1}                # no torsion anywhere
H0, H1, H2 = len(VERT) - r1, (len(EDGE) - r1) - r2, len(TRI) - r2
assert (r1, r2) == (11, 37) and (H0, H1, H2) == (1, 0, 27)
assert len(VERT) - len(EDGE) + len(TRI) == 28 == H0 - H1 + H2
print("A. Pham's polyhedron mu_4 * mu_4 * mu_4: 12, 48, 64 cells; Smith normal forms all 1: "
      "H_0 = Z, H_1 = 0, H_2 = Z^27 (Euler characteristic 28)")

# ---------------------------------------------------------------- B. the mu_4^3 action on H_2
IPOW = [(1, 0), (0, 1), (-1, 0), (0, -1)]
def trace_H2(g):                                        # Hopf: sum (-1)^i tr C_i = tr H_0 - tr H_1 + tr H_2
    c0 = sum(4 for f in range(3) if g[f] == 0)
    c1 = sum(16 for f, h in combinations(range(3), 2) if g[f] == 0 and g[h] == 0)
    c2 = 64 if g == (0, 0, 0) else 0
    return c2 - c1 + c0 - 1
mult = {}
for a in product(range(4), repeat=3):
    re = im = 0
    for g in product(range(4), repeat=3):
        t = trace_H2(g)
        u = IPOW[(-sum(x * y for x, y in zip(a, g))) % 4]
        re += t * u[0]; im += t * u[1]
    assert im == 0 and re % 64 == 0
    mult[a] = re // 64
assert all(mult[a] == (1 if 0 not in a else 0) for a in mult)
on_X = [a for a in mult if mult[a] and sum(a) % 4]
at_inf = [a for a in mult if mult[a] and sum(a) % 4 == 0]
assert (len(on_X), len(at_inf)) == (21, 6)
X_chars = sorted(tuple(list(a) + [(-sum(a)) % 4]) for a in on_X)
assert X_chars == sorted(b for b in product((1, 2, 3), repeat=4) if sum(b) % 4 == 0)
print("B. H_2 = sum of the 27 characters {1,2,3}^3 of mu_4^3, each once; 21 extend to the characters of "
      "H^2_prim(X), 6 (sum = 0 mod 4) are H^1 of the genus-3 curve at infinity")

# ---------------------------------------------------------------- C. the period of omega
getcontext().prec = 60
def agm(a, b):
    for _ in range(16):
        a, b = (a + b) / 2, (a * b).sqrt()
    return a
def compute_pi():
    a, b, t, p = D(1), 1 / D(2).sqrt(), D(1) / 4, D(1)
    for _ in range(10):
        an = (a + b) / 2
        b = (a * b).sqrt(); t -= p * (a - an) ** 2; a = an; p *= 2
    return (a + b) ** 2 / (4 * t)
PI = compute_pi(); VARPI = PI / agm(D(1), D(2).sqrt())
def bernoulli(m):
    B = [Fraction(0)] * (m + 1); B[0] = Fraction(1)
    for n in range(1, m + 1):
        B[n] = -sum(Fraction(factorial(n + 1) // (factorial(k) * factorial(n + 1 - k))) * B[k]
                    for k in range(n)) / (n + 1)
    return B
BERN = bernoulli(70)
def log_gamma(z):
    shift = D(1)
    for k in range(50):
        shift *= z + k
    w = z + 50
    s = (w - D(1) / 2) * w.ln() - w + (2 * PI).ln() / 2
    for k in range(1, 34):
        s += D(BERN[2 * k].numerator) / D(BERN[2 * k].denominator) / (2 * k * (2 * k - 1) * w ** (2 * k - 1))
    return s - shift.ln()
G14, G34 = log_gamma(D(1) / 4).exp(), log_gamma(D(3) / 4).exp()
cell = G14 ** 3 / (16 * G34)
assert abs(cell - VARPI ** 2 / (2 * D(2).sqrt())) < D(10) ** -50
# (b) direct quadrature of int_0^1 du int_0^{(1-u^4)^{1/4}} dv (1 - u^4 - v^4)^{-3/4}, tanh-sinh both ways
def tanh_sinh(f, a, b, h=1 / 64, kmax=400):             # int_a^b f, f may blow up at the ends
    s = 0.0
    for k in range(-kmax, kmax + 1):
        t = k * h
        x = pi / 2 * sinh(t)
        if abs(x) > 300:                                # the weight has underflowed
            continue
        w = pi / 2 * cosh(t) / cosh(x) ** 2
        ya = 1 / (exp(2 * x) + 1)                       # (1 - tanh x)/2: distance to a, as a fraction
        yb = 1 / (exp(-2 * x) + 1)                      # (1 + tanh x)/2: distance to b, computed directly
        if w < 1e-300 or ya == 0.0 or yb == 0.0:
            continue
        da, db = (b - a) * ya, (b - a) * yb
        if da == 0.0 or db == 0.0:                      # underflow: the node's share is below 1e-50
            continue
        point = a + da if ya < 0.5 else b - db
        s += w * f(point, da, db)                       # point, distance to a, distance to b
    return s * h * (b - a) / 2
# substituting v = (1 - u^4)^(1/4) w, the cell integral factorises:
#   int_0^1 du (1 - u^4)^(-1/2)  *  int_0^1 dw (1 - w^4)^(-3/4)
arc = tanh_sinh(lambda u, du, dbu: (dbu * (1 + u) * (1 + u * u)) ** -0.5, 0.0, 1.0)
beta = tanh_sinh(lambda w, dw, dbw: (dbw * (1 + w) * (1 + w * w)) ** -0.75, 0.0, 1.0)
assert abs(arc - float(VARPI) / 2) < 1e-13, arc               # the lemniscate arc: varpi/2
assert abs(beta - float(VARPI) / sqrt(2)) < 1e-12, beta       # (1/4) B(1/4, 1/4) = varpi/sqrt 2
quad = arc * beta
assert abs(quad - float(VARPI) ** 2 / (2 * sqrt(2))) < 1e-11, quad
# omega has character (1,1,1): u -> iu, v -> iv, t -> it multiply du dv / t^3 by i, i, i^-3 = i
# Pham's cycle: gamma = (1 - g1)(1 - g2)(1 - g3) Delta as a chain of triangles; its boundary vanishes
chain = {}
for e1, e2, e3 in product((0, 1), repeat=3):
    sign = (-1) ** (e1 + e2 + e3)
    tri = TRI.index(((0, e1), (1, e2), (2, e3)))
    chain[tri] = chain.get(tri, 0) + sign
vec = [chain.get(c, 0) for c in range(64)]
assert all(sum(D2[r][c] * vec[c] for c in range(64)) == 0 for r in range(48))
# integral over g^e Delta of omega = i^(e1 + e2 + e3) * cell, so over gamma: (1 - i)^3 * cell
period = (1 - 1j) ** 3 * float(VARPI) ** 2 / (2 * sqrt(2))
zeta8 = complex(1, 1) / sqrt(2)
assert abs(period - (-zeta8 * float(VARPI) ** 2)) < 1e-12
print(f"C. int_Delta du dv/t^3 = Gamma(1/4)^3/(16 Gamma(3/4)) = varpi^2/(2 sqrt 2) = {str(cell)[:22]} "
      f"(50 digits; quadrature {quad:.13f} = (varpi/2)(varpi/sqrt 2))")
print("   over Pham's cycle (1 - g1)(1 - g2)(1 - g3) Delta (closed): (1 - i)^3 varpi^2/(2 sqrt 2) = -zeta_8 varpi^2")
print("all stage 6(c) assertions passed")
