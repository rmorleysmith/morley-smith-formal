"""Level 23 (genus 2): the Riemann bilinear relations in Manin symbols and the period matrix in
Siegel's upper half-space.

S_2(Gamma0(23)) has dimension 2. Basis (eta quotients and a theta series, all from memory and
checked here numerically):
  f1 = eta(z)^2 eta(23z)^2                         = q^2 + ...
  f2 = eta(z) eta(23z) theta_Q(z),  Q = x^2+xy+6y^2 = q + ...
Both satisfy f|W_23 = -f (checked), so int_0^{i oo} f = -2 E(i/sqrt 23), E the Eichler integral.

Manin symbols m(x) = int_{A_x 0}^{A_x oo} f over P^1(F_23) (reps 1 and (0 -1; 1 j)), sigma the right
action of ST, (c:d) -> (d : d - c). Checks:
  * two- and three-term relations;
  * (R1) sum_x m_1(x) m_2(sigma x) = sum_x m_1(sigma x) m_2(x)   (Bilinear2.riemannBilinear_first);
  * (R2) H_ij = (i/12) sum_x (m_i(sigma x) conj m_j(x) - m_i(x) conj m_j(sigma x)) is Hermitian and
    positive definite (Bilinear2.peterssonInnerCosets_eq_intersection: H_ij = <f_j, f_i>);
  * the integral cohomology lattice L (integer solutions of the relations with v(1) = 0), rank 4,
    the pairing <<.,.>> on it (= 6 x a unimodular symplectic form), a symplectic basis, and the
    normalised period matrix Omega = A^{-1} B: symmetric with Im Omega > 0.

Output of 20 Nov 2026: relations to 3e-15; (R1) to 4e-16 relative (a genuine check, f1 != f2);
Gram matrix [[0.0460471, 0.0599724], [0.0599724, 0.13387]], positive definite; lattice rank 4 with
intersection matrix 6 x (unimodular), det 6^4; Omega = A^{-1}B =
[[-0.064320+0.869970i, -0.587957-0.409931i], [-0.587957-0.409931i, 1.112926+0.276078i]],
symmetric to 1e-15, Im Omega positive definite (det 0.0721): a point of Siegel's upper half-space.
"""
import cmath
import math
from fractions import Fraction

N = 23
NT = 3000


def eta_prod(exps, nt):
    """q-expansion (from q^0) of prod_n prod_(d, r) (1 - q^{dn})^r, without the q-power prefactor."""
    poly = [0] * (nt + 1)
    poly[0] = 1
    for d, r in exps:
        for n in range(1, nt // d + 1):
            e = d * n
            for _ in range(r):
                for i in range(nt, e - 1, -1):
                    poly[i] -= poly[i - e]
    return poly


def theta_Q(nt):
    t = [0] * (nt + 1)
    B = int(math.isqrt(4 * nt)) + 3
    for x in range(-B, B + 1):
        for y in range(-B, B + 1):
            v = x * x + x * y + 6 * y * y
            if v <= nt:
                t[v] += 1
    return t


def mul(a, b, nt):
    c = [0] * (nt + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(0, nt + 1 - i):
                if b[j]:
                    c[i + j] += ai * b[j]
    return c


base1 = eta_prod([(1, 2), (23, 2)], NT)
f1 = [0, 0] + base1[: NT - 1]                     # q^2 * prod
base2 = eta_prod([(1, 1), (23, 1)], NT)
eta1 = [0] + base2[:NT]                            # q * prod
f2 = mul(eta1, theta_Q(NT), NT)
forms = [f1, f2]
print("f1:", f1[:12])
print("f2:", f2[:12])


def ev(a, z):
    q = cmath.exp(2j * math.pi * z)
    s, qn = 0, 1
    for n in range(len(a)):
        s += a[n] * qn
        qn *= q
    return s


def E(a, z):
    """Eichler integral int_{i oo}^z f = sum a_n q^n / (2 pi i n)."""
    q = cmath.exp(2j * math.pi * z)
    s, qn = 0, q
    for n in range(1, len(a)):
        s += a[n] * qn / (2j * math.pi * n)
        qn *= q
        if abs(qn) < 1e-30:
            break
    return s


# Fricke check f(-1/(23 z)) = -23 z^2 f(z)
z0 = 0.13 + 0.31j
for k, f in enumerate(forms):
    lhs = ev(f, -1 / (23 * z0))
    rhs = -23 * z0 ** 2 * ev(f, z0)
    print(f"Fricke f{k+1}: |f(-1/23z) + 23 z^2 f(z)| = {abs(lhs - rhs):.2e}")


def act(g, z):
    (a, b), (c, d) = g
    return (a * z + b) / (c * z + d)


def per(f, g):
    """int_z^{g z} f for g in Gamma0(23), any z."""
    (a, b), (c, d) = g
    if c == 0:
        return 0
    z = complex(-d / c, 1 / abs(c))
    return E(f, act(g, z)) - E(f, z)


def gamma_for(j):
    """g in Gamma0(23) with g 0 = -1/j, small lower-left entry."""
    inv = pow(j, -1, N)
    best = None
    for a in range(inv - 3 * N, inv + 3 * N + 1, N):
        c = 1 - a * j
        if best is None or abs(c) < abs(best[2]):
            best = (a, -1, c, j)
    a, b, c, d = best
    assert a * d - b * c == 1 and c % N == 0
    return ((a, b), (c, d))


pts = ['inf'] + list(range(N))


def norm(c, d):
    c %= N
    d %= N
    return 'inf' if c == 0 else (d * pow(c, -1, N)) % N


def row(x):
    return (0, 1) if x == 'inf' else (1, x)


def right(x, M):
    c, d = row(x)
    (a, b), (cc, dd) = M
    return norm(c * a + d * cc, c * b + d * dd)


S = ((0, -1), (1, 0))
ST = ((0, -1), (1, 1))

symbols = []
for f in forms:
    I0 = -2 * E(f, 1j / math.sqrt(N))
    m = {}
    m['inf'] = I0                     # sym 1 = int_0^{i oo} f
    m[0] = -I0                        # sym (0 -1; 1 0) = int_{oo}^0 f
    for j in range(1, N):
        m[j] = -per(f, gamma_for(j))  # int_{-1/j}^0 f
    symbols.append(m)

for k, m in enumerate(symbols):
    t2 = max(abs(m[x] + m[right(x, S)]) for x in pts)
    t3 = max(abs(m[x] + m[right(x, ST)] + m[right(right(x, ST), ST)]) for x in pts)
    print(f"f{k+1}: two-term {t2:.1e}, three-term {t3:.1e}")

m1, m2 = symbols
sig = {x: right(x, ST) for x in pts}
R1 = sum(m1[x] * m2[sig[x]] - m1[sig[x]] * m2[x] for x in pts)
print("(R1) sum m1(x) m2(sx) - m1(sx) m2(x) =", R1)
scale = sum(abs(m1[x] * m2[sig[x]]) for x in pts)
print("     relative to the size of the terms:", abs(R1) / scale)


def herm(mi, mj):
    return 1j / 12 * sum(mi[sig[x]] * mj[x].conjugate() - mi[x] * mj[sig[x]].conjugate() for x in pts)


H = [[herm(symbols[i], symbols[j]) for j in range(2)] for i in range(2)]
print("(R2) Gram matrix H_ij = <f_j, f_i>:")
for r in H:
    print("     ", [f"{v.real:.6g}{v.imag:+.2e}i" for v in r])
detH = (H[0][0] * H[1][1] - H[0][1] * H[1][0]).real
print("     Hermitian:", abs(H[0][1] - H[1][0].conjugate()) < 1e-9, " det =", detH,
      " positive definite:", H[0][0].real > 0 and detH > 0)

# ---------- the integral lattice and its intersection form ----------
idx = {x: i for i, x in enumerate(pts)}
n = len(pts)
rows = []
for x in pts:
    r = [0] * n
    r[idx[x]] += 1
    r[idx[right(x, S)]] += 1
    rows.append(r)
    r = [0] * n
    r[idx[x]] += 1
    r[idx[sig[x]]] += 1
    r[idx[sig[sig[x]]]] += 1
    rows.append(r)
r = [0] * n
r[idx['inf']] = 1
rows.append(r)


def int_kernel(rows, n):
    """Z-basis of {v in Z^n : rows . v = 0}, by column-style Hermite reduction."""
    # Work with the matrix [rows ; I] and do unimodular column operations on rows.
    cols = [[rows[i][j] for i in range(len(rows))] + [1 if k == j else 0 for k in range(n)]
            for j in range(n)]
    m = len(rows)
    piv = 0
    for i in range(m):
        # bring a gcd into column `piv` at row i among columns piv..n-1
        while True:
            nz = [j for j in range(piv, n) if cols[j][i] != 0]
            if not nz:
                break
            jmin = min(nz, key=lambda j: abs(cols[j][i]))
            cols[piv], cols[jmin] = cols[jmin], cols[piv]
            done = True
            for j in range(piv + 1, n):
                if cols[j][i] != 0:
                    qt = cols[j][i] // cols[piv][i]
                    cols[j] = [a - qt * b for a, b in zip(cols[j], cols[piv])]
                    if cols[j][i] != 0:
                        done = False
            if done:
                break
        if any(cols[j][i] != 0 for j in range(piv, n)):
            piv += 1
    return [c[m:] for c in cols[piv:]]


L = int_kernel(rows, n)
print("rank of the integral cohomology lattice:", len(L))


def pair(u, v):
    return sum(u[idx[sig[x]]] * v[idx[x]] - u[idx[x]] * v[idx[sig[x]]] for x in pts)


G = [[pair(u, v) for v in L] for u in L]
print("intersection matrix <<b_k, b_l>> on the lattice basis:")
for r in G:
    print("     ", r)


def det(M):
    M = [[Fraction(x) for x in r] for r in M]
    k = len(M)
    d = Fraction(1)
    for i in range(k):
        p = next((r for r in range(i, k) if M[r][i] != 0), None)
        if p is None:
            return 0
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, k):
            fct = M[r][i] / M[i][i]
            M[r] = [a - fct * b for a, b in zip(M[r], M[i])]
    return d


dG = det(G)
print("det =", dG, " (6^4 =", 6 ** 4, ")")

# symplectic basis for G/6 by integer search on small combinations
import itertools
Gs = [[g // 6 for g in r] for r in G]
assert all(g % 6 == 0 for r in G for g in r)


def p6(u, v):
    return sum(u[i] * Gs[i][j] * v[j] for i in range(4) for j in range(4))


vecs = [v for v in itertools.product(range(-2, 3), repeat=4) if any(v)]
a1 = next(v for v in vecs if any(p6(v, w) == 1 for w in vecs))
b1 = next(w for w in vecs if p6(a1, w) == 1)


def proj(v):
    """Symplectic Gram-Schmidt: v - <v,b1> a1 + <v,a1> b1 is orthogonal to a1 and b1."""
    x, y = p6(v, b1), p6(v, a1)
    return tuple(v[i] - x * a1[i] + y * b1[i] for i in range(4))


comp = [proj(tuple(1 if i == k else 0 for i in range(4))) for k in range(4)]
cands = [tuple(sum(c * u[i] for c, u in zip(cs, comp)) for i in range(4))
         for cs in itertools.product(range(-2, 3), repeat=4)]
a2, b2 = next((u, w) for u in cands for w in cands if p6(u, w) == 1)
Bas = [a1, a2, b1, b2]
print("symplectic basis (coordinates in the lattice basis):", Bas, " det =", det(Bas))

# cohomology classes of f: v_f = m_f + I0 e, e the boundary class; then coordinates in Bas
O0 = lambda x: x != 'inf'      # A_x 0 or A_x oo in the orbit of 0 ...


def coords(m):
    """Least squares: m (with m('inf') removed by the boundary class) = sum c_k (lattice vector)."""
    # boundary class e(x) = [A_x oo ~ 0] - [A_x 0 ~ 0]
    e = {}
    for x in pts:
        if x == 'inf':
            e[x] = 0 - 1          # A = 1: oo not ~ 0, 0 ~ 0
        elif x == 0:
            e[x] = 1 - 0          # A = S: S oo = 0, S 0 = oo
        else:
            e[x] = 1 - 1          # A = M j: M j oo = 0, M j 0 = -1/j ~ 0
    v = [m[x] + m['inf'] * e[x] for x in pts]
    lat = [[sum(B[k] * L[k][i] for k in range(4)) for i in range(n)] for B in Bas]
    # solve 4x4 normal equations
    A = [[sum(lat[a][i] * lat[b][i] for i in range(n)) for b in range(4)] for a in range(4)]
    y = [sum(lat[a][i] * v[i] for i in range(n)) for a in range(4)]
    import copy
    M = [A[r][:] + [y[r]] for r in range(4)]
    for i in range(4):
        p = max(range(i, 4), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        for r in range(4):
            if r != i:
                fct = M[r][i] / M[i][i]
                M[r] = [a - fct * b for a, b in zip(M[r], M[i])]
    c = [M[r][4] / M[r][r] for r in range(4)]
    resid = max(abs(sum(c[k] * lat[k][i] for k in range(4)) - v[i]) for i in range(n))
    return c, resid


Pi = []
for k, m in enumerate(symbols):
    c, resid = coords(m)
    print(f"f{k+1}: coordinates in the symplectic basis {['%.6g%+.6gi' % (z.real, z.imag) for z in c]},"
          f" residual {resid:.1e}")
    Pi.append(c)

Amat = [[Pi[i][0], Pi[i][1]] for i in range(2)]
Bmat = [[Pi[i][2], Pi[i][3]] for i in range(2)]


def inv2(M):
    d = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return [[M[1][1] / d, -M[0][1] / d], [-M[1][0] / d, M[0][0] / d]]


def mm(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


for name, Om in (("A^-1 B", mm(inv2(Amat), Bmat)), ("B^-1 A", mm(inv2(Bmat), Amat))):
    sym = abs(Om[0][1] - Om[1][0])
    Y = [[Om[i][j].imag for j in range(2)] for i in range(2)]
    detY = Y[0][0] * Y[1][1] - Y[0][1] * Y[1][0]
    print(f"Omega = {name}: [[{Om[0][0]:.6f}, {Om[0][1]:.6f}], [{Om[1][0]:.6f}, {Om[1][1]:.6f}]]")
    print(f"   symmetric to {sym:.1e};  Im Omega = {Y},  det {detY:.6g},"
          f"  positive definite: {Y[0][0] > 0 and detY > 0},  negative definite: {Y[0][0] < 0 and detY > 0}")
