r"""X_0(23) inside its Jacobian, exactly (S48 stage 10, 26 Nov 2026). Standard library, integers only.

X_0(23) has genus 2. Its first homology and cohomology are computed with Manin symbols, the 24 points x of
P^1(F_23): the symbol x is the path {g 0, g oo} for a matrix g with bottom row x.

Objects, all exact:
- M*: the integer functions v on P^1(F_23) with v(x) + v(xS) = 0 and v(x) + v(xR) + v(xR^2) = 0 (R = ST). It is the
  dual of the relative homology H_1(X_0(23), cusps; Z), of rank 5.
- delta in M*: the boundary, delta(c : d) = [c = 0] - [d = 0]. H^1 := M* / Z delta is the cohomology of the curve,
  of rank 4; L = {v : v(oo) = 0} is a complement of Z delta.
- the pairing P(u, v) = sum_x u(xR) v(x) - u(x) v(xR) (the Riemann bilinear relation of S36, Bilinear2.lean).
- Hecke operators by Merel's matrices: (T_p v)(x) = sum v(x m) over m = (a b; c d) with ad - bc = p, a > b >= 0,
  d > c >= 0 ([memory] for the statement; checked below against q-expansions).
- S_2(Gamma_0(23)) with the basis f1 = eta(z)^2 eta(23z)^2 = q^2 + ..., f2 = eta(z) eta(23z) theta_Q(z) = q + ...,
  Q = x^2 + xy + 6y^2 (level23_siegel.py).

Asserts:
A. rank M* = 5; delta lies in M* and in the radical of P; P/6 is integral and unimodular on L (det 1): the cup
   product of H^1(X_0(23), Z).
B. T_p maps M* to M* (p = 2, 3, 5, 7); T_p delta = (p + 1) delta; the T_p commute; they are self-adjoint for P.
C. On S_2 (exact q-expansions, 60 coefficients): the span of f1, f2 is stable under T_p; the characteristic
   polynomial of T_p is x^2 - t_p x + n_p with (t_p, n_p) = (-1, -1), (0, -5), (-2, -4), (2, -4) for p = 2, 3, 5, 7.
   On H^1 the characteristic polynomial of T_p is its square. T_2^2 + T_2 - 1 = 0 on H^1: real multiplication by
   Z[(1 + sqrt 5)/2]. T_3 = -1 - 2 T_2 on H^1.
D. **The cusp class has order 11.** With Q(x) = x^2 + x - 1: Q(T_2) v is an integer multiple n_v of delta for every
   v in M*, Q(3) = 11, and the gcd of the n_v is prime to 11. So the projection of the path {0, oo} to H_1(X, Q) has
   denominator exactly 11.
E. **Two classes in the Neron-Severi group, and the curves that carry them.** theta = P/6 and
   theta_p = theta(T_p . , .) are alternating integral forms on H^1 (p = 2, 3, 5). With
   (E . E') = Pf(E + E') - Pf(E) - Pf(E') (normalised by Pf(theta) = 1):
       theta . theta = 2,   theta . theta_p = t_p,   theta_p . theta_p = 2 n_p.
   For p = 2 the Gram matrix is [[2, -1], [-1, -2]], of determinant -5: the lattice Z[(1 + sqrt 5)/2] with the form
   2 Norm. theta is the class of the curve (the theta divisor of a Jacobian of genus 2): theta . theta = 2 = 2g - 2.
   T_2 has norm -1, so it is an automorphism of the Jacobian, and theta(T_2 . , T_2 .) = theta - theta_2: the class
   of the second copy T_2^{-1}(X) of the curve. The two copies have Gram matrix [[2, 3], [3, 2]] (intersection number 3),
   again of determinant -5.
F. The polynomials (x^2 - a_p x + p)(x^2 - a_p' x + p) = x^4 - t_p x^3 + (2p + n_p) x^2 - p t_p x + p^2 are irreducible
   over Q for p = 2, 3, 5, 7.
G. **No further classes.** Let alpha, beta be roots of x^2 - a_p x + p, x^2 - a_p' x + p. If alpha^m = beta^m or
   alpha^m = conj(beta)^m then s_m(a_p) = alpha^m + conj(alpha)^m is rational. For p = 2, 5, 7 and 1 <= m <= 30
   (every m with phi(m) <= 8) s_m(a_p) is irrational, so exactly two of the six products of pairs of Frobenius
   eigenvalues are p times a root of unity. By Tate's theorem ([memory]) the Jacobian mod p has geometric Picard
   number 2, and the Picard number of J_0(23) is at most that: it is exactly 2, and since -5 is squarefree the
   Neron-Severi group is Z theta + Z theta_2. For p = 3, a_3 = +-sqrt 5 and s_2 = -1 is rational: mod 3 the
   Picard number is larger.
H. The Eisenstein prime: Norm(p + 1 - a_p) = (p + 1)^2 - t_p (p + 1) + n_p = 11, 11, 44, 44 for p = 2, 3, 5, 7,
   each divisible by 11. It is the value at 1 of the polynomial in F, the number of points of the Jacobian over
   F_p ([memory]: Eichler-Shimura, Weil). The gcd over p = 3, 5, 7 is 11, a bound for the rational torsion.
I. Wilton's congruence: tau(n) = c(n) mod 23 for n <= 400, where eta(z) eta(23z) = sum c(n) q^n is the weight-one
   form in f2.
J. An equation ([memory]): y^2 = (x^3 - x + 1)(x^3 - 8x^2 + 3x - 7) = x^6 - 8x^5 + 2x^4 + 2x^3 - 11x^2 + 10x - 7.
   Its number of points over F_p (two at infinity) is p + 1 - t_p for p = 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, with
   t_p the trace of T_p on S_2 from the q-expansions. (A necessary check of the equation, not a proof.)
   At p = 3: t_3 = 0 and the polynomial in F is x^4 + x^2 + 9, a polynomial in x^2 (the source of the case p = 3 in G).

Not asserted: that P/6 is the intersection form (S36 proves the bilinear relation for period vectors;
unimodularity is A); that the denominator in D is the order of the divisor class (0) - (oo) (Abel-Jacobi and the
Manin-Drinfeld splitting, [hand]; Ogg's value is the numerator of (23 - 1)/12 = 11, [memory]).
"""
from fractions import Fraction as Fr
from math import gcd, isqrt

N = 23
pts = ['inf'] + list(range(N))
idx = {x: i for i, x in enumerate(pts)}
n = len(pts)

def norm(c, d):
    c %= N; d %= N
    assert (c, d) != (0, 0)
    return 'inf' if c == 0 else (d * pow(c, -1, N)) % N

def row(x):
    return (0, 1) if x == 'inf' else (1, x)

def right(x, M):
    c, d = row(x)
    (a, b), (cc, dd) = M
    return norm(c * a + d * cc, c * b + d * dd)

S = ((0, -1), (1, 0))
R = ((0, -1), (1, 1))
sig = {x: right(x, R) for x in pts}
assert all(right(right(x, S), S) == x and sig[sig[sig[x]]] == x for x in pts)

def relation_rows():
    rows = []
    for x in pts:
        r = [0] * n; r[idx[x]] += 1; r[idx[right(x, S)]] += 1; rows.append(r)
        r = [0] * n; r[idx[x]] += 1; r[idx[sig[x]]] += 1; r[idx[sig[sig[x]]]] += 1; rows.append(r)
    return rows

def int_kernel(rows, n):
    """Z-basis of {v in Z^n : rows . v = 0}, by column Hermite reduction (saturated)."""
    cols = [[rows[i][j] for i in range(len(rows))] + [1 if k == j else 0 for k in range(n)]
            for j in range(n)]
    m = len(rows)
    piv = 0
    for i in range(m):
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

def in_Mstar(v):
    return all(sum(a * b for a, b in zip(r, v)) == 0 for r in REL)

REL = relation_rows()
Mstar = int_kernel(REL, n)
assert len(Mstar) == 5
delta = [0] * n
for x in pts:
    c, d = row(x)
    delta[idx[x]] = (1 if c % N == 0 else 0) - (1 if d % N == 0 else 0)
assert in_Mstar(delta) and delta[idx['inf']] == 1
e_inf = [0] * n; e_inf[idx['inf']] = 1
L = int_kernel(REL + [e_inf], n)
assert len(L) == 4

def pair(u, v):
    return sum(u[idx[sig[x]]] * v[idx[x]] - u[idx[x]] * v[idx[sig[x]]] for x in pts)

assert all(pair(delta, v) == 0 and pair(v, delta) == 0 for v in Mstar)
G = [[pair(u, v) for v in L] for u in L]
assert all(G[i][j] == -G[j][i] for i in range(4) for j in range(4))
assert all(g % 6 == 0 for r in G for g in r)
W = [[g // 6 for g in r] for r in G]                       # theta = P / 6 on the basis L

def pf(E):
    return E[0][1] * E[2][3] - E[0][2] * E[1][3] + E[0][3] * E[1][2]

assert pf(W) in (1, -1)                                    # unimodular
pfW = pf(W)
print("A. rank M* = 5; delta in M*, in the radical of P; P/6 integral and unimodular on H^1 (Pf = %d)" % pfW)

# --- Hecke operators (Merel)
def merel(p):
    out = []
    for a in range(1, p + 1):
        for d in range(1, p + 1):
            for b in range(a):
                for c in range(d):
                    if a * d - b * c == p:
                        out.append(((a, b), (c, d)))
    return out

def hecke(p, v):
    ms = merel(p)
    return [sum(v[idx[right(x, m)]] for m in ms) for x in pts]

def solve_in(basis, v):
    """integer coordinates of v in the given independent integer vectors (exact), or None"""
    k = len(basis)
    A = [[Fr(basis[j][i]) for j in range(k)] + [Fr(v[i])] for i in range(n)]
    r = 0; piv = []
    for col in range(k):
        p = next((i for i in range(r, n) if A[i][col] != 0), None)
        if p is None:
            return None
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][col] for x in A[r]]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col]; A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(col); r += 1
    if any(A[i][k] != 0 for i in range(r, n)):
        return None
    sol = [A[i][k] for i in range(k)]
    assert all(s.denominator == 1 for s in sol)
    return [int(s) for s in sol]

BAS5 = L + [delta]                                          # a basis of M*
PRIMES = (2, 3, 5, 7)
T5 = {}                                                     # matrices on M* in the basis L + [delta]
for p in PRIMES:
    rowsT = []
    for v in BAS5:
        tv = hecke(p, v)
        assert in_Mstar(tv), p
        co = solve_in(BAS5, tv)
        assert co is not None
        rowsT.append(co)
    assert rowsT[4] == [0, 0, 0, 0, p + 1]                  # T_p delta = (p + 1) delta
    T5[p] = rowsT
def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
for p in PRIMES:
    for q in PRIMES:
        assert mat_mul(T5[p], T5[q]) == mat_mul(T5[q], T5[p])
A4 = {p: [r[:4] for r in T5[p][:4]] for p in PRIMES}        # T_p on H^1 = M*/Z delta, basis L
for p in PRIMES:
    AW = mat_mul(A4[p], W)                                  # theta(T b_i, b_k)
    assert all(AW[i][k] == -AW[k][i] for i in range(4) for k in range(4)), p   # self-adjoint <=> alternating
print("B. T_p preserves M*, T_p delta = (p + 1) delta, the T_p commute and are self-adjoint (p = 2, 3, 5, 7)")

# --- S_2(Gamma_0(23)) by q-expansions
NT = 60 * 7 + 10
def eta_prod(exps, nt):
    poly = [0] * (nt + 1); poly[0] = 1
    for d, r in exps:
        for k in range(1, nt // d + 1):
            e = d * k
            for _ in range(r):
                for i in range(nt, e - 1, -1):
                    poly[i] -= poly[i - e]
    return poly
def theta_Q(nt):
    t = [0] * (nt + 1)
    Bd = isqrt(4 * nt) + 3
    for x in range(-Bd, Bd + 1):
        for y in range(-Bd, Bd + 1):
            v = x * x + x * y + 6 * y * y
            if v <= nt:
                t[v] += 1
    return t
def pmul(a, b, nt):
    c = [0] * (nt + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(nt + 1 - i):
                c[i + j] += ai * b[j]
    return c
f1 = [0, 0] + eta_prod([(1, 2), (23, 2)], NT)[:NT - 1]
f2 = [0] + pmul(eta_prod([(1, 1), (23, 1)], NT), theta_Q(NT), NT)[:NT]
assert f1[:6] == [0, 0, 1, -2, -1, 2] and f2[:6] == [0, 1, 1, -3, -2, 2]
def hecke_q(p, f, nt):
    return [f[p * k] + (p * f[k // p] if k % p == 0 else 0) for k in range(nt + 1)]
EXPECT = {2: (-1, -1), 3: (0, -5), 5: (-2, -4), 7: (2, -4)}
for p in PRIMES:
    M2 = []
    for f in (f1, f2):
        g = hecke_q(p, f, 60)
        b2 = g[1]                                           # coefficient of f2 (f2 = q + ...)
        b1 = g[2] - b2 * f2[2]                              # then of f1 (f1 = q^2 + ...)
        assert all(g[k] == b1 * f1[k] + b2 * f2[k] for k in range(61)), p
        M2.append((b1, b2))
    t = M2[0][0] + M2[1][1]; nrm = M2[0][0] * M2[1][1] - M2[0][1] * M2[1][0]
    assert (t, nrm) == EXPECT[p], (p, t, nrm)
    # characteristic polynomial of T_p on H^1 is (x^2 - t x + nrm)^2: check through Cayley-Hamilton on the quadratic
    A = A4[p]
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    Qm = [[mat_mul(A, A)[i][j] - t * A[i][j] + nrm * I4[i][j] for j in range(4)] for i in range(4)]
    assert all(x == 0 for r in Qm for x in r), p            # T^2 - t T + nrm = 0 on H^1
    assert sum(A[i][i] for i in range(4)) == 2 * t          # trace
assert A4[3] == [[-(1 if i == j else 0) - 2 * A4[2][i][j] for j in range(4)] for i in range(4)]   # T_3 = -1 - 2 T_2
print("C. S_2 = <f1, f2> is Hecke stable; (t_p, n_p) = (-1, -1), (0, -5), (-2, -4), (2, -4); "
      "T_p^2 - t_p T_p + n_p = 0 on H^1, trace 2 t_p")

# --- D. the cusp class
A5 = T5[2]
I5 = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
Q5 = [[mat_mul(A5, A5)[i][j] + A5[i][j] - I5[i][j] for j in range(5)] for i in range(5)]
assert all(Q5[i][j] == 0 for i in range(5) for j in range(4))       # Q(T_2) v is a multiple of delta
nv = [Q5[i][4] for i in range(5)]
assert nv[4] == 3 * 3 + 3 - 1 == 11                                # Q(3) = 11 on delta
g_nv = 0
for i in range(4):
    g_nv = gcd(g_nv, abs(nv[i]))
assert g_nv % 11 != 0
order = 11 // gcd(11, g_nv)
assert order == 11
print("D. Q(T_2) v = n_v delta with n_v = %s on the basis of L and 11 on delta; the cusp class has order 11" % nv[:4])

# --- E. Neron-Severi classes
def dot(E1, E2):
    S2 = [[E1[i][j] + E2[i][j] for j in range(4)] for i in range(4)]
    return (pf(S2) - pf(E1) - pf(E2)) // pfW
assert dot(W, W) == 2
for p in (2, 3, 5):
    Ep = mat_mul(A4[p], W)
    t, nrm = EXPECT[p]
    assert dot(W, Ep) == t and dot(Ep, Ep) == 2 * nrm, (p, dot(W, Ep), dot(Ep, Ep))
E2 = mat_mul(A4[2], W)
gram = [[dot(W, W), dot(W, E2)], [dot(E2, W), dot(E2, E2)]]
assert gram == [[2, -1], [-1, -2]] and gram[0][0] * gram[1][1] - gram[0][1] * gram[1][0] == -5
# independence of theta and theta_2 as forms
flatW = [W[i][j] for i in range(4) for j in range(4)]; flatE = [E2[i][j] for i in range(4) for j in range(4)]
assert any(flatW[i] * flatE[j] != flatW[j] * flatE[i] for i in range(16) for j in range(16))
# the second copy of the curve: theta(T_2 . , T_2 .) = theta - theta_2
A2 = A4[2]
A2t = [[A2[j][i] for j in range(4)] for i in range(4)]
Wsecond = mat_mul(mat_mul(A2, W), A2t)
assert Wsecond == [[W[i][j] - E2[i][j] for j in range(4)] for i in range(4)]
assert [[dot(W, W), dot(W, Wsecond)], [dot(Wsecond, W), dot(Wsecond, Wsecond)]] == [[2, 3], [3, 2]]
print("E. theta . theta = 2, theta . theta_p = t_p, theta_p . theta_p = 2 n_p (p = 2, 3, 5); "
      "Gram of (theta, theta_2) = [[2, -1], [-1, -2]], det -5; the curve and its image under T_2: [[2, 3], [3, 2]]")

# --- F. Frobenius polynomials
def irreducible_quartic(c3, c2, c1, c0):
    """x^4 + c3 x^3 + c2 x^2 + c1 x + c0 over Q: no rational root, no factorisation into monic integer quadratics"""
    f = lambda x: x ** 4 + c3 * x ** 3 + c2 * x * x + c1 * x + c0
    if any(f(r) == 0 for r in range(-abs(c0), abs(c0) + 1) if r != 0 and c0 % r == 0):
        return False
    for b in range(-abs(c0), abs(c0) + 1):
        if b == 0 or c0 % b:
            continue
        dd = c0 // b
        for a in range(-200, 201):
            c = c3 - a
            if b + dd + a * c == c2 and a * dd + b * c == c1:
                return False
    return True
for p in PRIMES:
    t, nrm = EXPECT[p]
    assert irreducible_quartic(-t, 2 * p + nrm, -p * t, p * p), p
print("F. the Frobenius polynomials x^4 - t x^3 + (2p + n) x^2 - p t x + p^2 are irreducible for p = 2, 3, 5, 7")
# --- G. the Picard number is 2
def rational_power_sums(p, t, nrm, mmax=30):
    """the m <= mmax with s_m = alpha^m + conj(alpha)^m rational; elements u + v a of Z[a]/(a^2 - t a + nrm)"""
    prev, cur, out = (2, 0), (0, 1), []
    for m in range(1, mmax + 1):
        if cur[1] == 0:
            out.append(m)
        u, v = cur
        prev, cur = cur, (-nrm * v - p * prev[0], u + t * v - p * prev[1])
    return out
assert all(rational_power_sums(p, *EXPECT[p]) == [] for p in (2, 5, 7))
assert 2 in rational_power_sums(3, *EXPECT[3])
assert -5 % 4 != 0 and all(-5 % (q * q) != 0 for q in (2, 3, 5))          # -5 is squarefree
print("G. s_m(a_p) is irrational for 1 <= m <= 30, p = 2, 5, 7: the Picard number is exactly 2 "
      "(Tate's theorem, [memory]); at p = 3, s_m is rational for m = %s" % rational_power_sums(3, *EXPECT[3]))

# --- H. the Eisenstein prime 11
NPTS = {p: (p + 1) ** 2 - EXPECT[p][0] * (p + 1) + EXPECT[p][1] for p in PRIMES}
assert NPTS == {2: 11, 3: 11, 5: 44, 7: 44}
assert all(v % 11 == 0 for v in NPTS.values())
assert all(NPTS[p] == 1 - EXPECT[p][0] + (2 * p + EXPECT[p][1]) - p * EXPECT[p][0] + p * p for p in PRIMES)  # = P_p(1)
assert gcd(gcd(NPTS[3], NPTS[5]), NPTS[7]) == 11
print("H. Norm(p + 1 - a_p) = P_p(1) = %s for p = 2, 3, 5, 7: divisible by 11; gcd over p = 3, 5, 7 is 11"
      % [NPTS[p] for p in PRIMES])

# --- I. Wilton's congruence
tau = [0] + eta_prod([(1, 24)], 400)[:400]
cc = [0] + eta_prod([(1, 1), (23, 1)], 400)[:400]
assert tau[1:5] == [1, -24, 252, -1472] and cc[1:5] == [1, -1, -1, 0]
assert all((tau[k] - cc[k]) % 23 == 0 for k in range(1, 401))
print("I. tau(n) = c(n) mod 23 for n <= 400, eta(z) eta(23z) = sum c(n) q^n")
# --- J. an equation, by point counts
def trace_q(p):
    """trace of T_p on <f1, f2> from the coefficients of q and q^2 of T_p f1, T_p f2"""
    def coords(f):
        g1 = f[p]; g2 = f[2 * p] + (p * f[1] if p == 2 else 0)
        return g2 - g1 * f2[2], g1
    return coords(f1)[0] + coords(f2)[1]
assert all(trace_q(p) == EXPECT[p][0] for p in PRIMES)
SEXTIC = [-7, 10, -11, 2, 2, -8, 1]
def polymul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c
assert polymul([1, -1, 0, 1], [-7, 3, -8, 1]) == SEXTIC
COUNTS = {}
for p in (3, 5, 7, 11, 13, 17, 19, 29, 31, 37):
    cnt = 2
    for x in range(p):
        v = sum(c * pow(x, i, p) for i, c in enumerate(SEXTIC)) % p
        cnt += 1 if v == 0 else (2 if pow(v, (p - 1) // 2, p) == 1 else 0)
    assert cnt == p + 1 - trace_q(p), p
    COUNTS[p] = cnt
assert COUNTS == {3: 4, 5: 8, 7: 6, 11: 18, 13: 8, 17: 12, 19: 24, 29: 36, 31: 32, 37: 36}
assert EXPECT[3][0] == 0 and 2 * 3 + EXPECT[3][1] == 1          # P_3(x) = x^4 + x^2 + 9
print("J. y^2 = (x^3 - x + 1)(x^3 - 8x^2 + 3x - 7) has p + 1 - t_p points over F_p for ten primes: %s" % COUNTS)
print("\nall assertions passed")
