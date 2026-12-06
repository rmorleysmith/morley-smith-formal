r"""S51 stage 7 (E4): the Eisenstein split of the modular symbols of prime level N = 11, 23, 37, 389.

Manin symbols: the N + 1 points x of P^1(F_N); the symbol x is the path {g 0, g oo} for a matrix g with bottom row x
(the symbol oo = (0 : 1) is the path from 0 to i oo). As in S48's `x0_23_exact.py`:

- M*: the integer functions v on P^1(F_N) with v(x) + v(xS) = 0 and v(x) + v(xR) + v(xR^2) = 0. It is the dual of
  the relative homology H_1(X_0(N), cusps; Z), of rank 2g + 1.
- delta in M*: the boundary, delta(c : d) = [c = 0] - [d = 0]. H^1 = M*/Z delta is the cohomology of the curve.
- Hecke operators by Merel's matrices, (T_q v)(x) = sum v(x m); the involution (iota v)(x) = v(-x).

Asserted, exactly (integers and rationals):
A. rank M* = 2g + 1 = 3, 5, 5, 65; delta in M*; T_q delta = (q + 1) delta (q = 2, 3); T_2, T_3 and iota commute.
B. The characteristic polynomial of T_2 on H^1 is a square, P^2, with P = x + 2 at 11, x^2 + x - 1 at 23,
   x (x + 2) at 37 (the curves 37b and 37a); at 389, P has degree 32 and x + 2 divides it exactly once (389a).
C. **The Eisenstein functional.** M* (x) Q = Q delta + C, with C the image of T_2 - 3 (the cuspidal part: T_2 - 3 is
   invertible on it because |a_2| <= 2 sqrt 2 < 3). Let c be the projection onto Q delta, c(delta) = 1. Then c is the
   functional with c o T_q = (q + 1) c (checked at q = 2, 3), and **the least n with n c integral on M* is the
   cuspidal index n_N = (N - 1)/gcd(N - 1, 12): 5, 11, 3, 97.** The projection of the path {0, oo} to H_1(X, Q)
   pairs with a class [v] to v(oo) - c(v), so its denominator is that n: the order of the class of (0) - (oo) in
   the Jacobian (the reading through Abel-Jacobi and the Manin-Drinfeld splitting is [hand]; Ogg's theorem is the
   same number).
D. **The split.** det(3 - T_2 | H^1) = P(3)^2 is divisible by n_N^2. The curve's own factor is 3 - a_2(E):
   5 at 11a (divisible by 5: the curve is the Eisenstein part), 5 at 37a and at 389a (prime to 3 and to 97: the
   curve of positive rank is not Eisenstein), 3 at 37b (the Eisenstein curve of level 37). At 389 the complementary
   factor P(3)/5 is divisible by 97.
E. **L(E, 1)/Omega, exactly.** phi_E: the primitive vector of M* with T_2 phi = a_2(E) phi and iota phi = phi (the
   space is one-dimensional). g = gcd of phi over the closed symbols x in F_N^x. Then
   L(E, 1)/Omega = |phi(oo)|/(2 g) (the factor 2: the real parts of the periods form the lattice Z Omega/2 when
   E(R) is connected, and Z Omega/2 again, Omega being twice the least real period, when it is not; [hand]):
       11a1: 1/5;   37a1: 0;   37b1: 1/3;   389a1: **0**.
   The value 0 at 389 is a statement about integers: the eigenvector of the curve of rank 2 vanishes on the path
   from 0 to i oo. At 37a the sign of the functional equation forces it; at 389 the sign is +1.
F. Numerical cross-checks (mpmath, 30 digits): L(E, 1)/Omega = 1/5 for 11a1 and 1/3 for 37b1 to 1e-25. On the
   isogeny class of 11a: Omega(11a3) = 5 Omega(11a1) and Omega(11a2) = Omega(11a1)/5 to 1e-25, so
   Omega prod c_p / #T^2 is the same number for the three curves with (c_11, #T) = (5, 5), (1, 1), (1, 5).
   Asserted here: Delta = -11^5, -11, -11 and a_11 = 1 (split, so c_11 = v_11(Delta) by Tate's algorithm, [memory]);
   (5, 5) on 11a1 and (0, 0) on 11a3 have order 5, and #E(F_3) = 5 bounds the torsion of all three by 5.
   That 11a2 has no point of order 5 is LMFDB's value ([memory]).
G. **The Dedekind-Rademacher homomorphism of the eta quotient.** u_N = (eta(tau)/eta(N tau))^r, r = 24/gcd(N - 1, 12),
   is invariant under Gamma_0(N) (stage 6, Lean), so log u_N(gamma tau) - log u_N(tau) = 2 pi i Phi_N(gamma) with
   Phi_N : Gamma_0(N) -> Z a homomorphism. By Dedekind's formula for log eta, for c > 0,
       Phi_N(a b; c d) = (r/2) [ (a + d)(1 - N)/(12 c) - s(d, c) + s(d, c/N) ],
   s the Dedekind sum (computed by the reciprocity law, checked against the defining sum). Asserted: Phi_N is an
   integer on 60 elements of Gamma_0(N) at each level and additive on 30 products; Phi_N(T) = -n_N and
   Phi_N(1 0; -N 1) = +n_N (the winding numbers of u_N round the cusps oo and 0: its divisor n_N((0) - (oo)));
   the values have gcd 1 (Phi_N is onto Z); Phi_N(a -b; -c d) = -Phi_N(a b; c d); and the formula agrees with
   r (log eta(tau) - log eta(N tau)) evaluated by the product, to 1e-20, on three elements at each level.
H. **Two Eisenstein classes modulo n_N.** A homomorphism psi : Gamma_0(N) -> Z/n that kills the parabolic elements
   is a function on the closed Manin symbols: v(x) = psi(gamma_x), gamma_x in Gamma_0(N) carrying g 0 to g oo
   (lower right entry -1/x modulo N). n_N is prime at the four levels (5, 11, 3, 97).
   - v_Phi(x) = Phi_N(gamma_x) mod n_N, 0 at the two open symbols: it satisfies the Manin relations modulo n_N,
     is odd under x -> -x, is not zero, and **T_q v_Phi = (q + 1) v_Phi (mod n_N)** for q = 2, 3, 5, 7.
     This is the class of the n_N-th root of the eta quotient (the cuspidal class).
   - v_log(x) = log x (the discrete logarithm of F_N^x reduced modulo n_N), 0 at the open symbols: it satisfies
     the relations, is even, and **T_q v_log = (q + 1) v_log + (q - 1) log(q) delta (mod n_N)** for q = 2, 3, 5, 7.
     This is the class of the Shimura covering. The term in delta is not zero for some q: on M*/n_N the
     Eisenstein eigenvalue has a Jordan block, and (q - 1) log q is Mazur's invariant of T_q - q - 1 in the
     Eisenstein ideal modulo its square ([memory]: Mazur 1977, the good primes).
   Phi_N modulo n_N is not a function of d mod N (asserted): the two classes are different.
I. **The Eisenstein curve carries both.** For 11a1 (n = 5) and 37b1 (n = 3), phi+ and phi- the primitive
   eigenvectors of the curve with iota = +1, -1:
       phi+ = phi+(oo) delta (mod n);   (phi+ - phi+(oo) delta)/n = kappa v_log (mod n);
       phi- = kappa' v_Phi (mod n),     kappa, kappa' units.
   The first line is the denominator of E: every closed real period is divisible by n, the path from 0 to i oo
   is not, so L(E, 1)/Omega has n in its denominator. For 37a1 and 389a1 neither congruence can hold: 3 - a_2 = 5
   is a unit modulo n.
"""

from fractions import Fraction as Fr
from math import gcd, isqrt

S = ((0, -1), (1, 0))
R = ((0, -1), (1, 1))


def int_kernel(rows, n):
    """Z-basis of {v in Z^n : rows . v = 0}, by column reduction (saturated)."""
    cols = [[rows[i][j] for i in range(len(rows))] + [1 if k == j else 0 for k in range(n)] for j in range(n)]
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


def merel(q):
    return [((a, b), (c, d)) for a in range(1, q + 1) for d in range(1, q + 1) for b in range(a) for c in range(d)
            if a * d - b * c == q]


def solve_many(basis, vecs):
    """Coordinates of each vector of `vecs` in the independent integer vectors `basis` (exact rationals)."""
    k, n = len(basis), len(basis[0])
    A = [[Fr(basis[j][i]) for j in range(k)] + [Fr(v[i]) for v in vecs] for i in range(n)]
    r = 0
    for col in range(k):
        p = next(i for i in range(r, n) if A[i][col] != 0)
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][col]
        A[r] = [x * inv for x in A[r]]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                A[i] = [x - f * y if y != 0 else x for x, y in zip(A[i], A[r])]
        r += 1
    assert all(all(x == 0 for x in A[i][k:]) for i in range(r, n))        # every vector lies in the span
    return [[A[i][k + j] for i in range(k)] for j in range(len(vecs))]


def nullspace(M):
    """A basis of {x : M x = 0} over Q (M a list of rows of rationals)."""
    M = [[Fr(x) for x in row] for row in M]
    ncol = len(M[0])
    piv, r = [], 0
    for col in range(ncol):
        p = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][col]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [x - f * y if y != 0 else x for x, y in zip(M[i], M[r])]
        piv.append(col)
        r += 1
    free = [c for c in range(ncol) if c not in piv]
    out = []
    for fc in free:
        v = [Fr(0)] * ncol
        v[fc] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][fc]
        out.append(v)
    return out


def primitive(v):
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in v]
    g = 0
    for x in w:
        g = gcd(g, x)
    return [x // g for x in w]


def mat_mul(A, B):
    return [[sum(a * b for a, b in zip(row, col) if a and b) for col in zip(*B)] for row in A]


def charpoly(A):
    """det(x - A), coefficients from the leading one, by Faddeev-LeVerrier (exact)."""
    n = len(A)
    Mk = [[0] * n for _ in range(n)]
    c = [1]
    for k in range(1, n + 1):
        Mk = [[Mk[i][j] + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        Mk = mat_mul(A, Mk)
        tr = sum(Mk[i][i] for i in range(n))
        assert tr % k == 0                                 # the method is integral
        c.append(-tr // k)
    return c


def polydiv(u, v):
    u = [Fr(x) for x in u]
    q = []
    while len(u) >= len(v):
        t = u[0] / v[0]
        q.append(t)
        u = [x - t * y for x, y in zip(u, list(v) + [0] * (len(u) - len(v)))][1:]
    return q, u


def polyval(p, x):
    r = Fr(0)
    for co in p:
        r = r * x + co
    return r


def polysqrt(p):
    """The monic polynomial s with s^2 = p (p monic of even degree), or None."""
    n = (len(p) - 1) // 2
    s = [Fr(1)]
    for k in range(1, n + 1):
        # coefficient of x^(2n - k) in s^2 is 2 s_k + sum_{i=1}^{k-1} s_i s_{k-i}
        s.append((Fr(p[k]) - sum(s[i] * s[k - i] for i in range(1, k))) / 2)
    sq = [sum(s[i] * s[k - i] for i in range(max(0, k - n), min(k, n) + 1)) for k in range(2 * n + 1)]
    return s if sq == [Fr(x) for x in p] else None


def level(N, curves):
    pts = ['inf'] + list(range(N))
    idx = {x: i for i, x in enumerate(pts)}
    n = N + 1

    def norm(c, d):
        c %= N
        d %= N
        return 'inf' if c == 0 else d * pow(c, -1, N) % N

    def right(x, M):
        c, d = (0, 1) if x == 'inf' else (1, x)
        (a, b), (cc, dd) = M
        return norm(c * a + d * cc, c * b + d * dd)

    xS = {x: right(x, S) for x in pts}
    xR = {x: right(x, R) for x in pts}
    assert all(xS[xS[x]] == x and xR[xR[xR[x]]] == x for x in pts)
    # reduce by the S-relation: v(x) = sgn(x) u[rep(x)], and v = 0 at the fixed points of S
    rep, sgn, reps = {}, {}, []
    for x in pts:
        if x in rep:
            continue
        y = xS[x]
        if y == x:
            rep[x], sgn[x] = None, 0
        else:
            rep[x], sgn[x] = len(reps), 1
            rep[y], sgn[y] = len(reps), -1
            reps.append(x)
    rows, seen = [], set()
    for x in pts:
        if x in seen:
            continue
        orbit = [x, xR[x], xR[xR[x]]]
        seen.update(orbit)
        row = [0] * len(reps)
        for y in orbit:
            if rep[y] is not None:
                row[rep[y]] += sgn[y]
        rows.append(row)
    kern = int_kernel(rows, len(reps))
    B = [[0 if rep[x] is None else sgn[x] * u[rep[x]] for x in pts] for u in kern]
    for v in B:
        assert all(v[idx[x]] + v[idx[xS[x]]] == 0 and v[idx[x]] + v[idx[xR[x]]] + v[idx[xR[xR[x]]]] == 0 for x in pts)
    g = 1 + Fr(N + 1, 12) - Fr(1 + (1 if pow(N - 1, (N - 1) // 2, N) == 1 else -1), 4) \
        - Fr(1 + (1 if N % 3 == 1 else -1), 3) - 1
    assert g.denominator == 1
    g = int(g)
    k = len(B)
    assert k == 2 * g + 1
    delta = [0] * n
    delta[idx['inf']], delta[idx[0]] = 1, -1
    # A: operators on M* in the basis B
    def hecke(q, v):
        ms = merel(q)
        return [sum(v[idx[right(x, m)]] for m in ms) for x in pts]
    def iota(v):
        return [v[idx['inf' if x == 'inf' else (-x) % N]] for x in pts]
    imgs = [hecke(2, v) for v in B] + [hecke(3, v) for v in B] + [iota(v) for v in B] + [delta]
    co = solve_many(B, imgs)
    T2, T3, IO, dco = co[:k], co[k:2 * k], co[2 * k:3 * k], co[3 * k]
    assert all(x.denominator == 1 for M_ in (T2, T3, IO) for r_ in M_ for x in r_) and all(x.denominator == 1 for x in dco)
    T2 = [[int(x) for x in r_] for r_ in T2]
    T3 = [[int(x) for x in r_] for r_ in T3]
    IO = [[int(x) for x in r_] for r_ in IO]
    dco = [int(x) for x in dco]
    row_mul = lambda a, M_: [sum(a[i] * M_[i][j] for i in range(k)) for j in range(k)]
    assert row_mul(dco, T2) == [3 * x for x in dco] and row_mul(dco, T3) == [4 * x for x in dco]
    assert mat_mul(T2, T3) == mat_mul(T3, T2) and mat_mul(T2, IO) == mat_mul(IO, T2) and mat_mul(T3, IO) == mat_mul(IO, T3)
    assert mat_mul(IO, IO) == [[int(i == j) for j in range(k)] for i in range(k)]
    print("A. N = %d: genus %d, rank M* = %d; T_q delta = (q + 1) delta; T_2, T_3, iota commute" % (N, g, k), flush=True)
    # B: the characteristic polynomial of T_2 on H^1
    cp = charpoly(T2)
    PH, rem = polydiv(cp, [1, -3])
    assert not any(rem)
    P = polysqrt(PH)
    assert P is not None and all(x.denominator == 1 for x in P)
    P = [int(x) for x in P]
    assert len(P) == g + 1
    # C: the Eisenstein functional
    ns = nullspace([[T2[i][j] - (3 if i == j else 0) for j in range(k)] for i in range(k)])
    assert len(ns) == 1
    c = ns[0]
    scale = sum(d * x for d, x in zip(dco, c))
    assert scale != 0
    c = [x / scale for x in c]
    assert all(sum(T3[i][j] * c[j] for j in range(k)) == 4 * c[i] for i in range(k))
    den = 1
    for x in c:
        den = den * x.denominator // gcd(den, x.denominator)
    nN = (N - 1) // gcd(N - 1, 12)
    assert den == nN, (N, den, nN)
    # D: the split
    P3 = int(polyval(P, 3))
    assert P3 % nN == 0
    print("B-D. N = %d: P(3) = %d, divisible by n_N = %d; the Eisenstein functional has denominator exactly %d"
          % (N, P3, nN, den), flush=True)
    out = {"P": P, "P3": P3, "n": nN, "pts": pts, "idx": idx, "hecke": hecke, "delta": delta, "xS": xS, "xR": xR,
           "phi": {}, "phim": {}}
    # E: L(E, 1)/Omega
    for name, a2, expected in curves:
        q1, r1 = polydiv(P, [1, -a2])
        assert not any(r1)
        q2, r2 = polydiv(q1, [1, -a2])
        assert any(r2)                                    # a_2(E) is a simple root of P
        eqs = [[T2[i][j] - (a2 if i == j else 0) for i in range(k)] for j in range(k)] + \
              [[IO[i][j] - (1 if i == j else 0) for i in range(k)] for j in range(k)]
        sol = nullspace(eqs)                               # row vectors a with a (T2 - a2) = 0 and a (IO - 1) = 0
        assert len(sol) == 1
        a = primitive(sol[0])
        phi = [sum(a[i] * B[i][j] for i in range(k)) for j in range(n)]
        gg = 0
        for x in phi:
            gg = gcd(gg, x)
        phi = [x // gg for x in phi]
        assert hecke(2, phi) == [a2 * x for x in phi] and iota(phi) == phi
        gc = 0
        for x in range(1, N):
            gc = gcd(gc, phi[idx[x]])
        ratio = Fr(abs(phi[idx['inf']]), 2 * gc)
        assert ratio == expected, (name, ratio)
        assert (3 - a2) % 1 == 0
        print("E. %s: a_2 = %d, 3 - a_2 = %d (%s by n_N = %d); phi(oo) = %d, gcd on closed symbols %d:"
              " L(E, 1)/Omega = %s" % (name, a2, 3 - a2, "divisible" if (3 - a2) % nN == 0 else "not divisible",
                                       nN, phi[idx['inf']], gc, ratio), flush=True)
        out[name] = ratio
        out["phi"][name] = phi
        eqm = [[T2[i][j] - (a2 if i == j else 0) for i in range(k)] for j in range(k)] + \
              [[IO[i][j] + (1 if i == j else 0) for i in range(k)] for j in range(k)]
        solm = nullspace(eqm)
        assert len(solm) == 1
        am = primitive(solm[0])
        phim = [sum(am[i] * B[i][j] for i in range(k)) for j in range(n)]
        gm = 0
        for x in phim:
            gm = gcd(gm, x)
        phim = [x // gm for x in phim]
        assert hecke(2, phim) == [a2 * x for x in phim] and iota(phim) == [-x for x in phim]
        out["phim"][name] = phim
    return out


res11 = level(11, [("11a1", -2, Fr(1, 5))])
assert res11["P"] == [1, 2]
res23 = level(23, [])
assert res23["P"] == [1, 1, -1] and res23["P3"] == 11
res37 = level(37, [("37a1", -2, Fr(0)), ("37b1", 0, Fr(1, 3))])
assert res37["P"] == [1, 2, 0] and res37["P3"] == 15
res389 = level(389, [("389a1", -2, Fr(0))])
assert len(res389["P"]) == 33
q1, r1 = polydiv(res389["P"], [1, 2])
assert not any(r1)
compl = int(polyval(q1, 3))
assert res389["P3"] == 5 * compl and compl % 97 == 0 and 5 % 97 != 0
print("D. N = 389: P(3) = 5 * %d, and 97 divides the second factor: the Eisenstein prime is off the curve" % compl)

# F. numerical cross-checks
from mpmath import mp, mpf, sqrt, exp, pi, quad, inf, polyroots, findroot

mp.dps = 30


def count(a, p):
    a1, a2, a3, a4, a6 = a
    return 1 + sum((y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0
                   for x in range(p) for y in range(p))


def an_list(a, N, nmax):
    ps = [p for p in range(2, nmax + 1) if all(p % d for d in range(2, isqrt(p) + 1))]
    ap = {p: p + 1 - count(a, p) for p in ps}
    an = [0, 1] + [0] * (nmax - 1)
    for m in range(2, nmax + 1):
        p = next(q for q in ps if m % q == 0)
        k_, r_ = 0, m
        while r_ % p == 0:
            r_ //= p
            k_ += 1
        pk = p ** k_
        if r_ > 1:
            an[m] = an[pk] * an[r_]
        elif k_ == 1:
            an[m] = ap[p]
        elif N % p:
            an[m] = ap[p] * an[pk // p] - p * an[pk // (p * p)]
        else:
            an[m] = ap[p] ** k_
    return an


def real_period(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    psi = lambda x: 4 * x ** 3 + b2 * x ** 2 + 2 * b4 * x + b6
    rts = sorted(findroot(psi, mpf(r.real)) for r in polyroots([4, b2, 2 * b4, b6], maxsteps=300, extraprec=300)
                 if abs(r.imag) < mpf(10) ** -15)
    e1 = rts[-1]
    d1 = 12 * e1 ** 2 + 2 * b2 * e1 + 2 * b4
    tot = quad(lambda t: 2 / sqrt(d1 + (12 * e1 + b2) * t * t + 4 * t ** 4), [0, 1, 4, 16, 64, 256, inf])
    if len(rts) == 3:
        e3, e2 = rts[0], rts[1]
        tot += quad(lambda th: 1 / sqrt(e1 - e3 - (e2 - e3) * mp.sin(th) ** 2), [0, pi / 4, pi / 2])
    return 2 * tot


for name, a, N, expected in (("11a1", [0, -1, 1, -10, -20], 11, res11["11a1"]),
                             ("37b1", [0, 1, 1, -23, -50], 37, res37["37b1"])):
    an = an_list(a, N, 110)
    L1 = 2 * sum(mpf(an[m]) / m * exp(-2 * pi * m / sqrt(N)) for m in range(1, 111))
    Om = real_period(a)
    assert abs(L1 / Om - mpf(expected.numerator) / expected.denominator) < mpf(10) ** -25, (name, L1 / Om)
    print("F. %s: L(E, 1)/Omega = %s numerically, %s from the modular symbols" % (name, mp.nstr(L1 / Om, 20), expected))


def disc(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def ec_add(a, P, Q):
    """The group law on y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6 over Q (None is the origin)."""
    a1, a2, a3, a4, a6 = a
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1) - a1 * x3 - a3)


A11 = {"11a1": [0, -1, 1, -10, -20], "11a2": [0, -1, 1, -7820, -263580], "11a3": [0, -1, 1, 0, 0]}
assert [disc(A11[k_]) for k_ in ("11a1", "11a2", "11a3")] == [-11 ** 5, -11, -11]
for k_, a in A11.items():
    assert 11 + 1 - count(a, 11) == 1                    # split multiplicative: c_11 = v_11(Delta)
    assert count(a, 3) == 5                              # the torsion injects into E(F_3), of order 5
for k_, P0 in (("11a1", (Fr(5), Fr(5))), ("11a3", (Fr(0), Fr(0)))):
    a = A11[k_]
    x0, y0 = P0
    assert y0 * y0 + a[0] * x0 * y0 + a[2] * y0 == x0 ** 3 + a[1] * x0 * x0 + a[3] * x0 + a[4]
    Q = P0
    for _ in range(4):
        Q = ec_add(a, Q, P0)
    assert Q is None                                     # 5 P = 0, P != 0
O1 = real_period([0, -1, 1, -10, -20])
O2 = real_period([0, -1, 1, -7820, -263580])
O3 = real_period([0, -1, 1, 0, 0])
assert abs(O3 / O1 - 5) < mpf(10) ** -25 and abs(O1 / O2 - 5) < mpf(10) ** -25
q = [O1 * 5 / 25, O2 * 1 / 1, O3 * 1 / 25]
assert max(abs(x / q[0] - 1) for x in q) < mpf(10) ** -25
print("F. Omega(11a3) = 5 Omega(11a1), Omega(11a2) = Omega(11a1)/5; Omega c_11 / #T^2 = %s for the three curves"
      % mp.nstr(q[0], 20))

# G. the Dedekind-Rademacher homomorphism of the eta quotient
import random
from mpmath import log as mplog, mpc


def ded_slow(h, k):
    tot = Fr(0)
    for i in range(1, k):
        t = Fr(h * i, k)
        f = t - (t.numerator // t.denominator)
        if f != 0:
            tot += Fr(i, k) * (f - Fr(1, 2))
    return tot


def ded(h, k):
    """The Dedekind sum s(h, k), k > 0, gcd(h, k) = 1, by the reciprocity law."""
    h %= k
    if h == 0:
        return Fr(0)
    return Fr(-1, 4) + (Fr(h, k) + Fr(k, h) + Fr(1, h * k)) / 12 - ded(k % h, h)


assert all(ded(h, k) == ded_slow(h, k) for k in range(1, 30) for h in range(-35, 35) if gcd(h, k) == 1)


def Phi(g, N):
    (a, b), (c, d) = g
    assert a * d - b * c == 1 and c % N == 0
    if c < 0:
        a, b, c, d = -a, -b, -c, -d
    r, n = 24 // gcd(N - 1, 12), (N - 1) // gcd(N - 1, 12)
    if c == 0:
        return Fr(-n * a * b)                             # +-T^b acts as T^(ab)
    return Fr(r, 2) * (Fr((a + d) * (1 - N), 12 * c) - ded(d, c) + ded(d, c // N))


def mmul(g, h):
    (a, b), (c, d) = g
    (e, f), (g_, h_) = h
    return ((a * e + b * g_, a * f + b * h_), (c * e + d * g_, c * f + d * h_))


def gamma_x(x, N):
    """An element of Gamma_0(N) carrying g 0 to g oo, g = (1, x - 1; 1, x) (bottom row the symbol x)."""
    t = (1 + x * x) * pow(x, -1, N) % N
    gm = mmul(mmul(mmul(((1, x - 1), (1, x)), ((0, -1), (1, 0))), ((1, 0), (t, 1))), ((x, 1 - x), (-1, 1)))
    assert gm[1][0] % N == 0 and (gm[1][1] * x + 1) % N == 0
    return gm


def rand_gamma(N, rng, size=40):
    while True:
        c = N * rng.randint(1, size) * rng.choice((1, -1))
        d = rng.randint(-size * N, size * N)
        if gcd(c, d) != 1:
            continue
        a = pow(d, -1, abs(c))
        return ((a, (a * d - 1) // c), (c, d))


def log_eta(tau):
    """The continuous logarithm of eta on the upper half plane: pi i tau/12 + sum log(1 - q^m)."""
    q = exp(2j * pi * tau)
    tot, qm = pi * 1j * tau / 12, q
    while abs(qm) > mpf(10) ** -(mp.dps + 5):
        tot += mplog(1 - qm)
        qm *= q
    return tot


rng = random.Random(7)
LEVELS = ((11, res11), (23, res23), (37, res37), (389, res389))
for N, res in LEVELS:
    n, r = res["n"], 24 // gcd(N - 1, 12)
    gs = [rand_gamma(N, rng) for _ in range(60)]
    vals = [Phi(g, N) for g in gs]
    assert all(v.denominator == 1 for v in vals)
    assert all(Phi(mmul(gs[i], gs[i + 1]), N) == vals[i] + vals[i + 1] for i in range(0, 60, 2))
    assert all(Phi(((g[0][0], -g[0][1]), (-g[1][0], g[1][1])), N) == -v for g, v in zip(gs, vals))
    assert Phi(((1, 1), (0, 1)), N) == -n and Phi(((1, 0), (-N, 1)), N) == n
    gg = 0
    for v in vals:
        gg = gcd(gg, int(v))
    assert gg == 1
    # not a function of +-d modulo N
    by_d = {}
    for g, v in zip(gs, vals):
        by_d.setdefault(min(g[1][1] % N, -g[1][1] % N), set()).add(int(v) % n)
    assert any(len(v) > 1 for v in by_d.values())
    for g in gs[:3]:
        (a, b), (c, d) = g if g[1][0] > 0 else ((-g[0][0], -g[0][1]), (-g[1][0], -g[1][1]))
        tau = mpc(-d, 1) / c                              # c tau + d = i
        gtau = (a * tau + b) / mpc(0, 1)
        num = r * (log_eta(gtau) - log_eta(N * gtau) - log_eta(tau) + log_eta(N * tau)) / (2j * pi)
        assert abs(num - int(Phi(g, N))) < mpf(10) ** -20, (N, g, num)
    print("G. N = %d: Phi_N integral, additive, odd, onto Z; Phi_N(T) = %d, at the cusp 0: %d; agrees with the"
          " eta product" % (N, -n, n), flush=True)

# H. the two Eisenstein classes modulo n_N
classes = {}
for N, res in LEVELS:
    n = res["n"]
    assert all(n % t for t in range(2, n))                # n_N is prime here
    pts, idx, hecke, delta, xS, xR = res["pts"], res["idx"], res["hecke"], res["delta"], res["xS"], res["xR"]
    gen = next(g for g in range(2, N) if len({pow(g, k_, N) for k_ in range(N - 1)}) == N - 1)
    dlog = {pow(gen, k_, N): k_ for k_ in range(N - 1)}
    vlog = [0 if x in ('inf', 0) else dlog[x] % n for x in pts]
    vphi = [0 if x in ('inf', 0) else int(Phi(gamma_x(x, N), N)) % n for x in pts]
    for v in (vlog, vphi):
        assert all((v[idx[x]] + v[idx[xS[x]]]) % n == 0 and
                   (v[idx[x]] + v[idx[xR[x]]] + v[idx[xR[xR[x]]]]) % n == 0 for x in pts)
        assert any(v)
    assert all(vlog[idx[x]] == vlog[idx[-x % N]] and (vphi[idx[x]] + vphi[idx[-x % N]]) % n == 0 for x in range(1, N))
    ts = []
    for q in (2, 3, 5, 7):
        assert all((a - (q + 1) * b) % n == 0 for a, b in zip(hecke(q, vphi), vphi))
        t = (q - 1) * dlog[q] % n
        assert all((a - (q + 1) * b - t * dl) % n == 0 for a, b, dl in zip(hecke(q, vlog), vlog, delta))
        ts.append(t)
    assert any(ts)
    classes[N] = (vlog, vphi)
    print("H. N = %d, n = %d: T_q v_Phi = (q + 1) v_Phi; T_q v_log = (q + 1) v_log + t_q delta, t_q = (q - 1) log q"
          " = %s at q = 2, 3, 5, 7 (generator %d)" % (N, n, ts, gen), flush=True)
print("   N = 11: Phi_11(gamma_x) for x = 1..10: %s" % [int(Phi(gamma_x(x, 11), 11)) for x in range(1, 11)])

# I. the Eisenstein curve carries both classes
for N, res, name in ((11, res11, "11a1"), (37, res37, "37b1")):
    n, idx, delta = res["n"], res["idx"], res["delta"]
    vlog, vphi = classes[N]
    php, phm = res["phi"][name], res["phim"][name]
    s0 = php[idx['inf']]
    assert s0 % n != 0 and all((a - s0 * dl) % n == 0 for a, dl in zip(php, delta))
    psi = [(a - s0 * dl) // n for a, dl in zip(php, delta)]
    kap = next(k_ for k_ in range(1, n) if all((a - k_ * b) % n == 0 for a, b in zip(psi, vlog)))
    kapm = next(k_ for k_ in range(1, n) if all((a - k_ * b) % n == 0 for a, b in zip(phm, vphi)))
    print("I. %s: phi+ = %d delta (mod %d); (phi+ - %d delta)/%d = %d v_log; phi- = %d v_Phi (mod %d)"
          % (name, s0 % n, n, s0, n, kap, kapm, n))
for N, res, name in ((37, res37, "37a1"), (389, res389, "389a1")):
    n = res["n"]
    assert (3 - (-2)) % n != 0                            # a_2 = -2: the curve is not Eisenstein modulo n
print("all assertions passed")
