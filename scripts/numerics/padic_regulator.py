r"""S51 stage 12(C)(ii) (R5): the p-adic Birch-Swinnerton-Dyer formula of Mazur, Tate and Teitelbaum for 389a1
(rank 2) and 37a1 (rank 1), with the p-adic regulator computed from scratch.

Needs mpmath (it loads stage 12(C)(i)'s `padic_L.py`, which loads `mazur_tate.py` and `eisenstein_split.py`; about
30 seconds in all).

Objects (p a good ordinary odd prime, E: y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6).
- Frobenius on de Rham cohomology. With Y = y + (a1 x + a3)/2, Y^2 = Q(x), Q monic cubic, the classes
  w0 = dx/Y, w1 = x dx/Y span H^1_dR(E/Q_p). Kedlaya's algorithm (Monsky-Washnitzer cohomology; x -> x^p,
  Y -> Y^p (1 + (Q(x^p) - Q(x)^p)/Y^(2p))^(1/2)) gives the matrix M of Frobenius in this basis, with trace a_p and
  determinant p. Its unit-root line (the eigenline of the unit root alpha) is spanned by w1 + c w0.
- The p-adic sigma function (Mazur-Tate). With z the formal logarithm of E and x(z) = z^-2 + ..., sigma is the odd
  function z exp(-sum_{k>=0} (x_k + c [k = 0]) z^(k+2)/((k+1)(k+2))), x(z) - z^-2 = sum x_k z^k, so that
  -(log sigma)'' = x + c. Rewritten in the formal parameter t = -x/y it lies in Z_p[[t]] for exactly one c; that c is
  the unit-root coefficient above (checked here: c gives integral coefficients, c + 1 does not).
- The p-adic height, in Stein and Wuthrich's normalisation (Math. Comp. 82 (2013), (4.1), [source, P]). For P in
  E(Q), Q = nP reducing to the identity modulo p (and on the identity component at the bad prime, automatic here
  since c_N = 1), x(Q) = a/d^2:
      h(P) = (2/n^2) log_p(d/sigma(t(Q))),
  log_p the Iwasawa logarithm. Pairing <P, R> = (h(P + R) - h(P) - h(R))/2; Reg_p = det <P_i, P_j> on the
  generators. Mazur, Stein and Tate (Doc. Math. 2006, (1.1)) write h_MST = (1/p) log_p(sigma/d) and the pairing
  (P, R) = h_MST(P) + h_MST(R) - h_MST(P + R), so their regulator is Reg_p/p^r; their table (Section 4.3) gives it
  for 389a1 at p = 5 and 7, checked here.
- The p-adic L-function L_p(E, T) = sum a_k T^k of stage 12(C)(i), built on phi = stage 7's primitive plus symbol.
  Calibration: phi = u_E lambda_E, lambda_E the symbol normalised by the BSD period Omega_E = 2 w_1 (two real
  components, Delta > 0), found from the quadratic twist by chi_5:
      sum_a chi_5(a) lambda_E(a/5) = sqrt 5 L(E, chi_5, 1)/Omega_E.

Asserted:
A. Kedlaya: tr M = a_p and det M = p modulo p^(N - 1).
B. sigma_c has p-integral coefficients up to degree 2p + 2 (and beyond, to the working degree); sigma_{c+1} does not.
C. The height is quadratic and satisfies the parallelogram law, h(2P) = 4h(P) and
   h(P + R) + h(P - R) = 2h(P) + 2h(R), to the working precision (a check of the evaluation).
D. Calibration (mpmath, 30 digits, margin 1e-20): sqrt 5 L(E, chi_5, 1)/w_1 = 8 for 389a1 and 2 for 37a1; with the
   exact sums sum chi_5(a) phi(a/5) = -8 and 2 this gives u_E = -2 for 389a1 and +2 for 37a1.
E. The formula (Sha, Tamagawa numbers, torsion all 1 for both curves): with gamma = 1 + p,
      a_r(lambda_E) log_p(gamma)^r = (1 - 1/alpha)^2 Reg_p,
   r = 2 for 389a1 at p = 3, 5, 7, 11, 13, and r = 1 for 37a1 at p = 5, 7, 11, 13, modulo p^(n - 1 + r) (the
   left side is exact to that power: a_r modulo p^(n - 1) as in stage 12(C)(i), log_p(gamma) of valuation 1), which
   exceeds the common valuation of the two sides.
F. Mazur-Stein-Tate's table for 389a1: Reg_p/p^2 = 1 + 2*5 + 2*5^2 + 4*5^3 + 3*5^4 + O(5^5) and
   6 + 3*7^2 + 2*7^3 + O(7^4) (their values, read by a fetch agent, [source, P]; truncated to our precision).
"""
import contextlib
import importlib.util
import io
import math
import os
from fractions import Fraction as Fr

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("padic_L", os.path.join(HERE, "padic_L.py"))
PL = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(PL)
MT, ES = PL.MT, PL.ES


# ---------------------------------------------------------------- p-adic rationals
def vp(x, p):
    if x == 0:
        return 10 ** 9
    n, d, v = x.numerator, x.denominator, 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def rnd(x, p, W):
    """x rounded to relative p-adic precision W (a rational with small height, p-adically close to x)."""
    if x == 0:
        return Fr(0)
    v = vp(x, p)
    u = x / Fr(p) ** v
    m = p ** W
    ui = u.numerator * pow(u.denominator, -1, m) % m
    if ui > m // 2:
        ui -= m
    return Fr(ui) * Fr(p) ** v


def logp(u, p, W):
    """Iwasawa logarithm of a p-adic unit u, to absolute precision about p^W."""
    assert vp(u, p) == 0
    m = p ** W
    w = pow(u.numerator * pow(u.denominator, -1, m) % m, p - 1, m)
    y, s, pw = Fr(w - 1), Fr(0), Fr(1)
    for k in range(1, 3 * W + 5):
        pw *= y
        s = rnd(s + (-1) ** (k + 1) * pw / k, p, W + 6)
    return s / (p - 1)


# ---------------------------------------------------------------- polynomials (low degree first)
def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))])


def pscal(c, a):
    return trim([c * x for x in a])


def psub(a, b):
    return padd(a, pscal(-1, b))


def pmul(a, b):
    if not a or not b:
        return []
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return trim(r)


def pder(a):
    return trim([i * a[i] for i in range(1, len(a))])


def pdivmod(a, b):
    a, q = list(a), [Fr(0)] * max(len(a) - len(b) + 1, 1)
    while len(trim(a)) >= len(b):
        c, s = a[-1] / b[-1], len(a) - len(b)
        q[s] = c
        for i, y in enumerate(b):
            a[s + i] -= c * y
    return trim(q), a


def bezout(a, b):
    r0, r1, u0, u1, v0, v1 = a, b, [Fr(1)], [], [], [Fr(1)]
    while r1:
        q, r = pdivmod(r0, r1)
        r0, r1, u0, u1, v0, v1 = r1, r, u1, psub(u0, pmul(q, u1)), v1, psub(v0, pmul(q, v1))
    assert len(r0) == 1
    return pscal(1 / r0[0], u0), pscal(1 / r0[0], v0)


# ---------------------------------------------------------------- Kedlaya
def kedlaya(Q, p, K, W):
    """Matrix of Frobenius on w0 = dx/Y, w1 = x dx/Y for Y^2 = Q(x) (columns: images of w0, w1)."""
    dQ = pder(Q)
    u, v = bezout(Q, dQ)
    Qp = [Fr(1)]
    for _ in range(p):
        Qp = pmul(Qp, Q)
    E = [rnd(c, p, W) for c in psub([Q[i // p] if i % p == 0 else Fr(0) for i in range(3 * p + 1)], Qp)]
    cols = []
    for i in range(2):
        buckets, Ek, bc = {}, [Fr(1)], Fr(1)
        for k in range(K):
            m = (p * (2 * k + 1) - 1) // 2
            mono = [Fr(0)] * (p * (i + 1) - 1) + [Fr(p)]
            buckets[m] = padd(buckets.get(m, []), pscal(bc, pmul(mono, Ek)))
            Ek = [rnd(c, p, W) for c in pmul(Ek, E)]
            bc *= (Fr(-1, 2) - k) / (k + 1)
        for m in range(max(buckets), 0, -1):                  # A dx/Y^(2m+1) -> (R + 2S'/(2m-1)) dx/Y^(2m-1)
            A = buckets.get(m, [])
            if not A:
                continue
            _, S = pdivmod(pmul(A, v), Q)
            R, rem = pdivmod(psub(A, pmul(S, dQ)), Q)
            assert not trim(rem)
            new = padd(R, pscal(Fr(2, 2 * m - 1), pder(S)))
            buckets[m - 1] = [rnd(c, p, W) for c in padd(buckets.get(m - 1, []), new)]
        B = buckets[0]
        while len(B) > 2:                                       # d(x^k Y) = (k x^(k-1) Q + x^k Q'/2) dx/Y
            k = len(B) - 3
            rel = padd(pmul([Fr(0)] * (k - 1) + [Fr(k)], Q) if k >= 1 else [], pmul([Fr(0)] * k + [Fr(1, 2)], dQ))
            B = trim([rnd(x, p, W) for x in psub(B, pscal(B[-1] / rel[-1], rel))])
        cols.append(B + [Fr(0)] * (2 - len(B)))
    return [[cols[0][0], cols[1][0]], [cols[0][1], cols[1][1]]]


def unit_root_c(M, p, N):
    v = [Fr(0), Fr(1)]
    for _ in range(N + 6):
        v = [M[0][0] * v[0] + M[0][1] * v[1], M[1][0] * v[0] + M[1][1] * v[1]]
        assert vp(v[1], p) == 0
        v = [rnd(v[0] / v[1], p, N + 6), Fr(1)]
    return v[0]


# ---------------------------------------------------------------- power series in t
def smul(a, b, K):
    r = [Fr(0)] * (K + 1)
    for i, x in enumerate(a[:K + 1]):
        if x:
            for j, y in enumerate(b[:K + 1 - i]):
                r[i + j] += x * y
    return r


def sinv(a, K):
    r = [Fr(0)] * (K + 1)
    r[0] = 1 / a[0]
    for n in range(1, K + 1):
        r[n] = -sum(a[k] * r[n - k] for k in range(1, min(n, len(a) - 1) + 1)) / a[0]
    return r


def sexp(f, K):
    e = [Fr(1)] + [Fr(0)] * K
    for n in range(1, K + 1):
        e[n] = sum(k * f[k] * e[n - k] for k in range(1, n + 1) if k < len(f)) / n
    return e


def scomp(f, g, K):
    r, pw = [Fr(0)] * (K + 1), [Fr(1)] + [Fr(0)] * K
    for i in range(min(len(f), K + 1)):
        if f[i]:
            r = [r[j] + f[i] * pw[j] for j in range(K + 1)]
        pw = smul(pw, g, K)
    return r


def srev(g, K):
    h = [Fr(0), Fr(1)] + [Fr(0)] * (K - 1)
    for _ in range(K + 1):
        gh = scomp(g, h, K)
        h = [h[i] - (gh[i] - (1 if i == 1 else 0)) for i in range(K + 1)]
    return h


def sigma_t(ainv, c, K):
    """sigma(t) to degree K, for -(log sigma)'' = x + c."""
    a1, a2, a3, a4, a6 = [Fr(x) for x in ainv]
    L = K + 4
    L3 = L + 3
    w = [Fr(0)] * (L3 + 1)                                   # w = -1/y = t^3 + ..., Silverman IV.1
    for _ in range(L3 + 1):
        w2 = smul(w, w, L3)
        w3 = smul(w2, w, L3)
        new = [Fr(0)] * (L3 + 1)
        new[3] = Fr(1)
        tw, t2w, tw2 = [Fr(0)] + w[:L3], [Fr(0), Fr(0)] + w[:L3 - 1], [Fr(0)] + w2[:L3]
        w = [new[i] + a1 * tw[i] + a2 * t2w[i] + a3 * w2[i] + a4 * tw2[i] + a6 * w3[i] for i in range(L3 + 1)]
    X = sinv(w[3:], L)                                       # x = t^-2 X
    num = [-2 * X[i] + i * X[i] for i in range(L + 1)]
    den = [-2 * X[i] + (a1 * X[i - 1] if i >= 1 else 0) + (a3 if i == 3 else 0) for i in range(L + 1)]
    om = smul(num, sinv(den, L), L)                          # omega = om(t) dt
    z = [Fr(0)] + [om[i - 1] / i for i in range(1, L + 1)]
    tz = srev(z, L)
    G = smul(scomp(X, tz, L), sinv(smul(tz[1:] + [Fr(0)], tz[1:] + [Fr(0)], L), L), L)    # x(z) = z^-2 G(z)
    assert G[0] == 1 and all(G[k] == 0 for k in range(1, L, 2))                          # x(z) is even
    F = [Fr(0)] * (L + 1)
    for k in range(L - 1):
        F[k + 2] = -(G[k + 2] + (c if k == 0 else 0)) / ((k + 1) * (k + 2))
    sz = [Fr(0)] + sexp(F, L)[:L]
    return scomp(sz, z, L)[:K + 1]


# ---------------------------------------------------------------- points and heights
def add(P, R, ainv):
    a1, a2, a3, a4, a6 = [Fr(x) for x in ainv]
    if P is None:
        return R
    if R is None:
        return P
    (x1, y1), (x2, y2) = P, R
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
        nu = (-x1 ** 3 + a4 * x1 + 2 * a6 - a3 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
        nu = (y1 * x2 - y2 * x1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    return (x3, -(lam + a1) * x3 - nu - a3)


def neg(P, ainv):
    a1, a3 = Fr(ainv[0]), Fr(ainv[2])
    return (P[0], -P[1] - a1 * P[0] - a3)


def height(P, ainv, p, sig, W):
    """h(P) = (2/n^2) log_p(d(nP)/sigma(t(nP))), nP the first multiple reducing to the identity modulo p."""
    Q, n = P, 1
    while vp(Q[0], p) >= 0:
        Q, n = add(Q, P, ainv), n + 1
    x, y = Q
    t = -x / y
    d = math.isqrt(x.denominator)
    assert d * d == x.denominator and vp(t, p) >= 1
    s, tp = Fr(0), Fr(1)
    for k, ck in enumerate(sig):
        if k:
            s += ck * tp
        tp = rnd(tp * t, p, W + 10)
    return 2 * logp(d / s, p, W) / (n * n)


# ---------------------------------------------------------------- calibration by the twist by chi_5
def calibration(ainv, N, wN, nmax):
    mp.mp.dps = 30
    ps = MT.primes(nmax + 1)
    ap = {q: (q + 1 - ES.count(ainv, q)) if q != N else wN for q in ps}
    a = [0] * (nmax + 1)
    a[1] = 1
    for n in range(2, nmax + 1):
        q = next(r for r in ps if n % r == 0)
        m, k = n, 0
        while m % q == 0:
            m, k = m // q, k + 1
        A = [1, ap[q]]
        for _ in range(2, k + 1):
            A.append(ap[q] * A[-1] - (q if q != N else 0) * A[-2])
        a[n] = A[k] * a[m]
    chi = {0: 0, 1: 1, 2: -1, 3: -1, 4: 1}
    X = 2 * mp.pi / (5 * mp.sqrt(N))
    assert mp.e ** (-X * nmax) < mp.mpf(10) ** -25
    L = 2 * mp.fsum(a[n] * chi[n % 5] / mp.mpf(n) * mp.e ** (-X * n) for n in range(1, nmax + 1))
    a1, a2, a3, a4, a6 = ainv
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    e1, e2, e3 = sorted(mp.re(z) for z in mp.polyroots([4, b2, 2 * b4, b6]))
    w1 = mp.pi / mp.agm(mp.sqrt(e3 - e1), mp.sqrt(e3 - e2))
    return mp.sqrt(5) * L / w1


CURVES = {                                  # generators (stage 2, 9), root number w = a_N, primes tested, rank
    "389a1": ([(Fr(0), Fr(0)), (Fr(-1), Fr(1))], 1, [(3, 10), (5, 8), (7, 7), (11, 6), (13, 6)], 2),
    "37a1": ([(Fr(0), Fr(0))], -1, [(5, 8), (7, 7), (11, 6), (13, 6)], 1),
}
for name, (gens, wN, plist, r) in CURVES.items():
    N, res, ainv, rank = MT.CURVES[name]
    assert rank == r
    phi, idx = res["phi"][name], res["idx"]
    a1, a2, a3, a4, a6 = [Fr(x) for x in ainv]
    Q = [a6 + a3 * a3 / 4, a4 + a1 * a3 / 2, a2 + a1 * a1 / 4, Fr(1)]          # Y^2 = Q(x), Y = y + (a1 x + a3)/2
    # D. calibration
    cal = calibration(ainv, N, wN, 1600 if N > 100 else 500)
    twist_phi = sum({1: 1, 2: -1, 3: -1, 4: 1}[a] * MT.symbol(N, idx, phi, a, 5) for a in range(1, 5))
    k = int(mp.nint(cal))
    assert abs(cal - k) < mp.mpf(10) ** -20 and k != 0
    uE = Fr(twist_phi * 2, k)                       # phi = uE * lambda_E, lambda_E = lambda_{w_1}/2
    assert (name, uE) in (("389a1", -2), ("37a1", 2)), (name, uE)
    print("%s: sqrt5 L(E, chi_5, 1)/w_1 = %s (= %d to 20 digits); sum chi_5(a) phi(a/5) = %d; phi = %s lambda_E"
          % (name, mp.nstr(cal, 22), k, twist_phi, uE), flush=True)
    for p, Nw in plist:
        ap = p + 1 - ES.count(ainv, p)
        # A. Kedlaya
        M = kedlaya(Q, p, Nw + 2, Nw + 10)
        assert vp(M[0][0] + M[1][1] - ap, p) >= Nw - 1 and vp(M[0][0] * M[1][1] - M[0][1] * M[1][0] - p, p) >= Nw - 1
        c = rnd(unit_root_c(M, p, Nw), p, Nw + 4)
        # B. integrality of sigma pins c
        K = max(2 * p + 3, Nw + 6)
        sig = sigma_t(ainv, c, K)
        assert min(vp(x, p) for x in sig) >= 0
        assert min(vp(x, p) for x in sigma_t(ainv, c + 1, 2 * p + 3)) < 0
        # C. heights: quadratic, parallelogram
        W = Nw + 4
        h = lambda P: height(P, ainv, p, sig, W)
        hs = [h(P) for P in gens]
        prec = Nw - 2
        assert vp(h(add(gens[0], gens[0], ainv)) - 4 * hs[0], p) >= vp(hs[0], p) + prec
        if r == 2:
            P, R = gens
            hpr, hmr = h(add(P, R, ainv)), h(add(P, neg(R, ainv), ainv))
            assert vp(hpr + hmr - 2 * hs[0] - 2 * hs[1], p) >= min(vp(hs[0], p), vp(hs[1], p)) + prec
            pair = (hpr - hs[0] - hs[1]) / 2
            reg = hs[0] * hs[1] - pair * pair
        else:
            reg = hs[0]
        # E. the formula
        n = PL.LEVEL[p]
        _, coef = PL.padic_L(N, idx, phi, p, ap, n)
        al = PL.unit_root(ap, p, n + 6)
        lhs = Fr(coef[r], 1) / uE * logp(Fr(1 + p), p, W) ** r
        rhs = (1 - Fr(1, al)) ** 2 * reg
        v0 = vp(rhs, p)
        assert vp(lhs - rhs, p) >= n - 1 + r and n - 1 + r > v0, (name, p, vp(lhs - rhs, p), v0)   # lhs exact mod p^(n-1+r)
        MST = {("389a1", 5): (1 + 2 * 5 + 2 * 25 + 4 * 125 + 3 * 625, 5), ("389a1", 7): (6 + 3 * 49 + 2 * 343, 4)}
        if (name, p) in MST:                                                                 # F
            val, e = MST[(name, p)]
            assert vp(reg / p ** 2 - val, p) >= e, (name, p, vp(reg / p ** 2 - val, p))
        print("%s, p = %d: Kedlaya tr = a_p = %d, det = p; c = %d (mod p^3); v_p(Reg_p) = %d, v_p((1 - 1/alpha)^2) = %d;"
              " a_%d log_p(gamma)^%d = (1 - 1/alpha)^2 Reg_p modulo p^%d (both sides of valuation %d)"
              % (name, p, ap, int(rnd(c, p, 3) % p ** 3), vp(reg, p), vp((1 - Fr(1, al)) ** 2, p), r, r,
                 n - 1 + r, v0), flush=True)
print("all assertions passed")
