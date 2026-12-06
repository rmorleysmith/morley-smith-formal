r"""Genus two: the spinor Euler factor sorts Saito-Kurokawa lifts from non-lifts (S66, 30 Nov 2026).
Lean side: Hub/TemperedPencil.lean (pencil_root_outside, rh_fails_of_real_pair).

A Siegel eigenform F of degree 2 and weight k has a spinor Euler factor of degree four,
    Q_p(X) = 1 - l(p) X + (l(p)^2 - l(p^2) - p^(2k-4)) X^2 - p^(2k-3) l(p) X^3 + p^(4k-6) X^4,
which is self-dual of weight q = p^(2k-3): Q_p(X) = X^2 P+(X + q/X) with a real quadratic P+.
Ramanujan-Petersson (Weissauer 2009 for non-lifts) says the roots beta of P+ are real with beta^2 <= 4q.
For a Saito-Kurokawa lift of f in S_{2k-2},
    Q_p(X) = (1 - p^(k-1) X)(1 - p^(k-2) X)(1 - a_f(p) X + p^(2k-3) X^2),
so one root of P+ is beta = p^(k-1) + p^(k-2), outside Hasse's interval (pencil_root_outside).

Construction, all exact over Q:
  * Siegel Eisenstein coefficients by Maass's formula through Cohen's H(k-1, N)
    (as in siegel_eisenstein_fourier.py, assert A there). Cohen's H(r, N) at r = 1 is the Hurwitz class
    number, and its Euler factor sum_{d | f} mu(d) chi(d) d^(r-1) sigma_{2r-1}(f/d) at r = 1 is cohenAF of
    Hub/RamanujanEuler.lean (Lean: hurwitz_eq_hurwitz_mul_cohenAF).
  * Igusa's cusp forms chi10 ~ E4 E6 - E10 and chi12 ~ 441 E4^3 + 250 E6^2 - 691 E12.
  * Fourier coefficients of products by convolution over semi-definite binary forms, with
    GL2(Z)-reduction of keys (even weight).
  * The Hecke operator T(p) on coefficients:
        a(T(p)F; Q) = a(pQ) + p^(k-2) sum_{j in P^1(F_p)} a(Q_j) + p^(2k-3) a(Q/p),
    Q_j(x, y) = Q(p x + j y, y)/p for j = 0..p-1 and Q_inf(x, y) = Q(x, p y)/p, terms with
    non-integral forms omitted.
  * Andrianov's rationality at a form T of fundamental discriminant -D with h(-D) = 1, p not dividing T:
        sum_d a(p^d T) X^d = a(T) (1 - p^(k-2) X)(1 - chi_{-D}(p) p^(k-2) X) / Q_p(X).
    The numerator was read off from chi10 at T = (1,1,1), (1,0,1), (1,1,2), (1,0,2) (inert, ramified,
    split, ramified at 2), where Q_2 is known from Saito-Kurokawa; it is then checked on chi12 and on the
    non-lift (S2, S4: two forms T agree, and the X^3 coefficient vanishes).

Asserts:
  S1. chi10 and chi12 are cusp forms (Phi = 0) and T(2)-eigen; l(2) matches Saito-Kurokawa from
      f18 = Delta E6 and f22 = Delta E10: l(p) = a_f(p) + p^(k-1) + p^(k-2).
  S2. Andrianov's rationality reproduces the Saito-Kurokawa spinor factor of chi10 and chi12 at p = 2,
      with the d = 3 coefficient as an independent check.
  S3. S20 = <chi10^2, E4^2 chi12, E4 E6 chi10> is T(2)-stable; its characteristic polynomial is
      (SK pair from S38) x (one non-lift). The SK pair matches pari's T2 on S38.
  S4. The non-lift: l(2) and Q_2. All four roots of Q_2 lie on |alpha|^2 = 2^37; both roots of P+ lie in
      Hasse's interval. For the SK forms one root of P+ lies outside, as pencil_root_outside says.
  S5. The same at p = 3 for the non-lift (l(3) from T(3), Q_3 from Andrianov with T = (1,1,1)).
"""
from fractions import Fraction as Fr
from functools import lru_cache
from math import gcd, isqrt, comb

import cypari2

pari = cypari2.Pari()


# ---------- arithmetic (from siegel_eisenstein_fourier.py) ----------
def bernoulli(nmax):
    B = [Fr(0)] * (nmax + 1)
    B[0] = Fr(1)
    for m in range(1, nmax + 1):
        B[m] = -sum(comb(m + 1, j) * B[j] for j in range(m)) / (m + 1)
    return B


BN = bernoulli(60)


def bern_poly(n, x):
    return sum(comb(n, j) * BN[j] * x ** (n - j) for j in range(n + 1))


def zeta_neg(m):  # zeta(-m)
    return -BN[m + 1] / (m + 1)


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mobius(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def sigma(s, n):
    return sum(d ** s for d in divisors(n))


def kronecker(D, n):
    return int(pari.kronecker(D, n))


def fundamental(N):
    best = None
    for f in range(1, isqrt(N) + 1):
        if N % (f * f) == 0:
            D = -(N // (f * f))
            if D % 4 == 1 or (D % 4 == 0 and (D // 4) % 4 in (2, 3)):
                if all(D % (q * q) != 0 for q in range(3, isqrt(-D) + 1, 2)):
                    best = (D, f)
    return best


@lru_cache(None)
def L_neg(s, D):
    F = abs(D)
    Bk = Fr(F) ** (s - 1) * sum(kronecker(D, a) * bern_poly(s, Fr(a, F)) for a in range(1, F + 1))
    return -Bk / s


@lru_cache(None)
def cohenH(r, N):
    if N == 0:
        return zeta_neg(2 * r - 1)
    if N % 4 in (1, 2):
        return Fr(0)
    D, f = fundamental(N)
    return L_neg(r, D) * sum(mobius(d) * kronecker(D, d) * d ** (r - 1) * sigma(2 * r - 1, f // d)
                             for d in divisors(f))


# ---------- binary forms (n, r, m) = n x^2 + r x y + m y^2 ----------
def reduce_form(n, r, m):
    """GL2(Z)-reduced representative of a positive semi-definite form."""
    if 4 * n * m - r * r == 0:
        return (0, 0, gcd(gcd(n, r), m))
    while True:
        if n > m:
            n, m = m, n
        if abs(r) > n:
            # x -> x - s y with s = round(r / 2n)
            s = (r + n) // (2 * n)
            m = m - s * r + s * s * n
            r = r - 2 * s * n
            continue
        break
    return (n, abs(r), m)


@lru_cache(None)
def eisen(k, key):
    n, r, m = key
    if key == (0, 0, 0):
        return Fr(1)
    N = 4 * n * m - r * r
    g = gcd(gcd(n, r), m)
    pref = 2 / (zeta_neg(k - 1) * zeta_neg(2 * k - 3))
    return pref * sum(d ** (k - 1) * cohenH(k - 1, N // (d * d)) for d in divisors(g))


class Form:
    """A Siegel modular form of degree 2 given by its Fourier coefficients (even weight)."""

    def __init__(self, k, coef, name):
        self.k, self._coef, self.name = k, coef, name
        self.cache = {}

    def __call__(self, n, r, m):
        if n < 0 or m < 0 or 4 * n * m - r * r < 0:
            return Fr(0)
        key = reduce_form(n, r, m)
        if key not in self.cache:
            self.cache[key] = self._coef(key)
        return self.cache[key]

    def __mul__(self, other):
        F, G = self, other

        def coef(key):
            n, r, m = key
            s = Fr(0)
            for n1 in range(n + 1):
                for m1 in range(m + 1):
                    n2, m2 = n - n1, m - m1
                    b1 = isqrt(4 * n1 * m1)
                    for r1 in range(-b1, b1 + 1):
                        r2 = r - r1
                        if r2 * r2 > 4 * n2 * m2:
                            continue
                        a = F(n1, r1, m1)
                        if a:
                            s += a * G(n2, r2, m2)
            return s
        return Form(F.k + G.k, coef, f"{F.name}*{G.name}")

    def lin(self, other, a, b):
        assert self.k == other.k
        return Form(self.k, lambda key: a * self(*key) + b * other(*key), f"({a}{self.name}+{b}{other.name})")

    def scale(self, c):
        return Form(self.k, lambda key: c * self(*key), self.name)


def E(k):
    return Form(k, lambda key: eisen(k, key), f"E{k}")


def hecke(F, p, n, r, m):
    k = F.k
    s = F(p * n, p * r, p * m)
    # Q_j(x, y) = Q(p x + j y, y)/p
    for j in range(p):
        c = n * j * j + r * j + m
        if c % p == 0:
            s += p ** (k - 2) * F(p * n, 2 * n * j + r, c // p)
    if n % p == 0:
        s += p ** (k - 2) * F(n // p, r, p * m)
    if n % p == 0 and r % p == 0 and m % p == 0:
        s += p ** (2 * k - 3) * F(n // p, r // p, m // p)
    return s


def tau_coef(k_form, p):
    """a_f(p) for the unique normalised cusp form of weight 18 or 22 (Delta*E6, Delta*E10)."""
    mf = pari.mfinit([1, k_form], 1)
    B = pari.mfeigenbasis(mf)
    assert len(B) == 1
    return int(pari.mfcoef(B[0], p))


def spinor_from_andrianov(F, p, T, D, dmax):
    """Q_p from sum_d a(p^d T) X^d = a(T)(1 - chi(p) p^(k-2) X)/Q_p(X). Returns (c1, c2, check list)."""
    k = F.k
    n, r, m = T
    a = [F(p ** d * n, p ** d * r, p ** d * m) for d in range(dmax + 1)]
    assert a[0] != 0
    chi = kronecker(-D, p)
    # power series A(X) = sum a_d X^d / a_0 ; A(X) Q(X) = N(X) = (1 - p^(k-2) X)(1 - chi p^(k-2) X)
    N1, N2 = -(1 + chi) * p ** (k - 2), chi * p ** (2 * k - 4)
    A = [x / a[0] for x in a]
    c1 = A[1] - N1                                        # X^1: A1 - c1 = N1
    c2 = N2 - A[2] + c1 * A[1]                            # X^2: A2 - c1 A1 + c2 = N2
    Q = [Fr(1), -c1, c2, -p ** (2 * k - 3) * c1, Fr(p ** (4 * k - 6))]
    checks = []
    for d in range(3, dmax + 1):
        checks.append(sum(Q[i] * A[d - i] for i in range(0, min(d, 4) + 1)))
    return c1, c2, checks


def roots_report(k, p, c1, c2):
    q = p ** (2 * k - 3)
    Qp = pari(f"1 - ({c1})*x + ({c2})*x^2 - ({q * c1})*x^3 + ({p ** (4 * k - 6)})*x^4")
    # reciprocal roots alpha: roots of x^4 Q(1/x)
    rev = pari.polrecip(Qp)
    alphas = pari.polroots(rev)
    mods = [float(abs(al) ** 2 / q) for al in alphas]
    # P+(Y) = Y^2 - c1 Y + (c2 - 2q)
    disc = c1 * c1 - 4 * (c2 - 2 * q)
    b1 = (c1 + pari(f"sqrt({disc})")) / 2 if disc >= 0 else None
    b2 = (c1 - pari(f"sqrt({disc})")) / 2 if disc >= 0 else None
    inside = None if b1 is None else [float(b ** 2 / (4 * q)) for b in (b1, b2)]
    return mods, inside


def main():
    E4, E6, E10, E12 = E(4), E(6), E(10), E(12)
    assert E4(1, 1, 1) == 13440 and E4(1, 0, 0) == 240

    chi10 = (E4 * E6).lin(E10, 1, -1)
    chi10 = chi10.scale(1 / chi10(1, 1, 1))
    chi12 = ((E4 * E4) * E4).lin(E6 * E6, 441, 250).lin(E12, 1, -691)
    chi12 = chi12.scale(1 / chi12(1, 1, 1))
    chi10.name, chi12.name = "chi10", "chi12"

    # S1: cusp forms, eigen under T(2), SK eigenvalues
    for F, kf in ((chi10, 18), (chi12, 22)):
        assert all(F(n, 0, 0) == 0 for n in range(0, 5)), F.name
        lam = hecke(F, 2, 1, 1, 1) / F(1, 1, 1)
        for key in [(1, 0, 1), (1, 1, 2), (1, 0, 2), (2, 1, 2), (2, 2, 3)]:
            if F(*key):
                assert hecke(F, 2, *key) == lam * F(*key), (F.name, key)
        k = F.k
        sk = tau_coef(kf, 2) + 2 ** (k - 1) + 2 ** (k - 2)
        assert lam == sk, (F.name, lam, sk)
        print(f"S1 {F.name}: cusp, T(2)-eigen, l(2) = {lam} = a_f(2) + 2^{k-1} + 2^{k-2} "
              f"with f in S_{kf}, a_f(2) = {tau_coef(kf, 2)}")

        # S2: Andrianov reproduces the SK factor
        af = tau_coef(kf, 2)
        for T, D in (((1, 0, 1), 4), ((1, 1, 2), 7)):
            d1, d2, ch = spinor_from_andrianov(F, 2, T, D, 3)
            assert all(c == 0 for c in ch), (F.name, T, ch)
            assert (d1, d2) == spinor_from_andrianov(F, 2, (1, 1, 1), 3, 3)[:2], (F.name, T)
        c1, c2, checks = spinor_from_andrianov(F, 2, (1, 1, 1), 3, 3)
        q = 2 ** (2 * k - 3)
        # SK factor (1 - u X)(1 - v X)(1 - a X + q X^2), u = 2^(k-1), v = 2^(k-2)
        u, v = 2 ** (k - 1), 2 ** (k - 2)
        e1 = u + v + af
        e2 = u * v + (u + v) * af + q
        assert c1 == e1 and c2 == e2 and all(c == 0 for c in checks), (F.name, c1, e1, c2, e2, checks)
        mods, inside = roots_report(k, 2, c1, c2)
        print(f"S2 {F.name}: Andrianov at T = (1,1,1), (1,0,1), (1,1,2) gives Q_2 = SK factor (d = 3 checks 0); "
              f"|alpha|^2/q = {[round(x, 4) for x in sorted(mods)]}, beta^2/4q = "
              f"{[round(x, 4) for x in inside]}")
        assert max(inside) > 1

    # S3: S20
    basis = [chi10 * chi10, (E4 * E4) * chi12, (E4 * E6) * chi10]
    keys = [(1, 1, 1), (1, 0, 1), (1, 1, 2), (1, 0, 2), (2, 2, 2), (2, 1, 2), (2, 0, 2)]
    import sympy
    Mc = sympy.Matrix([[sympy.Rational(B(*key).numerator, B(*key).denominator) for key in keys] for B in basis])
    Mh = sympy.Matrix([[sympy.Rational(hecke(B, 2, *key).numerator, hecke(B, 2, *key).denominator)
                        for key in keys] for B in basis])
    assert Mc.rank() == 3
    # T(2) B_i = sum_j A_ij B_j  =>  Mh = A Mc
    A = (Mh * Mc.T) * (Mc * Mc.T).inv()
    assert A * Mc == Mh, "S20 not T(2)-stable on the sample keys"
    x = sympy.symbols("x")
    cp = sympy.factor(A.charpoly(x).as_expr())
    print("S3 T(2) on S20: charpoly =", cp)
    mf38 = pari.mfinit([1, 38], 1)
    T2 = pari.mfheckemat(mf38, 2)
    cp38 = sympy.sympify(str(pari.charpoly(T2)))
    shift = 2 ** 19 + 2 ** 18
    sk_pair = sympy.expand(cp38.subs(sympy.Symbol("x"), x - shift))
    quo, rem = sympy.div(sympy.expand(A.charpoly(x).as_expr()), sk_pair, x)
    assert rem == 0 and sympy.degree(quo, x) == 1
    lam_nl = sympy.solve(quo, x)[0]
    print(f"S3 SK pair = T2 charpoly on S38 shifted by 2^19 + 2^18; non-lift l(2) = {lam_nl}")

    # S4: the non-lift eigenform
    evec = (A.T - lam_nl * sympy.eye(3)).nullspace()[0]
    coeffs = [Fr(int(sympy.fraction(c)[0]), int(sympy.fraction(c)[1])) for c in evec]
    F = Form(20, lambda key: sum(c * B(*key) for c, B in zip(coeffs, basis)), "F20")
    lam2 = hecke(F, 2, 1, 1, 1) / F(1, 1, 1)
    assert lam2 == Fr(int(lam_nl))
    for T, D in (((1, 1, 1), 3), ((1, 0, 1), 4)):
        c1, c2, checks = spinor_from_andrianov(F, 2, T, D, 3)
        assert c1 == lam2 and all(c == 0 for c in checks), (T, c1, checks)
    c1, c2, checks = spinor_from_andrianov(F, 2, (1, 1, 1), 3, 3)
    mods, inside = roots_report(20, 2, c1, c2)
    print(f"S4 F20 (non-lift): l(2) = {c1}, Q_2 = 1 - l X + ({c2}) X^2 - 2^37 l X^3 + 2^74 X^4 "
          f"(T = (1,1,1) and (1,0,1) agree, d = 3 checks 0)")
    print(f"   |alpha|^2/2^37 = {[round(x, 6) for x in mods]}, beta^2/(4*2^37) = {[round(x, 4) for x in inside]}")
    assert all(abs(x - 1) < 1e-9 for x in mods) and all(x <= 1 for x in inside)

    # S5: p = 3
    lam3 = hecke(F, 3, 1, 1, 1) / F(1, 1, 1)
    c1, c2, checks = spinor_from_andrianov(F, 3, (1, 1, 1), 3, 2)
    assert c1 == lam3
    mods, inside = roots_report(20, 3, c1, c2)
    print(f"S5 F20 at p = 3: l(3) = {lam3}; |alpha|^2/3^37 = {[round(x, 6) for x in mods]}, "
          f"beta^2/(4*3^37) = {[round(x, 4) for x in inside]}")
    assert all(abs(x - 1) < 1e-9 for x in mods) and all(x <= 1 for x in inside)
    print("all asserts passed")


if __name__ == "__main__":
    main()
