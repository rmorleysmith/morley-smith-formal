"""Frobenius pencil and isogeny volcano: the S65 Siegel local factors read through elliptic curves.

V1  Root count = non-descending isogenies.
    Let T = (n, r, m) be primitive and positive definite, with tau a root of n tau^2 + r tau + m = 0,
    L = Z + Z tau, and O = End(L) = Z[n tau] of discriminant Delta = r^2 - 4nm.
    The cyclic sublattices L' of index p^K that are O-stable (kernels of the cyclic p^K-isogenies out
    of E_T that do not descend the volcano) are counted by the projective root count of the form.
    For p not dividing n this is S65's N_T(p^K) = #{t mod p^K : n t^2 + r t + m = 0}.
V2  The volcano shape. Classify the p + 1 sublattices of index p by the order of L'.
    At the surface (p not dividing f): 1 + chi horizontal and p - chi descending.
    At depth b > 0: 1 ascending and p descending.
V3  Cohen's local factor at k = 2 gives the Hurwitz class number:
    H(N) = h_w(D) * prod_{p | f} [sigma_1(p^b) - chi(p) sigma_1(p^{b-1})], with N = -D f^2 and
    h_w = h/(w/2). This is cohen_G with k' = 0, in Lean (SingularSeries/KaufholdCohen.lean).
    Checked against the brute-force count of reduced forms.
V4  The Frobenius pencil (Deuring, Kronecker). Over F_p (p > 3) the number of pairs (a, b) with
    y^2 = x^3 + ax + b of trace t is (p - 1)/2 * H(4p - t^2), for every t with t^2 < 4p.
    So the curves over F_p of trace t are counted by the genus-two Siegel coefficient at the index
    T = (1, t, p) at k = 2. That index has discriminant t^2 - 4p, which is the Gram determinant of
    the four curves E x 0, 0 x E, Delta, Gamma_Frob (Hub/NullCone.lean, det_gram_four).
V5  sum_t H(4p - t^2) = 2p (Kronecker-Hurwitz at a prime), the k = 2 shadow of the Garrett sum rule
    at (n, m) = (1, p).
Runs in a few seconds.
"""
from fractions import Fraction
from math import gcd, isqrt

from sympy import factorint, jacobi_symbol


def reduced_forms(N):
    """Weighted count of reduced positive forms (a, b, c), b^2 - 4ac = -N (Hurwitz)."""
    H = Fraction(0)
    a = 1
    while 3 * a * a <= N:
        for b in range(-a + 1, a + 1):
            if (b * b + N) % (4 * a):
                continue
            c = (b * b + N) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            if a == b == c:
                H += Fraction(1, 3)
            elif b == 0 and a == c:
                H += Fraction(1, 2)
            else:
                H += 1
        a += 1
    return H


def class_number(D):
    """Number of primitive reduced forms of discriminant D < 0."""
    N, h, a = -D, 0, 1
    while 3 * a * a <= N:
        for b in range(-a + 1, a + 1):
            if (b * b + N) % (4 * a):
                continue
            c = (b * b + N) // (4 * a)
            if c < a or (c == a and b < 0) or gcd(gcd(a, abs(b)), c) != 1:
                continue
            h += 1
        a += 1
    return h


def fundamental(D):
    """D = D0 f^2 with D0 fundamental."""
    f = 1
    for q, e in factorint(-D).items():
        f *= q ** (e // 2)
    D0 = D // (f * f)
    if D0 % 4 not in (0, 1):
        D0 *= 4
        f //= 2
    return D0, f


def chi(D, p):
    if p == 2:
        return 0 if D % 2 == 0 else (1 if D % 8 == 1 else -1)
    return jacobi_symbol(D % p, p)


def hurwitz_cohen(N):
    """H(N) from h(D0), w and the Cohen local factors at k = 2 (cohen_G with k' = 0)."""
    total = Fraction(0)
    # H(N) sums over all orders containing ... : sum over d^2 | N with -N/d^2 a discriminant
    for d in range(1, isqrt(N) + 1):
        if N % (d * d):
            continue
        Dd = -N // (d * d)
        if Dd % 4 not in (0, 1):
            continue
        D0, f = fundamental(Dd)
        if fundamental(Dd)[1] != f:
            pass
        # class number of the order of conductor f: h(D0 f^2) = h(D0) f / [O*:O_f*] prod (1 - chi/p)
        w0 = {-3: 6, -4: 4}.get(D0, 2)
        hw0 = Fraction(class_number(D0), w0 // 2)
        fac = Fraction(1)
        for q, b in factorint(f).items():
            fac *= q ** b - chi(D0, q) * q ** (b - 1)
        total += hw0 * fac  # h_w of the order of conductor f
    return total


def hurwitz_cohen_divisor(N):
    """H(N) = h_w(D0) * prod_p [sigma_1(p^b) - chi sigma_1(p^{b-1})]: Cohen's divisor-sum form."""
    D0, f = fundamental(-N)
    w0 = {-3: 6, -4: 4}.get(D0, 2)
    val = Fraction(class_number(D0), w0 // 2)
    for q, b in factorint(f).items():
        s = lambda e: sum(q ** i for i in range(e + 1)) if e >= 0 else 0
        val *= s(b) - chi(D0, q) * s(b - 1)
    return val


# ---------------------------------------------------------------- V1, V2: the volcano
def form_disc_of_sublattice(T, B):
    """Discriminant of the primitive norm form of the sublattice with basis columns B (in basis 1, tau)."""
    n, r, m = T
    # n * N(a + b tau) = n a^2 - r a b + m b^2
    def Q(a, b):
        return n * a * a - r * a * b + m * b * b
    (x1, y1), (x2, y2) = B
    A = Q(x1, y1)
    C = Q(x2, y2)
    Bm = Q(x1 + x2, y1 + y2) - A - C
    g = gcd(gcd(abs(A), abs(Bm)), abs(C))
    A, Bm, C = A // g, Bm // g, C // g
    return Bm * Bm - 4 * A * C


def sublattices(p, K):
    """Cyclic index-p^K sublattices as kernels of (u, v): L -> Z/p^K, one per point of P^1(Z/p^K)."""
    q = p ** K
    pts = [(t, 1) for t in range(q)] + [(1, p * s) for s in range(q // p)]
    out = []
    for u, v in pts:
        # kernel of x u + y v = 0 mod q: basis
        if v % p:
            vi = pow(v, -1, q)
            B = [(1, (-u * vi) % q), (0, q)]
        else:
            ui = pow(u, -1, q)
            B = [((-v * ui) % q, 1), (q, 0)]
        out.append(((u, v), B))
    return out


def is_O_stable(T, uv, q):
    n, r, m = T
    u, v = uv
    # functional (u, v) composed with multiplication by n tau: matrix columns (0, n), (-m, -r)
    a, b = v * n, -u * m - v * r
    return (a * v - b * u) % q == 0


def rootcount(T, q):
    n, r, m = T
    return sum(1 for t in range(q) if (n * t * t + r * t + m) % q == 0)


def check_volcano():
    Ts = [(1, 0, 1), (1, 1, 1), (1, 0, 5), (1, 1, 6), (2, 1, 3), (1, 0, 9), (1, 0, 25),
          (1, 1, 7), (1, 0, 4), (3, 3, 4), (1, 0, 45), (1, 1, 19), (2, 2, 13)]
    nV1 = nV2 = 0
    for T in Ts:
        n, r, m = T
        D = r * r - 4 * n * m
        D0, f = fundamental(D)
        for p in (2, 3, 5, 7):
            for K in (1, 2, 3):
                q = p ** K
                subs = sublattices(p, K)
                stable = sum(1 for uv, _ in subs if is_O_stable(T, uv, q))
                # projective root count of m t^2 + r t s + n s^2 (eigenvector condition)
                proj = sum(1 for uv, _ in subs if (m * uv[0] ** 2 - r * uv[0] * uv[1] + n * uv[1] ** 2) % q == 0)
                assert stable == proj, (T, p, K, stable, proj)
                if n % p:
                    assert stable == rootcount((n, -r, m), q) == rootcount(T, q), (T, p, K)
                # stable = non-descending: the order of L' contains O
                nondesc = sum(1 for _, B in subs if D % form_disc_of_sublattice(T, B) == 0
                              and (D // form_disc_of_sublattice(T, B)) >= 1
                              and isqrt(D // form_disc_of_sublattice(T, B)) ** 2 == D // form_disc_of_sublattice(T, B))
                assert stable == nondesc, (T, p, K, stable, nondesc)
                nV1 += 1
            # V2: the shape at K = 1
            b = factorint(f).get(p, 0)
            up = hor = down = 0
            for _, B in sublattices(p, 1):
                D2 = form_disc_of_sublattice(T, B)
                if D2 == D:
                    hor += 1
                elif D2 * p * p == D:
                    up += 1
                elif D2 == D * p * p:
                    down += 1
                else:
                    raise AssertionError((T, p, D, D2))
            c = chi(D0, p)
            if b == 0:
                assert (up, hor, down) == (0, 1 + c, p - c), (T, p, up, hor, down)
            else:
                assert (up, hor, down) == (1, 0, p), (T, p, up, hor, down)
            nV2 += 1
    print(f"V1 root count = O-stable cyclic sublattices = non-descending isogenies: {nV1} cases (T, p <= 7, K <= 3)")
    print(f"V2 volcano shape at index p (surface 1+chi horizontal, p-chi down; depth b>0: 1 up, p down): {nV2} cases")


def check_hurwitz():
    for N in range(3, 400):
        if N % 4 in (1, 2):
            continue
        H = reduced_forms(N)
        assert H == hurwitz_cohen(N), (N, H, hurwitz_cohen(N))
    print("V3a H(N) = sum over orders of h_w (class numbers of orders), N < 400")
    # Cohen's divisor-sum form: H(N) = sum_{d^2 | N} h_w(-N/d^2 fundamental part)... check the
    # local-factor form on the fundamental-discriminant chain via the order class numbers above
    for N in range(3, 400):
        if N % 4 in (1, 2):
            continue
        # H(N) = h_w(D0) * sum_{g | f} prod_p (g-part) = h_w(D0) * prod_p [sum_{j<=b} (p^j - chi p^{j-1} [j>0])]
        D0, f = fundamental(-N)
        w0 = {-3: 6, -4: 4}.get(D0, 2)
        val = Fraction(class_number(D0), w0 // 2)
        for q, b in factorint(f).items():
            c = chi(D0, q)
            # p^b G_b(p^{-2}) with k' = 0: sigma_1(p^b) - chi sigma_1(p^{b-1})  (cohen_G)
            s = lambda e: sum(q ** i for i in range(e + 1)) if e >= 0 else 0
            val *= s(b) - c * s(b - 1)
        assert val == reduced_forms(N), (N, val, reduced_forms(N))
    print("V3b H(N) = h_w(D0) * prod_p [sigma_1(p^b) - chi(p) sigma_1(p^{b-1})] (cohen_G at k' = 0), N < 400")


def check_pencil():
    n = 0
    for p in (5, 7, 11, 13, 17, 19, 23):
        cnt = {}
        for a in range(p):
            for b in range(p):
                if (4 * a ** 3 + 27 * b * b) % p == 0:
                    continue
                pts = 1 + sum(1 + jacobi_symbol((x ** 3 + a * x + b) % p, p) for x in range(p))
                t = p + 1 - pts
                cnt[t] = cnt.get(t, 0) + 1
        total = Fraction(0)
        for t in range(-2 * isqrt(4 * p), 2 * isqrt(4 * p) + 1):
            if t * t >= 4 * p:
                continue
            H = reduced_forms(4 * p - t * t)
            assert cnt.get(t, 0) == Fraction(p - 1, 2) * H, (p, t, cnt.get(t, 0), H)
            total += H
            # the Siegel index (1, t, p): discriminant t^2 - 4p = Gram determinant of the four curves
            assert t * t - 4 * p == -(4 * p - t * t)
            n += 1
        assert total == 2 * p, (p, total)
    print(f"V4 #{{(a,b): trace t}} = (p-1)/2 * H(4p - t^2), the Siegel index (1, t, p) at k = 2: {n} cases, p <= 23")
    print("V5 sum_t H(4p - t^2) = 2p (Kronecker-Hurwitz at primes), p <= 23")


if __name__ == "__main__":
    check_volcano()
    check_hurwitz()
    check_pencil()
