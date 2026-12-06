"""S43 stage 8 addendum: the local theta series of the four-curve surface E_i x E_i.

Coordinates as in S42 9(b) and S43 stages 2, 5, 6: H_1(E_i x E_i) = Z^4 with e1, e2 the real periods and
e3 = J e1, e4 = J e2 the periods i; Lambda^2 Z^4 = H_2; the intersection form is -wedge (stage 5). The
Neron-Severi lattice (the Hodge classes, x12 = x34 and x14 = x23) has the Z-basis
f1 = e12 + e34, e13, e24, f2 = e14 + e23; write beta = p f1 + q e13 + r e24 + s f2.

Asserts:
A. NS(E_i x E_i) is the lattice of 2 x 2 hermitian matrices over Z[i]: beta -> M(beta) = (q, w; conj w, r),
   w = s - ip, with beta . beta' = tr M tr M' - tr(M M') (so beta^2 = 2 det M) and the polarisation
   theta = [E x 0] + [0 x E] -> the identity (theta^2 = 2, theta . beta = tr M).
B. The four curves are the rank-one matrices v v^dagger, v^dagger = (conj a, conj b):
   E x 0 <- v = (1, 0), 0 x E <- (0, 1), the diagonal <- (1, 1), the graph of i <- (1, i).
C. The classes orthogonal to theta are the traceless hermitian matrices, spanned by the Pauli matrices:
   sigma_z = [E x 0] - [0 x E], sigma_x = [Delta] - [E x 0] - [0 x E] (stage 6's weilIm),
   sigma_y = [E x 0] + [0 x E] - [Gamma_i] (stage 6's weilRe), Gram diag(-2, -2, -2) since
   det(x sigma_x + y sigma_y + z sigma_z) = -(x^2 + y^2 + z^2); NS contains Z theta + (Pauli) with index 2,
   glued by [E x 0] = (theta + sigma_z)/2.
D. The local theta series: the number of beta in NS with theta . beta = 0 and beta^2 = -2n is r_3(n), and
   equals 12 (H(4n) - 2 H(n)) (stage 8) for n <= 300: Gauss's identity counts the classes, orthogonal to
   the polarisation, of the four-curve surface.
E. Elliptic curves on E_i x E_i: the primitive classes beta with beta^2 = 0 and theta . beta = d are exactly the
   v v^dagger with v = (a, b) in Z[i]^2 primitive, up to the 4 units; for d <= 30 the counts agree with
   #{(a, b) primitive : N(a) + N(b) = d} / 4 (d = 1: the two axes; d = 2: the graphs of 1, -1, i, -i).
F. E_i x E_Ni (stage 5's basis): the classes orthogonal to theta = [E x 0] + [0 x E] have Gram
   diag(-2, -2N, -2N), so the local theta series counts x^2 + N y^2 + N z^2 = n (checked by enumeration,
   N = 1, 2, 4, n <= 60).
"""
import math
import os
import sys
from fractions import Fraction
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shioda_inose import G, wedge, vec, wz, E12, E13, E14, E23, E24, E34   # noqa: E402
from special_cycles_theta import hurwitz, r3                                  # noqa: E402


def inter(x, y):
    v = -wz(x, y)
    assert v.im == 0 and v.re.denominator == 1
    return int(v.re)


def combo(terms):
    out = {}
    for c, X in terms:
        for K, v in X.items():
            out[K] = out.get(K, G()) + G(c) * v
    return {K: v for K, v in out.items() if not v == 0}


def same(X, Y):
    keys = set(X) | set(Y)
    return all(X.get(K, G()) == Y.get(K, G()) for K in keys)


u = [[int(i == j) for j in range(4)] for i in range(4)]
e1, e2, e3, e4 = u
add = lambda a, b, s=1: [x + s * y for x, y in zip(a, b)]
CURVES = {"Ex0": wedge(vec(e1), vec(e3)), "0xE": wedge(vec(e2), vec(e4)),
          "Delta": wedge(vec(add(e1, e2)), vec(add(e3, e4))),
          "Gamma_i": wedge(vec(add(e1, e4)), vec(add(e3, e2, -1)))}


def ns_basis(N):
    """Stage 5's Z-basis of NS(E_i x E_Ni) in Siegel coordinates: N e12 + e34, e13, e24, e14 + N e23."""
    return [{E12: G(N), E34: G(1)}, {E13: G(1)}, {E24: G(1)}, {E14: G(1), E23: G(N)}]


def beta(p, q, r, s, N=1):
    f1, a, b, f2 = ns_basis(N)
    return combo([(p, f1), (q, a), (r, b), (s, f2)])


def coords(X):
    """(p, q, r, s) of a class of NS(E_i x E_i), N = 1."""
    p, q, r, s = X.get(E12, G()).re, X.get(E13, G()).re, X.get(E24, G()).re, X.get(E14, G()).re
    assert same(X, beta(p, q, r, s))
    return p, q, r, s


def herm(p, q, r, s):
    """M(beta) = (q, w; conj w, r) with w = s - ip, as ((q, 0), (w_re, w_im), (r, 0))."""
    return (q, (s, -p), r)


def herm_mul_trace(M, M2):
    """tr(M M') for hermitian 2 x 2 matrices (q, w, r): q q' + r r' + 2 Re(w conj w')."""
    (q, w, r), (q2, w2, r2) = M, M2
    return q * q2 + r * r2 + 2 * (w[0] * w2[0] + w[1] * w2[1])


def vvdag(a, b):
    """v v^dagger for v = (a, b), a, b Gaussian integers as pairs: (N(a), conj(a) b; a conj(b), N(b))."""
    Na, Nb = a[0] ** 2 + a[1] ** 2, b[0] ** 2 + b[1] ** 2
    w = (a[0] * b[0] + a[1] * b[1], a[0] * b[1] - a[1] * b[0])       # conj(a) * b
    return (Na, w, Nb)


def gauss_gcd_unit(a, b):
    """True if a, b in Z[i] generate the unit ideal."""
    def mod(x, y):
        n = y[0] ** 2 + y[1] ** 2
        num = (x[0] * y[0] + x[1] * y[1], x[1] * y[0] - x[0] * y[1])    # x * conj(y)
        qr, qi = round(num[0] / n), round(num[1] / n)
        return (x[0] - (qr * y[0] - qi * y[1]), x[1] - (qr * y[1] + qi * y[0]))
    x, y = a, b
    while y != (0, 0):
        x, y = y, mod(x, y)
    return x[0] ** 2 + x[1] ** 2 == 1


def section_ABC():
    theta = combo([(1, CURVES["Ex0"]), (1, CURVES["0xE"])])
    assert coords(theta) == (0, 1, 1, 0) and inter(theta, theta) == 2
    basis = [beta(*v) for v in u]
    for i, j in product(range(4), range(4)):
        Mi, Mj = herm(*u[i]), herm(*u[j])
        tr = lambda M: M[0] + M[2]
        assert inter(basis[i], basis[j]) == tr(Mi) * tr(Mj) - herm_mul_trace(Mi, Mj)
    for X in basis:
        assert inter(theta, X) == herm(*coords(X))[0] + herm(*coords(X))[2]
    print("A. NS(E_i x E_i) = hermitian 2x2 matrices over Z[i]: beta.beta' = trM trM' - tr(MM'), theta = 1")
    gens = {"Ex0": ((1, 0), (0, 0)), "0xE": ((0, 0), (1, 0)), "Delta": ((1, 0), (1, 0)), "Gamma_i": ((1, 0), (0, 1))}
    for name, (a, b) in gens.items():
        assert herm(*coords(CURVES[name])) == vvdag(a, b), name
    print("B. the four curves are v v^dagger for v = (1,0), (0,1), (1,1), (1,i)")
    C = CURVES
    sz = combo([(1, C["Ex0"]), (-1, C["0xE"])])
    sx = combo([(1, C["Delta"]), (-1, C["Ex0"]), (-1, C["0xE"])])
    sy = combo([(1, C["Ex0"]), (1, C["0xE"]), (-1, C["Gamma_i"])])
    assert herm(*coords(sz)) == (1, (0, 0), -1)                 # sigma_z = diag(1, -1)
    assert herm(*coords(sx)) == (0, (1, 0), 0)                  # sigma_x = (0 1; 1 0)
    assert herm(*coords(sy)) == (0, (0, -1), 0)                 # sigma_y = (0 -i; i 0)
    assert same(sx, {E14: G(1), E23: G(1)}) and same(sy, {E12: G(1), E34: G(1)})   # weilIm, weilRe
    P = [sx, sy, sz]
    assert [[inter(a, b) for b in P] for a in P] == [[-2, 0, 0], [0, -2, 0], [0, 0, -2]]
    assert all(inter(theta, a) == 0 for a in P)
    half = {K: v * G(Fraction(1, 2)) for K, v in combo([(1, theta), (1, sz)]).items()}
    assert same(half, C["Ex0"])
    rows = [list(coords(X)) for X in [theta] + P]
    det = round(abs(_det4(rows)))
    assert det == 2                                              # index of Z theta + Pauli in NS
    print("C. theta-perp = Z sigma_x + Z sigma_y + Z sigma_z (Pauli), Gram diag(-2,-2,-2); index 2, "
          "[E x 0] = (theta + sigma_z)/2")


def _det4(M):
    from fractions import Fraction
    A = [[Fraction(x) for x in r] for r in M]
    d = Fraction(1)
    for c in range(4):
        p = next(i for i in range(c, 4) if A[i][c] != 0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, 4):
            f = A[i][c] / A[c][c]
            A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return d


def section_D():
    theta = (0, 1, 1, 0)
    NMAX = 300
    B = math.isqrt(NMAX) + 1
    counts = [0] * (NMAX + 1)
    for p, q, s in product(range(-B, B + 1), repeat=3):
        r = -q                                                  # theta . beta = q + r = 0
        b2 = 2 * (q * r - p * p - s * s)                        # beta^2 = 2 det M
        n = -b2 // 2
        if 0 <= n <= NMAX:
            counts[n] += 1
    for n in range(1, NMAX + 1):
        assert counts[n] == r3(n) == 12 * (hurwitz(4 * n) - 2 * hurwitz(n)), n
    print("D. #{beta in NS : theta.beta = 0, beta^2 = -2n} = r_3(n) = 12(H(4n) - 2H(n)) for n <= 300; first:",
          counts[1:9])


def section_E():
    units = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    for d in range(1, 31):
        # classes: primitive (p, q, r, s) with q + r = d, q r = p^2 + s^2
        cls = set()
        for q in range(0, d + 1):
            r = d - q
            m = math.isqrt(q * r)
            for p in range(-m, m + 1):
                s2 = q * r - p * p
                s = math.isqrt(s2)
                for ss in {s, -s}:
                    if ss * ss == s2 and math.gcd(math.gcd(p, q), math.gcd(r, ss)) == 1:
                        cls.add(herm(p, q, r, ss))
        # pairs (a, b) primitive with N(a) + N(b) = d, up to units
        R = math.isqrt(d) + 1
        vv = set()
        npairs = 0
        for a0, a1, b0, b1 in product(range(-R, R + 1), repeat=4):
            if a0 * a0 + a1 * a1 + b0 * b0 + b1 * b1 != d:
                continue
            if not gauss_gcd_unit((a0, a1), (b0, b1)):
                continue
            npairs += 1
            vv.add(vvdag((a0, a1), (b0, b1)))
        assert npairs % 4 == 0 and len(vv) == npairs // 4 and vv == cls, (d, len(cls), npairs)
        if d == 1:
            assert cls == {herm(0, 1, 0, 0), herm(0, 0, 1, 0)}
        if d == 2:
            assert len(cls) == 4
    print("E. elliptic curves of degree d (primitive, square 0) = v v^dagger, v primitive in Z[i]^2 up to "
          "units, d <= 30")


def section_F():
    for N in (1, 2, 4):
        f1, a, b, f2 = ns_basis(N)
        theta = combo([(1, a), (1, b)])
        perp = [combo([(1, a), (-1, b)]), f1, f2]
        assert [[inter(x, y) for y in perp] for x in perp] == [[-2, 0, 0], [0, -2 * N, 0], [0, 0, -2 * N]]
        assert inter(theta, theta) == 2 and all(inter(theta, x) == 0 for x in perp)
        NMAX = 60
        B = math.isqrt(NMAX) + 1
        cnt = [0] * (NMAX + 1)
        for p, q, s in product(range(-B, B + 1), repeat=3):
            X = beta(p, q, -q, s, N)
            n = -inter(X, X) // 2
            if 0 <= n <= NMAX:
                cnt[n] += 1
        ref = [sum(1 for x, y, z in product(range(-B, B + 1), repeat=3) if x * x + N * (y * y + z * z) == n)
               for n in range(NMAX + 1)]
        assert cnt == ref, N
    print("F. E_i x E_Ni: theta-perp Gram diag(-2, -2N, -2N); local theta = #{x^2 + N y^2 + N z^2 = n} "
          "(N = 1, 2, 4)")


if __name__ == "__main__":
    section_ABC()
    section_D()
    section_E()
    section_F()
    print("all assertions passed")
