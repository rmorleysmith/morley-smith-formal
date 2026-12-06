r"""Markman's linear algebra at n = 1, 2, 3, exactly (S48 stage 6(a), 26 Nov 2026). Standard library.

X: a principally polarised abelian variety of dimension n. M = H^1(X) with basis x_1..x_{2n}; M* = H^1(X^) with the
dual basis d_1..d_{2n}; V = M* + M with the pairing (d, v) = d(v); S = Lambda M = H^*(X), the spinor module:
c(d, v) s = v ^ s + d _| s (TauTrack/WeilClasses/SpinorModule.lean). Theta = sum x_{2i-1} ^ x_{2i}.
K = Q(t), t^2 = -d. Elements of K are pairs (re, im) of rationals; everything is exact.

Classes on X x X^ (in Lambda V = H^*(X x X^)):  A = Theta (in Lambda^2 M),  B = sum d_{2i-1} ^ d_{2i} (the dual
form, in Lambda^2 M*),  pi = sum d_j ^ x_j (the canonical element of M* (x) M; the class of the Poincare bundle up
to sign, [memory]).

The pairing of spinors: beta(s, s') = top coefficient of rev(s) ^ s' (rev = reversal). The map
T : S (x) S -> Lambda V, <T_k(s, s'), v_1 ^ .. ^ v_k> = beta(s, c(v_1) .. c(v_k) s') for orthogonal v_i.

Asserts, for n = 1, 2, 3 and d = 1, 2, 3, 4, 7:
A. c is a Clifford module: c(u) c(v) + c(v) c(u) = pairing, on the hyperbolic basis.
B. The pure spinor l = exp(t Theta) = alpha + t beta is killed by w_j = d_j - t (d_j _| Theta), j = 1..2n; these span a
   subspace W isotropic for the pairing, and W + conj(W) = V_K.
C. eta (= t on W, -t on conj W) is rational: eta(d_j) = d (d_j _| Theta), eta(d_j _| Theta) = -d_j; eta^2 = -d; the
   pairing scales by d. So X x X^ carries the action of K of Markman's Example 5.1 (it is X (x) O_K).
D. Omega = B - d A + t pi equals sum_i w_{2i-1} ^ w_{2i}, and **Lambda^{2n} W = Omega^n / n!**.
E. **T(l, l) is concentrated in degree 2n, and T_{2n}(l, l) = 4^n Omega^n / n!** (Markman's Prop. 1.2.1 at these
   n). So the Weil classes are Re and Im of (B - d A + t pi)^n / n!: polynomials in the three classes A, B, pi.
   They are integral and primitive, and eta^* multiplies them by (-d)^n.
F. The image of P (x) P in degree 2n, P = <alpha, beta>: T(alpha, beta) = T(beta, alpha) there; the span of
   T(alpha, alpha), T(alpha, beta), T(beta, beta) has dimension 3: the two Weil classes and
   **Re T(l, conj l) = 4^n (B + d A)^n / n!**, the n-th divided power of the eta-invariant class h = B + d A
   (eta^* h = d h).
G. n = 1, on E x E (X^ = X through Theta: d_1 -> y_2, d_2 -> -y_1): the class of the diagonal, fixed by
   int [Delta] ^ a(x) ^ b(y) = int_E a ^ b, is [pt x E] + [E x pt] + (x_2 ^ y_1 - x_1 ^ y_2); pi goes to
   [Delta] - [E x pt] - [pt x E]; B to [E x pt]; A is [pt x E]. So the Weil classes are [E x pt] - d [pt x E] and
   [Delta] - [E x pt] - [pt x E] (S47's reducedClass 1 0, in homology).
"""
from fractions import Fraction as Fr
from math import factorial
import sys

def below(mask, j):
    return bin(mask & ((1 << j) - 1)).count("1")

def clean(a):
    return {k: v for k, v in a.items() if v != 0}

def add(a, b, cb=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + cb * v
    return clean(out)

def scal(a, c):
    return clean({k: c * v for k, v in a.items()})

def wedge(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            if ma & mb:
                continue
            s = 0; m = mb
            while m:
                j = (m & -m).bit_length() - 1
                s += bin(ma >> (j + 1)).count("1")
                m &= m - 1
            out[ma | mb] = out.get(ma | mb, 0) + (-ca * cb if s & 1 else ca * cb)
    return clean(out)

def gen(j):
    return {1 << j: Fr(1)}

ONE = {0: Fr(1)}

# K-valued objects are pairs (re, im) of rational ones; t^2 = -d
def kwedge(a, b, d):
    return (add(wedge(a[0], b[0]), wedge(a[1], b[1]), -d), add(wedge(a[0], b[1]), wedge(a[1], b[0])))

def run(n, d):
    m = 2 * n                     # rank of M
    N = 2 * m                     # rank of V: generator j < m is d_j, generator m + j is x_j
    top = (1 << m) - 1
    # --- the spinor module on Lambda M (generators x_0 .. x_{m-1})
    def wx(j, s):
        return {mk | 1 << j: (-c if below(mk, j) & 1 else c) for mk, c in s.items() if not mk >> j & 1}
    def cd(j, s):
        return {mk ^ (1 << j): (-c if below(mk, j) & 1 else c) for mk, c in s.items() if mk >> j & 1}
    def cl(v, s):                 # v = (dcoef, xcoef), lists of length m
        out = {}
        for j in range(m):
            if v[0][j]:
                out = add(out, cd(j, s), v[0][j])
            if v[1][j]:
                out = add(out, wx(j, s), v[1][j])
        return out
    def vec(dj=None, xj=None, cdj=1, cxj=1):
        a = [Fr(0)] * m; b = [Fr(0)] * m
        if dj is not None: a[dj] = Fr(cdj)
        if xj is not None: b[xj] = Fr(cxj)
        return (a, b)
    def pair(u, v):
        return sum(u[0][j] * v[1][j] + v[0][j] * u[1][j] for j in range(m))
    # A. Clifford relations on the hyperbolic basis, on every basis spinor
    hyp = [vec(dj=j) for j in range(m)] + [vec(xj=j) for j in range(m)]
    if n <= 2:
        for u in hyp:
            for v in hyp:
                for mk in range(1 << m):
                    s = {mk: Fr(1)}
                    assert add(cl(u, cl(v, s)), cl(v, cl(u, s))) == scal(s, pair(u, v))
    # --- Theta, alpha, beta
    Theta = {}
    for i in range(n):
        Theta = add(Theta, wedge(gen(2 * i), gen(2 * i + 1)))
    powers = [ONE]
    for k in range(1, n + 1):
        powers.append(scal(wedge(powers[-1], Theta), Fr(1, k)))          # Theta^k / k!
    alpha, beta = {}, {}
    for k in range(n + 1):
        if k % 2 == 0:
            alpha = add(alpha, powers[k], Fr(-d) ** (k // 2))
        else:
            beta = add(beta, powers[k], Fr(-d) ** (k // 2))
    # l = alpha + t beta = exp(t Theta):  t^k = (-d)^(k/2) or t (-d)^((k-1)/2)
    # B. annihilator
    fd = [cd(j, Theta) for j in range(m)]                                 # d_j _| Theta, an element of M
    def as_x(elt):                                                        # element of M -> x-coefficients
        b = [Fr(0)] * m
        for mk, c in elt.items():
            b[mk.bit_length() - 1] = c
        return b
    W = []
    for j in range(m):
        re = vec(dj=j)
        im = ([Fr(0)] * m, [-c for c in as_x(fd[j])])                     # w_j = d_j - t f(d_j)
        W.append((re, im))
        # c(re + t im)(alpha + t beta) = [c(re) alpha - d c(im) beta] + t [c(re) beta + c(im) alpha]
        assert add(cl(re, alpha), cl(im, beta), -d) == {} and add(cl(re, beta), cl(im, alpha)) == {}
    for (ur, ui) in W:
        for (vr, vi) in W:
            assert pair(ur, vr) - d * pair(ui, vi) == 0 and pair(ur, vi) + pair(ui, vr) == 0
    # W + conj W = V_K: the 4n vectors (re, +-im) are independent iff the 2n re's and the 2n im's are (they are
    # d_j and -f(d_j), a basis of M* and of M)
    assert sorted(max(range(m), key=lambda q: abs(as_x(fd[j])[q])) for j in range(m)) == list(range(m))
    # C. eta
    def eta(v):                                                           # on V_Q
        a = [Fr(0)] * m; b = [Fr(0)] * m
        for j in range(m):
            if v[0][j]:                                                   # eta(d_j) = d f(d_j)
                fx = as_x(fd[j])
                for q in range(m): b[q] += v[0][j] * d * fx[q]
        # eta(f(d_j)) = -d_j: invert f on the x-part
        for j in range(m):
            fx = as_x(fd[j])                                              # f(d_j) = +- x_q for one q
            q = max(range(m), key=lambda r: abs(fx[r]))
            if v[1][q]:
                a[j] += -v[1][q] / fx[q]
        return (a, b)
    for v in hyp:
        e2 = eta(eta(v))
        assert e2 == ([-d * c for c in v[0]], [-d * c for c in v[1]])
        for u in hyp:
            assert pair(eta(u), eta(v)) == d * pair(u, v)
    for (re, im) in W:                                                    # eta w = t w: eta(re) = -d im, eta(im) = re
        assert eta(re) == ([-d * c for c in im[0]], [-d * c for c in im[1]]) and eta(im) == re
    # --- classes in Lambda V (generator j < m: d_j; generator m + j: x_j)
    def v_elt(v):
        out = {}
        for j in range(m):
            if v[0][j]: out[1 << j] = v[0][j]
            if v[1][j]: out[1 << (m + j)] = v[1][j]
        return out
    A, B, PI = {}, {}, {}
    for i in range(n):
        A = add(A, wedge(gen(m + 2 * i), gen(m + 2 * i + 1)))
        B = add(B, wedge(gen(2 * i), gen(2 * i + 1)))
    for j in range(m):
        PI = add(PI, wedge(gen(j), gen(m + j)))
    Omega = (add(B, A, -d), PI)
    # D. Omega = sum w_{2i-1} ^ w_{2i};  Lambda^{2n} W = Omega^n / n!
    S2 = ({}, {})
    for i in range(n):
        wa = (v_elt(W[2 * i][0]), v_elt(W[2 * i][1])); wb = (v_elt(W[2 * i + 1][0]), v_elt(W[2 * i + 1][1]))
        pr = kwedge(wa, wb, d)
        S2 = (add(S2[0], pr[0]), add(S2[1], pr[1]))
    assert S2 == Omega
    topW = (ONE, {})
    for j in range(m):
        topW = kwedge(topW, (v_elt(W[j][0]), v_elt(W[j][1])), d)
    On = (ONE, {})
    for k in range(n):
        On = kwedge(On, Omega, d)
    On = (scal(On[0], Fr(1, factorial(n))), scal(On[1], Fr(1, factorial(n))))
    assert topW == On and (On[0] or On[1])
    # --- beta and T
    def rev(s):
        return {mk: (-c if (bin(mk).count("1") * (bin(mk).count("1") - 1) // 2) & 1 else c) for mk, c in s.items()}
    def bform(s, s2):
        return wedge(rev(s), s2).get(top, Fr(0))
    orth = []                                                             # (vector, Q, element of Lambda V)
    for j in range(m):
        orth.append((vec(dj=j, xj=j), 1, add(gen(j), gen(m + j))))
        orth.append((vec(dj=j, xj=j, cxj=-1), -1, add(gen(j), gen(m + j), -1)))
    def T(firsts, s2):
        outs = [dict() for _ in firsts]                                   # each: degree -> element of Lambda V
        def rec(limit, cur, wcur, q, k):
            for idx, s in enumerate(firsts):
                b = bform(s, cur)
                if b:
                    outs[idx][k] = add(outs[idx].get(k, {}), wcur, b / q)
            for i in range(limit - 1, -1, -1):
                rec(i, cl(orth[i][0], cur), wedge(orth[i][2], wcur), q * orth[i][1], k + 1)
        rec(N, s2, ONE, 1, 0)
        return [{k: v for k, v in o.items() if v} for o in outs]
    Taa, Tba = T([alpha, beta], alpha)                                    # T(alpha, alpha), T(beta, alpha)
    Tab, Tbb = T([alpha, beta], beta)
    # E. T(l, l) = Taa - d Tbb + t (Tab + Tba): concentrated in degree 2n, proportional to Omega^n / n!
    cn = None
    for k in range(N + 1):
        re = add(Taa.get(k, {}), Tbb.get(k, {}), -d)
        im = add(Tab.get(k, {}), Tba.get(k, {}))
        if k != m:
            assert re == {} and im == {}, (n, d, k)
        else:
            key = next(iter(On[0]))
            cn = re[key] / On[0][key]
            assert cn != 0 and re == scal(On[0], cn) and im == scal(On[1], cn), (n, d)
    assert cn == 4 ** n
    # the Weil classes are integral and primitive
    from math import gcd
    for part in On:
        assert all(c.denominator == 1 for c in part.values())
        g = 0
        for c in part.values():
            g = gcd(g, abs(c.numerator))
        assert g == 1
    # F. the image of P (x) P in degree 2n
    assert Tab.get(m, {}) == Tba.get(m, {})
    h = add(B, A, d)                                                      # the eta-invariant class B + d A
    hn = ONE
    for _ in range(n):
        hn = wedge(hn, h)
    third = add(Taa[m], Tbb.get(m, {}), d)                                # Taa + d Tbb = Re T(l, conj l) in degree 2n
    assert third == scal(hn, Fr(4 ** n, factorial(n)))
    # eta^* h = d h on Lambda^2 V: eta acts on generators, extended multiplicatively
    def eta_elt(elt):
        out = {}
        for mk, c in elt.items():
            term = {0: c}
            for q in range(N):
                if mk >> q & 1:
                    v = vec(dj=q) if q < m else vec(xj=q - m)
                    term = wedge(term, v_elt(eta(v)))
            out = add(out, term)
        return out
    assert eta_elt(h) == scal(h, d)
    assert eta_elt(On[0]) == scal(On[0], Fr(-d) ** n) and eta_elt(On[1]) == scal(On[1], Fr(-d) ** n)
    # dimension of span{Taa, Tab, Tbb} in degree 2n
    vecs = [Taa[m], Tab.get(m, {}), Tbb.get(m, {})]
    coords = sorted(set().union(*[set(v) for v in vecs]))
    rows = [[v.get(c, Fr(0)) for c in coords] for v in vecs]
    rank = 0
    for col in range(len(coords)):
        p = next((i for i in range(rank, 3) if rows[i][col] != 0), None)
        if p is None: continue
        rows[rank], rows[p] = rows[p], rows[rank]
        for i in range(3):
            if i != rank and rows[i][col] != 0:
                f = rows[i][col] / rows[rank][col]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    assert rank == 3, (n, d, rank)
    return cn

for n in (1, 2, 3):
    for d in (1, 2, 3, 4, 7):
        cn = run(n, d)
        print("n = %d, d = %d: T(l, l) = %d Omega^n/n! in degree %d only; Re T(l, conj l) = %d (B + dA)^n/n! there; "
              "the Weil classes Re, Im Omega^n/n! are integral and primitive" % (n, d, cn, 2 * n, cn))
        sys.stdout.flush()

# G. n = 1 on E x E: generators x_1, x_2 (first factor), y_1, y_2 (second factor): indices 0, 1, 2, 3
x1, x2, y1, y2 = gen(0), gen(1), gen(2), gen(3)
vol = lambda e: e.get(0b1111, Fr(0))                                      # int over E x E, x1 x2 y1 y2 -> 1
cross = add(wedge(x2, y1), wedge(x1, y2), -1)
Delta = add(add(wedge(x1, x2), wedge(y1, y2)), cross)
intE = {(0, 1): 1, (1, 0): -1, (0, 0): 0, (1, 1): 0}                      # int_E x_i ^ x_j
xs, ys = [x1, x2], [y1, y2]
for i in range(2):
    for j in range(2):
        assert vol(wedge(Delta, wedge(xs[i], ys[j]))) == intE[(i, j)]
assert vol(wedge(Delta, wedge(x1, x2))) == 1 and vol(wedge(Delta, wedge(y1, y2))) == 1   # Delta . (E x pt), (pt x E)
assert vol(wedge(Delta, Delta)) == 0                                      # self-intersection of the diagonal: 2 - 2g
# transport d_1 -> y_2, d_2 -> -y_1 (f(d_1) = x_2, f(d_2) = -x_1, then x -> y)
d1, d2 = y2, scal(y1, -1)
PIe = add(wedge(d1, x1), wedge(d2, x2))
Be = wedge(d1, d2)
assert PIe == cross == add(add(Delta, wedge(x1, x2), -1), wedge(y1, y2), -1)
assert Be == wedge(y1, y2)
print("G. n = 1 on E x E: pi = [Delta] - [E x pt] - [pt x E], B = [E x pt], A = [pt x E]; "
      "Weil classes: [E x pt] - d [pt x E] and [Delta] - [E x pt] - [pt x E]")
print("\nall assertions passed")
