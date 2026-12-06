r"""S47 stage 9(b): the Fourier coefficients of the Schottky form J from Delta, through Ikeda's lift.

J = Theta_{E8+E8} - Theta_{D16+} spans S_8(Gamma_4) (Poor-Yuen, [source, P]) and is the Ikeda lift of Delta up to a
scalar (Clery-van der Geer, arXiv:1409.7176, section 3, [source, P]). Its Fourier coefficients at the six degree-4 root
Gram matrices G (T = G/2), divided by 5160960 = 2^10 7!, are (schottky_birth.py, S46 stage 3):
    D4: 1,  A4: -1,  A3+A1: 2,  A2+A2: 6,  A2+A1+A1: -12,  A1^4: 40.

Ikeda's theorem (Kohnen's notes, Thm 18, 19, [source, P]; docs/batches/S47-sources.md item 8): for f in S_{2k}(SL_2(Z)) a normalised
eigenform and n = k mod 2, the lift F in S_{k+n}(Gamma_{2n}) has
    a(T) = c(|D_{T,0}|) f_T^{k - 1/2} prod_{p | f_T} F~_p(T; alpha_p),   D_T = (-1)^n det(2T) = D_{T,0} f_T^2,
with c(m) the coefficients of the Kohnen plus-space form g in S^+_{k+1/2}(Gamma_0(4)) attached to f by Shimura's
correspondence, D_{T,0} a fundamental discriminant (1 allowed). Here f = Delta, k = 6, n = 2: weight 8, degree 4,
D_T = det(G). Kohnen's linear version: a(T) = sum_{a | f_T} a^{k-1} phi(a; T) c(|D_T|/a^2), phi(1; T) = 1.

Asserts (exact integers, standard library):
A. g = [E_4(4z), theta]_1 / normalisation, the first Rankin-Cohen bracket (weight 4 + 1/2 + 2 = 13/2), is
   q - 56 q^4 + 120 q^5 - 240 q^8 + 9 q^9 + 1440 q^12 - ...; it lies in the plus space (c(m) = 0 unless m = 0, 1 mod 4)
   for m <= 400.
B. g is Delta's form: the Shimura relations c(p^2 m) + (m/p) p^5 c(m) + p^11 c(m/p^2) = tau(p) c(m) hold for
   p = 2, 3, 5, 7 and every m with p^2 m <= 400 ((m/p) the Kronecker symbol). In particular c(p^2) = tau(p) - p^5.
C. The six Gram matrices: det G = 4, 5, 8, 9, 12, 16, so D_{T,0} f_T^2 = 1*2^2, 5, 8, 1*3^2, 12, 1*4^2.
D. **Fundamental D_T** (f_T = 1): a(T) = c(D_T) = c(5), c(8), c(12) = 120, -240, 1440, and these are -120 times J's
   -1, 2, -12: **three of the six ratios are values of g**; the scalar is -120.
E. **Kohnen's phi(a; T)**, computed from its definition (Kohnen, notes "A short course on Siegel modular forms",
   section 5, notation i)-iii) before Thm 19, [source, P]): for p | f_T, reduce the quadratic form q(x) = T[x] mod p
   to V over F_p, R(V) its radical (for p = 2 the singular vectors of the radical of the bilinear form; our reading,
   [hand]), s_p = dim R(V), V = R(V) + W, lambda_p(T) = 1 if W is hyperbolic, -1 otherwise;
       H_{n,p}(T, X) = 1 (s_p = 0), prod_{j=1}^{[(s_p-1)/2]} (1 - p^{2j-1} X^2) (s_p odd),
                       (1 + lambda_p(T) p^{(s_p-1)/2} X) prod_{j=1}^{[(s_p-1)/2]} (1 - p^{2j-1} X^2) (s_p even);
       sum_mu rho_T(p^mu) X^mu = (1 - X^2) H_{n,p}(T, X) if p | f_T, else 1;
       phi(a; T) = sqrt(a) sum_{d^2 | a} sum_{G in D(T), |det G| = d} rho_{T[G^-1]}(a/d^2),
   D(T) = the overlattices of Z^{2n} of index d on which q stays integral. Results: (s_p, lambda_p) = (2, -1) for D4
   at 2 and A2+A2 at 3, so phi(p; T) = sqrt(p) * (-sqrt(p)) = -p; for 1_4 at 2, s_2 = 3, rho(2) = 0, rho(4) = -3, one
   overlattice of index 2 (Z^4 + (1/2)(1,1,1,1)), so phi(2; 1_4) = 0, phi(4; 1_4) = 2(-3 + 1) = -4.
F. **All six ratios**: Kohnen's formula a(T) = sum_{a | f_T} a^5 phi(a; T) c(D_T/a^2) gives -120 x (1, -1, 2, 6, -12,
   40) at (D4, A4, A3+A1, A2+A2, A2+A1+A1, A1^4): a(D4) = tau(2) - 3*2^5, a(A2+A2) = tau(3) - 4*3^5,
   a(1_4) = c(16) + 1024*(-4) = -704 - 4096 = -4800. Reading R(V) for p = 2 as the whole radical of the bilinear form
   instead would give s_2 = 4 and a(1_4) = -11968, which does not fit.

Record: docs/batches/S47-progress.md, "Stage 9(b)".
"""
from fractions import Fraction as Fr
from itertools import product
from math import isqrt, log

N = 400


def sigma(m, k):
    return sum(d ** k for d in range(1, m + 1) if m % d == 0)


def tau_list(n):
    """Coefficients of Delta = q prod (1 - q^m)^24 up to q^n."""
    P = [0] * (n + 1)
    P[0] = 1
    for m in range(1, n + 1):
        for _ in range(24):
            for i in range(n, m - 1, -1):
                P[i] -= P[i - m]
    return [0] + P[:n]                        # tau(i) = P[i - 1]


def plus_form(n):
    """The first Rankin-Cohen bracket 8 f D(theta) - D(f) theta, f = E_4(4z), D = q d/dq, normalised (c(1) = 1)."""
    f = [0] * (n + 1)
    f[0] = 1
    for m in range(1, n // 4 + 1):
        f[4 * m] = 240 * sigma(m, 3)
    th = [0] * (n + 1)
    for k in range(-isqrt(n), isqrt(n) + 1):
        th[k * k] += 1
    Dth = [i * th[i] for i in range(n + 1)]
    Df = [i * f[i] for i in range(n + 1)]
    out = [0] * (n + 1)
    for i in range(n + 1):
        for j in range(n + 1 - i):
            out[i + j] += 8 * f[i] * Dth[j] - Df[i] * th[j]
    assert out[0] == 0 and out[1] != 0
    return [Fr(x, out[1]) for x in out]


def kronecker(m, p):
    if p == 2:
        if m % 2 == 0:
            return 0
        return 1 if m % 8 in (1, 7) else -1
    r = pow(m % p, (p - 1) // 2, p)
    return 0 if m % p == 0 else (1 if r == 1 else -1)


def det(M):
    M = [[Fr(x) for x in row] for row in M]
    n, d = len(M), Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            t = M[r][c] / M[c][c]
            M[r] = [a - t * b for a, b in zip(M[r], M[c])]
    return d


def blocks(*Ms):
    n = sum(len(M) for M in Ms)
    G = [[0] * n for _ in range(n)]
    o = 0
    for M in Ms:
        for i in range(len(M)):
            for j in range(len(M)):
                G[o + i][o + j] = M[i][j]
        o += len(M)
    return G


A1 = [[2]]
A2 = [[2, -1], [-1, 2]]
A3 = [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
A4 = [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
D4 = [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]
GRAMS = {"D4": D4, "A4": A4, "A3+A1": blocks(A3, A1), "A2+A2": blocks(A2, A2), "A2+A1+A1": blocks(A2, A1, A1),
         "A1^4": blocks(A1, A1, A1, A1)}
J_RATIO = {"D4": 1, "A4": -1, "A3+A1": 2, "A2+A2": 6, "A2+A1+A1": -12, "A1^4": 40}      # schottky_birth.py / 5160960


def is_fundamental(D):
    if D == 1:
        return True
    if D % 4 == 1:
        return all(D % (q * q) for q in range(2, isqrt(D) + 1))
    if D % 4 == 0:
        m = D // 4
        return m % 4 in (2, 3) and all(m % (q * q) for q in range(2, isqrt(m) + 1))
    return False


def split_disc(D):
    for f in range(isqrt(D), 0, -1):
        if D % (f * f) == 0 and is_fundamental(D // (f * f)):
            return D // (f * f), f
    raise ValueError(D)


def quad_space(G, p):
    """The quadratic space Z^n/p with q(x) = x'Gx/2 (= T[x]) mod p and bilinear form x'Gy mod p."""
    n = len(G)
    V = list(product(range(p), repeat=n))

    def q(x):
        return (sum(x[i] * G[i][j] * x[j] for i in range(n) for j in range(n)) // 2) % p

    def B(x, y):
        return sum(x[i] * G[i][j] * y[j] for i in range(n) for j in range(n)) % p
    return V, q, B


def local_data(G, p):
    """(s_p, lambda_p): s_p = dim R(V), R(V) the singular vectors of the radical of B; lambda_p = +1 iff W = V/R(V)
    is hyperbolic (counted by the number of zeros of q)."""
    n = len(G)
    V, q, B = quad_space(G, p)
    E = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    radB = [x for x in V if all(B(x, e) == 0 for e in E)]
    R = [x for x in radB if q(x) == 0]
    s = round(log(len(R), p))
    assert p ** s == len(R)
    zeros_W = sum(1 for x in V if q(x) == 0) // p ** s
    w = n - s
    if w == 0:
        lam = 1
    elif w % 2:
        lam = -1
    else:
        m = w // 2
        hyp = p ** (2 * m - 1) + p ** m - p ** (m - 1)
        ani = p ** (2 * m - 1) - p ** m + p ** (m - 1)
        assert zeros_W in (hyp, ani)
        lam = 1 if zeros_W == hyp else -1
    return s, lam


def rho_poly(G, p):
    """Coefficients of (1 - X^2) H_{n,p}(T, X) as pairs (r, t) meaning r + t sqrt(p)."""
    s, lam = local_data(G, p)
    H = {0: (Fr(1), Fr(0))}

    def mul(P, Q):
        out = {}
        for i, (a, b) in P.items():
            for j, (c2, d) in Q.items():
                r, t = a * c2 + b * d * p, a * d + b * c2
                x = out.get(i + j, (Fr(0), Fr(0)))
                out[i + j] = (x[0] + r, x[1] + t)
        return out
    for j in range(1, (s - 1) // 2 + 1) if s > 0 else []:
        H = mul(H, {0: (Fr(1), Fr(0)), 2: (Fr(-p ** (2 * j - 1)), Fr(0))})
    if s > 0 and s % 2 == 0:
        H = mul(H, {0: (Fr(1), Fr(0)), 1: (Fr(0), Fr(lam * p ** ((s - 2) // 2)))})
    return mul(H, {0: (Fr(1), Fr(0)), 2: (Fr(-1), Fr(0))})


def overlattices(G, p):
    """Overlattices Z^n + Z v/p (v a line of F_p^n) on which q stays integral: G v = 0 mod p and v'Gv/2 = 0 mod p^2."""
    n = len(G)
    out = []
    for v in product(range(p), repeat=n):
        if not any(v):
            continue
        first = next(x for x in v if x)
        if first != 1:
            continue                                    # one representative per line
        if any(sum(G[i][j] * v[j] for j in range(n)) % p for i in range(n)):
            continue
        if (sum(v[i] * G[i][j] * v[j] for i in range(n) for j in range(n)) // 2) % (p * p) == 0:
            out.append(v)
    return out


def kohnen_phi(G, a, f):
    """phi(a; T) for a | f_T a prime power p^e, e <= 2 (enough here)."""
    if a == 1:
        return 1
    ps = [p for p in range(2, a + 1) if a % p == 0 and all(p % r for r in range(2, p))]
    assert len(ps) == 1
    p = ps[0]
    e = round(log(a, p))
    assert p ** e == a and e <= 2 and f % p == 0
    P = rho_poly(G, p)
    r, t = P.get(e, (Fr(0), Fr(0)))                    # d = 1: rho_T(p^e)
    if e == 2:
        r += len(overlattices(G, p))                  # d = p: rho(1) = 1 for each overlattice of index p
    # phi = sqrt(p^e) (r + t sqrt p)
    if e % 2 == 0:
        assert t == 0
        val = p ** (e // 2) * r
    else:
        assert r == 0
        val = p ** ((e - 1) // 2) * t * p
    assert val.denominator == 1
    return int(val)


def run():
    print("S47 stage 9(b): J's Fourier coefficients from Delta, through Ikeda's lift\n")
    c = plus_form(N)
    tau = tau_list(N)
    assert tau[1:5] == [1, -24, 252, -1472] and tau[11] == 534612
    # A.
    assert [c[m] for m in (1, 4, 5, 8, 9, 12)] == [1, -56, 120, -240, 9, 1440]
    assert all(c[m] == 0 for m in range(N + 1) if m % 4 in (2, 3)), "plus space"
    assert all(x.denominator == 1 for x in c)
    print("A. g = q - 56q^4 + 120q^5 - 240q^8 + 9q^9 + 1440q^12 + ...; plus space to q^%d; integral" % N)
    # B. Shimura relations
    checked = 0
    for p in (2, 3, 5, 7):
        for m in range(1, N // (p * p) + 1):
            if m % 4 not in (0, 1):
                continue
            lhs = c[p * p * m] + kronecker(m, p) * p ** 5 * c[m] + (p ** 11 * c[m // (p * p)] if m % (p * p) == 0 else 0)
            assert lhs == tau[p] * c[m], (p, m)
            checked += 1
        assert c[p * p] == tau[p] - p ** 5
    print("B. Shimura relations with tau(p), p = 2, 3, 5, 7: %d checks; c(p^2) = tau(p) - p^5" % checked)
    # C. discriminants
    disc = {name: int(det(G)) for name, G in GRAMS.items()}
    assert list(disc.values()) == [4, 5, 8, 9, 12, 16]
    parts = {name: split_disc(D) for name, D in disc.items()}
    assert parts == {"D4": (1, 2), "A4": (5, 1), "A3+A1": (8, 1), "A2+A2": (1, 3), "A2+A1+A1": (12, 1), "A1^4": (1, 4)}
    print("C. det G:", disc, "; (D_0, f):", parts)
    # D. fundamental
    scalar = None
    for name, (D0, f) in parts.items():
        if f == 1:
            r = c[D0] / J_RATIO[name]
            scalar = r if scalar is None else scalar
            assert r == scalar == -120, (name, r)
    print("D. f_T = 1: a(T) = c(D_T): c(5), c(8), c(12) = 120, -240, 1440 = -120 x (J: -1, 2, -12)")
    # E. Kohnen's phi from its definition
    phis = {}
    for name, (D0, f) in parts.items():
        phis[name] = {a: kohnen_phi(GRAMS[name], a, f) for a in range(1, f + 1) if f % a == 0}
    assert phis["D4"] == {1: 1, 2: -2} and phis["A2+A2"] == {1: 1, 3: -3}
    assert phis["A1^4"] == {1: 1, 2: 0, 4: -4}
    assert all(phis[nm] == {1: 1} for nm in ("A4", "A3+A1", "A2+A1+A1"))
    assert local_data(GRAMS["D4"], 2) == (2, -1) and local_data(GRAMS["A2+A2"], 3) == (2, -1)
    assert local_data(GRAMS["A1^4"], 2)[0] == 3 and len(overlattices(GRAMS["A1^4"], 2)) == 1
    print("E. Kohnen's phi(a; T) from its definition: D4: phi(2) = -2; A2+A2: phi(3) = -3; 1_4: phi(2) = 0, phi(4) = -4"
          " ((s_p, lambda_p) = (2, -1), (2, -1), (3, .); one overlattice Z^4 + (1/2)(1,1,1,1))")
    # F. all six
    for name, (D0, f) in parts.items():
        D = disc[name]
        aT = sum(a ** 5 * ph * c[D // (a * a)] for a, ph in phis[name].items())
        assert aT == scalar * J_RATIO[name], (name, aT)
    assert sum(a ** 5 * ph * c[16 // (a * a)] for a, ph in {1: 1, 2: 4, 4: -4}.items()) == -11968, "other reading"
    print("F. Kohnen's formula reproduces all six: a(T) = -120 x (1, -1, 2, 6, -12, 40); a(1_4) = c(16) + 4^5 (-4) ="
          " -704 - 4096 = -4800 (the reading s_2 = 4 would give -11968)")
    print("\nall assertions passed")


if __name__ == "__main__":
    run()
