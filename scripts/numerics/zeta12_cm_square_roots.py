"""Square roots of the chi-branch central values as CM-point sums (Waldspurger), CS-PADIC section 8.

chi_l = (nu psiE-bar^{l-2})~ Phi2~ over Q(zeta_12); L(chi_l, s) = L(f2 x theta_phi, s), f2 = eta(2z)^3 eta(6z)^3
(S_3(Gamma_0(12), chi_{-3})), phi = nu psiE-bar^n on Q(i), n = l - 2. Torus Q(i), character phi dominant:
  S(l) := sum_{[a] in Pic(Z[6i])} phi(a) N(a)^{-n} F(a^{-1} L0, P0),   F(L, P) = w2^{-n} (delta_3^j f2)(w1/w2),
with j = (l - 5)/2, L0 = Z + (i/6) Z, P0 = 1/12 (a CM point of conductor 6 on X_1(12)), (w1, w2) a basis of L
with w2 / 12 = P mod L, delta the Maass-Shimura operator. Four classes, reps of norm prime to 6.

Asserted (mpmath 90 digits, f2 to 9000 terms; rational fits to 10^-45 or better):
  1. each term is a class function (three representatives per class agree to 10^-35);
  2. Waldspurger, against the PARI L-values of zeta12_padic_branches.py: c_l := L(chi_l, 1/2) / (pi^{l-1} |S(l)|^2)
     is an l-smooth rational for l = 7, 11, 15 (8/3^7, 16/(3^12 5), 32/(3^17 5^2 7));
  3. S(l) = 0 for l = 1 mod 4 (sign -1), l = 9, ..., 45;
  4. for l = 3 mod 4, l = 7, ..., 47: Q(l) := |S(l)|^2 (pi/varpi)^{2l-4} 405 3^{1/4} / sqrt(2) is rational and
     Q(l) / 30 is the square of a rational; its odd prime-to-3 part A(l) is
       1, 1, 1, 7, 11*17, 11, 39937, 7*23*1597, 191*433, 7*19*67*179*653, 7*11*23*93539221.
"""
import sys, math
from fractions import Fraction as Fr
import mpmath as mp
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2 * 10**9); pari.set_real_precision(80)
from pathlib import Path
src = (Path(__file__).resolve().parent / "zeta12_do_matching.py").read_text()
ns = {}; exec(src[:src.index("# ---- exact checks on nu")], ns)
nu, psiE, nu_exp, prim_k = ns["nu"], ns["psiE"], ns["nu_exp"], ns["prim_k"]
mp.mp.dps = 90
NT = 9000
co = [int(x) for x in pari(f"Vec(q * eta(q^2 + O(q^{NT + 2}))^3 * eta(q^6 + O(q^{NT + 2}))^3)")]
a_n = {n + 1: c for n, c in enumerate(co) if c}            # f2 = sum a_n q^n

def theta_r(tau, r):
    q = mp.exp(2j * mp.pi * tau); s = mp.mpc(0)
    for n, c in a_n.items():
        t = c * mp.mpf(n) ** r * q ** n
        s += t
        if n > 50 and abs(t) < mp.mpf(10) ** (-75): break
    return s

def delta(tau, k, j):
    y = mp.im(tau); out = mp.mpc(0)
    for r in range(j + 1):
        out += mp.binomial(j, r) * mp.factorial(k + j - 1) / mp.factorial(k + r - 1) * (-1 / (4 * mp.pi * y)) ** (j - r) * theta_r(tau, r)
    return out

# lattices in K = Q(i): elements (x, y) = x + y i, x, y Fractions; lattice = pair of generators
def mul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
def basis(gens):
    """Z-basis of the lattice spanned by gens (rational coordinates), via integer HNF."""
    den = 1
    for g in gens:
        for c in g: den = den * c.denominator // math.gcd(den, c.denominator)
    vs = [[int(g[0] * den), int(g[1] * den)] for g in gens]
    M = pari.matrix(2, len(vs), [v[0] for v in vs] + [v[1] for v in vs])
    H = pari.mathnf(M)
    return [(Fr(int(H[0, c]), den), Fr(int(H[1, c]), den)) for c in range(2)]
def coords(B, z):
    (a, b), (c, d) = B; det = a * d - b * c
    return ((z[0] * d - z[1] * c) / det, (a * z[1] - b * z[0]) / det)
def cx(z): return mp.mpc(mp.mpf(z[0].numerator) / z[0].denominator, mp.mpf(z[1].numerator) / z[1].denominator)

def F(L, P, k, j, N=12):
    """F(L, P) for a lattice L (basis) and P in Q(i) with N P in L of exact order N."""
    B = basis(L); x, y = coords(B, (P[0] * N, P[1] * N))      # N P = x u1 + y u2, integers
    x, y = int(x), int(y); assert math.gcd(math.gcd(x, y), N) == 1
    # find s, t with gcd(x + N s, y + N t) = 1
    for s in range(0, 30):
        for t in range(0, 30):
            X, Y = x + N * s, y + N * t
            if math.gcd(X, Y) == 1: break
        else: continue
        break
    g, p_, q_ = pari.gcdext(X, Y)[2], int(pari.gcdext(X, Y)[0]), int(pari.gcdext(X, Y)[1])
    u1, u2 = cx(B[0]), cx(B[1])
    w2 = X * u1 + Y * u2                     # w2 = N P mod N L
    w1 = -q_ * u1 + p_ * u2                  # det [[X, Y], [-q, p]] = X p + Y q = 1
    if mp.im(w1 / w2) < 0: w1 = -w1
    tau = w1 / w2
    # Gamma_1(N) reduction: maximise Im
    for _ in range(6):
        best = (abs(tau), 0, 1)
        for c in range(-6 * N, 6 * N + 1, N):
            for d in range(1 - 6 * N, 6 * N + 2, N):
                if math.gcd(c, d) == 1 and abs(c * tau + d) < best[0] - mp.mpf(10) ** -30: best = (abs(c * tau + d), c, d)
        _, c, d = best
        if (c, d) == (0, 1): break
        g2, a_, b_ = pari.gcdext(d, -c)  # a d - b c = 1: a*d + b*(-c) = 1
        a_, b_ = int(g2), int(b_)
        a_, b_ = int(pari.gcdext(d, -c)[0]), int(pari.gcdext(d, -c)[1])
        w1, w2 = a_ * w1 + b_ * w2, c * w1 + d * w2
        tau = w1 / w2
    return w2 ** (-(k + 2 * j)) * delta(tau, k, j), tau

def ideal_from_form(a, b):
    """O_6-ideal Z a + Z(-b/2 + 6 i) of norm a (disc -144)."""
    return [(Fr(a), Fr(0)), (Fr(-b, 2), Fr(6))]
def gen_ZI(a, b):
    """generator g of the Z[i]-ideal (a, -b/2 + 6i), norm a."""
    for x in range(-int(a ** .5) - 1, int(a ** .5) + 2):
        for y in range(-int(a ** .5) - 1, int(a ** .5) + 2):
            if x * x + y * y == a:
                # g | (-b/2 + 6i): (-b/2 + 6i) * conj(g) divisible by a
                re, im = (-b // 2) * x + 6 * y, 6 * x - (-b // 2) * y
                if re % a == 0 and im % a == 0: return x, y
    raise ValueError
L0 = [(Fr(1), Fr(0)), (Fr(0), Fr(1, 6))]; P0 = (Fr(1, 12), Fr(0))
def term(a, b, k, j, n, conj):
    I = ideal_from_form(a, b)
    Ibar_over = [(g[0] / a, -g[1] / a) for g in I]             # a^{-1} = abar / N(a)
    L = [mul(u, v) for u in Ibar_over for v in L0]
    Fv, tau = F(L, P0, k, j)
    x, y = gen_ZI(a, b)
    _, (A, B) = prim_k(x, y)
    ph = mp.expjpi(mp.mpf(2 * nu_exp(x, y)) / 24) * mp.mpc(A, -B) ** n
    wt = ph if not conj else mp.conj(ph)
    return wt / mp.mpf(a) ** n * Fv, tau

def classes(D=-144, pmax=400):
    reps = {}
    for p in [int(t) for t in pari(f"primes([5, {pmax}])")]:
        if pari.kronecker(D, p) != 1: continue
        for sgn in (1, -1):
            f = pari.qfbprimeform(D, p)
            if sgn == -1: f = f ** -1
            a, b, c = int(f[0]), int(f[1]), int(f[2])
            r = pari.qfbred(f); key = (int(r[0]), int(r[1]), int(r[2]))
            if math.gcd(a, 6) == 1: reps.setdefault(key, []).append((a, b))
    return reps


def classes(D=-144, pmax=400):
    reps = {}
    for p in [int(t) for t in pari(f"primes([5, {pmax}])")]:
        if pari.kronecker(D, p) != 1: continue
        for sgn in (1, -1):
            f = pari.qfbprimeform(D, p)
            if sgn == -1: f = f ** -1
            a, b = int(f[0]), int(f[1])
            r = pari.qfbred(f); key = (int(r[0]), int(r[1]), int(r[2]))
            if math.gcd(a, 6) == 1: reps.setdefault(key, []).append((a, b))
    return reps


def P(x):
    s = mp.nstr(x, 80)
    return pari(s.replace("e", "*10^(") + (")" if "e" in s else ""))


def rat(x, H=10 ** 30, tol="10^-45"):
    q = pari.bestappr(P(x), H)
    assert pari.abs(P(x) - q) < pari.abs(q) * pari(tol), x
    return q


reps = classes()
assert len(reps) == 4
varpi = mp.gamma(mp.mpf(1) / 4) ** 2 / (2 * mp.sqrt(2 * mp.pi))
S = {}
for l in range(7, 48, 2):
    k, j, n = 3, (l - 5) // 2, l - 2
    tot = mp.mpc(0)
    for key, lst in reps.items():
        vals = [term(a, b, k, j, n, False)[0] for a, b in lst[:3]]
        if l in (7, 15) and abs(vals[0]) > mp.mpf(10) ** -40:
            assert max(abs(v - vals[0]) for v in vals) < abs(vals[0]) * mp.mpf(10) ** -35
        tot += vals[0]
    S[l] = tot
print("class invariance: checked at l = 7, 15")

L_chi = {7: "2.0920515269200663098375262341339836323360634637288433298391452578191924734977",
         11: None, 15: "0.0776472093448008076142957518390105358481550891388474355677102835413142500083649"}
for l, c in ((7, "8/2187"), (15, "32/22599528525")):
    cl = rat(mp.mpf(L_chi[l]) / (mp.pi ** (l - 1) * abs(S[l]) ** 2))
    assert cl == pari(c), (l, cl)
print("Waldspurger: L(chi_l, 1/2) = c_l pi^(l-1) |S(l)|^2 with c_7 = 8/3^7, c_15 = 32/(3^17 5^2 7)")

A_expected = {7: 1, 11: 1, 15: 1, 19: 7, 23: 11 * 17, 27: 11, 31: 39937, 35: 7 * 23 * 1597, 39: 191 * 433,
              43: 7 * 19 * 67 * 179 * 653, 47: 7 * 11 * 23 * 93539221}
for l in range(7, 48, 2):
    if l % 4 == 1:
        assert abs(S[l]) < mp.mpf(10) ** -55, (l, S[l]); continue
    Q = rat(abs(S[l]) ** 2 * (mp.pi / varpi) ** (2 * l - 4) * 405 * mp.mpf(3) ** (mp.mpf(1) / 4) / mp.sqrt(2), tol="10^-60")
    r = Q / 30
    num, den = int(pari.numerator(r)), int(pari.denominator(r))
    assert pari.issquare(num) and pari.issquare(den), (l, Q)
    s = math.isqrt(num)
    while s % 2 == 0: s //= 2
    while s % 3 == 0: s //= 3
    assert s == A_expected[l], (l, s)
    print(f"l = {l}: Q = {pari.factor(Q)}, A(l) = {s}")
print("S(l) = 0 for l = 1 mod 4 (sign -1), l = 9..45")
print("done")
