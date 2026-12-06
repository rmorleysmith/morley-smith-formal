"""Weil's explicit formula for L(f, s), f = eta(z)^2 eta(11z)^2 (curve 11a), and for L(Delta, s).

Analytic normalisation L(s) = sum lambda(n) n^{-s}, lambda(n) = a(n)/n^{(k-1)/2}, centre s = 1/2,
completed Lambda(s) = N^{s/2} (2 pi)^{-s} Gamma(s + (k-1)/2) L(s) = Lambda(1 - s) (root number +1 in
both cases; the level-11 sign is proved in Lean, ElevenFunctionalEquation/Fricke.lean).

For an even test function h with h(r) = int g(x) e^{irx} dx, the explicit formula (contour
integration of Phi(s) Lambda'/Lambda(s), Phi(1/2 + ir) = h(r)) reads

  sum_gamma h(gamma) = (1/pi) int h(r) [log(sqrt N / 2 pi) + Re psi((k-1)/2 + 1/2 + i r)] dr
                       - 2 sum_n Lambda_f(n) g(log n) / sqrt n,

the sum over all zeros rho = 1/2 + i gamma, and Lambda_f(p^m) = (alpha^m + beta^m) log p with
alpha + beta = lambda(p), alpha beta = chi_0(p). Under GRH every gamma is real, so the left side is
>= 0 for h >= 0: Weil's positivity (Weil 1952: GRH <=> positivity of the right side for all g of
positive type). Here both sides are computed: the zeros from sign changes of Lambda(1/2 + it), the
right side from primes and the Gamma factor.

Output of 20 Nov 2026 (zeros 0 < gamma < 32 from sign changes on the critical line):
  11a:   gamma = 6.362613895, 8.603539619, 10.0355091, 11.45125861, 13.56863906, ... (19 zeros);
         h = exp(-(r/3)^2): both sides 0.0228249082456637, difference 1.5e-32;
         h = exp(-(r/4)^2): 0.183136415931977, difference 4e-30.
  Delta: gamma = 9.2223794, 13.90754986, 17.44277698, 19.65651314, ... (9 zeros);
         h = exp(-(r/4)^2): 0.0098382672389141, difference 1.4e-29.
(With A = 5 the difference is ~2e-19, the cut-off of the zero list at height 32.) The balance with
only critical-line zeros means no off-line zero contributes at these heights.
"""
import mpmath as mp

mp.mp.dps = 30


def coeffs_eta(N, nt):
    poly = [0] * (nt + 1)
    poly[0] = 1
    for d in (1, N):
        for n in range(1, nt // d + 1):
            e = d * n
            for _ in range(2):
                for i in range(nt, e - 1, -1):
                    poly[i] -= poly[i - e]
    return [0] + poly[:nt]


def coeffs_delta(nt):
    poly = [0] * (nt + 1)
    poly[0] = 1
    for n in range(1, nt + 1):
        for _ in range(24):
            for i in range(nt, n - 1, -1):
                poly[i] -= poly[i - n]
    return [0] + poly[:nt]


def completed(a, N, k, s, nt):
    """Lambda(s) in the classical normalisation (centre k/2), root number +1."""
    tot = mp.mpf(0)
    for n in range(1, nt):
        if a[n] == 0:
            continue
        c = 2 * mp.pi * n / mp.sqrt(N)
        tot += a[n] * (c ** (-s) * mp.gammainc(s, c) + c ** (-(k - s)) * mp.gammainc(k - s, c))
    return tot


def zeros(a, N, k, T, nt, step=0.05):
    zs = []
    f = lambda t: mp.re(completed(a, N, k, mp.mpf(k) / 2 + 1j * t, nt))
    prev_t, prev = mp.mpf(0.01), f(mp.mpf(0.01))
    t = prev_t + step
    while t < T:
        v = f(t)
        if prev * v < 0:
            zs.append(mp.findroot(f, (prev_t, t), solver='anderson'))
        prev_t, prev = t, v
        t += step
    return zs, f(mp.mpf(0))


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0:2] = [False, False]
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = [False] * len(sieve[i * i::i])
    return [i for i, v in enumerate(sieve) if v]


def explicit_formula(a, N, k, zs, central_order, A, X):
    """Both sides for h(r) = exp(-(r/A)^2), g(x) = (A / (2 sqrt pi)) exp(-(A x / 2)^2)."""
    h = lambda r: mp.exp(-(r / A) ** 2)
    g = lambda x: A / (2 * mp.sqrt(mp.pi)) * mp.exp(-(A * x / 2) ** 2)
    lhs = central_order * h(0) + 2 * sum(h(z) for z in zs)
    arch = mp.quad(lambda r: h(r) * (mp.log(mp.sqrt(N) / (2 * mp.pi))
                                     + mp.re(mp.digamma(mp.mpf(k - 1) / 2 + mp.mpf(1) / 2 + 1j * r))),
                   [-mp.inf, 0, mp.inf]) / mp.pi
    prime = mp.mpf(0)
    for p in primes_upto(X):
        lam = mp.mpf(a[p]) / mp.mpf(p) ** (mp.mpf(k - 1) / 2)
        chi0 = 0 if N % p == 0 else 1
        # roots of X^2 - lam X + chi0
        disc = mp.sqrt(lam ** 2 - 4 * chi0 + 0j)
        al, be = (lam + disc) / 2, (lam - disc) / 2
        m, pm = 1, p
        while pm <= X:
            prime += mp.re(al ** m + be ** m) * mp.log(p) * g(mp.log(pm)) / mp.sqrt(pm)
            m += 1
            pm *= p
    rhs = arch - 2 * prime
    return lhs, rhs, arch, prime


for name, a, N, k, nt, T in (("11a  (f = eta^2 eta(11)^2)", coeffs_eta(11, 400), 11, 2, 400, 32),
                             ("Delta (level 1, weight 12)", coeffs_delta(200), 1, 12, 200, 32)):
    print("=" * 70)
    print(name)
    zs, centre = zeros(a, N, k, T, nt)
    print(f"Lambda at the centre: {mp.nstr(centre, 12)}  (nonzero: no central zero)")
    print("zeros 0 < gamma <", T, ":", [mp.nstr(z, 10) for z in zs])
    for A in (3, 4, 5):
        lhs, rhs, arch, prime = explicit_formula(a, N, k, zs, 0, A, len(a) - 1)
        print(f"  h = exp(-(r/{A})^2):  zeros side {mp.nstr(lhs, 15)}   prime + Gamma side {mp.nstr(rhs, 15)}"
              f"   difference {mp.nstr(lhs - rhs, 3)}")
