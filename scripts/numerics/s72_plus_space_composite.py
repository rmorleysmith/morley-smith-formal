"""J^{W,cusp}_{k,N} ≅ S⁺_{k−1/2}(Γ₀(4N)) under φ ↦ h at composite N, by exact linear algebra over ℚ.

For a Jacobi cusp form φ = Σ c(n, r) qⁿ ζʳ of weight k and index N, h = Σ_D c*(D) q^D with
c*(D) = Σ_{μ mod 2N, μ² ≡ −D (4N)} c(n_μ, μ), n_μ = (D + μ²)/4N. The plus cusp space S⁺ is the
subspace of S_{k−1/2}(Γ₀(4N)) (theta multiplier, PARI's mfinit([4N, (2k−1)/2, 1], 1)) with c(D) = 0
unless −D is a square mod 4N. J^W is the subspace of J^cusp fixed by the Atkin–Lehner involutions
W_d (d ‖ N) on ℤ/2N: W_d(μ) ≡ −μ (2d), W_d(μ) ≡ μ (2N/d).

Asserted, for each (N, k): dim J^W = rank h(J^W) = dim S⁺ = rank[h(J^W); S⁺], and rank h(J) = rank h(J^W).
So φ ↦ h is injective on J^W with image S⁺, and kills the W-anti-invariant part.

J^cusp is cut out of the span of E₄^a E₆^b φ₋₂,₁^j φ₀,₁^{N−j} (weak Jacobi forms of even weight are
M_*[φ₋₂,₁, φ₀,₁], Eichler–Zagier Theorem 9.3 [memory, not source-checked]) by c(n, r) = 0 for
4Nn − r² ≤ 0 on n ≤ Q; Q ≥ N/4 reaches every class. Coefficients of h are compared for
D ≤ 4NQ − N², where every class has a representative with n ≤ Q, beyond the Sturm bound.

Calibration for the Lean proof at squarefree N (Siegel/PlusSpaceLevelImage.lean,
`exists_jacobiForm_of_plusCuspFormLevel`, `toJacobiForm_toPlusCuspFormLevel_of_disc`): odd squarefree N
(15 here) and even squarefree N = 2M (6, 10 here). For squarefree N the W-invariant forms are those with
c(n, r) depending only on 4Nn − r². N = 4, 8, 9, 12 (not squarefree) are the cases the Lean proof does
not cover. Exact arithmetic only; nothing is a float. Runtime under a minute.
"""
from fractions import Fraction
from math import gcd

import cypari2
import sympy as sp

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)

CASES = [(4, 10, 5), (6, 10, 5), (6, 12, 5), (8, 10, 5), (9, 10, 5), (10, 10, 5), (12, 10, 5), (15, 10, 7)]


def make_ring(Q):
    """E₄, E₆, φ₋₂,₁, φ₀,₁ as dicts (n, r) → coefficient, truncated at n ≤ Q."""

    def smul(a, b):
        c = {}
        for (n1, r1), x in a.items():
            for (n2, r2), y in b.items():
                n = n1 + n2
                if n <= Q:
                    c[(n, r1 + r2)] = c.get((n, r1 + r2), 0) + x * y
        return {key: v for key, v in c.items() if v != 0}

    def spow(a, e):
        r = {(0, 0): 1}
        for _ in range(e):
            r = smul(r, a)
        return r

    def qseries(coeffs):
        return {(n, 0): c for n, c in enumerate(coeffs) if n <= Q and c != 0}

    # Π = Π_n (1 − qⁿζ)²(1 − qⁿζ⁻¹)² / (1 − qⁿ)⁴
    Pi = {(0, 0): 1}
    for n in range(1, Q + 1):
        f = {(0, 0): 1, (n, 1): -1}
        g = {(0, 0): 1, (n, -1): -1}
        Pi = smul(Pi, smul(smul(f, f), smul(g, g)))
    p = [1] + [0] * Q
    for n in range(1, Q + 1):
        p = [p[i] - (p[i - n] if i >= n else 0) for i in range(Q + 1)]
    p4 = [1] + [0] * Q
    for _ in range(4):
        p4 = [sum(p4[j] * p[i - j] for j in range(i + 1)) for i in range(Q + 1)]
    inv = [Fraction(1)] + [Fraction(0)] * Q
    for n in range(1, Q + 1):
        inv[n] = -sum(p4[i] * inv[n - i] for i in range(1, n + 1))
    Pi = smul(Pi, qseries(inv))
    phim2 = smul({(0, 1): 1, (0, 0): -2, (0, -1): 1}, Pi)
    S = {}
    for n in range(1, Q + 1):
        for d in range(1, n + 1):
            if n % d == 0:
                for r, c in ((d, d), (0, -2 * d), (-d, d)):
                    S[(n, r)] = S.get((n, r), 0) + c
    phi0 = dict(phim2)
    for key, v in Pi.items():
        phi0[key] = phi0.get(key, 0) + 12 * v
    for key, v in smul(phim2, S).items():
        phi0[key] = phi0.get(key, 0) + 12 * v
    phi0 = {key: v for key, v in phi0.items() if v != 0}
    # self-test: index-one coefficients depend only on 4n − r²
    for f in (phim2, phi0):
        seen = {}
        for (n, r), c in f.items():
            if n <= Q - 1:
                assert seen.setdefault(4 * n - r * r, c) == c

    def eis(k):
        B = {4: 240, 6: -504}[k]
        return [1] + [B * sum(d ** (k - 1) for d in range(1, n + 1) if n % d == 0) for n in range(1, Q + 1)]

    return smul, spow, qseries(eis(4)), qseries(eis(6)), phim2, phi0


def check(N, k, Q):
    smul, spow, E4, E6, phim2, phi0 = make_ring(Q)
    L = 4 * N
    gens = []
    for j in range(N + 1):
        w = k + 2 * j
        for a in range(w // 4 + 1):
            if (w - 4 * a) % 6 == 0:
                b = (w - 4 * a) // 6
                gens.append(smul(smul(spow(E4, a), spow(E6, b)), smul(spow(phim2, j), spow(phi0, N - j))))
    keys = sorted({key for g in gens for key in g})
    nonpos = [key for key in keys if L * key[0] - key[1] ** 2 <= 0]
    ns = sp.Matrix([[g.get(key, 0) for g in gens] for key in nonpos]).nullspace()
    J = [{key: sum(v[i] * gens[i].get(key, 0) for i in range(len(gens))) for key in keys} for v in ns]

    def coef(f, D, mu):
        for r in range(-N, N + 1):
            if (r - mu) % (2 * N) == 0 and (D + r * r) % L == 0:
                n = (D + r * r) // L
                assert 0 <= n <= Q
                return f.get((n, r), 0)
        raise AssertionError

    Dmax = L * Q - N * N
    sq = {(-mu * mu) % L for mu in range(2 * N)}
    ds = [d for d in range(1, N + 1) if N % d == 0 and gcd(d, N // d) == 1]

    def W(d, mu):
        return next(x for x in range(2 * N) if (x + mu) % (2 * d) == 0 and (x - mu) % (2 * N // d) == 0)

    rows = []
    for D in range(1, Dmax + 1):
        for mu in range(2 * N):
            if (mu * mu + D) % L == 0:
                for d in ds:
                    rows.append([coef(f, D, mu) - coef(f, D, W(d, mu)) for f in J])
    wns = sp.Matrix(rows).nullspace() if rows else [sp.eye(len(J))[:, i] for i in range(len(J))]
    JW = [{key: sum(v[i] * J[i].get(key, 0) for i in range(len(J))) for key in keys} for v in wns]

    def hvec(f):
        return [sum(coef(f, D, mu) for mu in range(2 * N) if (mu * mu + D) % L == 0) for D in range(1, Dmax + 1)]

    HJ, HJW = sp.Matrix([hvec(f) for f in J]), sp.Matrix([hvec(f) for f in JW])
    mf = pari.mfinit([L, pari(f"{2 * k - 1}/2"), 1], 1)
    B = pari.mfbasis(mf)
    coefs = [[Fraction(int(pari.numerator(c)), int(pari.denominator(c))) for c in pari.mfcoefs(f, Dmax)]
             for f in B]
    bad = [D for D in range(1, Dmax + 1) if D % L not in sq]
    plus = sp.Matrix([[coefs[i][D] for i in range(len(B))] for D in bad]).nullspace()
    SP = sp.Matrix([[sum(v[i] * coefs[i][D] for i in range(len(B))) for D in range(1, Dmax + 1)] for v in plus])
    dJW, rJ, rJW, dS = len(JW), HJ.rank(), HJW.rank(), SP.rank()
    joint = HJW.col_join(SP).rank()
    print(f"N={N} k={k}: dim J={len(J)}, dim J^W={dJW}, rank h(J)={rJ}, rank h(J^W)={rJW}, "
          f"dim S+={dS}, joint rank={joint}", flush=True)
    assert dJW == rJW == dS == joint == rJ, (N, k)


if __name__ == "__main__":
    for N, k, Q in CASES:
        check(N, k, Q)
    print("all asserts passed")
