"""S41 stage 5: the pole of L(H^4(X x X), s) at s = 3 against explicit algebraic classes.

X : x0^4 + x1^4 + x2^4 + x3^4 = 0. Kunneth: H^4(X x X) = H^0 (x) H^4 + H^2 (x) H^2 + H^4 (x) H^0 with
H^2 = NS + T (ranks 20 + 2). Over F in {Q, Q(i), Q(zeta_8)}, with H_F = Gal(Q(zeta_8)/F) inside (Z/8)^x:

  L side (pole order at s = 3):
    points      2
    NS (x) NS   (1/|H|) sum_{k in H} chi_NS(k)^2          (stage 4a: Dirichlet pole counting)
    NS (x) T    0                                          (twists of the CM form: no pole)
    T (x) T     #{trivial among 1, chi_-4 on H}            (stage 4b: zeta(s-2) L(chi_-4, s-2) L(psi^2, s))
  class side (explicit cycles, defined over F):
    points      pt x X, X x pt
    NS (x) NS   Galois-averaged products of lines  sum_{k in H} L_{ka} x L_{kb}; rank computed
    T (x) T     T-part of the diagonal; over Q(i), Q(zeta_8) also of the graph of sigma: x0 -> i x0
                (tr sigma on T from the Lefschetz fixed-point formula and the line permutation)
  sanity check: mean of tr(Frob_p | H^4(X x X)(2)) = 2 + ((#X(F_p) - 1 - p^2)/p)^2 over p split in F,
  averaged within each class p mod 8 in H and then uniformly over H (Chebotarev is a statement about
  Haar measure on the Galois group; weighting by prime counts instead picks up Chebyshev's bias, about
  -0.3 at x = 2e6 because primes = 1 mod 8 are slightly rarer). Statistical; the residual is the slowly
  decaying mean of a_p/p in each class.

Asserts that both sides give 109 / 212 / 404 and that the means are within the stated tolerance.
"""
import os
import sys
from math import isqrt, lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fermat_quartic_ns as s1          # reruns the stage 1 assertions (~3 s)

LINES, B, coords, act, ODD, char = s1.LINES, s1.B, s1.coords, s1.act, s1.ODD, s1.char
idx = {L: j for j, L in enumerate(LINES)}
D = lcm(*(x.denominator for v in coords.values() for x in v))
ivec = {j: [int(x * D) for x in coords[j]] for j in coords}            # integral classes of lines

FIELDS = {"Q": (1, 3, 5, 7), "Q(i)": (1, 5), "Q(zeta_8)": (1,)}
EXPECTED = {"Q": 109, "Q(i)": 212, "Q(zeta_8)": 404}
PMOD = (1 << 61) - 1

def rank_mod(vectors):
    pivots = {}                                     # pivot column -> reduced row
    for v in vectors:
        v = [x % PMOD for x in v]
        for c, r in pivots.items():
            if v[c]:
                f = v[c]
                v = [(x - f * y) % PMOD for x, y in zip(v, r)]
        c = next((c for c, x in enumerate(v) if x), None)
        if c is not None:
            inv = pow(v[c], PMOD - 2, PMOD)
            v = [x * inv % PMOD for x in v]
            for c2, r in pivots.items():           # keep the basis reduced
                if r[c]:
                    f = r[c]
                    pivots[c2] = [(x - f * y) % PMOD for x, y in zip(r, v)]
            pivots[c] = v
    return len(pivots)

def tensor(u, v): return [x * y for x in u for y in v]

def averaged_products(H):
    """sum_{k in H} [L_{ka}] (x) [L_{kb}] for basis lines a, b: Gal-rational cycles on X x X."""
    seen, out = set(), []
    for a in B:
        for b in B:
            orbit = frozenset((idx[act(k, LINES[a])], idx[act(k, LINES[b])]) for k in H)
            if orbit in seen:
                continue
            seen.add(orbit)
            w = [0] * 400
            for (ja, jb) in orbit:
                w = [x + y for x, y in zip(w, tensor(ivec[ja], ivec[jb]))]
            out.append(w)
    return out

# sigma : x0 -> i x0 = zeta_8^2 x0 permutes the lines: (P, a, b) -> (P, a + 2, b) (x0 = z^a x_j always)
def sigma(L, m=1): P, a, b = L; return (P, (a + 2 * m) % 8, b)
assert all(sigma(L) in idx for L in LINES)
def tr_NS(f):
    t = sum(coords[idx[f(LINES[b])]][pos] for pos, b in enumerate(B))
    assert t.denominator == 1
    return int(t)
# Lefschetz: sum (-1)^i tr(g | H^i) = e(X^g). For g = sigma, sigma^2 the fixed locus on X is the
# plane quartic C : x0 = 0 (genus 3, e = -4); (1:0:0:0) is not on X. So tr(g | H^2) = -4 - 2 = -6.
trT1 = -6 - tr_NS(lambda L: sigma(L, 1))
trT2 = -6 - tr_NS(lambda L: sigma(L, 2))
assert (trT1, trT2) == (0, -2), (trT1, trT2)
# sigma_T is 2x2 over Q with tr 0 and tr(sigma_T^2) = -2, so its char poly is x^2 + 1 and it is conjugate
# over Q to S below. Correspondences in T (x) T = End(T): Delta_T <-> id_T, Gamma_sigma,T <-> sigma_T.
# Gal(Q(i)/Q) sends sigma to sigma^-1 = sigma^3 (complex conjugation fixes x1, x2, x3, sends i to -i).
def mm(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
I2, S = [[1, 0], [0, 1]], [[0, -1], [1, 0]]
assert (S[0][0] + S[1][1], mm(S, S)[0][0] + mm(S, S)[1][1]) == (trT1, trT2)
S3 = mm(S, mm(S, S))
flat = lambda X: [X[0][0], X[0][1], X[1][0], X[1][1]]
def T_classes(field):
    if field == "Q":                                # Gal-invariant combinations c0 id + c1 (S + S^3)/2
        return rank_mod([flat(I2), [(x + y) // 2 for x, y in zip(flat(S), flat(S3))]])
    return rank_mod([flat(I2), flat(S)])            # Delta_T, Gamma_sigma,T (sigma defined over Q(i))

def chi_m4(k): return 1 if k % 4 == 1 else -1
print()
rows = []
for F, H in FIELDS.items():
    ns_L = sum(char[k] ** 2 for k in H) // len(H)
    assert sum(char[k] ** 2 for k in H) % len(H) == 0
    tt_L = 1 + (1 if all(chi_m4(k) == 1 for k in H) else 0)
    L_side = 2 + ns_L + 0 + tt_L
    ns_C = rank_mod(averaged_products(H))
    assert ns_C == ns_L, (F, ns_C, ns_L)        # rank_p <= rank_Q <= dim of invariants = ns_L
    tt_C = T_classes(F)
    assert tt_C == tt_L, (F, tt_C, tt_L)
    C_side = 2 + ns_C + tt_C
    assert L_side == C_side == EXPECTED[F], (F, L_side, C_side)
    rows.append((F, ns_C, tt_C, C_side))

# Chebotarev sanity check: mean normalized Frobenius trace over primes split in F
NMAX = 2000000
sieve = bytearray([1]) * NMAX; sieve[0:2] = b"\x00\x00"
for i in range(2, isqrt(NMAX) + 1):
    if sieve[i]: sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
T8 = {1: 20, 3: 2, 5: -4, 7: 2}
def a_p(p):                                         # psi(pi) + psi(pibar), stage 3
    if p % 4 == 3: return 0
    for b in range(0, isqrt(p) + 1, 2):
        a2 = p - b * b; a = isqrt(a2)
        if a * a == a2 and a % 2: return 2 * (a * a - b * b)
    raise AssertionError(p)
sieve[2] = 0
means = {}
for F, H in FIELDS.items():
    cls = {h: [2 + (T8[h] + a_p(p) / p) ** 2 for p in range(h, NMAX, 8) if sieve[p]] for h in H}
    means[F] = (sum(sum(v) / len(v) for v in cls.values()) / len(H), sum(len(v) for v in cls.values()))
    assert abs(means[F][0] - EXPECTED[F]) < 0.25, (F, means[F])

print(f"{'field':10} {'points':>6} {'NS(x)NS':>8} {'T(x)T':>6} {'classes':>8} {'pole':>5}   mean trace (p < {NMAX})")
for F, ns, tt, tot in rows:
    m, n = means[F]
    print(f"{F:10} {2:>6} {ns:>8} {tt:>6} {tot:>8} {EXPECTED[F]:>5}   {m:8.3f} over {n} primes")
print("classes: pt x X, X x pt; sum_{k in H} L_{ka} x L_{kb} (lines); Delta_T; Gamma_sigma,T over Q(i), Q(zeta_8)")
