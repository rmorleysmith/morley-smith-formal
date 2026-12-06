"""S41 stage 1: the 48 lines on the Fermat quartic X: x0^4+x1^4+x2^4+x3^4 = 0, and NS(X) as a
Galois representation (roadmap S41; 24 Nov 2026).

Lines: for a pairing {{i,j},{k,l}} of {0,1,2,3} and odd a, b mod 8: x_i = z^a x_j, x_k = z^b x_l,
z = zeta_8 (z^a)^4 = -1). 3 pairings x 16 = 48 lines. Gal(Q(zeta_8)/Q) = (Z/8)^x acts by a -> ka.
Intersections: self -2 (smooth rational curve on a K3), else 1 if the lines meet, else 0; meeting is
tested over F_17 and F_41 (both contain zeta_8) and the two must agree.
Asserts: Gram rank 20; character of Gal on NS = (20, 2, -4, 2) on k = 1, 3, 5, 7, i.e.
NS = 5*1 + 3*chi_-4 + 6*chi_8 + 6*chi_-8; and point counts:
#X(F_p) - 1 - p^2 - a_p(eta(4z)^6) = p * t(p mod 8) for all primes 3 <= p < 1000.
"""
from fractions import Fraction
from itertools import product

PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
ODD = (1, 3, 5, 7)
LINES = [(P, a, b) for P in range(3) for a in ODD for b in ODD]

def equations(line, z, p):
    P, a, b = line
    (i, j), (k, l) = PAIRINGS[P]
    e1 = [0] * 4; e1[i] = 1; e1[j] = (-pow(z, a, p)) % p
    e2 = [0] * 4; e2[k] = 1; e2[l] = (-pow(z, b, p)) % p
    return [e1, e2]

def det_mod(M, p):
    M = [r[:] for r in M]; n = len(M); d = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % p), None)
        if piv is None: return 0
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d = d * M[c][c] % p; inv = pow(M[c][c], p - 2, p)
        for r in range(c + 1, n):
            f = M[r][c] * inv % p
            M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return d % p

def gram(p):
    z = next(g for g in range(2, p) if pow(g, 4, p) == p - 1)  # a primitive 8th root of unity
    eq = [equations(L, z, p) for L in LINES]
    n = len(LINES)
    return [[-2 if s == t else (1 if det_mod(eq[s] + eq[t], p) == 0 else 0) for t in range(n)] for s in range(n)]

G = gram(17)
assert G == gram(41), "intersection pattern differs between F_17 and F_41"

def rank_and_basis(M):
    rows = [[Fraction(x) for x in r] for r in M]; basis = []; red = []
    for idx, r in enumerate(rows):
        v = r[:]
        for piv, b in red:
            if v[piv]: f = v[piv] / b[piv]; v = [x - f * y for x, y in zip(v, b)]
        piv = next((c for c, x in enumerate(v) if x), None)
        if piv is not None: red.append((piv, v)); basis.append(idx)
    return len(basis), basis

rk, B = rank_and_basis(G)
assert rk == 20, rk

def solve(A, y):  # exact Gauss-Jordan
    n = len(A); M = [[Fraction(x) for x in A[i]] + [Fraction(y[i])] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c]); M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]: f = M[r][c]; M[r] = [x - f * w for x, w in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]

GB = [[G[s][t] for t in B] for s in B]
coords = {j: solve(GB, [G[s][j] for s in B]) for j in range(len(LINES))}  # class of line j in basis B

def act(k, L): P, a, b = L; return (P, k * a % 8, k * b % 8)
char = {}
for k in ODD:
    tr = sum(coords[LINES.index(act(k, LINES[b]))][pos] for pos, b in enumerate(B))
    assert tr.denominator == 1; char[k] = int(tr)
print("character of Gal(Q(zeta_8)/Q) on NS (k = 1,3,5,7):", [char[k] for k in ODD])
assert [char[k] for k in ODD] == [20, 2, -4, 2]
CHARS = {"1": (1, 1, 1, 1), "chi_-4": (1, -1, 1, -1), "chi_8": (1, -1, -1, 1), "chi_-8": (1, 1, -1, -1)}
mult = {n: sum(c * char[k] for c, k in zip(v, ODD)) // 4 for n, v in CHARS.items()}
print("multiplicities:", mult); assert mult == {"1": 5, "chi_-4": 3, "chi_8": 6, "chi_-8": 6}

# point counts against eta(4z)^6
N = 1000
c = [0] * (N + 1); c[0] = 1
for _ in range(6):
    for n in range(1, N // 4 + 1):
        for i in range(N, 4 * n - 1, -1): c[i] -= c[i - 4 * n]
a = lambda n: c[n - 1]
def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
def count(p):
    cnt = {}
    for x in range(p): v = pow(x, 4, p); cnt[v] = cnt.get(v, 0) + 1
    conv = dict(cnt)
    for _ in range(3):
        new = {}
        for u, cu in conv.items():
            for v, cv in cnt.items(): w = (u + v) % p; new[w] = new.get(w, 0) + cu * cv
        conv = new
    return (conv[0] - 1) // (p - 1)
T = {1: 20, 3: 2, 5: -4, 7: 2}
ps = [p for p in range(3, N) if is_prime(p)]
for p in ps: assert count(p) - 1 - p * p - a(p) == p * T[p % 8], p
print(f"point counts agree with p*t(p) + a_p(eta(4z)^6) for all {len(ps)} primes 3 <= p < {N}")
