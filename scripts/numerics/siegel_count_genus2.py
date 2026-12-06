"""Genus-two frame counts through the symmetric square root V = P Q^T (Hub/SiegelCount.lean).

N(E) = #{M in Sp(4, Z) : Q Q^H = E}, with P = (A + D) + i(B - C), Q = (A - D) - i(B + C).
Lean proves: every fibre of M -> (E, V) has 32 elements (ncard_fibre_two), and V(M) lies in
  Sym(E) = {V in Sym_2(Z[i]) : V V^H = E(E + 4), E V = V conj(E), V = conj(E) mod 2}.
This script asserts, for every Hermitian E with tr E <= TMAX, the exact equality
  N(E) = 32 * #Sym(E),
i.e. that every V in Sym(E) comes from some M (the classical input: a positive unimodular
integral form of rank 4 is the sum of four squares). N(E) is computed independently from the
pairs (P, Q). Genus one: #{M in SL_2(Z) : |Q|^2 = n} = 4 * #{v in Z[i] : |v|^2 = n(n + 4), v = n mod 2},
checked by brute force over SL_2(Z).
Also: genus one as a Dirichlet coefficient of zeta_{Q(i)} (8 or 16 times (1*chi_4)), and the split energies
N(diag(n1, n2)) = 2 N_1(n1) N_1(n2) for n1 != n2, with extra frames at n1 = n2.
Integer arithmetic only. Inputs: TMAX = 11 (genus two), n <= 60 (genus one).
"""
import itertools, math
from collections import defaultdict, Counter

TMAX = 11

def mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def cj(x): return (x[0], -x[1])
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def nrm(x): return x[0]*x[0] + x[1]*x[1]

# --- N(E) from the Cayley pairs (P, Q) -------------------------------------------------
R = math.isqrt(TMAX + 4) + 1
G = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1) if a*a + b*b <= TMAX + 4]
rows = defaultdict(list)
for x in G:
    for y in G:
        s = nrm(x) + nrm(y)
        if s <= TMAX + 4: rows[s].append((x, y))
def herm(r, s): return add(mul(r[0], cj(s[0])), mul(r[1], cj(s[1])))
def bil(r, s): return add(mul(r[0], s[0]), mul(r[1], s[1]))
def par(p, q): return all((pp[0] - qq[0]) % 2 == 0 and (pp[1] + qq[1]) % 2 == 0 for pp, qq in zip(p, q))
N = Counter()
for t in range(TMAX + 1):
    for s0 in range(t + 1):
        s1 = t - s0
        for q0 in rows[s0]:
            for q1 in rows[s1]:
                e01 = herm(q0, q1)
                for p0 in rows[s0 + 4]:
                    if not par(p0, q0): continue
                    for p1 in rows[s1 + 4]:
                        if not par(p1, q1): continue
                        if herm(p0, p1) != e01 or bil(p0, q1) != bil(p1, q0): continue
                        N[(s0, e01, s1)] += 1

# --- #Sym(E) ---------------------------------------------------------------------------
def mm(A, B): return [[add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])) for j in range(2)] for i in range(2)]
def conjm(A): return [[cj(A[i][j]) for j in range(2)] for i in range(2)]
def H(A): return [[cj(A[j][i]) for j in range(2)] for i in range(2)]
bynorm = defaultdict(list)
RR = 3 * (TMAX + 4)
for a in range(-RR, RR + 1):
    for b in range(-RR, RR + 1):
        bynorm[a*a + b*b].append((a, b))
def sym_count(a, b, c):
    E = [[(a, 0), b], [cj(b), (c, 0)]]
    E4 = [[(a + 4, 0), b], [cj(b), (c + 4, 0)]]
    T = mm(E, E4)
    t00, t11 = T[0][0][0], T[1][1][0]
    Ebar = conjm(E)
    k = 0
    for n01 in range(min(t00, t11) + 1):
        for v01 in bynorm[n01]:
            for v00 in bynorm[t00 - n01]:
                for v11 in bynorm[t11 - n01]:
                    V = [[v00, v01], [v01, v11]]
                    if mm(V, H(V)) != T or mm(E, V) != mm(V, Ebar): continue
                    if all((V[i][j][0] - Ebar[i][j][0]) % 2 == 0 and (V[i][j][1] - Ebar[i][j][1]) % 2 == 0
                           for i in range(2) for j in range(2)):
                        k += 1
    return k

checked = 0
for (a, b, c), v in sorted(N.items()):
    assert v == 32 * sym_count(a, b, c), ((a, b, c), v)
    checked += 1
# every E with nonzero Sym(E) also has nonzero N(E): scan all Hermitian E with tr <= TMAX
for a in range(TMAX + 1):
    for c in range(TMAX + 1 - a):
        for b in [(x, y) for x in range(-TMAX, TMAX + 1) for y in range(-TMAX, TMAX + 1)]:
            if nrm(b) > a * c: continue
            assert 32 * sym_count(a, b, c) == N.get((a, b, c), 0), (a, b, c)
print(f"genus 2: N(E) = 32 #Sym(E) for all {checked} energies with N(E) > 0 and tr E <= {TMAX}")

# --- genus one -------------------------------------------------------------------------
def n1_brute(n):
    # #{(a,b,c,d) : ad - bc = 1, a^2+b^2+c^2+d^2 = n + 2}
    r = math.isqrt(n + 2); k = 0
    for a, b, c in itertools.product(range(-r, r + 1), repeat=3):
        rest = n + 2 - a*a - b*b - c*c
        if rest < 0: continue
        d = math.isqrt(rest)
        for dd in {d, -d}:
            if dd*dd == rest and a*dd - b*c == 1: k += 1
    return k
def n1_formula(n):
    m = n * (n + 4); r = math.isqrt(m); k = 0
    for x in range(-r, r + 1):
        y2 = m - x*x; y = math.isqrt(y2)
        if y*y != y2: continue
        for yy in {y, -y}:
            if (x - n) % 2 == 0 and yy % 2 == 0: k += 1
    return k
for n in range(61):
    assert n1_brute(n) == 4 * n1_formula(n), n
print("genus 1: #{M in SL2(Z) : energy n} = 4 #{v : |v|^2 = n(n+4), v = n mod 2} for n <= 60")

# --- genus one as a Dirichlet coefficient (side note of 3 Dec 2026) --------------------------
# (1 * chi_4)(m) = r_2(m)/4 is the m-th coefficient of zeta_{Q(i)} = zeta L(chi_4). Parity and halving:
#   #{M} = 8 (1*chi_4)(n(n+4)) for n odd,   #{M} = 16 (1*chi_4)(n'(n'+2)) for n = 2n' > 0.
def one_chi4(m): return sum((1, 0, -1, 0)[(d - 1) % 4] if d % 2 else 0 for d in range(1, m + 1) if m % d == 0)
for n in range(1, 61):
    assert n1_brute(n) == (8 * one_chi4(n * (n + 4)) if n % 2 else 16 * one_chi4((n // 2) * (n // 2 + 2))), n
print("genus 1: #{M} = 8 (1*chi4)(n(n+4)) (n odd), 16 (1*chi4)(n'(n'+2)) (n = 2n') for 1 <= n <= 60")

# --- split energies: genus two restricted to the centre --------------------------------------
# N(diag(n1, n2)) = 2 N_1(n1) N_1(n2) for n1 != n2 (2 = 32/(4*4), the ratio of stabilisers);
# at n1 = n2 frames mixing the two factors appear.
eq = {}
for n1 in range(TMAX + 1):
    for n2 in range(n1, TMAX + 1 - n1):
        v = N.get((n1, (0, 0), n2), 0)
        if n1 != n2: assert v == 2 * n1_brute(n1) * n1_brute(n2), (n1, n2, v)
        else: eq[n1] = (v, 2 * n1_brute(n1) ** 2)
print(f"genus 2: N(diag(n1,n2)) = 2 N_1(n1) N_1(n2) for n1 != n2, n1 + n2 <= {TMAX}; "
      f"n1 = n2: (N, product) = {eq}")
