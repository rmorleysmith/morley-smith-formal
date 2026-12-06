"""S52 step 2(c)/(d): find a linear certificate for the vanishing of the symbol (0 : 1) at a prime level N.

A certificate search, not a recomputation: Lean checks the output (TauTrack/ManinSymbols/LinearSystem.lean,
cuspIntegral_eq_zero_of_certificate). Unknowns: the N + 1 standard symbols, index j < N for (1 : j), index N
for (0 : 1). Relations at each standard point (c, d):
  S: R(d : -c) + R(c : d) = 0
  T: R(c : d) + R(-d : c + d) + R(c + d : -c) = 0
  H: R(c : 2d) + R(2c : d) + R(2c : c + d) + R(c + d : 2d) - e R(c : d) = 0     (T_2 f = e f)
Output: integer multipliers m_r with sum_r m_r * relation_r = D * (unknown N), written as Lean `Line`s.
Usage: manin_certificate.py N e name
"""
import sys
from fractions import Fraction as Fr
from math import gcd

N = int(sys.argv[1]); e = int(sys.argv[2]); name = sys.argv[3]

def idx(u, v):
    u %= N; v %= N
    assert (u, v) != (0, 0)
    return N if u == 0 else (v * pow(u, -1, N)) % N

rels = []                                   # (kind, p, [indices], [coefficients])
for p in range(N + 1):
    c, d = (0, 1) if p == N else (1, p)
    rels.append(("S", p, [idx(d, -c), idx(c, d)], [1, 1]))
    rels.append(("T", p, [idx(c, d), idx(-d, c + d), idx(c + d, -c)], [1, 1, 1]))
    rels.append(("H", p, [idx(c, 2 * d), idx(2 * c, d), idx(2 * c, c + d), idx(c + d, 2 * d), idx(c, d)],
                 [1, 1, 1, 1, -e]))

# Elimination in two stages. Stage 1: the S and T relations (coefficients 0, 1, 2, 3), which cut the N + 1
# unknowns down to the free ones (2g + 1 of them). Stage 2: the T_2 relations, read on the free unknowns.
def vec_of(r):
    _, _, js, cs = rels[r]
    vec = {}
    for j, cf in zip(js, cs):
        vec[j] = vec.get(j, 0) + Fr(cf)
    return {j: x for j, x in vec.items() if x}

def axpy(target, f, src):
    for k, x in src.items():
        y = target.get(k, 0) + f * x
        if y: target[k] = y
        else: target.pop(k, None)

def eliminate(rows, avoid=None):
    """rows: list of (label, vec). Returns pivots {col: (vec with vec[col] = 1, comb over labels)}."""
    pivots = {}
    for lab, vec in rows:
        vec = dict(vec); comb = {lab: Fr(1)}
        while True:
            hit = next((j for j in vec if j in pivots), None)
            if hit is None:
                break
            f = vec[hit]
            axpy(vec, -f, pivots[hit][0]); axpy(comb, -f, pivots[hit][1])
        if vec:
            cols = [k for k in vec if k != avoid] or list(vec)
            j = min(cols)
            f = vec[j]
            pv = {k: x / f for k, x in vec.items()}; pc = {k: x / f for k, x in comb.items()}
            for k, (qv, qc) in pivots.items():          # keep the echelon form reduced
                if j in qv:
                    g_ = qv[j]
                    axpy(qv, -g_, pv); axpy(qc, -g_, pc)
            pivots[j] = (pv, pc)
    return pivots

ST = [r for r in range(len(rels)) if rels[r][0] in "ST"]
HH = [r for r in range(len(rels)) if rels[r][0] == "H"]
piv1 = eliminate([(r, vec_of(r)) for r in ST], avoid=N)

def reduce1(vec):
    """vec = free part + sum comb[r] * relation_r over S, T relations."""
    vec = dict(vec); comb = {}
    for j in [j for j in vec if j in piv1]:
        f = vec[j]
        axpy(vec, -f, piv1[j][0]); axpy(comb, f, piv1[j][1])
    return vec, comb

red = {r: reduce1(vec_of(r)) for r in HH}
tvec, tcomb = reduce1({N: Fr(1)})
piv2 = {}
lam = None
def reduce2(vec):
    vec = dict(vec); comb = {}
    for j in [j for j in vec if j in piv2]:
        f = vec[j]
        axpy(vec, -f, piv2[j][0]); axpy(comb, f, piv2[j][1])
    return vec, comb
for r in HH:
    vec, comb = reduce2(red[r][0])
    comb = {k: -x for k, x in comb.items()}; comb[r] = comb.get(r, 0) + Fr(1)   # vec = sum comb[h] * red[h]
    if not vec:
        continue
    j = min(vec); f = vec[j]
    pv = {k: x / f for k, x in vec.items()}; pc = {k: x / f for k, x in comb.items()}
    for k, (qv, qc) in piv2.items():
        if j in qv:
            g_ = qv[j]
            axpy(qv, -g_, pv); axpy(qc, -g_, pc)
    piv2[j] = (pv, pc)
    rest, lam_try = reduce2(tvec)
    if not rest:
        lam = lam_try
        break
assert lam is not None, "the unknown (0 : 1) is not in the span of the relations: no certificate"
# e_N = tvec + sum tcomb[k] ST_k ;  tvec = sum lam[h] * red[h].vec ;  red[h].vec = H_h - sum red[h].comb[k] ST_k
comb = dict(tcomb)
for h, x in lam.items():
    comb[h] = comb.get(h, 0) + x
    axpy(comb, -x, red[h][1])
comb = {r: x for r, x in comb.items() if x}
den = 1
for x in comb.values():
    den = den * x.denominator // gcd(den, x.denominator)
mult = {r: int(x * den) for r, x in comb.items()}
g = 0
for m in list(mult.values()) + [den]:
    g = gcd(g, abs(m))
mult = {r: m // g for r, m in mult.items()}; D = den // g
# check
tot = {}
for r, m in mult.items():
    _, _, js, cs = rels[r]
    for j, cf in zip(js, cs):
        tot[j] = tot.get(j, 0) + m * cf
assert {j: x for j, x in tot.items() if x} == {N: D}, "certificate check failed"
lines = []
for r in sorted(mult):
    kind, p, js, _ = rels[r]
    m = mult[r]
    ms = str(m) if m >= 0 else "(%d)" % m
    lines.append(".%s %d %s %s" % (kind, p, ms, " ".join(map(str, js))))
print("-- generated by scripts/numerics/manin_certificate.py %d %d %s" % (N, e, name))
print("/-- The certificate at level %d for the eigenvalue %d: %d lines, `D = %d`. -/" % (N, e, len(lines), D))
print("def %s : List Line := [" % name)
print(",\n".join("  " + l for l in lines))
print("]")
print("-- D = %d ; lines = %d ; largest multiplier has %d digits" % (D, len(lines), max(len(str(abs(m))) for m in mult.values())), file=sys.stderr)
