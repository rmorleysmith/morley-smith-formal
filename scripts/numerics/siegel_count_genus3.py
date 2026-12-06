"""Genus three at iI_3: genus two inside, and a class-group character at 2  (CS-FRAMES §11.11).

For a Hermitian 3x3 energy E over Z[i] (PSD), Sym_3(E) is the set of symmetric V over Z[i] with
E V = V Ebar and V V^H = E(E + 4); "good" means V = E (mod 2). For g <= 3 every good V comes from
some M in Sp(6, Z) (positive unimodular lattices of rank 6 are Z^6), and the fibres have
|U_3(Z[i])| = 4^3 3! = 384 elements, so N_3(E) = 384 #good.

Counting: the commutant {X : X^T = X, E X = X Ebar} is a Z-lattice (PARI matkerint); its points with
sum_j |X_{i0 j}|^2 <= (E(E + 4))_{i0 i0} are enumerated by qfminim and filtered by the exact equation.
Energies are taken up to conjugation by U_3(Z[i]) (counts are invariant).

Asserted, for every energy with tr E <= TMAX and disc(charpoly E) odd or E block-diagonal:
  (a) one unit factor at 2 (charpoly mod 2 is x^3+x+1, x^3+x^2+1 or x(x^2+x+1)): #good = #all/2;
  (b) genus two inside genus three: for E = E_2 + (n) with n not an eigenvalue of E_2,
      Sym_3(E) = Sym_2(E_2) x Sym_1(n) (all and good; Sylvester), so N_3 = 3 N_2 N_1;
      Sym_2 is counted independently (the genus-two equations solved entry by entry);
  (c) two unit factors at 2 (charpoly = x^3 + 1 mod 2), irreducible charpoly: two good-orbit
      statuses differ exactly when the numerator of n'/n (n = w b^{-1} the candidate ideal of K = F(i))
      lies in the class of the prime P_1 over 2, which generates Cl(K)/Cl(F) here; ratios 1/2, 1/3, 1/4
      and 0 occur, and 0 occurs with the parity criterion holding;
  (d) for F of discriminant 229 the Hilbert class field H of K contains F(sqrt(eps)), eps a root of
      y^3 - 4y + 1 (a unit of F of signs (-, +, +)): the character of (c) is a genus character.
Exact arithmetic; PARI through cypari2, numpy for the filtering.
"""
import itertools, time, sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
import cypari2
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
TMAX = 9
def gm(p, q): return (p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0])
def mmn(X, Y):
    n = len(X)
    return [[tuple(map(sum, zip(*[gm(X[i][k], Y[k][j]) for k in range(n)]))) for j in range(n)] for i in range(n)]
def kernel(E):
    n = len(E); N = 2*n*n
    idx = lambda i, j, r: 2*(n*i + j) + r
    Eb = [[(p[0], -p[1]) for p in row] for row in E]
    rows = []
    for i in range(n):
        for j in range(n):
            re = [0]*N; im = [0]*N
            for k in range(n):
                a, b = E[i][k]
                re[idx(k, j, 0)] += a; re[idx(k, j, 1)] -= b; im[idx(k, j, 0)] += b; im[idx(k, j, 1)] += a
                a, b = Eb[k][j]
                re[idx(i, k, 0)] -= a; re[idx(i, k, 1)] += b; im[idx(i, k, 0)] -= b; im[idx(i, k, 1)] -= a
            rows += [re, im]
            if i < j:
                for r in (0, 1):
                    v = [0]*N; v[idx(i, j, r)] = 1; v[idx(j, i, r)] = -1; rows.append(v)
    K = pari.matkerint(pari.matrix(len(rows), N, [x for r in rows for x in r]))
    return np.array([[int(K[c][l]) for c in range(len(K))] for l in range(N)], dtype=np.int64)
def count_fast(E, want_sols=False):
    n = len(E); N = 2*n*n
    B = kernel(E); r = B.shape[1]
    T = mmn(E, [[(E[i][j][0] + (4 if i == j else 0), E[i][j][1]) for j in range(n)] for i in range(n)])
    Tc = np.array([[T[i][j][0] for j in range(n)] for i in range(n)]), np.array([[T[i][j][1] for j in range(n)] for i in range(n)])
    if all(T[i][i][0] == 0 for i in range(n)): return 1, 1, []
    # row form for the row with smallest T_ii
    i0 = min(range(n), key=lambda i: T[i][i][0])
    rowsel = [2*(n*i0 + j) + rr for j in range(n) for rr in (0, 1)]
    Br = B[rowsel]
    G = Br.T @ Br
    if int(pari.matdet(pari.matrix(r, r, G.flatten().tolist()))) == 0:
        G = B.T @ B; bound = sum(T[i][i][0] for i in range(n))
    else:
        bound = T[i0][i0][0]
    vecs = pari.qfminim(pari.matrix(r, r, G.flatten().tolist()), bound, None, 2)[2]
    if len(vecs) == 0: return 0, 0, []
    C = np.array([[int(x) for x in col] for col in vecs], dtype=np.int64)    # (#vec, r)
    X = C @ B.T                                                             # (#vec, N)
    Xr = X[:, 0::2].reshape(-1, n, n); Xi = X[:, 1::2].reshape(-1, n, n)
    # V V^H = (Xr + i Xi)(Xr^T - i Xi^T) = (Xr Xr^T + Xi Xi^T) + i (Xi Xr^T - Xr Xi^T)
    Re = Xr @ Xr.transpose(0, 2, 1) + Xi @ Xi.transpose(0, 2, 1)
    Im = Xi @ Xr.transpose(0, 2, 1) - Xr @ Xi.transpose(0, 2, 1)
    ok = np.all(Re == Tc[0], axis=(1, 2)) & np.all(Im == Tc[1], axis=(1, 2))
    Er = np.array([[E[i][j][0] for j in range(n)] for i in range(n)]); Ei = np.array([[E[i][j][1] for j in range(n)] for i in range(n)])
    good = np.all((Xr - Er) % 2 == 0, axis=(1, 2)) & np.all((Xi - Ei) % 2 == 0, axis=(1, 2))
    nall = 2*int(ok.sum()); ngood = 2*int((ok & good).sum())
    sols = [(Xr[k], Xi[k], bool(good[k])) for k in np.nonzero(ok)[0]] if want_sols else []
    return nall, ngood, sols

def emat(e):
    a0, a1, a2, b01, b02, b12 = e
    c = lambda b: (b[0], -b[1])
    return [[(a0, 0), b01, b02], [c(b01), (a1, 0), b12], [c(b02), c(b12), (a2, 0)]]

def field_setup(t, s, d):
    p = pari(f"x^3 - ({t})*x^2 + ({s})*x - ({d})")
    Kp = pari.polredbest(pari.polcompositum(p, pari("x^2+1"))[0]).subst('x', 'y')
    bnf = pari.bnfinit(Kp, 1)
    ii = [r for r in pari.nfroots(bnf, pari("x^2+1"))][0]
    roots = pari.nfroots(bnf, p)
    auts = pari.nfgaloisconj(bnf)
    return bnf, Kp, ii, roots, auts
def orbit_reps(sols):
    reps = []
    def key(Xr, Xi): return (tuple(Xr.flatten()), tuple(Xi.flatten()))
    seen = set()
    for Xr, Xi, g in sols:
        k = key(Xr, Xi)
        if k in seen: continue
        orb = [(Xr, Xi), (-Xr, -Xi), (-Xi, Xr), (Xi, -Xr)]   # X, -X, iX, -iX
        for a, b in orb: seen.add(key(a, b))
        reps.append((Xr, Xi, g))
    return reps
def analyse(e):
    E = emat(e)
    nall, ngood, sols = count_fast(E, True)
    reps = orbit_reps(sols)
    # orbit good if some member good: members good are X or iX classes; recompute
    def good_orbit(Xr, Xi):
        Er = np.array([[E[i][j][0] for j in range(3)] for i in range(3)]); Ei = np.array([[E[i][j][1] for j in range(3)] for i in range(3)])
        g1 = np.all((Xr - Er) % 2 == 0) and np.all((Xi - Ei) % 2 == 0)
        g2 = np.all((-Xi - Er) % 2 == 0) and np.all((Xr - Ei) % 2 == 0)
        return bool(g1 or g2)
    t = e[0] + e[1] + e[2]
    n2 = lambda b: b[0]**2 + b[1]**2
    a0, a1, a2, b01, b02, b12 = e
    s = a0*a1 + a0*a2 + a1*a2 - n2(b01) - n2(b02) - n2(b12)
    pp = gm(gm(b01, b12), (b02[0], -b02[1]))
    d = a0*a1*a2 + 2*pp[0] - a0*n2(b12) - a1*n2(b02) - a2*n2(b01)
    bnf, Kp, ii, roots, auts = field_setup(t, s, d)
    x = pari('x')
    # complex conjugation: automorphism fixing the roots of p (F) and sending i to -i
    def ap(a, z): return pari.nfgaloisapply(bnf, a, z)
    conj = [a for a in auts if ap(a, ii) == -ii and all(ap(a, r) == r for r in roots)][0]
    res = []
    for ev in roots[:1]:
        Em = pari.matrix(3, 3, [pari.Mod(pari.lift(E[i][j][0] + E[i][j][1]*ii), Kp) for i in range(3) for j in range(3)])
        M = pari.mattranspose(Em - pari.Mod(pari.lift(ev), Kp)*pari.matid(3))
        u = pari.matker(M)[0]                     # u E = ev u  (column of ker of (E - ev)^T)
        u = [pari.lift(u[k]) for k in range(3)]
        A = pari.idealhnf(bnf, u[0])
        for k in (1, 2): A = pari.idealadd(bnf, A, u[k])
        cA = pari.nfgaloisapply(bnf, conj, A)
        Bb = pari.idealdiv(bnf, A, cA)
        cu0 = pari.nfgaloisapply(bnf, conj, u[0])
        ws = []
        for Xr, Xi, g in reps:
            col = sum(u[k] * pari.lift(int(Xr[k][0]) + int(Xi[k][0])*ii) for k in range(3))
            w = pari.lift(pari.Mod(col, Kp) / pari.Mod(cu0, Kp))
            ws.append((w, good_orbit(Xr, Xi)))
        P2 = pari.idealprimedec(bnf, 2)
        cls = lambda I: [int(z) for z in pari.bnfisprincipal(bnf, I, 0)]
        info = {"Cl(K)": [int(z) for z in bnf.bnf_get_cyc()], "classes of P|2": [cls(P) for P in P2]}
        w0, g0 = ws[0]
        rows = []
        for w, g in ws:
            lam = pari.nfeltdiv(bnf, w, w0)
            num = pari.idealnumden(bnf, lam)[0]
            rows.append((g, cls(num)))
        res.append((info, rows))
    return nall, ngood, res

def criterion(E):
    """The parity criterion: some X in the commutant lattice has X = E (mod 2)."""
    B = kernel(E); n = len(E)
    v = np.array([E[i][j][r] for i in range(n) for j in range(n) for r in (0, 1)], dtype=np.int64)
    Bm = pari.matrix(B.shape[0], B.shape[1], [int(x) for row in B for x in row])
    Mm = pari.matrix(B.shape[0], B.shape[1] + 1, [int(x) for row in np.hstack([B, v[:, None]]) for x in row])
    return pari.matrank(pari.Mod(1, 2) * Bm) == pari.matrank(pari.Mod(1, 2) * Mm)

def n2(b): return b[0]*b[0] + b[1]*b[1]
def invariants(e):
    a0, a1, a2, b01, b02, b12 = e
    t = a0 + a1 + a2
    s = a0*a1 + a0*a2 + a1*a2 - n2(b01) - n2(b02) - n2(b12)
    p = gm(gm(b01, b12), (b02[0], -b02[1]))
    d = a0*a1*a2 + 2*p[0] - a0*n2(b12) - a1*n2(b02) - a2*n2(b01)
    return t, s, d, t*t*s*s - 4*s**3 - 4*t**3*d + 18*t*s*d - 27*d*d
def herm_energies(t):
    def offs(p, q):
        r = int((p*q)**0.5) + 1
        return [(x, y) for x in range(-r, r+1) for y in range(-r, r+1) if x*x + y*y <= p*q]
    for a0 in range(t + 1):
        for a1 in range(t + 1 - a0):
            a2 = t - a0 - a1
            for b01 in offs(a0, a1):
                for b02 in offs(a0, a2):
                    for b12 in offs(a1, a2):
                        yield (a0, a1, a2, b01, b02, b12)
U4 = [(1, 0), (0, 1), (-1, 0), (0, -1)]
def canon(e):
    a = e[:3]; b = {(0, 1): e[3], (0, 2): e[4], (1, 2): e[5]}
    def B(i, j):
        if i == j: return (a[i], 0)
        if i < j: return b[(i, j)]
        x = b[(j, i)]; return (x[0], -x[1])
    best = None
    for s in itertools.permutations(range(3)):
        for z1 in U4:
            for z2 in U4:
                zs = ((1, 0), z1, z2)
                Bn = lambda i, j: gm(gm(zs[i], B(s[i], s[j])), (zs[j][0], -zs[j][1]))
                img = (a[s[0]], a[s[1]], a[s[2]], Bn(0, 1), Bn(0, 2), Bn(1, 2))
                if best is None or img < best: best = img
    return best
def is_block(c):
    z = (0, 0)
    return (c[3] == z and c[4] == z) or (c[3] == z and c[5] == z) or (c[4] == z and c[5] == z)

# independent genus-two and genus-one counts (entry by entry, as in siegel_count_cyclotomic.fast_count)
def gauss_by_norm(N):
    r = int(N**0.5) + 1
    return [(x, y) for x in range(-r, r + 1) for y in range(-r, r + 1) if x*x + y*y == N]
def count2(a, b, c):
    T = mmn([[(a, 0), b], [(b[0], -b[1]), (c, 0)]], [[(a + 4, 0), b], [(b[0], -b[1]), (c + 4, 0)]])
    t00, t11, t01 = T[0][0][0], T[1][1][0], T[0][1]
    nb = n2(b); nall = ngood = 0
    if nb == 0: return None
    for ny in range(t00 + 1):
        for y in gauss_by_norm(ny):
            for x in gauss_by_norm(t00 - ny):
                num = (gm((b[0], -b[1]), x)[0] + (c - a)*y[0], gm((b[0], -b[1]), x)[1] + (c - a)*y[1])
                q = gm(num, (b[0], -b[1]))
                if q[0] % nb or q[1] % nb: continue
                z = (q[0] // nb, q[1] // nb)
                if n2(y) + n2(z) != t11: continue
                s_ = gm(x, (y[0], -y[1])); s2 = gm(y, (z[0], -z[1]))
                if (s_[0] + s2[0], s_[1] + s2[1]) != t01: continue
                nall += 1
                E = [(a, 0), (b[0], -b[1]), b, (c, 0)]          # parity: V = E (mod 2), V = (x y; y z)
                V = [x, y, y, z]
                Ef = [(a, 0), b, (b[0], -b[1]), (c, 0)]
                ngood += all((V[k][0] - Ef[k][0]) % 2 == 0 and (V[k][1] - Ef[k][1]) % 2 == 0 for k in range(4))
    return nall, ngood
def count1(n):
    vs = gauss_by_norm(n*(n + 4))
    return len(vs), sum(1 for v in vs if (v[0] - n) % 2 == 0 and v[1] % 2 == 0)

t0 = time.time()
reps = Counter(); inv = {}
for t in range(1, TMAX + 1):
    for e in herm_energies(t):
        tt, s, d, disc = invariants(e)
        if d < 0 or disc == 0: continue
        if disc % 2 == 0 and not is_block(e): continue
        c = canon(e); reps[c] += 1; inv[c] = (tt, s, d, disc)
res = {}
for c in reps:
    res[c] = count_fast(emat(c))[:2]
print(f"t <= {TMAX}: {len(reps)} orbits, {sum(reps.values())} energies counted ({time.time() - t0:.0f} s)")

# (a) one unit factor at 2
ONE = {(1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0)}
na = 0
for c, (nall, ngood) in res.items():
    tt, s, d, disc = inv[c]
    if disc % 2 == 0 or tuple(x % 2 for x in (1, -tt, s, -d)) not in ONE: continue
    if nall:
        assert 2*ngood == nall, (c, nall, ngood); na += reps[c]
print(f"(a) one unit factor at 2: #good = #all/2 for all {na} energies with solutions")

# (b) genus two inside genus three
nb_ = 0
for c, (nall, ngood) in res.items():
    if not is_block(c): continue
    a0, a1, a2, b01, b02, b12 = c
    z = (0, 0)
    if b02 == z and b12 == z: A, Bq, C, n = a0, b01, a1, a2
    elif b01 == z and b12 == z: A, Bq, C, n = a0, b02, a2, a1
    else: A, Bq, C, n = a1, b12, a2, a0
    if Bq == z: continue                                   # fully diagonal: genus one three times
    c2 = count2(A, Bq, C); c1 = count1(n)
    assert (nall, ngood) == (c2[0]*c1[0], c2[1]*c1[1]), (c, nall, ngood, c2, c1)
    nb_ += reps[c]
print(f"(b) Sym_3(E_2 + n) = Sym_2(E_2) x Sym_1(n), all and good, for {nb_} block energies: N_3 = 3 N_2 N_1")

# (c) two unit factors at 2: the class rule
dist = defaultdict(Counter); irr = []
for c, (nall, ngood) in res.items():
    tt, s, d, disc = inv[c]
    if disc % 2 == 0 or tuple(x % 2 for x in (1, -tt, s, -d)) != (1, 0, 0, 1) or not nall: continue
    kind = 'block' if is_block(c) else ('irreducible' if pari.polisirreducible(pari(f"x^3-({tt})*x^2+({s})*x-({d})")) else 'glued')
    dist[kind][str(Fr(ngood, nall))] += reps[c]
    if kind == 'irreducible': irr.append(c)
print("(c) two unit factors, #good/#all:", {k: dict(v) for k, v in dist.items()})
fams = [((1, 2, 3, (-1, 0), (0, 0), (-1, -1)), range(1, 6)), ((1, 2, 5, (0, 0), (-1, -1), (-2, -1)), range(1, 5)),
        ((1, 3, 4, (-1, -1), (-1, 0), (0, 0)), range(1, 4))]
cases = irr + [(b[0] + 2*k, b[1] + 2*k, b[2] + 2*k) + b[3:] for b, ks in fams for k in ks]
ratios = Counter(); nmulti = 0
for c in cases:
    nall, ngood, rr = analyse(c)
    if not nall: continue
    info, rows = rr[0]
    P1 = info["classes of P|2"][0]; zero = [0]*len(P1)
    assert P1 != zero
    g0 = rows[0][0]
    for g, cl in rows:
        assert cl in (zero, P1), (c, cl)
        assert (g == g0) == (cl == zero), (c, rows)
    assert criterion(emat(c))
    ratios[str(Fr(ngood, nall))] += 1; nmulti += len(rows) > 1
print(f"    class rule holds for {len(cases)} irreducible energies ({nmulti} with several orbits); "
      f"ratios {dict(ratios)}; criterion holds in all")

# (d) the 229 character is a genus character
p229 = pari("x^3 - 6*x^2 + 8*x - 1")
Kp = pari.polredbest(pari.polcompositum(p229, pari("x^2+1"))[0]).subst('x', 'y')
bnfK = pari.bnfinit(Kp, 1)
H = pari.bnrclassfield(bnfK, 0, 2)
assert [int(z) for z in bnfK.bnf_get_cyc()] == [2] and pari.poldegree(H) == 12
sub6 = [pari.polredabs(sv[0]) for sv in pari.nfsubfields(H, 6)]
assert pari.polredabs(pari("x^6 - 4*x^2 + 1")) in sub6
assert pari.nfdisc(pari("x^3 - 4*x - 1")) == 229
print("(d) disc F = 229: Cl(K) = Z/2, and H = K(sqrt(eps)) with eps^3 - 4 eps + 1 = 0: a genus character")
print(f"total {time.time() - t0:.0f} s")
