"""Glued genus-three energies: genus one and genus two glued along Z[i]/c  (CS-FRAMES §11.13).

An energy E (3x3 Hermitian over Z[i], PSD) is *glued* when its characteristic polynomial factors as
(x - n) q(x) over Z with q irreducible, but E is not conjugate under U_3(Z[i]) to a block sum. We take
disc(charpoly) odd and charpoly = x^3 + 1 (mod 2): two unit factors at 2, as in §11.11. Let u be a
primitive eigenvector, E u = n u, and c = u^H u (the glue: Z[i]^3 / (Z[i]u + u^perp) = Z[i]/c).

Asserted, for every such energy with tr E <= TMAX:
  (a) c divides q(n) (the resultant of x - n and q), and c > 1;
  (b) the only unitary matrices commuting with E are the scalars mu_4 (for blocks also (i, 1, 1));
  (c) every frame V restricts to the eigenline: V ubar = alpha u with alpha in Z[i],
      alpha alphabar = n(n + 4) (a genus-one frame of n), and to the plane: v V = w_2 conj(v) for the
      row eigenvector v of a root theta of q, w_2 in K_2 = Q(i)(theta);
  (d) the glue congruence: alpha = kappa phi(w_2) (mod c), kappa fixed by E up to mu_4, where
      phi: Z[i][theta] -> Z[i]/c sends theta to n (whenever alpha, w_2 are units at c);
  (e) the class rule with the glued order: for two frame orbits with ratio w'/w, numerators d_1 in Z[i]
      and (d_2) in K_2 (principal, prime to c), the class g = d_1/phi(d_2) of (Z[i]/c)^x lies in
      H = mu_4 (Z/c)^x when the parity statuses agree and in (1 + i)H when they differ;
      H contains phi of every unit of K_2, and (Z[i]/c)^x / H has order h(Z[ci]) = Pic of the order
      of conductor c in Q(i): the prime over 2, [1 + i], is the non-trivial class that flips parity.
Exact arithmetic; PARI through cypari2.
"""
import itertools, time, sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
import cypari2
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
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

from math import gcd
def emat(e):
    a0, a1, a2, b01, b02, b12 = e
    c = lambda b: (b[0], -b[1])
    return [[(a0, 0), b01, b02], [c(b01), (a1, 0), b12], [c(b02), c(b12), (a2, 0)]]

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


TMAX = 15

def glued_energies(tmax):
    reps = Counter(); inv = {}
    for t in range(1, tmax + 1):
        for e in herm_energies(t):
            tt, s, d, disc = invariants(e)
            if d < 0 or disc == 0 or disc % 2 == 0: continue
            if tuple(x % 2 for x in (1, -tt, s, -d)) != (1, 0, 0, 1) or is_block(e): continue
            if pari.polisirreducible(pari(f"x^3-({tt})*x^2+({s})*x-({d})")): continue
            c = canon(e); reps[c] += 1; inv[c] = (tt, s, d, disc)
    return reps, inv

def monomials():
    for s in itertools.permutations(range(3)):
        for zs in itertools.product(U4, repeat=3):
            U = [[(0, 0)]*3 for _ in range(3)]
            for k in range(3): U[k][s[k]] = zs[k]
            yield U

def gmulC(a, b, C): return ((a[0]*b[0] - a[1]*b[1]) % C, (a[0]*b[1] + a[1]*b[0]) % C)
def ginv(a, C):
    t = pow((a[0]*a[0] + a[1]*a[1]) % C, -1, C); return ((a[0]*t) % C, (-a[1]*t) % C)
def isunit(a, C): return gcd((a[0]*a[0] + a[1]*a[1]) % C, C) == 1
def subgroup(gens, C):
    H = {(1 % C, 0)}; fr = [(1 % C, 0)]
    while fr:
        new = []
        for h in fr:
            for g_ in gens:
                y = gmulC(h, g_, C)
                if y not in H: H.add(y); new.append(y)
        fr = new
    return H
def h_order(C):    # class number of Z[ci], c > 1: c prod_{p | c} (1 - chi_{-4}(p)/p) / 2
    h = Fr(C, 2)
    for p in range(3, C + 1, 2):
        if C % p == 0 and all(p % r for r in range(3, int(p**0.5) + 1, 2)):
            h *= 1 - Fr(1 if p % 4 == 1 else -1, p)
    return h

t0 = time.time()
reps, inv = glued_energies(TMAX)
st = Counter(); other = Counter(); classrule = Counter(); kap_ok = 0; nframes = 0; ratios = Counter()
for e in sorted(reps):
    tt, s, d, disc = inv[e]
    E = emat(e)
    n = [r for r in range(0, tt + 1) if r**3 - tt*r*r + s*r - d == 0][0]
    a1 = n - tt; a0 = s + n*a1; qn = n*n + a1*n + a0
    Eg = [[pari(f"{E[i][j][0]}+{E[i][j][1]}*I") for j in range(3)] for i in range(3)]
    k = pari.matker(pari.matrix(3, 3, [Eg[i][j] - (n if i == j else 0) for i in range(3) for j in range(3)]))[0]
    k = [pari(k[j]) for j in range(3)]; den = pari.denominator(pari.Vec(k)); k = [x*den for x in k]
    g = k[0]
    for x in k[1:]: g = pari.gcd(g, x)
    u = [x/g for x in k]
    C = int(sum(pari.norm(x) for x in u))
    # (a)
    assert C > 1 and qn % C == 0, (e, C, qn)
    st['c = |q(n)|' if C == abs(qn) else 'c < |q(n)|'] += reps[e]
    # (b)
    comm = [U for U in monomials() if mmn(U, E) == mmn(E, U)]
    assert len(comm) == 4 and all(U[0][0] == U[1][1] == U[2][2] for U in comm), e
    nall, ngood, sols = count_fast(E, True)
    if not nall: other['no frames'] += reps[e]; continue
    ratios[str(Fr(ngood, nall))] += reps[e]
    # K_2 and phi
    qpol = pari(f"x^2+({a1})*x+({a0})")
    Kp = pari.polredbest(pari.polcompositum(qpol, pari("x^2+1"))[0]).subst('x', 'z')
    bnf = pari.bnfinit(Kp, 1)
    ii = pari.Mod(pari.nfroots(bnf, pari("x^2+1"))[0], Kp); th = pari.Mod(pari.nfroots(bnf, qpol)[0], Kp)
    B = [pari.Mod(1, Kp), ii, th, ii*th]
    Bm = pari.matconcat([pari.Col(pari.nfalgtobasis(bnf, b)) for b in B])
    def coords(x): return list(pari.matsolve(Bm, pari.Col(pari.nfalgtobasis(bnf, x))))
    def conjK(x):
        cs = coords(x); return cs[0]*B[0] - cs[1]*B[1] + cs[2]*B[2] - cs[3]*B[3]
    def phi(x):
        val = [0, 0]
        for r, (bi, bt) in zip(coords(x), [(0, 0), (1, 0), (0, 1), (1, 1)]):
            D = int(pari.denominator(r)); N_ = int(pari.numerator(r))
            if gcd(D, C) != 1: return None
            val[bi] += N_*pow(D, -1, C)*n**bt
        return (val[0] % C, val[1] % C)
    Em = [[E[i][j][0] + E[i][j][1]*ii for j in range(3)] for i in range(3)]
    v = list(pari.matker(pari.matrix(3, 3, [Em[j][i] - (th if i == j else 0) for i in range(3) for j in range(3)]))[0])
    jv = [j for j in range(3) if v[j] != 0][0]; cvj = conjK(v[jv])
    ub = [pari.conj(x) for x in u]; j0 = [j for j in range(3) if u[j] != 0][0]
    data = []
    for Xr, Xi, gd in orbit_reps(sols):
        V = [[pari(f"{Xr[i][j]}+{Xi[i][j]}*I") for j in range(3)] for i in range(3)]
        Vu = [sum(V[i][j]*ub[j] for j in range(3)) for i in range(3)]
        al = Vu[j0]/u[j0]
        # (c)
        assert pari.denominator(pari.real(al)) == 1 and pari.denominator(pari.imag(al)) == 1
        assert all(Vu[i] == al*u[i] for i in range(3)) and pari.norm(al) == n*(n + 4)
        VK = [[int(Xr[i][j]) + int(Xi[i][j])*ii for j in range(3)] for i in range(3)]
        row = [sum((v[i]*VK[i][j] for i in range(3)), pari.Mod(0, Kp)) for j in range(3)]
        w2 = row[jv]/cvj
        assert all(row[j] == w2*conjK(v[j]) for j in range(3))
        Er = np.array([[E[i][j][0] for j in range(3)] for i in range(3)]); Ei = np.array([[E[i][j][1] for j in range(3)] for i in range(3)])
        good = bool((np.all((Xr - Er) % 2 == 0) and np.all((Xi - Ei) % 2 == 0)) or (np.all((-Xi - Er) % 2 == 0) and np.all((Xr - Ei) % 2 == 0)))
        data.append((al, w2, good)); nframes += 1
    # (d)
    kap = set(); defined = True
    for al, w2, _ in data:
        p = phi(w2); a = (int(pari.real(al)) % C, int(pari.imag(al)) % C)
        if p is None or not isunit(p, C) or not isunit(a, C): defined = False; break
        kv = gmulC(a, ginv(p, C), C)
        kap.add(min(gmulC(kv, z, C) for z in [(1, 0), (0, 1), (C - 1, 0), (0, C - 1)]))
    if defined: assert len(kap) == 1, e; kap_ok += reps[e]
    else: other['frames meet c: congruence not tested'] += reps[e]
    # (e)
    if len(data) < 2: continue
    H = subgroup([(r, 0) for r in range(1, C) if gcd(r, C) == 1] + [(0, 1)], C)
    nG = sum(1 for x in range(C) for y in range(C) if gcd(x*x + y*y, C) == 1)
    assert nG % len(H) == 0 and nG // len(H) == h_order(C), (C, nG, len(H))
    units = [pari.Mod(f, Kp) for f in bnf.bnf_get_fu()] + [pari.Mod(bnf.bnf_get_tu()[1], Kp)]
    if any(phi(x) is None for x in units):
        classrule['K_2 order not maximal at c (not tested)'] += len(data) - 1; continue
    assert all(phi(x) in H for x in units), e
    o1 = ginv((1 % C, 1 % C), C)
    assert gmulC((1 % C, 1 % C), (1, 0), C) not in H
    al0, w0, st0 = data[0]
    for al, w2, stj in data[1:]:
        num1 = al*pari.conj(al0); d1 = num1/pari.gcd(num1, pari.norm(al0))
        bp = pari.bnfisprincipal(bnf, pari.idealnumden(bnf, pari.lift(w2/w0))[0], 1)
        if any(int(z) for z in bp[0]): classrule['numerator not principal (not tested)'] += 1; continue
        p2 = phi(pari.Mod(pari.nfbasistoalg(bnf, bp[1]), Kp))
        d1t = (int(pari.real(d1)) % C, int(pari.imag(d1)) % C)
        if p2 is None or not isunit(p2, C) or not isunit(d1t, C):
            classrule['numerator meets c (not tested)'] += 1; continue
        gv = gmulC(d1t, ginv(p2, C), C)
        if stj == st0: assert gv in H, e; classrule['same status, g in H'] += 1
        else: assert gmulC(gv, o1, C) in H, e; classrule['different status, g in (1+i)H'] += 1
print(f"t <= {TMAX}: {len(reps)} glued orbits ({sum(reps.values())} energies), {time.time() - t0:.0f} s")
print("(a) c | q(n), c > 1 (energies):", dict(st), dict(other))
print("(b) unitary commutant = mu_4 for every glued energy")
print(f"(c) {nframes} frame orbits: alpha in Z[i] with |alpha|^2 = n(n + 4), plane part w_2 in K_2")
print(f"(d) glue congruence alpha = kappa phi(w_2) (mod c) for {kap_ok} energies")
print("(e) class rule:", dict(classrule))
print("    #good/#all:", dict(ratios))
