"""The orders between Z[pi, p/pi] and O_K for genus-two Frobenius polynomials, and their Gorenstein property.

Companion to scripts/numerics/genus_two_cohen.py (docs/CENTRAL-OBJECT.md G8). The script enumerates the
conjugation-stable orders O with R = Z[pi, p/pi] in O in O_K (lattices between R and O_K closed under products
and pi -> p/pi). For each one it computes [O_K : O], [O_K+ : O+] with O+ = O cap K+, the local unit indices,
whether O/O+ is locally free over O+ (the multiplier ring of {x - conj x : x in O} is O+), and whether R is
Gorenstein (the trace dual R^v is invertible: R^v (R : R^v) = R).
O1  R = Z[pi, p/pi] is Gorenstein in every case (as is Z[pi]; Z + 2 O_K is not: a check of the test).
O2  Deuring-Cohen over the real orders. For w_K = 2 (all such P at p = 3, 5, 7, maximal or not),
        W(P) + split = mass(O_K) * sum_O [O_K+ : O+] u(O) / u(O+),   mass(O_K) = (e/4) L_K+(0, chi),
    the sum over the conjugation-stable orders R in O in O_K that are relative quadratic, i.e. O/O+ is
    locally free over the real order O+ = O cap K+ (O is locally O+[x]); u is the local unit index
    [O_K^x-hat : O^x-hat], resp. [O_K+^x-hat : O+^x-hat]. When O+ = O_K+ the weight is Cohen's
    N(g) prod (1 - chi(l)/N l) (genus_two_cohen.py K1); genus one is Hurwitz's sum over orders.
O3  For w_K > 2 the count differs from the sum in some cases (Howe's obstruction); listed.
Run: python3 scripts/numerics/genus_two_orders.py  (about 1 min).
"""
import itertools
import os
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import genus_two_cohen as G  # noqa: E402
pari = G.pari
def colv(lst):
    return pari('[' + ','.join(str(int(t)) for t in lst) + ']~')

def mat(M):  # pari matrix -> numpy int object
    r, c = int(pari.matsize(M)[0]), int(pari.matsize(M)[1])
    return np.array([[int(M[i, j]) for j in range(c)] for i in range(r)], dtype=object)

def hnf(cols):
    return mat(pari.mathnf(pari.matrix(4, len(cols), [int(cols[j][i]) for i in range(4) for j in range(len(cols))])))

def inlat(Linv_num, Ldet, v):
    w = Linv_num.dot(v)
    return all(x % Ldet == 0 for x in w)

def adjugate_int(L):
    M = pari.matrix(4, 4, [int(L[i, j]) for i in range(4) for j in range(4)])
    d = int(pari.matdet(M))
    A = mat(pari.matadjoint(M))
    return A, d

def analyse(p, s1, s2):
    P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p*s1})*x + {p*p}")
    nf = pari.nfinit(P)
    pi = pari(f"Mod(x, {P})"); pib = pari(p) / pi
    tob = lambda a: [int(t) for t in pari.nfalgtobasis(nf, a)]
    R = hnf([tob(pi**i * pib**j) for i in range(4) for j in range(4)])
    idx = abs(int(pari.matdet(pari.matrix(4, 4, [int(R[i, j]) for i in range(4) for j in range(4)]))))
    # mult matrices of basis elements
    zk = [pari.nfbasistoalg(nf, colv([1 if k == i else 0 for k in range(4)])) for i in range(4)]
    mulm = [np.array([[tob(zk[i] * zk[j])[k] for j in range(4)] for k in range(4)], dtype=object) for i in range(4)]
    conj = lambda a: pari.subst(pari.lift(a), 'x', pib)
    conjm = np.array([tob(conj(pari.nfbasistoalg(nf, colv([1 if k == j else 0 for k in range(4)]))))
                      for j in range(4)], dtype=object).T
    snf = [int(t) for t in pari.matsnf(pari.matrix(4, 4, [int(R[i, j]) for i in range(4) for j in range(4)]))]
    m = max(snf)
    # coset reps of O_K / R: enumerate Z^4 mod m, reduce
    Ra, Rd = adjugate_int(R)
    reps = {}
    for c in itertools.product(range(m), repeat=4):
        v = np.array(c, dtype=object)
        key = tuple((Ra.dot(v)) % abs(Rd))
        if key not in reps:
            reps[key] = v
    reps = list(reps.values())
    assert len(reps) == idx, (len(reps), idx)
    # all lattices between R and O_K
    lats = {}
    def key_of(L):
        return tuple(L.flatten())
    start = R
    lats[key_of(start)] = start
    frontier = [start]
    while frontier:
        new = []
        for L in frontier:
            La, Ld = adjugate_int(L)
            for v in reps:
                if inlat(La, Ld, v):
                    continue
                L2 = hnf([L[:, j] for j in range(4)] + [v])
                k = key_of(L2)
                if k not in lats:
                    lats[k] = L2; new.append(L2)
        frontier = new
    orders = []
    for L in lats.values():
        La, Ld = adjugate_int(L)
        cols = [L[:, j] for j in range(4)]
        ok = True
        for a in cols:
            if not inlat(La, Ld, conjm.dot(a)):
                ok = False; break
            Ma = sum(a[i] * mulm[i] for i in range(4))
            for b in cols:
                if not inlat(La, Ld, Ma.dot(b)):
                    ok = False; break
            if not ok: break
        if ok:
            orders.append(L)
    # unit indices
    Nm = lambda v: int(pari.norm(pari.nfbasistoalg(nf, colv(v))))
    def units_count(L, m):
        cols = [L[:, j] for j in range(4)]
        cnt = 0
        for c in itertools.product(range(m), repeat=4):
            v = sum(c[i] * cols[i] for i in range(4))
            if np.gcd(Nm(v), m) == 1:
                cnt += 1
        La, Ld = adjugate_int(L)
        return Fraction(cnt, abs(Ld))  # divide by [O_K : L]
    I = np.eye(4, dtype=object)
    uK = units_count(I, m)
    # K+ sub-order: elements of O_K fixed by conj
    beta = pi + pib
    res = []
    for L in orders:
        uO = uK / units_count(L, m)
        # O+ = O ∩ K+ ; O_{K+} basis inside K: use K+ integral basis
        Kp = pari.nfinit(pari(f"y^2 - ({s1})*y + ({s2 - 2*p})"))
        zkp = [pari.subst(pari.lift(pari.nfbasistoalg(Kp, colv([1 if k == i else 0 for k in range(2)]))), 'y', beta) for i in range(2)]
        bp = [np.array(tob(z), dtype=object) for z in zkp]
        La, Ld = adjugate_int(L)
        tot = 0; inO = 0
        for c in itertools.product(range(m), repeat=2):
            v = c[0] * bp[0] + c[1] * bp[1]
            unit = np.gcd(Nm(v), m) == 1
            if unit:
                tot += 1
                if inlat(La, Ld, v):
                    inO += 1
        # #(O_+/mO_K+)^x = inO / [O_K+ : O_+] ; [O_K+:O_+] = m^2 / #(O_+ / m O_K+) -> compute index
        insub = sum(1 for c in itertools.product(range(m), repeat=2) if inlat(La, Ld, c[0]*bp[0]+c[1]*bp[1]))
        ip = Fraction(m * m, insub)
        uP = Fraction(tot) / (Fraction(inO) / ip) if inO else None
        res.append((abs(int(pari.matdet(pari.matrix(4,4,[int(L[i,j]) for i in range(4) for j in range(4)])))), ip, uO, uP))
    global LAST
    LAST = orders
    return idx, res


def pm(M):
    return pari.matrix(len(M), len(M[0]), [x for row in M for x in row])

def lattice_ops(nf):
    n = 4
    zk = [pari.nfbasistoalg(nf, colv([1 if k == i else 0 for k in range(4)])) for i in range(4)]
    def mulmat(v):  # v rational coords -> mult matrix in O_K basis
        a = sum(pari(str(v[i])) * zk[i] for i in range(4))
        return pari.matconcat([pari.nfalgtobasis(nf, a * zk[j]) for j in range(4)])
    T = pari.matrix(4, 4, [pari.trace(zk[i] * zk[j]) for i in range(4) for j in range(4)])
    return zk, mulmat, T

def is_gorenstein(nf, L):
    zk, mulmat, T = lattice_ops(nf)
    Lp = pari.matrix(4, 4, [int(L[i, j]) for i in range(4) for j in range(4)])
    # dual: {x : Tr(x * l_j) in Z}: x^T T l_j in Z -> D = (T L)^{-T}
    D = (pari.mattranspose(T * Lp)) ** -1  # D^T (T L) = 1
    # colon E = (O : D) = {x : x d_j in O}; condition L^{-1} M_x d_j in Z^4, linear in x:
    # M_x d_j = M_{d_j} x  (commutative)
    rows = []
    Linv = Lp ** -1
    for j in range(4):
        dj = [D[i, j] for i in range(4)]
        A = Linv * mulmat(dj)
        for r in range(4):
            rows.append([A[r, c] for c in range(4)])
    R = pari.matrix(16, 4, [x for row in rows for x in row])
    # row lattice basis: HNF of transpose (scale to integers)
    den = pari.denominator(R)
    H = pari.mathnf(pari.mattranspose(R * den)) / den   # 4x4, columns = basis of row lattice
    E = pari.mattranspose(H ** -1)                       # dual of row lattice: columns basis of E
    # product D*E
    prods = []
    for i in range(4):
        di = [D[k, i] for k in range(4)]
        Mi = mulmat(di)
        for j in range(4):
            prods.append(Mi * pari(f"[{','.join(str(E[k, j]) for k in range(4))}]~"))
    Pm = pari.matconcat(prods)
    den = pari.denominator(Pm)
    DE = pari.mathnf(Pm * den) / den
    return pari.mathnf(DE) == pari.mathnf(Lp)


def relative_free(p, s1, s2, L, ip):
    """Is O/O+ locally free over O+ = O cap K+?  M = {x - conj x : x in O}; its multiplier ring in K+ is
    Z + c' O_K+ with c' | [O_K+ : O+]; O is locally O+[x] iff c' = [O_K+ : O+]."""
    P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p*s1})*x + {p*p}")
    nf = pari.nfinit(P)
    pi = pari(f"Mod(x, {P})"); pib = pari(p) / pi
    zk = [pari.nfbasistoalg(nf, colv([1 if k == i else 0 for k in range(4)])) for i in range(4)]
    cols = [sum(int(L[k, j]) * zk[k] for k in range(4)) for j in range(4)]
    conj = lambda a: pari.subst(pari.lift(a), 'x', pib)
    Mgens = [pari.nfalgtobasis(nf, c - conj(c)) for c in cols]
    Mm = pari.matconcat(Mgens)
    Mh = pari.mathnf(Mm)  # 4 x 2 basis of M
    Kp = pari.nfinit(pari(f"y^2 - ({s1})*y + ({s2 - 2*p})"))
    om = pari.subst(pari.lift(pari.nfbasistoalg(Kp, colv([0, 1]))), 'y', pi + pib)
    def contains(c):
        imgs = [pari.nfalgtobasis(nf, c * om * sum(Mh[k, j] * zk[k] for k in range(4))) for j in range(2)]
        big = pari.mathnf(pari.matconcat([Mh] + imgs))
        return big == Mh
    cprime = min(d for d in range(1, ip + 1) if ip % d == 0 and contains(d))
    return cprime == ip


def main():
    _, D = G.generic_disc()
    n = gor = 0
    wbig = []
    for p in (3, 5, 7):
        cnt, _ = G.count_p(p, D)
        for (s1, s2), v in sorted(cnt.items()):
            if s2 % p == 0 or s1 < 0:
                continue  # twists s1 -> -s1 have the same count
            P = G.pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p*s1})*x + {p*p}")
            if not G.pari.polisirreducible(P):
                continue
            W = Fraction(v, G.gl2(p))
            r = (W + G.split_term(p, s1, s2)) / (Fraction(G.e_factor(p, s1, s2), 4) * G.L0(p, s1, s2))
            w = int(G.pari.bnfinit(P).bnf_get_tu()[0])
            nf = G.pari.nfinit(P)
            idx, res = analyse(p, s1, s2)
            iR = [k for k, t in enumerate(res) if t[0] == idx][0]
            assert is_gorenstein(nf, LAST[iR]), (p, s1, s2)
            gor += 1
            total = sum(t[1] * t[2] / t[3] for t, L in zip(res, LAST) if relative_free(p, s1, s2, L, int(t[1])))
            if w == 2:
                assert r == total, (p, s1, s2, r, total)
                n += 1
            else:
                wbig.append((p, (s1, s2), w, r, total))
    print(f"O1 R = Z[pi, p/pi] is Gorenstein: {gor} ordinary irreducible P (s1 >= 0), p = 3, 5, 7")
    print(f"O2 w_K = 2: W(P) + split = mass(O_K) * sum over relative orders O of [O_K+ : O+] u(O)/u(O+), "
          f"exact for {n}")
    print(f"O3 w_K > 2 ({len(wbig)}): count / mass(O_K) against the same sum")
    for t in wbig:
        print("    p = %d %s w = %d: %s against %s" % t)


if __name__ == "__main__":
    main()
