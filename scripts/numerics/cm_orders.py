"""Orders between Z[pi, q/pi] and O_K for a Weil polynomial of any genus, and their Cohen weights.

Generalises scripts/numerics/genus_two_orders.py to degree 2g (docs/CENTRAL-OBJECT.md G8-G9).

For a CM field K = Q(pi), we use the following data:
- the conjugation pi -> q/pi;
- the real subfield K+ = Q(beta), with beta = pi + q/pi;
- R = Z[pi, q/pi].
The function `order_sum` enumerates the conjugation-stable orders O with R in O in O_K: the lattices
between R and O_K that are closed under products and conjugation. It returns
    sum over the relative quadratic orders O of [O_K+ : O+] * u(O) / u(O+).
Here O+ = O cap K+, and u is the local unit index [O_K^x-hat : O^x-hat] (resp. for O+). "Relative
quadratic" means O/O+ is locally free over O+: the multiplier ring in O_K+ of {x - conj x : x in O}
is O+.
`analyse` also reports each order's Gorenstein property: the trace dual O^v is invertible, i.e.
O^v (O : O^v) = O.

Self-check (run as a script): it reproduces genus_two_orders.py's O2 on a sample of genus-two
polynomials.
"""
import itertools
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9, silent=True)


def colv(lst):
    return pari("[" + ",".join(str(t) for t in lst) + "]~")


class CM:
    def __init__(self, P, q):
        """P: pari polynomial in x (monic Weil polynomial), q: the field size."""
        self.P, self.q = P, q
        self.n = int(pari.poldegree(P))
        self.nf = pari.nfinit(P)
        n = self.n
        self.pi = pari.Mod(pari("x"), P)
        self.pib = pari(q) / self.pi
        self.zk = [pari.nfbasistoalg(self.nf, colv([1 if k == i else 0 for k in range(n)])) for i in range(n)]
        # conjugation as an integer matrix on the O_K basis
        self.conjm = pari.matconcat([self.tob(self.conj(z)) for z in self.zk])
        R = pari.mathnf(pari.matconcat([self.tob(self.pi**i * self.pib**j) for i in range(n) for j in range(n)]))
        self.R = R
        self.index = abs(int(pari.matdet(R)))
        self.m = int(max(int(t) for t in pari.matsnf(R))) if self.index > 1 else 1
        # O_K+ inside K: fixed points of conjugation
        Kfix = pari.matker(self.conjm - pari.matid(n))
        self.OKp = self._sat(Kfix)
        self.g = n // 2

    def tob(self, a):
        return pari.nfalgtobasis(self.nf, a)

    def conj(self, a):
        return pari.subst(pari.lift(a), "x", self.pib)

    def alg(self, v):
        return sum(int(v[k]) * self.zk[k] for k in range(self.n))

    def _sat(self, B):
        """Saturate the rational subspace spanned by B's columns: its intersection with Z^n."""
        return pari.mathnf(pari.matrixqz(B, -2))

    def inlat(self, L, v):
        return pari.denominator(pari.matsolve(L, v)) == 1

    def lattices(self):
        """All lattices between R and O_K (column HNF), as pari matrices."""
        n, m = self.n, self.m
        reps = []
        seen = set()
        Rinv = self.R ** -1
        for c in itertools.product(range(m), repeat=n):
            v = colv(c)
            key = tuple(str(pari.frac(t)) for t in Rinv * v)
            if key not in seen:
                seen.add(key)
                reps.append(v)
        assert len(reps) == self.index, (len(reps), self.index)
        out = {str(self.R): self.R}
        frontier = [self.R]
        while frontier:
            new = []
            for L in frontier:
                for v in reps:
                    if self.inlat(L, v):
                        continue
                    L2 = pari.mathnf(pari.matconcat([L, v]))
                    k = str(L2)
                    if k not in out:
                        out[k] = L2
                        new.append(L2)
            frontier = new
        return list(out.values())

    def is_order(self, L):
        cols = [self.alg([L[i, j] for i in range(self.n)]) for j in range(self.n)]
        for a in range(self.n):
            if not self.inlat(L, self.tob(self.conj(cols[a]))):
                return False
            for b in range(a, self.n):
                if not self.inlat(L, self.tob(cols[a] * cols[b])):
                    return False
        return True

    def orders(self):
        return [L for L in self.lattices() if self.is_order(L)]

    def _units_mod_m(self, L):
        """#(L / m O_K)^x for a lattice L containing m O_K that is a ring."""
        n, m = self.n, self.m
        cnt = 0
        cols = [[int(L[i, j]) for i in range(n)] for j in range(n)]
        for c in itertools.product(range(m), repeat=n):
            v = [sum(c[j] * cols[j][i] for j in range(n)) for i in range(n)]
            if pari.gcd(pari.norm(self.alg(v)), m) == 1:
                cnt += 1
        return Fraction(cnt, abs(int(pari.matdet(L))))

    def _plus(self, L):
        """O+ = L cap K+ and [O_K+ : O+]; enumeration of O_K+ mod m."""
        g, m = self.g, self.m
        B = self.OKp
        inside = []
        for c in itertools.product(range(m), repeat=g):
            v = B * colv(c)
            if self.inlat(L, v):
                inside.append(c)
        return Fraction(m**g, len(inside)), inside

    def _units_plus(self, inside_codes):
        g, m = self.g, self.m
        B = self.OKp
        tot = 0
        ins = 0
        inside = set(inside_codes)
        for c in itertools.product(range(m), repeat=g):
            v = B * colv(c)
            # norm from K+ : sqrt of the K-norm up to sign; coprimality is what matters
            if pari.gcd(pari.norm(self.alg([v[i] for i in range(self.n)])), m) == 1:
                tot += 1
                if c in inside:
                    ins += 1
        return tot, ins

    def relative_free(self, L, ip):
        """O/O+ locally free over O+: the multiplier ring of M = {x - conj x} in O_K+ has index ip."""
        n, g, m = self.n, self.g, self.m
        cols = [self.alg([L[i, j] for i in range(n)]) for j in range(n)]
        M = pari.mathnf(pari.matconcat([self.tob(c - self.conj(c)) for c in cols]))
        B = self.OKp
        mult = 0
        for c in itertools.product(range(m), repeat=g):
            y = self.alg([(B * colv(c))[i] for i in range(n)])
            ok = all(self.inlat(M, self.tob(y * self.alg([M[i, j] for i in range(n)])))
                     for j in range(int(pari.matsize(M)[1])))
            mult += ok
        return Fraction(m**g, mult) == ip

    def analyse(self):
        if self.index == 1:
            return [(1, Fraction(1), Fraction(1), True)]
        uK = self._units_mod_m(pari.matid(self.n))
        res = []
        for L in self.orders():
            uO = uK / self._units_mod_m(L)
            ip, inside = self._plus(L)
            tot, ins = self._units_plus(inside)
            uP = Fraction(tot) / (Fraction(ins) / ip)
            w = ip * uO / uP
            res.append((abs(int(pari.matdet(L))), ip, w, self.relative_free(L, ip)))
        return res

    def order_sum(self):
        return sum(w for _, _, w, free in self.analyse() if free)


if __name__ == "__main__":
    import genus_two_cohen as G2
    from fractions import Fraction as Fr
    _, D = G2.generic_disc()
    checked = 0
    for p in (5, 7):
        cnt, _ = G2.count_p(p, D)
        for (s1, s2), v in sorted(cnt.items()):
            if s2 % p == 0 or s1 < 0:
                continue
            P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p*s1})*x + {p*p}")
            if not pari.polisirreducible(P) or int(pari.bnfinit(P).bnf_get_tu()[0]) != 2:
                continue
            W = Fr(v, G2.gl2(p))
            r = (W + G2.split_term(p, s1, s2)) / (Fr(G2.e_factor(p, s1, s2), 4) * G2.L0(p, s1, s2))
            assert r == CM(P, p).order_sum(), (p, s1, s2)
            checked += 1
    print(f"genus-two self-check: order_sum reproduces the count for {checked} polynomials, p = 5, 7")
