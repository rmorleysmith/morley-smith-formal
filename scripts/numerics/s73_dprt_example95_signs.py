"""docs/LATTICE-WALKS.md §2: the sign label in Dummigan–Pacetti–Rama–Tornaría, Example 9.5 (arXiv:2112.03797v1).

Proposition 9.4 there: Saito–Kurokawa lifts into M_{b,b}(K(D)) with D = D_- D_+ come from newforms g with
global root number -(-1)^{omega(d_-)}. Example 9.5 (D_- = 5, D_+ = 77, b = 0, weight 4) lists the spaces
S_4^{new,-}(N) for N in {5, 35, 55, 385} (d_- = 1) and S_4^{new,+}(N) for N in {1, 7, 11, 77} (d_- = 5).

For every weight-4 trivial-character newform of level N | 385 this computes the Atkin–Lehner signs
w_p exactly (PARI's mf package via cypari2) and the root number eps = (-1)^{k/2} prod_p w_p = prod_p w_p.
Labels are LMFDB's (orbits ordered by dimension, then trace form); on 4 Dec 2026 LMFDB's API returned
the same Atkin–Lehner signs, with analytic rank 1 exactly where eps = -1.

Asserts: the root-number rule reproduces the example at N = 7, 11, 77, 35, 385 and not at N = 5, 55,
where S_4^{new,-}(5) is empty (5.4.a.a has eps = +1, also proved in Lean: EisensteinCongruences/FiveFourFricke.lean) and
S_4^{new,-}(55) = {55.4.a.a, 55.4.a.b}.
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)


def newforms(N):
    """[(label, dim, {p: w_p}, eps)] for S_4^new(Gamma0(N)), in LMFDB order."""
    pari(f"mf=mfinit([{N},4],0); L=mfeigenbasis(mf); F=mffields(mf);")
    n = int(pari("#L"))
    ps = [int(p) for p in pari(f"factor({N})[,1]")] if N > 1 else []
    al = {p: pari(f"mfatkineigenvalues(mf,{p})") for p in ps}
    rows = []
    for i in range(n):
        d = max(1, int(pari(f"poldegree(F[{i+1}])")))
        tr = [int(t) for t in pari(
            f"my(c=mfcoefs(L[{i+1}],40)); vector(40,j,my(x=c[j+1]);"
            f" if(type(x)==\"t_POLMOD\", trace(x), {d}*x))")]
        ws = {}
        for p in ps:
            vals = {int(pari(f"round(real({v}))")) for v in al[p][i]}
            assert len(vals) == 1 and vals <= {1, -1}
            ws[p] = vals.pop()
        eps = 1
        for w in ws.values():
            eps *= w
        rows.append((d, tr, ws, eps))
    rows.sort(key=lambda r: (r[0], r[1]))
    return [(f"{N}.4.a.{chr(97 + j)}", d, ws, eps) for j, (d, tr, ws, eps) in enumerate(rows)]


DPRT = {  # Example 9.5 as printed
    5: (-1, {"5.4.a.a"}), 35: (-1, {"35.4.a.a"}), 55: (-1, set()),
    385: (-1, {"385.4.a.b", "385.4.a.e", "385.4.a.h", "385.4.a.i", "385.4.a.j", "385.4.a.l"}),
    1: (+1, set()), 7: (+1, {"7.4.a.a"}), 11: (+1, {"11.4.a.a"}),
    77: (+1, {"77.4.a.a", "77.4.a.d", "77.4.a.e"}),
}
agree, disagree = [], []
for N, (sign, listed) in DPRT.items():
    forms = newforms(N) if N > 1 else []
    for lab, d, ws, eps in forms:
        print(f"{lab:10s} dim {d}  AL {ws}  eps {eps:+d}")
    predicted = {lab for lab, d, ws, eps in forms if eps == sign}
    (agree if predicted == listed else disagree).append(N)
    if predicted != listed:
        print(f"  N = {N}: root-number rule gives {sorted(predicted)}, Example 9.5 lists {sorted(listed)}")
assert sorted(agree) == [1, 7, 11, 35, 77, 385] and sorted(disagree) == [5, 55]
assert [eps for lab, d, ws, eps in newforms(5)] == [1]
assert {lab for lab, d, ws, eps in newforms(55) if eps == -1} == {"55.4.a.a", "55.4.a.b"}
print("root-number rule matches Example 9.5 at N =", sorted(agree), "and not at N =", sorted(disagree))
