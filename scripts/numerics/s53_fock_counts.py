# Calibration for the plan: invariants of the Hodge sl_2 (no CM) and of J (E_i) on Lambda^k Q^{2n}, by degree,
# and the multiplicities of each spin.  Exact rational rank.
import sys, io, contextlib
sys.path.insert(0, "scripts/numerics")
with contextlib.redirect_stdout(io.StringIO()):
    import codim2_sparse_certs as C
from math import comb
def catalan(m): return comb(2*m, m)//(m + 1)
for n in (1, 2, 3, 4):
    d = 2*n; inv, cm, hw = [], [], {}
    for k in range(d + 1):
        B = C.masks(d, k); N = len(B)
        if N == 0: continue
        Me = C.der_mat(d, k, C.pi_e, C.c_e); Mf = C.der_mat(d, k, C.pi_f, C.c_f); MJ = C.der_mat(d, k, C.pi_J, C.c_J)
        inv.append(N - C.rank_q(Me + Mf)); cm.append(N - C.rank_q(MJ))
        # highest-weight vectors: ker e inside each weight space h = #x - #y
        for w in range(0, n + 1):
            idx = [i for i, m in enumerate(B) if sum(((m >> (2*j)) & 1) - ((m >> (2*j+1)) & 1) for j in range(n)) == w]
            if not idx: continue
            rows = [[Me[t][s] for s in idx] for t in range(N)]
            hw[w] = hw.get(w, 0) + len(idx) - C.rank_q(rows)
    print("n =", n, "| no CM by degree:", inv, "sum", sum(inv), "Catalan", catalan(n + 1),
          "| E_i by degree:", cm, "sum", sum(cm), "C(2n,n)", comb(2*n, n))
    print("     highest-weight vectors by weight (multiplicity of the sl_2 module of dimension w+1):", hw,
          " check:", sum((w + 1)*m for w, m in hw.items()), "=", 2**d)
