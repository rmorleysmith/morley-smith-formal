"""S52 step 4: sparse certificates for `tau-track/TauTrack/HodgeOnPowers/CodimTwoFour.lean` (codimension 2 on E^4), asserted.

The model is S51's (`TauTrack/HodgeOnPowers/CodimTwo.lean`, `codim2_lean_certs.py`): a basis k-vector of Lambda^k(Q^8) is a
bitmask with k bits; the Hodge classes are the kernel of the derivations e, f (no CM) or J (E_i).  For n = 4 the dense
70 x 70 certificates of S51 exhausted the kernel's memory.  Here the same certificates are written as sparse rows
(lists of (column, value)), the masks as literal lists, and each divisor class with its support, so that Lean
evaluates only the non-zero terms.

A certificate search: Lean checks every identity.  Asserted here: M B = 0, C B = d 1, d 1 - B C = X M in integers;
the dimensions 10, 16 (degree 2) and 20, 36 (degree 4); and the count of Hodge classes by multidegree
(calibration: 6 + 12 + 2 = 20 without CM, 6 + 24 + 6 = 36 for E_i).

Usage: python codim2_sparse_certs.py [--lean OUT].  Standard library only.  Exits 0 on success.
"""
import sys
from fractions import Fraction
from math import comb, lcm

def popc(m): return bin(m).count("1")
def masks(d, k): return [m for m in range(2 ** d) if popc(m) == k]

def der_entry(d, pi, c, T, S):
    acc = 0
    for s in range(d):
        if not (S >> s) & 1: continue
        Sp = S - 2 ** s; t = pi(s)
        if (Sp >> t) & 1: continue
        if T == Sp + 2 ** t:
            lo, hi = min(s, t), max(s, t)
            between = (2 ** hi - 2 ** (lo + 1)) if hi > lo else 0
            acc += c(s) * (-1) ** popc(Sp & between)
    return acc

def der_mat(d, k, pi, c):
    B = masks(d, k)
    return [[der_entry(d, pi, c, T, S) for S in B] for T in B]

def wsign(d, S, T): return (-1) ** sum(popc(T & (2 ** s - 1)) for s in range(d) if (S >> s) & 1)

def wedge(d, a, b, u, v):
    A, Bm, R = masks(d, a), masks(d, b), masks(d, a + b)
    idx = {m: i for i, m in enumerate(R)}
    out = [0] * len(R)
    for i, Si in enumerate(A):
        if u[i] == 0: continue
        for j, Tj in enumerate(Bm):
            if v[j] and Si & Tj == 0:
                out[idx[Si | Tj]] += wsign(d, Si, Tj) * u[i] * v[j]
    return out

def basis_vec2(d, a, b):
    return [(1 if a < b else -1) if m == 2 ** a + 2 ** b else 0 for m in masks(d, 2)]
def vadd(u, v): return [x + y for x, y in zip(u, v)]

pi_e = lambda s: s - 1 if s % 2 == 1 else s
c_e = lambda s: 1 if s % 2 == 1 else 0
pi_f = lambda s: s + 1 if s % 2 == 0 else s
c_f = lambda s: 1 if s % 2 == 0 else 0
pi_J = lambda s: s + 1 if s % 2 == 0 else s - 1
c_J = lambda s: 1 if s % 2 == 0 else -1

def divisors(n, cm):
    d = 2 * n; out = []
    for j in range(n):
        for k in range(j, n):
            out.append(basis_vec2(d, 2*j, 2*j + 1) if j == k else
                       vadd(basis_vec2(d, 2*j, 2*k + 1), basis_vec2(d, 2*k, 2*j + 1)))
    if cm:
        for j in range(n):
            for k in range(j + 1, n):
                out.append(vadd(basis_vec2(d, 2*j, 2*k), basis_vec2(d, 2*j + 1, 2*k + 1)))
    return out

def mat_mul(A, B):
    Bs = [[(j, x) for j, x in enumerate(r) if x] for r in B]
    out = []
    for r in A:
        acc = [0] * len(B[0])
        for t, x in enumerate(r):
            if x:
                for j, y in Bs[t]: acc[j] += x * y
        out.append(acc)
    return out

def rref(rows):
    M = [[Fraction(x) for x in r] for r in rows]; piv = []; rk = 0
    for col in range(len(M[0]) if M else 0):
        p = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        pv = M[rk][col]; M[rk] = [a / pv for a in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                q = M[i][col]; M[i] = [a - q * b for a, b in zip(M[i], M[rk])]
        piv.append(col); rk += 1
    return M, piv

def rank_q(rows): return len(rref(rows)[1]) if rows else 0

def certificate(Mrows, vecs, r_expected):
    N = len(vecs[0]); m = len(Mrows)
    sel, chosen = [], []
    for i, v in enumerate(vecs):
        if rank_q(chosen + [v]) > len(chosen): chosen.append(v); sel.append(i)
    r = len(sel)
    assert r == r_expected, (r, r_expected)
    assert N - rank_q(Mrows) == r
    B = [[chosen[j][a] for j in range(r)] for a in range(N)]
    P, rows = [], []
    for a in range(N):
        if rank_q(rows + [B[a]]) > len(rows): rows.append(B[a]); P.append(a)
    # C: left inverse of B supported on the rows P
    aug = [[Fraction(x) for x in B[a]] + [Fraction(int(i == t)) for t in range(r)] for i, a in enumerate(P)]
    R, _ = rref(aug)
    Binv = [row[r:] for row in R]
    Cq = [[Binv[i][P.index(a)] if a in P else Fraction(0) for a in range(N)] for i in range(r)]
    Y = [[Fraction(int(a == b)) - sum(B[a][t] * Cq[t][b] for t in range(r)) for b in range(N)] for a in range(N)]
    # X with X M = Y: reduce M^T augmented with Y^T once
    aug = [[Fraction(Mrows[i][c]) for i in range(m)] + [Y[a][c] for a in range(N)] for c in range(N)]
    R, piv = rref([row for row in aug])
    piv = [p for p in piv if p < m]
    for i in range(len(piv), N): assert all(x == 0 for x in R[i][m:])
    Xq = [[Fraction(0)] * m for _ in range(N)]
    for i, col in enumerate(piv):
        for a in range(N): Xq[a][col] = R[i][m + a]
    L = 1
    for row in Cq + Xq:
        for q in row: L = lcm(L, q.denominator)
    C = [[int(q * L) for q in row] for row in Cq]; X = [[int(q * L) for q in row] for row in Xq]; d = L
    MB = mat_mul(Mrows, B)
    assert all(x == 0 for row in MB for x in row)
    CB = mat_mul(C, B)
    assert all(CB[i][j] == (d if i == j else 0) for i in range(r) for j in range(r))
    BC = mat_mul(B, C); XM = mat_mul(X, Mrows)
    assert all(int(a == b) * d - BC[a][b] == XM[a][b] for a in range(N) for b in range(N))
    return sel, B, C, X, d

def sparse(A):
    return "[" + ",\n    ".join("[" + ", ".join("(%d, %d)" % (j, x) for j, x in enumerate(r) if x) + "]" for r in A) + "]"

def lean_rows(name, A, doc):
    return "/-- %s (generated by `scripts/numerics/codim2_sparse_certs.py`). -/\ndef %s : List (List (ℕ × ℤ)) :=\n  %s\n" % (doc, name, sparse(A))

def main():
    n, d8 = 4, 8
    L2, L4 = masks(8, 2), masks(8, 4)
    out = ["import TauTrack.HodgeOnPowers.CodimTwo\n",
           "/-!\n# Sparse certificates for codimension 2 on `E⁴` (generated)\n\nGenerated by `scripts/numerics/codim2_sparse_certs.py`; "
           "used by `TauTrack/HodgeOnPowers/CodimTwoFour.lean`. Do not edit by hand.\n-/\n",
           "namespace TauTrack.HodgeOnPowers.CodimTwoFour\n",
           "/-- The 2-subsets of `{0, …, 7}` as bitmasks, in increasing order. -/\ndef L2 : List ℕ := %s\n" % L2,
           "/-- The 4-subsets of `{0, …, 7}` as bitmasks, in increasing order. -/\ndef L4 : List ℕ := %s\n" % L4]
    for k in (2, 4):
        for nm, pi, c in (("e", pi_e, c_e), ("f", pi_f, c_f), ("J", pi_J, c_J)):
            out.append(lean_rows("M%s%d" % (nm, k), der_mat(8, k, pi, c), "The derivation `%s` on `Λ^%d ℚ⁸`, by rows" % (nm, k)))
    for cm in (False, True):
        divs = divisors(4, cm); D = len(divs)
        tag0 = "CM" if cm else "No"
        out.append("/-- The support of each divisor class (indices into `L2`). -/\ndef supp%s : Fin %d → Finset (Fin 28) :=\n  ![%s]\n"
                   % (tag0, D, ", ".join("{" + ", ".join(str(i) for i, x in enumerate(v) if x) + "}" for v in divs)))
        prods = [wedge(8, 2, 2, divs[i], divs[j]) for i in range(D) for j in range(D)]
        for k, vecs, r_exp in ((2, divs, 16 if cm else 10), (4, prods, 36 if cm else 20)):
            Mrows = der_mat(8, k, pi_J, c_J) if cm else der_mat(8, k, pi_e, c_e) + der_mat(8, k, pi_f, c_f)
            sel, B, C, X, dd = certificate(Mrows, vecs, r_exp)
            N = len(vecs[0]); tag = "%s%d" % (tag0, k)
            nnz = lambda A: sum(1 for r in A for x in r if x)
            print("%s degree %d: %d vectors, rank %d; d = %d; non-zeros B %d, C %d, X %d; max |entry| %d"
                  % ("E_i" if cm else "no CM", k, len(vecs), r_exp, dd, nnz(B), nnz(C), nnz(X),
                     max(abs(x) for r in C + X for x in r)), flush=True)
            if k == 4:
                out.append("/-- The selected products. -/\ndef sel%s : Fin %d → Fin %d × Fin %d :=\n  ![%s]\n"
                           % (tag, len(sel), D, D, ", ".join("(%d, %d)" % (i // D, i % D) for i in sel)))
            else:
                out.append("/-- The selected divisors. -/\ndef sel%s : Fin %d → Fin %d :=\n  ![%s]\n"
                           % (tag, len(sel), D, ", ".join(map(str, sel))))
            out.append("/-- The scale. -/\ndef d%s : ℤ := %d\n" % (tag, dd))
            out.append(lean_rows("B" + tag, B, "The selected vectors as columns"))
            out.append(lean_rows("C" + tag, C, "A left inverse of `B`, times `d`"))
            if cm:
                out.append(lean_rows("X" + tag, X, "`X` with `d − B·C = X·M`"))
            else:
                out.append(lean_rows("X" + tag + "e", [r[:N] for r in X], "`X_e` with `d − B·C = X_e·M_e + X_f·M_f`"))
                out.append(lean_rows("X" + tag + "f", [r[N:] for r in X], "`X_f`"))
    out.append("end TauTrack.HodgeOnPowers.CodimTwoFour\n")

    # Calibration: the Hodge classes by multidegree (how many of x_j, y_j lie in the mask, for each j).
    def mdeg(m): return tuple(((m >> (2*j)) & 1) + ((m >> (2*j + 1)) & 1) for j in range(4))
    for cm, expect in ((False, {(2, 2, 0, 0): 1, (2, 1, 1, 0): 1, (1, 1, 1, 1): 2}), (True, {(2, 2, 0, 0): 1, (2, 1, 1, 0): 2, (1, 1, 1, 1): 6})):
        Ms = [der_mat(8, 4, pi_J, c_J)] if cm else [der_mat(8, 4, pi_e, c_e), der_mat(8, 4, pi_f, c_f)]
        total = 0
        for md in sorted(set(mdeg(m) for m in L4)):
            idx = [i for i, m in enumerate(L4) if mdeg(m) == md]
            for M in Ms:   # the derivations preserve the multidegree
                assert all(M[t][s] == 0 for s in idx for t in range(70) if t not in idx)
            rows = [[M[t][s] for s in idx] for M in Ms for t in idx]
            dim = len(idx) - rank_q(rows)
            assert dim == expect[tuple(sorted(md, reverse=True))], (md, dim)
            total += dim
        assert total == (36 if cm else 20)
    print("multidegree blocks: 6*1 + 12*1 + 2 = 20 (no CM), 6*1 + 12*2 + 6 = 36 (E_i)")
    if "--lean" in sys.argv:
        path = sys.argv[sys.argv.index("--lean") + 1]
        open(path, "w").write("\n".join(out))
        print("wrote", path)
    print("all assertions passed")


if __name__ == "__main__":
    main()
