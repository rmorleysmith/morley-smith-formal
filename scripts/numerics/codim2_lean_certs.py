"""S51 stage 10(b): certificates for `tau-track/TauTrack/HodgeOnPowers/CodimTwo.lean`, asserted.

The Lean file models H^k(E^n, Q) = Lambda^k(Q^{2n}) in coordinates: a basis k-vector e_S is a bitmask S (bit 2j for
x_j, bit 2j + 1 for y_j), and the coordinates are indexed by the masks with k bits, in increasing order. This
script mirrors the Lean definitions `popc`, `masks`, `derEntry`, `wsign`, `wedge`, `basisVec2` exactly, and for each
case (n = 2, 3, 4; no CM with the derivations e, f; E_i with J; degree 2 and 4) it finds
  * `sel`: r of the given vectors (divisor classes in degree 2, their products in degree 4) that are independent,
  * integers d != 0, C (r x N) and X (N x m) with  C B = d 1  and  d 1 - B C = X M,
where B (N x r) has the selected vectors as columns and M (m x N) stacks the derivation matrices. Then over Q,
ker M = range B = span of all the given vectors, of dimension r (Lean: `eq_span_of_cert`). It asserts the
identities in integers, and the dimensions r against stage 10(a): n(n + 1)/2 and n^2 in degree 2,
n^2(n^2 - 1)/12 and C(n, 2)^2 in degree 4.

Usage: python codim2_lean_certs.py [--lean OUT]   (with --lean, writes the certificate definitions and the theorems
of `HodgeOnPowers/CodimTwo.lean`, everything after its hand-written part, to OUT).
Standard library only. Exits 0 on success.
"""

import sys
from fractions import Fraction
from math import comb, lcm


def popc(m):
    return bin(m).count("1")


def masks(d, k):
    return [m for m in range(2 ** d) if popc(m) == k]


def der_entry(d, pi, c, T, S):
    acc = 0
    for s in range(d):
        if not (S >> s) & 1:
            continue
        Sp = S - 2 ** s
        t = pi(s)
        if (Sp >> t) & 1:
            continue
        if T == Sp + 2 ** t:
            lo, hi = min(s, t), max(s, t)
            between = (2 ** hi - 2 ** (lo + 1)) if hi > lo else 0
            acc += c(s) * (-1) ** popc(Sp & between)
    return acc


def der_mat(d, k, pi, c):
    B = masks(d, k)
    return [[der_entry(d, pi, c, T, S) for S in B] for T in B]


def wsign(d, S, T):
    return (-1) ** sum(popc(T & (2 ** s - 1)) for s in range(d) if (S >> s) & 1)


def wedge(d, a, b, u, v):
    A, Bm, R = masks(d, a), masks(d, b), masks(d, a + b)
    out = []
    for r in R:
        tot = 0
        for i, Si in enumerate(A):
            for j, Tj in enumerate(Bm):
                if Si & Tj == 0 and Si | Tj == r:
                    tot += wsign(d, Si, Tj) * u[i] * v[j]
        out.append(tot)
    return out


def basis_vec2(d, a, b):
    m2 = masks(d, 2)
    return [(1 if a < b else -1) if m == 2 ** a + 2 ** b else 0 for m in m2]


def vadd(u, v):
    return [x + y for x, y in zip(u, v)]


# the operators, as in Lean: e : y_j -> x_j, f : x_j -> y_j, J : x_j -> y_j, y_j -> -x_j
pi_e = lambda s: s - 1 if s % 2 == 1 else s
c_e = lambda s: 1 if s % 2 == 1 else 0
pi_f = lambda s: s + 1 if s % 2 == 0 else s
c_f = lambda s: 1 if s % 2 == 0 else 0
pi_J = lambda s: s + 1 if s % 2 == 0 else s - 1
c_J = lambda s: 1 if s % 2 == 0 else -1


def divisors(n, cm):
    d = 2 * n
    out = []
    for j in range(n):
        for k in range(j, n):
            if j == k:
                out.append(basis_vec2(d, 2 * j, 2 * j + 1))                       # x_j ^ y_j
            else:
                out.append(vadd(basis_vec2(d, 2 * j, 2 * k + 1), basis_vec2(d, 2 * k, 2 * j + 1)))
    if cm:
        for j in range(n):
            for k in range(j + 1, n):
                out.append(vadd(basis_vec2(d, 2 * j, 2 * k), basis_vec2(d, 2 * j + 1, 2 * k + 1)))
    return out


def mat_mul(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def rank_q(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    rk, col = 0, 0
    ncols = len(M[0]) if M else 0
    for col in range(ncols):
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                q = M[i][col] / M[rk][col]
                M[i] = [a - q * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def solve_left(Mrows, y):
    """x with x M = y (M given by rows, m x N), exactly over Q, or None."""
    m, N = len(Mrows), len(y)
    # columns of the system: unknowns x_1..x_m, equations sum_i x_i M[i][c] = y[c]
    A = [[Fraction(Mrows[i][c]) for i in range(m)] + [Fraction(y[c])] for c in range(N)]
    piv_cols, rk = [], 0
    for col in range(m):
        piv = next((i for i in range(rk, N) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        pv = A[rk][col]
        A[rk] = [a / pv for a in A[rk]]
        for i in range(N):
            if i != rk and A[i][col] != 0:
                q = A[i][col]
                A[i] = [a - q * b for a, b in zip(A[i], A[rk])]
        piv_cols.append(col)
        rk += 1
    if any(A[i][m] != 0 for i in range(rk, N)):
        return None
    x = [Fraction(0)] * m
    for i, col in enumerate(piv_cols):
        x[col] = A[i][m]
    return x


def inverse(Msq):
    n = len(Msq)
    A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(Msq)]
    for col in range(n):
        piv = next(i for i in range(col, n) if A[i][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [a / pv for a in A[col]]
        for i in range(n):
            if i != col and A[i][col] != 0:
                q = A[i][col]
                A[i] = [a - q * b for a, b in zip(A[i], A[col])]
    return [r[n:] for r in A]


def certificate(Mrows, vecs, r_expected):
    N = len(vecs[0])
    # products in the kernel, exactly
    for v in vecs:
        assert all(sum(row[c] * v[c] for c in range(N)) == 0 for row in Mrows)
    # select independent vectors greedily
    sel, chosen = [], []
    for i, v in enumerate(vecs):
        if rank_q(chosen + [v]) > len(chosen):
            chosen.append(v)
            sel.append(i)
    r = len(sel)
    assert r == r_expected, (r, r_expected)
    assert N - rank_q(Mrows) == r                       # dim ker M = r (exact, over Q)
    Bt = [vecs[i] for i in sel]                         # r x N (rows are the selected vectors)
    B = [[Bt[j][a] for j in range(r)] for a in range(N)]
    # pivot rows of B with an invertible r x r block
    P, rows = [], []
    for a in range(N):
        if rank_q(rows + [B[a]]) > len(rows):
            rows.append(B[a])
            P.append(a)
    assert len(P) == r
    Binv = inverse([B[a] for a in P])                   # r x r, Binv * B[P] = 1
    Cq = [[Binv[i][P.index(a)] if a in P else Fraction(0) for a in range(N)] for i in range(r)]
    Y = [[Fraction(int(a == b)) - sum(B[a][t] * Cq[t][b] for t in range(r)) for b in range(N)] for a in range(N)]
    Xq = []
    for a in range(N):
        x = solve_left(Mrows, Y[a])
        assert x is not None
        Xq.append(x)
    L = 1
    for row in Cq + Xq:
        for q in row:
            L = lcm(L, q.denominator)
    C = [[int(q * L) for q in row] for row in Cq]
    X = [[int(q * L) for q in row] for row in Xq]
    d = L
    # the identities, in integers
    CB = mat_mul(C, B)
    assert all(CB[i][j] == (d if i == j else 0) for i in range(r) for j in range(r))
    BC = mat_mul(B, C)
    XM = mat_mul(X, Mrows)
    assert all(int(a == b) * d - BC[a][b] == XM[a][b] for a in range(N) for b in range(N))
    return sel, C, X, d


def wrap(items, indent, width=110):
    lines, cur = [], indent
    for it in items:
        piece = it + ","
        if len(cur) + len(piece) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = indent
        cur += piece + " "
    lines.append(cur.rstrip().rstrip(","))
    return "\n".join(lines)


def lean_matrix(name, A, rows_t, cols_t):
    rows = [wrap([str(x) for x in row], "    ") for row in A]
    body = ";\n".join(rows).lstrip()
    return (f"/-- Certificate (generated by `scripts/numerics/codim2_lean_certs.py`). -/\n"
            f"def {name} : Matrix ({rows_t}) ({cols_t}) ℤ :=\n  !![{body}]\n")


CASES = []
THEOREMS = []
out_lean = []
for n in (2, 3, 4):
    d = 2 * n
    N2, N4 = comb(d, 2), comb(d, 4)
    for cm in (False, True):
        divs = divisors(n, cm)
        assert len(divs) == (n * n if cm else n * (n + 1) // 2)
        prods = [wedge(d, 2, 2, divs[i], divs[j]) for i in range(len(divs)) for j in range(len(divs))]
        for k, vecs, r_exp in ((2, divs, n * n if cm else n * (n + 1) // 2),
                               (4, prods, comb(n, 2) ** 2 if cm else n * n * (n * n - 1) // 12)):
            if cm:
                Mrows = der_mat(d, k, pi_J, c_J)
            else:
                Mrows = der_mat(d, k, pi_e, c_e) + der_mat(d, k, pi_f, c_f)
            sel, C, X, dd = certificate(Mrows, vecs, r_exp)
            emit = n <= 3                  # Lean: n <= 3 (n = 4 exhausts memory in the kernel; asserted here only)
            tag = "%s%d_%d" % ("CM" if cm else "", n, k)
            CASES.append((n, cm, k, len(vecs), r_exp, dd, max(abs(x) for row in C + X for x in row)))
            N = len(vecs[0])
            m = len(Mrows)
            if k == 4:
                D = len(divs)
                sel_l = wrap(["(%d, %d)" % (i // D, i % D) for i in sel], "    ").lstrip()
                emit and out_lean.append(f"/-- The selected products for `{tag}`. -/\ndef sel{tag} : Fin {len(sel)} → Fin {D} × Fin {D} :=\n  ![{sel_l}]\n")
            else:
                emit and out_lean.append(f"/-- The selected divisors for `{tag}`. -/\ndef sel{tag} : Fin {len(sel)} → Fin {len(divs)} :=\n  ![{', '.join(map(str, sel))}]\n")
            emit and out_lean.append(f"/-- The scale for `{tag}`. -/\ndef d{tag} : ℤ := {dd}\n")
            emit and out_lean.append(lean_matrix("C" + tag, C, "Fin %d" % len(sel), "Fin %d" % N))
            B = [[vecs[sel[b]][a] for b in range(len(sel))] for a in range(N)]
            emit and out_lean.append(lean_matrix("B" + tag, B, "Fin %d" % N, "Fin %d" % len(sel)))
            emit and THEOREMS.append((n, cm, k, N, len(divs), len(sel), tag))
            if cm:
                emit and out_lean.append(lean_matrix("X" + tag, X, "Fin %d" % N, "Fin %d" % N))
            else:
                X1 = [row[:N] for row in X]
                X2 = [row[N:] for row in X]
                emit and out_lean.append(lean_matrix("X" + tag + "e", X1, "Fin %d" % N, "Fin %d" % N))
                emit and out_lean.append(lean_matrix("X" + tag + "f", X2, "Fin %d" % N, "Fin %d" % N))

WORDS = {2: "two", 3: "three", 4: "four"}
SUP = {2: "²", 3: "³", 4: "⁴"}
out_lean.append("/-! ## The results: degree 2 (divisors) and degree 4 (codimension 2), for `n = 2, 3, 4` -/\n")
for n, cm, k, N, D, r, tag in THEOREMS:
    N2, N4 = comb(2 * n, 2), comb(2 * n, 4)
    hodge = "hodgeCM" if cm else "hodgeNoCM"
    name = "%s_%s_%s" % (hodge, WORDS[n], "two" if k == 2 else "four")
    curve = ("`E_i%s`" % SUP[n]) if cm else ("`E%s` for `E` without CM" % SUP[n])
    allvecs = n <= 3 or k == 2             # for n = 4 in degree 4 only the selected products are checked
    if k == 2:
        fam = "%s %d %d %d" % ("divCM" if cm else "divNoCM", n, N2, D)
        what = "the divisor classes"
    else:
        fam = "%s %d %d %d %d" % ("prodCM" if cm else "prodNoCM", n, N2, N4, D)
        what = "products of two divisor classes" if allvecs else "the %d products of divisor classes `sel%s`" % (r, tag)
    span = ("Set.range fun i => Int.castRingHom ℚ ∘ %s i" % fam) if allvecs else (
        "Set.range fun b => Int.castRingHom ℚ ∘ %s (sel%s b)" % (fam, tag))
    if cm:
        M = "(derMat (2 * %d) %d %d πJ cJ)" % (n, k, N)
        X = "X" + tag
    else:
        M = "(Matrix.fromRows (derMat (2 * %d) %d %d πe ce) (derMat (2 * %d) %d %d πf cf))" % (n, k, N, n, k, N)
        X = "(Matrix.fromCols X%se X%sf)" % (tag, tag)
    lemma = "eq_span_of_cert" if allvecs else "eq_span_sel_of_cert"
    extra = " (by decide +kernel)" if allvecs else ""
    heavy = (k == 4 and n >= 3) or n == 4
    lines = []
    if heavy:
        lines.append("set_option maxHeartbeats 20000000 in")
    lines.append("/-- **%s, degree %d**: the Hodge classes are spanned by %s,\nof dimension %d. -/" % (curve, k, what, r))
    lines.append("theorem %s :\n    %s %d %d %d = Submodule.span ℚ (%s) ∧\n      finrank ℚ (%s %d %d %d) = %d := by" % (
        name, hodge, n, k, N, span, hodge, n, k, N, r))
    lines.append("  have h := %s %s\n    B%s C%s %s d%s (%s) sel%s\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (by decide +kernel)%s" % (
        lemma, M, tag, tag, X, tag, fam, tag, extra))
    if cm:
        lines.append("  rw [Fintype.card_fin] at h\n  exact h\n")
    else:
        lines.append("  rw [ker_fromRows_map, Fintype.card_fin] at h\n  exact h\n")
    out_lean.append("\n".join(lines))
out_lean.append("end TauTrack.HodgeOnPowers.CodimTwo\n")

for n, cm, k, nv, r, dd, mx in CASES:
    print("n = %d, %s, degree %d: %d vectors, rank %d = dim ker; d = %d, max |entry| = %d"
          % (n, "E_i" if cm else "no CM", k, nv, r, dd, mx), flush=True)

if "--lean" in sys.argv:
    path = sys.argv[sys.argv.index("--lean") + 1]
    with open(path, "w") as fh:
        fh.write("\n".join(out_lean))
    print("wrote", path)
print("all assertions passed")
