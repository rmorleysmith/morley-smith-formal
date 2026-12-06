"""Popa-Zagier's explicit Hecke element (eq. (15), as in TauCeti's PopaZagier.weight) acting on
period polynomials; test of self-adjointness for the bracket {P,Q} = <P|T - P|T^-1, Q>.
Exact arithmetic.  Not a proof."""
import importlib.util, io, contextlib, itertools, sys
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("p2", "pairing_check.py")
p2 = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(p2)

def cw3(x, y, z):
    if x < y and y < z: return 12
    if x == y and y == z: return 2
    if x <= y and y <= z: return 6
    return 0
def cw4(w, x, y, z):
    if w < x and x < y and y < z: return 12
    if w <= x and x <= y and y <= z:
        if w == x and y == z: return 3
        if (w == x and x == y) or (x == y and y == z): return 2
        return 6
    return 0
def weight(a, b, c, d):
    w1 = cw3(a-d, -b, c) if (0 <= c and c < a) else 0
    w2 = cw3(-b, a-d, c) if (b < d and d <= 0) else 0
    w3 = cw4(0, a-d, c, -b) if (a <= 0 and 0 < c) else 0
    w4 = cw4(0, a-d, -b, c) if (d <= 0 and 0 < -b) else 0
    return w1 - w2 - w3 - w4
def element(n):
    out = []
    R = range(-2*n, 2*n+1)
    for a, b, c, d in itertools.product(R, R, R, R):
        if a*d - b*c == n:
            wt = weight(a, b, c, d)
            if wt: out.append((F(wt, 12), ((a, b), (c, d))))
    return out
def hecke(P, xi, w):
    r = [F(0)]*(w+1)
    for cf, M in xi:
        q = p2.act(P, M, w)
        r = [x + cf*y for x, y in zip(r, q)]
    return r
def Wbasis(w):
    cols = []
    for j in range(w+1):
        b = p2.unit(j, w)
        r1 = p2.add(b, p2.act(b, p2.S, w)); bu = p2.act(b, p2.U, w); r2 = p2.add(p2.add(b, bu), p2.act(bu, p2.U, w))
        cols.append(r1 + r2)
    rows = [[cols[j][i] for j in range(w+1)] for i in range(2*(w+1))]
    return p2.nullspace(rows, w+1)
def coords(v, basis):
    # solve sum c_i basis_i = v
    n = len(basis); m = len(v)
    rows = [[basis[i][r] for i in range(n)] + [v[r]] for r in range(m)]
    piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if rows[i][c] != 0), None)
        if p is None: return None
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [x/rows[r][c] for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [x - f*y for x, y in zip(rows[i], rows[r])]
        r += 1
    if any(rows[i][n] != 0 for i in range(n, m)): return None
    return [rows[i][n] for i in range(n)]
def sigma(k, n): return sum(d**k for d in range(1, n+1) if n % d == 0)
tau = {1: 1, 2: -24, 3: 252}
for w, ns in ((10, (2, 3)), (22, (2,))):
    basis = Wbasis(w); e = p2.sub(p2.unit(w, w), p2.unit(0, w))
    def br(P, Q): return p2.B(p2.sub(p2.act(P, p2.T, w), p2.act(P, p2.Ti, w)), Q, w)
    G = [[br(p, q) for q in basis] for p in basis]
    for n in ns:
        xi = element(n)
        img = [hecke(b, xi, w) for b in basis]
        A = [coords(v, basis) for v in img]            # A[i] = coordinates of basis_i | xi
        stable = all(a is not None for a in A)
        he = hecke(e, xi, w)
        eig_e = all(x == sigma(w+1, n)*y for x, y in zip(he, e))
        line = f"w={w} n={n}: |support|={len(xi)}  W stable: {stable}  e|xi = sigma_{w+1}(n) e: {eig_e}"
        if stable:
            k = len(basis)
            # adjointness: {b_i|xi, b_j} = {b_i, b_j|xi}
            left = [[sum(A[i][l]*G[l][j] for l in range(k)) for j in range(k)] for i in range(k)]
            right = [[sum(G[i][l]*A[j][l] for l in range(k)) for j in range(k)] for i in range(k)]
            line += f"  self-adjoint: {left == right}"
            if w == 10:
                # eigenvalue on W/e
                ok = True
                for i in range(k):
                    d = [x - tau[n]*y for x, y in zip(img[i], basis[i])]
                    c = coords(d, [e]); ok = ok and c is not None
                line += f"  acts as tau({n})={tau[n]} modulo e: {ok}"
            else:
                tr = sum(A[i][i] for i in range(k))
                line += f"  trace on W = {tr}  (2*Tr(T_n|S_{w+2}) + sigma = ?; sigma_{w+1}({n}) = {sigma(w+1, n)})"
        print(line)
