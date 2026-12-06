"""Which frames are realised: the Gaussian E8 (CS-FRAMES §11.15).

A frame (E, V) of genus g determines S = frameGram(E, V), integral symmetric symplectic, positive
definite when E >= 0. The frame is realised by some M in Sp(2g, Z) exactly when the lattice
(Z^{2g}, S) is the standard Z^{2g}; K = S^{-1} J is then an integral complex structure, so
(Z^{2g}, S, J) is a unimodular Hermitian Z[i]-lattice of rank g.

Asserted here (exact integer arithmetic only):
 (a) the coordinate rotation J0 preserves E8 and J0^2 = -1 (E8 is a Z[i]-lattice of rank 4);
 (b) the frame of Hub/GaussianE8.lean (E = 2 I_4, V = 2 (0 A; A^T 0), A = (1+i, 1; -1, 1-i)) satisfies the
     frame equations, its Gram matrix is even, unimodular, symplectic, with 240 roots, and the matrix B of
     frameGram_e8Frame carries it to the Cartan matrix of E8;
 (c) census of the frames of E = 2 I_g, g = 1..5: V = 2W, W symmetric with W W^H = 3;
     counts 0, 32, 0, 5760, 0; in genus 4, 4224 frames have odd S with 8 orthonormal unit vectors (Z^8,
     realised) and 1536 have even S without unit vectors (E8, not realised).
 (d) with --genus6 (about half an hour): the 1781760 frames of 2 I_6 are all odd; 1044480 have 24 unit
     vectors (Z^12, realised) and 737280 have 8 (Z^4 + E8, not realised); no D12+ at this energy.
     Unit vectors are counted with PARI's qfminim (Fincke-Pohst, exact).
"""
import sys
import itertools
import numpy as np

# (a) E8 in doubled coordinates
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (2, -2):
        for sj in (2, -2):
            v = [0] * 8; v[i] = si; v[j] = sj; roots.append(tuple(v))
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append(tuple(signs))
assert len(roots) == 240
def J0(v):
    w = list(v)
    for k in range(0, 8, 2):
        w[k], w[k + 1] = -v[k + 1], v[k]
    return tuple(w)
rs = set(roots)
assert all(J0(r) in rs for r in roots) and all(J0(J0(r)) == tuple(-x for x in r) for r in roots)
print("(a) J0 preserves E8, J0^2 = -1")

def gram_from_frame(Er, Ei, Vr, Vi):
    g = Er.shape[0]
    I = np.eye(g, dtype=int)
    assert ((Er + Vr) % 2 == 0).all() and ((Ei - Vi) % 2 == 0).all()
    A = (Er + Vr) // 2 + I; D = (Er - Vr) // 2 + I
    B = (Ei - Vi) // 2; C = (-Ei - Vi) // 2
    return np.block([[A, B], [C, D]])

def gmul(Xr, Xi, Yr, Yi):
    return Xr @ Yr - Xi @ Yi, Xr @ Yi + Xi @ Yr

def is_frame(Er, Ei, Vr, Vi):
    g = Er.shape[0]
    ok = (Vr == Vr.T).all() and (Vi == Vi.T).all()
    L = gmul(Er, Ei, Vr, Vi); R = gmul(Vr, Vi, Er, -Ei)
    ok &= (L[0] == R[0]).all() and (L[1] == R[1]).all()
    VV = gmul(Vr, Vi, Vr.T, -Vi.T); EE = gmul(Er, Ei, Er + 4 * np.eye(g, dtype=int), Ei)
    ok &= (VV[0] == EE[0]).all() and (VV[1] == EE[1]).all()
    ok &= ((Vr - Er) % 2 == 0).all() and ((Vi - Ei) % 2 == 0).all()
    return bool(ok)

def Jmat(g):
    Z = np.zeros((g, g), int); I = np.eye(g, dtype=int)
    return np.block([[Z, -I], [I, Z]])

def short_vectors(S, n):
    """All x with x^T S x = n, by a box from S^{-1} (exact)."""
    g2 = S.shape[0]
    Sinv = -Jmat(g2 // 2) @ S @ Jmat(g2 // 2)
    assert (S @ Sinv == np.eye(g2, dtype=int)).all()
    bound = [int(np.floor(np.sqrt(n * Sinv[i, i]) + 1e-9)) for i in range(g2)]
    grid = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bound], indexing='ij')).reshape(g2, -1).T
    q = np.einsum('ni,ij,nj->n', grid, S, grid)
    return grid[q == n]

# (b) the Lean frame
Z2 = np.zeros((2, 2), int)
Ar = np.array([[1, 1], [-1, 1]]); Ai = np.array([[1, 0], [0, -1]])
Er = 2 * np.eye(4, dtype=int); Ei = np.zeros((4, 4), int)
Vr = 2 * np.block([[Z2, Ar], [Ar.T, Z2]]); Vi = 2 * np.block([[Z2, Ai], [Ai.T, Z2]])
assert is_frame(Er, Ei, Vr, Vi)
S = gram_from_frame(Er, Ei, Vr, Vi)
assert (S == S.T).all() and (S @ Jmat(4) @ S == Jmat(4)).all()
assert all(S[k, k] % 2 == 0 for k in range(8))
assert len(short_vectors(S, 1)) == 0 and len(short_vectors(S, 2)) == 240
B = np.array([[0, 1, 0, 0, 0, -1, 1, -1], [-1, 0, 0, 0, 0, 1, 0, -1], [0, -1, 0, 0, 0, 1, 0, 0],
              [1, 0, 0, -1, 1, 0, -1, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, -1, -1, 2, -1, 0, 0, 0],
              [0, 1, 1, -1, 0, 0, 0, 0], [0, -1, 0, 1, 0, -1, 0, 1]])
cartan = np.array([[2 if i == j else (-1 if ((i, j) in [(0, 2), (2, 0), (1, 3), (3, 1)]
                    or (2 <= i and i + 1 == j) or (2 <= j and j + 1 == i)) else 0)
                    for j in range(8)] for i in range(8)])
assert (B.T @ S @ B == cartan).all()
print("(b) the Lean frame: even unimodular symplectic Gram matrix, 240 roots, = E8 by B")

# (c) census for E = 2 I_g
G = [(a, b) for a in range(-1, 2) for b in range(-1, 2)]
def nrm(w): return w[0] * w[0] + w[1] * w[1]
def mulc(w, z): return (w[0] * z[0] + w[1] * z[1], w[1] * z[0] - w[0] * z[1])
def enum(g, target=3):
    W = [[None] * g for _ in range(g)]
    out = []
    def fill(i, k, rem):
        if k == g:
            if rem:
                return
            for j in range(i):
                s = [0, 0]
                for t in range(g):
                    p = mulc(W[i][t], W[j][t]); s[0] += p[0]; s[1] += p[1]
                if s != [0, 0]:
                    return
            if i + 1 == g:
                out.append([row[:] for row in W]); return
            r = target - sum(nrm(W[i + 1][t]) for t in range(i + 1))
            if r >= 0:
                fill(i + 1, i + 1, r)
            return
        for w in G:
            if nrm(w) <= rem:
                W[i][k] = w
                if k > i:
                    W[k][i] = w
                fill(i, k + 1, rem - nrm(w))
        W[i][k] = None
        if k > i:
            W[k][i] = None
    fill(0, 0, target)
    return out
expected = {1: {}, 2: {(False, 8): 32}, 3: {}, 4: {(False, 16): 4224, (True, 0): 1536}, 5: {}}
for g in range(1, 6):
    types = {}
    for W in enum(g):
        Wr = np.array([[W[i][j][0] for j in range(g)] for i in range(g)])
        Wi = np.array([[W[i][j][1] for j in range(g)] for i in range(g)])
        Er = 2 * np.eye(g, dtype=int); Ei = np.zeros((g, g), int)
        assert is_frame(Er, Ei, 2 * Wr, 2 * Wi)
        S = gram_from_frame(Er, Ei, 2 * Wr, 2 * Wi)
        assert (S == S.T).all() and (S @ Jmat(g) @ S == Jmat(g)).all()
        even = all(S[k, k] % 2 == 0 for k in range(2 * g))
        units = len(short_vectors(S, 1))
        if not even:
            assert units == 4 * g  # (Z^{2g}, S) has 2g orthonormal vectors: it is Z^{2g}
        key = (even, units)
        types[key] = types.get(key, 0) + 1
    assert types == expected[g], (g, types)
    print(f"(c) g={g}: frames of 2I = {sum(types.values())}; (even, #unit vectors): {types}")
print("N(2 I_4) = 4^4 * 4! * 4224 =", 4 ** 4 * 24 * 4224)

if "--genus6" in sys.argv:
    import cypari2
    pari = cypari2.Pari()
    g = 6
    types = {}
    for W in enum(g):
        Wr = np.array([[W[i][j][0] for j in range(g)] for i in range(g)])
        Wi = np.array([[W[i][j][1] for j in range(g)] for i in range(g)])
        Er = 2 * np.eye(g, dtype=int); Ei = np.zeros((g, g), int)
        S = gram_from_frame(Er, Ei, 2 * Wr, 2 * Wi)
        assert (S == S.T).all() and (S @ Jmat(g) @ S == Jmat(g)).all()
        even = all(S[k, k] % 2 == 0 for k in range(2 * g))
        units = int(pari.qfminim(pari.matrix(2 * g, 2 * g, [int(x) for x in S.flatten()]), 1, 0, 2)[0])
        types[(even, units)] = types.get((even, units), 0) + 1
    assert types == {(False, 24): 1044480, (False, 8): 737280}, types
    print(f"(d) g=6: frames of 2I = {sum(types.values())}; (even, #unit vectors): {types}")
