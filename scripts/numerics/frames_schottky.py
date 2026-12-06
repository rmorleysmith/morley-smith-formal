"""The Jacobian test for frames: Schottky's form at the period point of the Gaussian E8 (CS-FRAMES §11.16).

A frame (E, V) with E >= 0 gives S = frameGram(E, V): integral, symmetric, symplectic, positive definite.
K = J S has K^2 = -1 and preserves S, so (Z^{2g}, S, K) is a unimodular Gaussian lattice and
A = R^{2g} / Z^{2g} with complex structure K is a principally polarized abelian variety isomorphic to
E_i^g as a variety (Beauville, arXiv:1112.2843, §1). Its period point is

    Z = X + iY,  Y = S22^{-1},  X = S12 S22^{-1}    (S = [[Y + X Y^{-1} X, X Y^{-1}], [Y^{-1} X, Y^{-1}]]),

rational in Q(i) for a frame. Schottky's form J = f4^2 - f8 (f4 = Theta_E8, f8 = Theta_D16+, through the 136 even
theta constants as in schottky_theta.py) vanishes on A_4 exactly on the closure of the Jacobian locus
(Igusa 1981).

Asserted (exact arithmetic only):
 (a) the Lean frame of Hub/GaussianE8.lean: K = J S satisfies K^2 = -1, K^T S K = S; 240 roots; the 60
     complex reflections t_r = s_r s_{Kr} commute with K and preserve S and J; they and K generate a group of
     order 46080 (Beauville's order of Aut(A); by Springer 1974 and Shephard-Todd: the group G31);
 (b) the period point: Y = S22^{-1} positive definite (leading minors), X symmetric, both rational; every
     generator fixes Z exactly in Q(i) under gamma = J t J^{-1};
 (c) on the 136 even characteristics the generators have exactly three orbits, of sizes 120, 6, 10; K fixes
     the 16 characteristics of the orbits 6 and 10 and none of the 120 (Beauville's count of vanishing
     thetanulls for an even lattice of rank 8: 2^{g/2-1}(2^{g/2} - (-1)^{g/4}) = 10);
 (d) if theta^8 is 0 on the orbit of 10, c on the orbit of 6 and c/16 on the orbit of 120, then
     J / f4^2 = 35/81 (Fraction arithmetic).
 (e)-(g) the proof of that pattern (CS-FRAMES §11.17):
 (e) magnitudes. Poisson summation in the difference of the two summation variables gives, for every even
     characteristic m = [a, b] and every Z = X + iY,
         |theta[a, b](Z)|^2 = (2^g det Y)^{-1/2} sum_{lambda = (u, v) in Z^{2g}} (-1)^{q_m(lambda)} e^{-(pi/2) S[lambda]},
         q_m(u, v) = u.v + a.v + b.u  (mod 2),
     a signed theta series of the lattice (Z^{2g}, S) at tau = i/2. For S = E8: the 256 classes of
     E8 / 2 E8 are 0, 120 classes of roots (one pair +-r each) and 135 classes of norm-4 vectors (16 each),
     asserted by enumeration; W(E8) is transitive on each kind, so the coset theta series are T0, T_R, T_F.
     A_m = sum over root classes of (-1)^q_m, B_m = the same over the 135; asserted: 1 + A + B = 16, and
     (A, B) = (8, 7), (40, -25), (-24, 39) on the orbits of 120, 6, 10;
 (f) T0 = E4(2i), T0 + 120 T_R + 135 T_F = E4(i/2), T0 - 120 T_R + 135 T_F = E4((1+i)/2) (signs (-1)^{S/2}).
     E4(2i) = 11/16 E4(i) from E4 = (th2^8 + th3^8 + th4^8)/2, th2(i)^4 = th4(i)^4 = th3(i)^4 / 2 (Jacobi and
     tau -> -1/tau) and Landen's formulas, exactly in Q(sqrt 2); E4(i/2) = 16 E4(2i), E4((1+i)/2) =
     (i-1)^4 E4(i) = -4 E4(i). So (T0, T_R, T_F) = (11/16, 1/16, 1/48) E4(i), det Y = 1/4, and
     |theta_m|^2 = (E4(i)/2)(1 + A_m/24) = (2/3, 4/3, 0) E4(i) on the orbits of (120, 6, 10);
 (g) phase. Riemann's theta formula at z = 0: 2^g theta_m^4 = sum_n (-1)^{a.b' + b.a'} theta_n^4. At m in the
     orbit of 6, divided by theta_m^4: 16 = s6 + s * s120, with |s6| <= 6 an integer, s120 an integer and s a
     square root of r = theta^8(120) / theta^8(6), |s| = 1/4 by (f). So s * s120 is real and >= 10, s is real
     and r = s^2 = 1/16. Hence J / f4^2 = 35/81, |f4| = (8/3) E4(i)^4, |J| = (2240/729) E4(i)^8 exactly.
 (h) the Construction-A route over Z[i] (CS-FRAMES §11.20). S is not J mod 2, so the sign identity of the
     Coxeter-Todd proof (which needs S = J mod 2, an Sp(2g, Z)-invariant condition) does not apply. Instead:
     an explicit P with P^T P = 2S and P K = i P carries (Z^8, 2S, K) onto L = {x in Z[i]^4 : x mod 2 in C},
     C a Z[i]/2-code of 16 words (the extended Hamming code as a binary code), with R = 2 P^{-1} integral;
     for one characteristic in each orbit (0 in the orbit of 120) the sign factors over the four Z[i]
     coordinates with eighth roots of unity: 4 q_m(lambda) = c_m + sum_j f_j(x_j mod 4) (mod 8), x = P lambda,
     checked at all 4^8 classes of lambda mod 4. No such factorisation is separable in (Re x_j, Im x_j).
Printed cross-checks (floats, never asserted): theta^8 on each orbit; J / f4^2 at the E8 point (35/81 =
0.432098765...); J at i 1_4 and at realised frames (zero); J / f4^2 at other E8-type frames of energy 2 I_4;
the identity of (e) at all 136 characteristics; E4 at 2i, i/2, (1+i)/2; Riemann's relation of (g); for (h),
the coset sums psi_j(c) = sum_{y = c mod 2} zeta8^{f_j(y)} e^{-pi |y|^2 / 4} as multiples of th3(i) th4(i),
th4(i)^2, th3(i)^2, and the enumerators F = 2 th3^4 th4^4, 0, 2 th3^8 on the orbits of 120, 10, 6.
With --all, every one of the 5760 frames of 2 I_4 (about 25 minutes).
"""
import itertools
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

PI = np.pi


# ---------- theta constants (vectorised version of schottky_theta.py) ----------
def even_chars(g):
    return [(a, b) for a in itertools.product((0, 1), repeat=g) for b in itertools.product((0, 1), repeat=g)
            if sum(x * y for x, y in zip(a, b)) % 2 == 0]


def theta_consts(Z, R):
    g = Z.shape[0]
    pts = np.array(list(itertools.product(range(-R, R + 1), repeat=g)))
    par = pts & 1
    res = {}
    for a in itertools.product((0, 1), repeat=g):
        v = pts + np.array(a) / 2
        t = np.exp(1j * PI * np.einsum('ni,ij,nj->n', v, Z, v))
        for b in itertools.product((0, 1), repeat=g):
            ab = sum(x * y for x, y in zip(a, b))
            if ab % 2:
                continue
            sg = 1 - 2 * ((par @ np.array(b)) % 2)
            res[(a, b)] = (1j ** ab) * np.sum(sg * t)
    return res


def R_for(Z):
    lam = np.linalg.eigvalsh(Z.imag).min()
    R = 1
    while PI * lam * (R - 0.5) ** 2 <= 40:
        R += 1
    return R


def schottky(Z):
    g = Z.shape[0]
    th = theta_consts(Z, R_for(Z))
    f4 = sum(t ** 8 for t in th.values()) / 2 ** g
    f8 = sum(t ** 16 for t in th.values()) / 2 ** g
    return f4 * f4 - f8, f4, th


# ---------- frames ----------
def gram_from_frame(Er, Ei, Vr, Vi):
    g = Er.shape[0]
    I = np.eye(g, dtype=int)
    return np.block([[(Er + Vr) // 2 + I, (Ei - Vi) // 2], [(-Ei - Vi) // 2, (Er - Vr) // 2 + I]])


def Jmat(g):
    Z = np.zeros((g, g), int)
    I = np.eye(g, dtype=int)
    return np.block([[Z, -I], [I, Z]])


def period(S):
    g = S.shape[0] // 2
    Sf = S.astype(float)
    Y = np.linalg.inv(Sf[g:, g:])
    return Sf[:g, g:] @ Y + 1j * Y


G4 = 4
Z2 = np.zeros((2, 2), int)
Ar = np.array([[1, 1], [-1, 1]]); Ai = np.array([[1, 0], [0, -1]])
Er = 2 * np.eye(4, dtype=int); Ei = np.zeros((4, 4), int)
Vr = 2 * np.block([[Z2, Ar], [Ar.T, Z2]]); Vi = 2 * np.block([[Z2, Ai], [Ai.T, Z2]])
S = gram_from_frame(Er, Ei, Vr, Vi)
J = Jmat(4)
I8 = np.eye(8, dtype=int)

# (a) complex structure, roots, complex reflections, the group
K = J @ S
assert (K @ K == -I8).all() and (K.T @ S @ K == S).all() and (K.T @ J @ K == J).all()
Sinv = -J @ S @ J
assert (S @ Sinv == I8).all()
bound = [int(np.floor(np.sqrt(2 * Sinv[i, i]) + 1e-9)) for i in range(8)]
grid = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bound], indexing='ij')).reshape(8, -1).T
roots = grid[np.einsum('ni,ij,nj->n', grid, S, grid) == 2]
assert len(roots) == 240


def refl(r):
    return I8 - np.outer(r, r @ S)


gens, seen = [], set()
for r in roots:
    assert r @ S @ (K @ r) == 0
    t = refl(r) @ refl(K @ r)
    if t.tobytes() not in seen:
        seen.add(t.tobytes()); gens.append(t)
assert len(gens) == 60
for t in gens:
    assert (t @ K == K @ t).all() and (t.T @ S @ t == S).all() and (t.T @ J @ t == J).all() and (t @ t == I8).all()
group = {I8.tobytes(): I8}
frontier = [I8]
while frontier:
    new = []
    for x in frontier:
        for t in gens + [K]:
            y = x @ t
            k = y.tobytes()
            if k not in group:
                group[k] = y; new.append(y)
    frontier = new
assert len(group) == 46080
print("(a) K = J S: K^2 = -1, K^T S K = S; 240 roots; 60 complex reflections; with K they generate 46080 elements")

# (b) the period point, exactly
Ss = sp.Matrix(S.tolist())
Y = Ss[4:, 4:].inv(); X = Ss[:4, 4:] * Y
assert X == X.T and all(Y[:k, :k].det() > 0 for k in range(1, 5))
Zs = X + sp.I * Y
Js = sp.Matrix(J.tolist())
for t in gens + [K]:
    gam = Js * sp.Matrix(t.tolist()) * (-Js)
    A_, B_, C_, D_ = gam[:4, :4], gam[:4, 4:], gam[4:, :4], gam[4:, 4:]
    assert sp.simplify(A_ * Zs + B_ - Zs * (C_ * Zs + D_)) == sp.zeros(4, 4)
print("(b) Z = X + iY in M_4(Q(i)), Y > 0, X = X^T; every generator fixes Z exactly")
print("    Z =", Zs.tolist())


# (c) orbits on even characteristics
def char_act(gam, m):
    A_, B_, C_, D_ = gam[:4, :4], gam[:4, 4:], gam[4:, :4], gam[4:, 4:]
    a = np.array(m[0]); b = np.array(m[1])
    na = (D_ @ a - C_ @ b + np.diag(C_ @ D_.T)) % 2
    nb = (-B_ @ a + A_ @ b + np.diag(A_ @ B_.T)) % 2
    return tuple(int(x) for x in na), tuple(int(x) for x in nb)


chars = even_chars(4)
gams = [J @ t @ (-J) for t in gens] + [J @ K @ (-J)]
rem, orbits = set(chars), []
while rem:
    m = rem.pop(); orb = [m]; st = [m]
    while st:
        x = st.pop()
        for gam in gams:
            y = char_act(gam, x)
            assert y in chars
            if y in rem:
                rem.remove(y); orb.append(y); st.append(y)
    orbits.append(orb)
orbits.sort(key=len, reverse=True)
gK = J @ K @ (-J)
assert [len(o) for o in orbits] == [120, 10, 6]
assert [sum(char_act(gK, m) == m for m in o) for o in orbits] == [0, 10, 6]
assert 2 ** (G4 // 2 - 1) * (2 ** (G4 // 2) - (-1) ** (G4 // 4)) == 10
print("(c) orbits on the 136 even characteristics: 120 (K moves all), 10 and 6 (K fixes all)")

# (d) the value of J / f4^2 from the orbit pattern
c, r = Fraction(1), Fraction(1, 16)
s8 = 6 * c + 120 * c * r
s16 = 6 * c * c + 120 * (c * r) ** 2
ratio = 1 - (s16 / 16) / (s8 / 16) ** 2
assert ratio == Fraction(35, 81)
print("(d) theta^8 = (0, c, c/16) on the orbits (10, 6, 120) gives J / f4^2 = 35/81")

# (e) magnitudes: classes of E8 / 2E8 and the signed sums
norm4 = grid4 = None
b4 = [int(np.floor(np.sqrt(4 * Sinv[i, i]) + 1e-9)) for i in range(8)]
grid4 = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in b4], indexing='ij')).reshape(8, -1).T
norm4 = grid4[np.einsum('ni,ij,nj->n', grid4, S, grid4) == 4]
assert len(norm4) == 2160
cls = lambda x: tuple(int(t) % 2 for t in x)
root_cls = {}
for r in roots:
    root_cls.setdefault(cls(r), []).append(r)
frame_cls = {}
for x in norm4:
    frame_cls.setdefault(cls(x), []).append(x)
assert len(root_cls) == 120 and all(len(v) == 2 for v in root_cls.values())
assert len(frame_cls) == 135 and all(len(v) == 16 for v in frame_cls.values())
assert not (set(root_cls) & set(frame_cls)) and (0,) * 8 not in set(root_cls) | set(frame_cls)


def qm(m, c):
    a, b = np.array(m[0]), np.array(m[1])
    u, v = np.array(c[:4]), np.array(c[4:])
    return int(u @ v + a @ v + b @ u) % 2


AB = []
for o in orbits:
    vals = {(sum((-1) ** qm(m, c) for c in root_cls), sum((-1) ** qm(m, c) for c in frame_cls)) for m in o}
    assert len(vals) == 1
    (A_, B_), = vals
    assert 1 + A_ + B_ == 16
    AB.append((len(o), A_, B_))
assert AB == [(120, 8, 7), (10, -24, 39), (6, 40, -25)], AB
print("(e) E8/2E8 = 1 + 120 root classes + 135 frame classes; (A, B) = (8, 7), (-24, 39), (40, -25) on 120, 10, 6")

# (f) the coset theta series at tau = i/2, in units of E4(i)
r2 = sp.sqrt(2)
t3 = sp.Integer(1)                        # theta3(i)^2, as the unit
t4 = t3 / r2                              # theta4(i)^2 = theta2(i)^2 = theta3(i)^2 / sqrt 2
E4_i = sp.Rational(1, 2) * (t4 ** 4 + t3 ** 4 + t4 ** 4)
E4_2i = sp.Rational(1, 2) * (((t3 - t4) / 2) ** 4 + ((t3 + t4) / 2) ** 4 + (sp.sqrt(t3 * t4) ** 2) ** 2)
assert sp.nsimplify(sp.simplify(E4_2i / E4_i)) == sp.Rational(11, 16)
assert sp.expand((sp.I - 1) ** 4) == -4
T0, TR, TF = sp.symbols('T0 TR TF')
sol = sp.solve([T0 - sp.Rational(11, 16), T0 + 120 * TR + 135 * TF - 16 * sp.Rational(11, 16),
                T0 - 120 * TR + 135 * TF + 4], [T0, TR, TF])
assert (sol[T0], sol[TR], sol[TF]) == (sp.Rational(11, 16), sp.Rational(1, 16), sp.Rational(1, 48))
assert Y.det() == sp.Rational(1, 4)
pref = (2 ** 4 * Y.det()) ** sp.Rational(-1, 2)
mags = [pref * (sol[T0] + A_ * sol[TR] + B_ * sol[TF]) for (_, A_, B_) in AB]
assert mags == [sp.Rational(2, 3), 0, sp.Rational(4, 3)]
print("(f) (T0, T_R, T_F) = (11/16, 1/16, 1/48) E4(i); |theta|^2 = (2/3, 0, 4/3) E4(i) on 120, 10, 6")

# (g) the phase from Riemann's relation: 16 = s6 + s * s120 with |s6| <= 6
ratio_abs = (mags[0] / mags[2]) ** 4
assert ratio_abs == sp.Rational(1, 16) and 16 - 6 >= 10 > 0
print("(g) |r| = 1/16 and Riemann's relation at the orbit of 6 force r = +1/16; J/f4^2 = 35/81,"
      " |f4| = (8/3) E4(i)^4, |J| = (2240/729) E4(i)^8")
assert Fraction(27, 32) * Fraction(4, 3) ** 4 == Fraction(8, 3)
assert Fraction(35, 81) * Fraction(8, 3) ** 2 == Fraction(2240, 729)

# (h) the Construction-A route over Z[i]
Jm = Jmat(4)
assert not ((S - Jm) % 2 == 0).all()            # S is not J mod 2
mulI = np.zeros((8, 8), int)
for j in range(4):
    mulI[2 * j, 2 * j + 1], mulI[2 * j + 1, 2 * j] = -1, 1
Pz = np.array([[0, 0, -1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, -1, -2, 0], [1, 0, 1, 1, -1, 0, 0, 1],
               [0, 0, 0, -1, 0, -1, 0, 1], [1, 1, 0, 1, 0, 0, 0, 0], [0, 1, -1, 1, 1, 1, 0, 0],
               [0, 1, 0, 0, -1, 0, 0, 1], [1, -1, 1, 0, 0, 1, 0, -1]])
assert (Pz.T @ Pz == 2 * S).all() and (Pz @ K == mulI @ Pz).all()
Rz = sp.Matrix(Pz).inv() * 2
assert all(v.is_integer for v in Rz)
lam4 = np.array(list(itertools.product(range(4), repeat=8)))
Xz = lam4 @ Pz.T
codeZ = {tuple(int(t) for t in x % 2) for x in Xz}
assert len(codeZ) == 16 and min(sum(c) for c in codeZ if any(c)) == 4
assert all(tuple(c[2 * (j // 2) + 1 - j % 2] for j in range(8)) in codeZ for c in codeZ)   # closed under i
fz = {  # characteristic (a, b): (c_m, [f_0, ..., f_3]) with f_j[a mod 4][b mod 4] in Z/8
    ((0, 0, 0, 0), (0, 0, 0, 0)): (6, [[[4, 4, 4, 4], [4, 6, 0, 2], [0, 4, 0, 4], [0, 6, 4, 2]],
                                      [[4, 6, 4, 6], [2, 2, 6, 6], [0, 6, 0, 6], [6, 2, 2, 6]],
                                      [[2, 0, 2, 0], [4, 0, 0, 4], [6, 0, 6, 0], [0, 0, 4, 4]],
                                      [[0, 0, 0, 0], [4, 6, 0, 2], [4, 0, 4, 0], [0, 6, 4, 2]]]),
    ((0, 0, 1, 1), (0, 0, 1, 1)): (6, [[[0, 2, 4, 6], [4, 4, 4, 4], [4, 2, 0, 6], [0, 4, 0, 4]],
                                      [[0, 0, 4, 4], [2, 4, 2, 4], [4, 0, 0, 4], [6, 4, 6, 4]],
                                      [[0, 4, 4, 0], [2, 0, 2, 0], [4, 4, 0, 0], [6, 0, 6, 0]],
                                      [[2, 4, 6, 0], [2, 2, 2, 2], [6, 4, 2, 0], [6, 2, 6, 2]]]),
    ((0, 0, 0, 0), (0, 1, 1, 0)): (2, [[[0, 2, 0, 2], [4, 4, 0, 0], [0, 6, 0, 6], [4, 0, 0, 4]],
                                      [[0, 0, 0, 0], [2, 4, 6, 0], [0, 4, 0, 4], [2, 0, 6, 4]],
                                      [[0, 0, 0, 0], [6, 0, 2, 4], [0, 4, 0, 4], [6, 4, 2, 0]],
                                      [[6, 4, 6, 4], [2, 6, 6, 2], [6, 0, 6, 0], [2, 2, 6, 6]]]),
}
for (m, k) in zip(fz, (0, 1, 2)):
    assert m in orbits[k]                         # orbits of 120, 10, 6
    a, b = np.array(m[0]), np.array(m[1])
    qz = ((lam4[:, :4] * lam4[:, 4:]).sum(1) + lam4[:, 4:] @ a + lam4[:, :4] @ b) % 2
    cm, tabs = fz[m]
    tot = cm + sum(np.array(tabs[j])[Xz[:, 2 * j] % 4, Xz[:, 2 * j + 1] % 4] for j in range(4))
    assert ((tot - 4 * qz) % 8 == 0).all()
print("(h) Z[i] Construction A: P K = i P, P^T P = 2S, code of 16 words; the signs of 0 (orbit 120) and of one"
      " characteristic in each of the orbits 10, 6 factor over Z[i]^4 with eighth roots of unity (mod 8, all 4^8 classes)")

# printed cross-checks
Z = period(S)
Jv, f4, th = schottky(Z)
cmax = max(abs(v) ** 8 for v in th.values())
for o in orbits:
    vals = sorted({round(abs(th[m]) ** 8 / cmax, 10) for m in o})
    print(f"    orbit of {len(o)}: theta^8 / c = {vals}")
print(f"    E8 point: J = {Jv.real:.12f}, f4 = {f4.real:.12f}, J/f4^2 = {(Jv / f4 ** 2).real:.15f} (35/81 = {35 / 81:.15f})")
# cross-checks of (e), (f), (g)
R4 = 4
pts = np.array(list(itertools.product(range(-R4, R4 + 1), repeat=8)))
Qp = np.einsum('ni,ij,nj->n', pts, S, pts)
pts, Qp = pts[Qp <= 48], Qp[Qp <= 48]
wts = np.exp(-np.pi / 2 * Qp)
err = 0.0
for m, val in th.items():
    a, b = np.array(m[0]), np.array(m[1])
    sg = 1 - 2 * (((pts[:, :4] * pts[:, 4:]).sum(1) + pts[:, 4:] @ a + pts[:, :4] @ b) % 2)
    err = max(err, abs(abs(val) ** 2 - 0.5 * np.sum(sg * wts)))
print(f"    (e) |theta|^2 = signed theta series at i/2: max error over 136 characteristics {err:.1e}")


def E4num(tau, N=60):
    qq = np.exp(2j * np.pi * tau)
    return 1 + 240 * sum(sum(d ** 3 for d in range(1, n + 1) if n % d == 0) * qq ** n for n in range(1, N))


e4 = E4num(1j)
print(f"    (f) E4(i) = {e4.real:.15f}; E4(2i)/E4(i) = {(E4num(2j) / e4).real:.15f}, E4(i/2)/E4(i) = "
      f"{(E4num(0.5j, 200) / e4).real:.12f}, E4((1+i)/2)/E4(i) = {(E4num(0.5 + 0.5j, 200) / e4).real:.12f}")
print(f"        |theta|^2 / E4(i) on the orbits: " + ", ".join(
    f"{len(o)}: {abs(th[o[0]]) ** 2 / e4.real:.12f}" for o in orbits))
rel = 0.0
for m in th:
    a, b = np.array(m[0]), np.array(m[1])
    tot = sum((-1) ** int((a @ np.array(n[1]) + b @ np.array(n[0])) % 2) * v ** 4 for n, v in th.items())
    rel = max(rel, abs(16 * th[m] ** 4 - tot) / cmax ** 0.5)
print(f"    (g) Riemann's relation 16 theta_m^4 = sum (-1)^(a.b'+b.a') theta_n^4: max relative error {rel:.1e}")
z8 = np.exp(1j * np.pi / 4)
qq = np.exp(-np.pi)
th3 = sum(qq ** (n * n) for n in range(-30, 31))
th4 = sum((-1) ** n * qq ** (n * n) for n in range(-30, 31))
yy = np.array([(u, v) for u in range(-16, 17) for v in range(-16, 17)])
gw = np.exp(-np.pi * (yy ** 2).sum(1) / 4)
for m, nm in zip(fz, ("120", "10", "6")):
    cm, tabs = fz[m]
    psi = [[np.sum(z8 ** np.array(tabs[j])[yy[:, 0] % 4, yy[:, 1] % 4] * gw * ((yy[:, 0] % 2 == c0) & (yy[:, 1] % 2 == c1)))
            for (c0, c1) in ((0, 0), (1, 0), (0, 1), (1, 1))] for j in range(4)]
    F = z8 ** cm * sum(np.prod([psi[j][c[2 * j] + 2 * c[2 * j + 1]] for j in range(4)]) for c in codeZ)
    print(f"    (h) orbit {nm}: F = {F.real:.12f} {F.imag:+.1e}i; F/(th3^4 th4^4) = {(F / (th3 * th4) ** 4).real:.12f},"
          f" F/th3^8 = {(F / th3 ** 8).real:.12f}; th3^4/th4^4 = {(th3 / th4) ** 4:.12f}")
Jv0, f40, _ = schottky(1j * np.eye(4))
print(f"    i 1_4:    J = {abs(Jv0):.2e}, f4 = {f40.real:.12f}")

# other frames of 2 I_4 (enumeration as in frames_gaussian_e8.py)
Gs = [(a, b) for a in range(-1, 2) for b in range(-1, 2)]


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
            rr = target - sum(nrm(W[i + 1][t]) for t in range(i + 1))
            if rr >= 0:
                fill(i + 1, i + 1, rr)
            return
        for w in Gs:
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


frames = enum(4)
assert len(frames) == 5760
step = 1 if "--all" in sys.argv else 96
stats = {True: [], False: []}
for W in frames[::step]:
    Wr = np.array([[W[i][j][0] for j in range(4)] for i in range(4)])
    Wi = np.array([[W[i][j][1] for j in range(4)] for i in range(4)])
    S1 = gram_from_frame(Er, Ei, 2 * Wr, 2 * Wi)
    even = all(S1[k, k] % 2 == 0 for k in range(8))
    Jv1, f41, _ = schottky(period(S1))
    stats[even].append(abs(Jv1 / f41 ** 2) if not even else (Jv1 / f41 ** 2).real)
print(f"    {len(stats[False])} realised frames (odd S): max |J/f4^2| = {max(stats[False]):.2e}")
print(f"    {len(stats[True])} E8-type frames (even S): J/f4^2 in [{min(stats[True]):.15f}, {max(stats[True]):.15f}]")
