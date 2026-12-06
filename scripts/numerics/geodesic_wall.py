r"""S51 stage 12(F) (R5): the real-quadratic twin of the Heegner wall. Closed-geodesic periods at 11, 37, 389 by
exact modular symbols. Needs mpmath (it loads stage 12(B)'s `mazur_tate.py`, which loads stage 7's
`eisenstein_split.py`; about 25 seconds in all).

Objects. N = 11, 37, 389; f the newform of 11a1, 37a1, 389a1; [r] = phi^+({oo, r}) its primitive integer plus modular
symbol (stage 7, `mazur_tate.symbol`). D > 0 a fundamental discriminant with N not dividing D and D a square modulo
4N (N split in Q(sqrt D)); beta with beta^2 = D (mod 4N), fixed. For each narrow (proper) class of binary quadratic
forms of discriminant D, a form Q = [A, B, C] in it with N | A and B = beta (mod 2N) (found by an SL2(Z) search from
a Gauss-reduced form of the class). Its automorph
    gamma_Q = [[(t - Bu)/2, -Cu], [Au, (t + Bu)/2]] in Gamma_0(N),   t^2 - D u^2 = 4 (t, u > 0 least),
moves a point once round the closed geodesic of Q on X_0(N). The period of f along it is the modular symbol
{oo, gamma_Q oo} (the homomorphism gamma -> int_tau^{gamma tau} 2 pi i f(z) dz is independent of tau), and its
plus part is p(Q) = [(t - Bu)/(2Au)], an integer. The class sum (the trivial genus character) is
    P_D = sum over the narrow classes of p(Q).
Popa (2006, [memory]; the case h = 1 checked to 30 digits at 11a1 in S48 8(c)) gives
P_D^2 = sqrt(D) L(f, 1) L(f x chi_D, 1) for the complex periods, and with a genus character chi = chi_{D1, D2}
(D = D1 D2) the product L(f x chi_{D1}, 1) L(f x chi_{D2}, 1). For a real quadratic field in which N splits, the
sign of L(E/K, s) is +1, so the periods see central values, not derivatives.

Asserted, exactly (integers):
A. The narrow class numbers h+ (cycles of Gauss-reduced forms) and the norm of the fundamental unit, against the
   known values h+(12) = 2, h+(40) = 2 (norm -1, h = 2), h+(60) = 4 (h = 2); every gamma_Q is in Gamma_0(N), of
   determinant 1.
B. 11a1 (rank 0): P_D = -10 (P_D / Omega) with S48's values of P_D / Omega at the 13 discriminants of stage 8(c)
   (the symbol unit is -Omega/10); P_D != 0 at every tested D.
C. 37a1 (rank 1) and 389a1 (rank 2): P_D = 0 at every tested D (at least 10 each). When h = 1 the single period p(Q)
   is 0; when h = 2 (D = 40, 65, 85, 104 at 37; 65, 85 at 389) the two periods are p and -p with p != 0, so the
   genus-twisted sum 2p is not 0 (Popa: L(f x chi_{D1}, 1) L(f x chi_{D2}, 1) != 0), and only the trivial
   character vanishes. This is L(f, 1) = 0 seen on every real quadratic field at once.
"""
import contextlib
import importlib.util
import io
import os
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("mazur_tate", os.path.join(HERE, "mazur_tate.py"))
MT = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(MT)

DMAX = 220


def egcd(x, y):
    if y == 0:
        return (1, 0, x)
    u, v, g = egcd(y, x % y)
    return (v, u - (x // y) * v, g)


def fundamental(D):
    if D % 4 == 1:
        m = D
    elif D % 16 in (8, 12):
        m = D // 4
    else:
        return False
    return all(m % (p * p) for p in range(2, isqrt(m) + 1))


def pell(D):
    """the least t, u > 0 with t^2 - D u^2 = +-4, and the sign (the norm of the fundamental unit)."""
    u = 1
    while True:
        for s in (-4, 4):
            v = D * u * u + s
            t = isqrt(v)
            if t * t == v:
                return t, u, (1 if s == 4 else -1)
        u += 1


def narrow_classes(D):
    """the cycles of Gauss-reduced primitive forms (a, b, c), b^2 - 4ac = D: 0 < b < sqrt D,
    sqrt D - b < 2|a| < sqrt D + b. Each cycle is one narrow class."""
    r = isqrt(D)
    red = set()
    for b in range(1, r + 1):
        if (D - b * b) % 4:
            continue
        n = (D - b * b) // 4                                   # -ac
        for a0 in range(1, n + 1):
            if n % a0:
                continue
            x = 2 * a0
            if (x + b) ** 2 > D and (x < b or (x - b) ** 2 < D):
                for a in (a0, -a0):
                    c = -n // a
                    if gcd(gcd(a0, b), abs(c)) == 1:
                        red.add((a, b, c))

    def rho(f):
        a, b, c = f
        m = 2 * abs(c)
        bp = r - ((r + b) % m)                                 # b' = -b (mod 2|c|), sqrt D - 2|c| < b' < sqrt D
        return (c, bp, (bp * bp - D) // (4 * c))

    seen, cycles = set(), []
    for f in sorted(red):
        if f in seen:
            continue
        cyc, g = [], f
        while g not in seen:
            assert g in red, (D, g)
            cyc.append(g); seen.add(g); g = rho(g)
        assert g == f
        cycles.append(cyc)
    return cycles


def heegner_form(form, N, beta):
    """an SL2(Z)-transform [A', B', C'] of `form` with N | A' and B' = beta (mod 2N)."""
    A, B, C = form
    D = B * B - 4 * A * C
    for R in range(1, 400):
        for al in range(-R, R + 1):
            for ga in range(-R, R + 1):
                if max(abs(al), abs(ga)) != R or gcd(abs(al), abs(ga)) != 1:
                    continue
                val = A * al * al + B * al * ga + C * ga * ga
                if val == 0 or val % N:
                    continue
                be, de, _ = egcd(al, ga)                       # al be + ga de = 1; g = [[al, -de], [ga, be]]
                bb = 2 * A * al * (-de) + B * (al * be - de * ga) + 2 * C * ga * be
                if (bb - beta) % (2 * N) == 0:
                    return (val, bb, (bb * bb - D) // (4 * val))
    raise AssertionError((form, N))


def plus_period(N, idx, phi, Q, t, u):
    A, B, C = Q
    g = ((t - B * u) // 2, -C * u, A * u, (t + B * u) // 2)
    assert (t - B * u) % 2 == 0 and g[0] * g[3] - g[1] * g[2] == 1 and g[2] % N == 0        # A
    num, den = g[0], g[2]
    if den < 0:
        num, den = -num, -den
    assert gcd(abs(num), den) == 1
    return MT.symbol(N, idx, phi, num, den)


for D, hp, nm in ((12, 2, 1), (40, 2, -1), (60, 4, 1), (5, 1, -1), (65, 2, -1)):
    assert len(narrow_classes(D)) == hp and pell(D)[2] == nm                                # A

S48 = {5: 1, 12: 1, 37: 1, 53: 2, 56: -2, 69: 3, 92: 1, 93: -1, 133: 2, 141: -2, 152: 2, 188: 2, 213: 1}
TABLE = {}
for name, (N, res, ainv, rank) in MT.CURVES.items():
    phi, idx = res["phi"][name], res["idx"]
    rows = []
    for D in range(5, DMAX):
        if not fundamental(D) or D % N == 0:
            continue
        betas = [b for b in range(2 * N) if (b * b - D) % (4 * N) == 0]
        if not betas:
            continue
        t, u, nm = pell(D)
        if nm == -1:
            t, u = (t * t + D * u * u) // 2, t * u                   # the square of the unit: norm +1
        assert t * t - D * u * u == 4
        cls = narrow_classes(D)
        per = [plus_period(N, idx, phi, heegner_form(c[0], N, betas[0]), t, u) for c in cls]
        rows.append((D, len(cls), nm, sum(per), per))
    TABLE[name] = rows
    print("%s (rank %d): (D, h+, norm of the unit, P_D, the periods p(Q) by narrow class)" % (name, rank))
    for r in rows:
        print("   ", r)

r11 = {D: P for D, _, _, P, _ in TABLE["11a1"]}
assert all(r11[D] == -10 * v for D, v in S48.items())                                     # B: S48, exactly
assert all(P != 0 for P in r11.values())                                                  # B
for name in ("37a1", "389a1"):
    rows = TABLE[name]
    assert len(rows) >= 10 and all(P == 0 for _, _, _, P, _ in rows)                        # C: the wall
    for D, hp, nm, P, per in rows:
        if hp == 1:
            assert per == [0]                                                               # C: h = 1
    twisted = [(D, per) for D, hp, nm, P, per in rows if nm == -1 and hp == 2]
    assert twisted and all(per[0] == -per[1] != 0 for _, per in twisted)                    # C: chi != 1
    print("%s: P_D = 0 at all %d discriminants; genus-twisted sums at h = 2: %s"
          % (name, len(rows), [(D, per[0] - per[1]) for D, per in twisted]))
assert [D for D, hp, nm, P, per in TABLE["37a1"] if nm == -1 and hp == 2] == [40, 65, 85, 104]
assert [D for D, hp, nm, P, per in TABLE["389a1"] if nm == -1 and hp == 2] == [65, 85]
print("all assertions passed")
