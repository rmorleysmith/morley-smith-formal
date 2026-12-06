r"""S51 stage 12(B) (R5): the Mazur-Tate elements of 11a1, 37a1, 389a1 and the powers of the augmentation ideal.

Needs mpmath (it loads stage 7's `eisenstein_split.py`, whose assertions run first; about 15 seconds).

Objects. phi = phi_E^+: stage 7's primitive integer eigenvector of T_2 (eigenvalue a_2(E)) with iota phi = phi, a
function on the Manin symbols x in P^1(F_N), x = (c : d) standing for the path {g 0, g oo}, g = (a b; c d) in SL_2(Z).
The modular symbol of a cusp r: [r] = phi({oo, r}), written as a sum of Manin symbols by the continued fraction of r
(Manin's trick). For a prime l not dividing N, G = (Z/l)^x (the Galois group of Q(zeta_l)/Q, a -> sigma_a), and the
Mazur-Tate element (Mazur and Tate, Duke Math. J. 54 (1987), [source, P], not yet regraded)
    theta_l = sum_{a in G} [a/l] sigma_a   in Z[G].
I = the augmentation ideal of Z[G] (the kernel of sum c_a sigma_a -> sum c_a). Their conjecture ("weak vanishing"):
theta_l lies in I^r, r = rank E(Q).

Exact test of membership in I^k (k <= 3). G is cyclic of order n = l - 1 with generator g; T = sigma_g - 1. Then
Z[G] = Z[T]/(F), F = (1 + T)^n - 1 = nT + C(n,2)T^2 + ..., I = (T), and theta = sum_j b_j T^j with
b_j = sum_a [a/l] C(k_a, j), a = g^{k_a}. Since I^2 + (F) = (T^2, nT) and I^3 + (F) = (T^3, nT + C(n,2)T^2, nT^2):
    theta in I     iff b_0 = 0;
    theta in I^2   iff also n | b_1;
    theta in I^3   iff also b_2 = (b_1/n) C(n,2) (mod n).
The normalisation of phi (the period lattice, a factor 2 between Omega and the least real period, the Manin constant)
can rescale theta by a power of 2 and by units, so the tests are made locally at each odd prime p | n: in Z_(p)[G],
with p^v || n, theta in I^2 iff p^v | b_1, and in I^3 iff also b_2 = u C(n,2) (mod p^v), u = b_1/n in Z_(p).

Asserted, exactly (integers):
A. [-r] = [r] (the plus part), and the Hecke relation sum_{a=1}^{l-1} [a/l] = (a_l - 2) [0] for every l < LMAX,
   with a_l = l + 1 - #E(F_l) by point counts. This pins the orientation and the decomposition into Manin symbols.
B. 11a1 (rank 0): theta_l is not in I for every l with a_l != 2 (its augmentation is (a_l - 2)[0], [0] != 0).
C. 37a1 (rank 1): theta_l is in I for every l (since [0] = 0, L(E, 1) = 0); it is not in I^2 at some odd p (the
   count is printed): the order is exactly 1 there.
D. 389a1 (rank 2): theta_l is in I^2 (Z_(p)) for every l < LMAX and every odd p | l - 1; it is not in I^3 at some
   (l, p): the order is exactly 2 there. Mazur and Tate's weak vanishing at rank 2, seen on 389a1.
"""
import contextlib
import importlib.util
import io
import os
from math import comb, gcd

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("eisenstein_split", os.path.join(HERE, "eisenstein_split.py"))
ES = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(ES)

LMAX = 400
CURVES = {                                   # name: (level, stage-7 result, Weierstrass coefficients, rank)
    "11a1": (11, ES.res11, (0, -1, 1, -10, -20), 0),
    "37a1": (37, ES.res37, (0, 0, 1, -1, 0), 1),
    "389a1": (389, ES.res389, (0, 1, 1, -2, 0), 2),
}


def primes(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def symbol(N, idx, phi, a, m):
    """[a/m] = phi({oo, a/m}), by the convergents p_k/q_k of a/m: {oo, a/m} = sum_{k >= 0} {p_{k-1}/q_{k-1}, p_k/q_k},
    the k-th path being g{0, oo} with g = ((-1)^(k-1) p_k, p_{k-1}; (-1)^(k-1) q_k, q_{k-1})."""
    a %= m
    pm2, qm2, pm1, qm1 = 0, 1, 1, 0
    x, y = a, m
    total, k = 0, 0
    while y:
        t = x // y
        x, y = y, x - t * y
        p, q = t * pm1 + pm2, t * qm1 + qm2
        s = 1 if k % 2 == 1 else -1                       # (-1)^(k-1)
        assert p * qm1 - pm1 * q == -s or p * qm1 - pm1 * q == s
        c, d = s * q, qm1
        key = 'inf' if c % N == 0 else (d * pow(c, -1, N)) % N
        total += phi[idx[key]]
        pm2, qm2, pm1, qm1 = pm1, qm1, p, q
        k += 1
    assert pm1 * m == a * qm1 or (pm1, qm1) == (a, m)
    return total


def generator(l):
    n = l - 1
    fac = [p for p in range(2, n + 1) if n % p == 0 and all(p % d for d in range(2, int(p ** 0.5) + 1))]
    return next(g for g in range(2, l) if all(pow(g, n // p, l) != 1 for p in fac)) if l > 2 else 1


def order_I(coef, l):
    """For theta = sum_a coef[a] sigma_a in Z[(Z/l)^x]: b_0, and for each odd prime p | l - 1 the largest k <= 3
    with theta in I^k (Z_(p)), as a dict p -> k (b_0 = 0 assumed for k >= 1)."""
    n = l - 1
    g = generator(l)
    klog, t = {}, 1
    for k in range(n):
        klog[t] = k
        t = t * g % l
    b = [sum(coef[a] * comb(klog[a], j) for a in range(1, l)) for j in range(3)]
    out = {}
    for p in [p for p in range(3, n + 1, 2) if n % p == 0 and all(p % d for d in range(2, int(p ** 0.5) + 1))]:
        if b[0] != 0:
            out[p] = 0
            continue
        pv = 1
        while n % (pv * p) == 0:
            pv *= p
        if b[1] % pv:
            out[p] = 1
            continue
        w = n // pv                                        # a unit at p
        u = (b[1] // pv) * pow(w, -1, pv) % pv             # b_1 / n in Z_(p), modulo p^v
        out[p] = 3 if (b[2] - u * comb(n, 2)) % pv == 0 else 2
    return b[0], out


RESULT = {}
for name, (N, res, ainv, rank) in CURVES.items():
    phi, idx = res["phi"][name], res["idx"]
    zero = symbol(N, idx, phi, 0, 1)                       # [0] = phi({oo, 0})
    assert zero == -phi[idx['inf']]
    stats = {"notI": 0, "I": 0, "orders": {}}
    for l in primes(LMAX):
        if N % l == 0:
            continue
        coef = {a: symbol(N, idx, phi, a, l) for a in range(1, l)}
        assert all(coef[a] == coef[l - a] for a in range(1, l))                        # A: plus part
        al = l + 1 - ES.count(ainv, l)
        assert sum(coef.values()) == (al - 2) * zero, (name, l)                        # A: Hecke relation
        b0, orders = order_I(coef, l)
        if b0 != 0:
            stats["notI"] += 1
        else:
            stats["I"] += 1
        for p, k in orders.items():
            stats["orders"][k] = stats["orders"].get(k, 0) + 1
            RESULT.setdefault(name, []).append((l, p, k))
        if rank == 0:
            assert (b0 != 0) == (al != 2)                                              # B
        if rank >= 1:
            assert b0 == 0                                                             # C, D: theta in I
        if rank == 2:
            assert all(k >= 2 for k in orders.values()), (l, orders)                   # D: theta in I^2
    print("%s (rank %d): [0] = %d; over the primes l < %d: theta_l not in I for %d, in I for %d; at the odd p | l - 1,"
          " the largest k <= 3 with theta in I^k (Z_(p)): %s"
          % (name, rank, zero, LMAX, stats["notI"], stats["I"], dict(sorted(stats["orders"].items()))), flush=True)
    if rank == 1:
        assert stats["orders"].get(1, 0) > 0 and 0 not in stats["orders"]              # C: exactly 1 somewhere
    if rank == 2:
        assert stats["orders"].get(2, 0) > 0 and min(stats["orders"]) == 2             # D: exactly 2 somewhere
ex = [t for t in RESULT["389a1"] if t[2] == 2][:6]
ex37 = [t for t in RESULT["37a1"] if t[2] == 1][:6]
print("examples (l, p, k): 37a1 order exactly 1 at %s; 389a1 order exactly 2 at %s" % (ex37, ex))
print("all assertions passed")
