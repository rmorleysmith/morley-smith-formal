r"""S51 stage 12(C)(i) (R5): the p-adic L-functions of 11a1, 37a1, 389a1 at good ordinary primes, and their order
of vanishing at T = 0.

Needs mpmath (it loads stage 12(B)'s `mazur_tate.py`, which loads stage 7's `eisenstein_split.py`; their assertions
run first; about 20 seconds in all).

Objects. [r] = phi_E^+({oo, r}), stage 7's primitive integer plus modular symbol, by Manin's trick (`mazur_tate.symbol`).
p a prime of good ordinary reduction (p does not divide N, p does not divide a_p), alpha in Z_p the unit root of
x^2 - a_p x + p (alpha = a_p mod p). The Mazur-Swinnerton-Dyer measure on Z_p^x (Mazur, Tate and Teitelbaum, Invent.
Math. 84 (1986), [memory] for the normalisation):
    mu(a + p^n Z_p) = alpha^(-n) [a/p^n] - alpha^(-n-1) [a/p^(n-1)]      (n >= 1, p not dividing a),
and the p-adic L-function L_p(E, T) = int_{Z_p^x} (1 + T)^{log_gamma <x>} d mu(x), gamma = 1 + p, <x> = x / omega(x)
(omega the Teichmueller character). Over Z_p (the symbols are integers and alpha is a unit) L_p lies in
Lambda = Z_p[[T]].

Exact finite computation. The function x -> (1 + T)^{log_gamma <x>} modulo w_{n-1}(T) = (1 + T)^(p^(n-1)) - 1 depends
only on x mod p^n; so, with x = omega(a) gamma^j,
    L_p(E, T) = sum_{j < p^(n-1)} c_j (1 + T)^j   (mod w_{n-1}(T) Lambda),   c_j = sum_{a=1}^{p-1} mu(omega(a) gamma^j + p^n).
For k <= 2 and p odd the coefficient of T^k in w_{n-1}(T) g(T) is divisible by p^(n-1) for every g in Lambda, so the
first three coefficients a_0, a_1, a_2 of L_p(E, T) = sum a_k T^k are known exactly modulo p^(n-1). All arithmetic is
in integers modulo p^M, M = n + 3.

Asserted, exactly (integers):
A. The distribution relation mu(a + p^k) = sum_{b = a mod p^k} mu(b + p^(k+1)) at every level k < n (it is the Hecke
   relation at p on the symbols with denominator p^k), and alpha^2 - a_p alpha + p = 0 mod p^M.
B. a_0 = (1 - 1/alpha)^2 [0] (the interpolation property at the trivial character), mod p^(n-1).
C. 11a1 (rank 0): a_0 != 0 mod p^(n-1) at every good ordinary p < PMAX: the order of L_p at T = 0 is 0.
D. 37a1 (rank 1): a_0 = 0 and a_1 != 0 mod p^(n-1): the order is exactly 1.
E. 389a1 (rank 2): a_0 = 0, a_1 = 0 mod p^(n-1) (as the functional equation with sign +1 forces), and
   a_2 != 0 mod p^(n-1): the order is at most 2, and with a_1 = 0 exactly 2.
F. Residual irreducibility: for each tested p there is a prime l (not dividing pN) with a_l != 1 + l (mod p). For a
   semistable curve a reducible rho-bar_{E,p} has semisimplification 1 + chi_p, so a_l = 1 + l (mod p) for every
   such l [hand]; the check rules that out. 11a1 at p = 5 is the exception (its rational 5-torsion), and is reported.
"""
import contextlib
import importlib.util
import io
import os
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("mazur_tate", os.path.join(HERE, "mazur_tate.py"))
MT = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(MT)
ES = MT.ES

PMAX = 14
LEVEL = {3: 7, 5: 5, 7: 4, 11: 3, 13: 3}           # n: symbols with denominator p^n; a_0, a_1, a_2 exact mod p^(n-1)


def unit_root(ap, p, M):
    mod = p ** M
    x = ap % p
    for _ in range(M + 2):
        x = (x - (x * x - ap * x + p) * pow(2 * x - ap, -1, mod)) % mod
    assert (x * x - ap * x + p) % mod == 0 and x % p                                       # A
    return x


def val(x, p, cap):
    if x % p ** cap == 0:
        return cap
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def padic_L(N, idx, phi, p, ap, n):
    """The first three coefficients of L_p(E, T) modulo p^(n-1), with the checks A and B."""
    M = n + 3
    mod = p ** M
    al = unit_root(ap, p, M)
    ainv = pow(al, -1, mod)
    sym = {k: {a: MT.symbol(N, idx, phi, a, p ** k) for a in range(p ** k)} for k in range(n + 1)}

    def mu(a, k):
        return (pow(ainv, k, mod) * sym[k][a % p ** k] - pow(ainv, k + 1, mod) * sym[k - 1][a % p ** (k - 1)]) % mod

    for k in range(1, n):                                                                   # A: distribution
        for a in range(1, p ** k):
            if a % p:
                assert mu(a, k) == sum(mu(a + t * p ** k, k + 1) for t in range(p)) % mod, (N, p, k, a)
    pn = p ** n
    gam = 1 + p
    c = [0] * p ** (n - 1)
    g = 1
    for j in range(p ** (n - 1)):
        for a in range(1, p):
            c[j] += mu(pow(a, p ** (n - 1), pn) * g % pn, n)
        g = g * gam % pn
    prec = p ** (n - 1)
    coef = [sum(c[j] * comb(j, k) for j in range(len(c))) % prec for k in range(3)]
    zero = sym[0][0]
    assert coef[0] == (1 - ainv) ** 2 * zero % prec                                       # B: interpolation
    return al % p, coef


def irreducible_witness(ainv, N, p):
    for l in MT.primes(200):
        if l == p or N % l == 0:
            continue
        al = l + 1 - ES.count(ainv, l)
        if (al - 1 - l) % p:
            return l, al
    return None


RANK = {"11a1": 0, "37a1": 1, "389a1": 2}
TABLE = []
for name, (N, res, ainv, rank) in MT.CURVES.items():
    phi, idx = res["phi"][name], res["idx"]
    for p in [q for q in MT.primes(PMAX) if q > 2 and N % q]:
        ap = p + 1 - ES.count(ainv, p)
        if ap % p == 0:
            print("%s, p = %d: a_p = %d, supersingular, skipped" % (name, p, ap), flush=True)
            continue
        n = LEVEL[p]
        alp, (a0, a1, a2) = padic_L(N, idx, phi, p, ap, n)
        cap = n - 1
        v = [val(x, p, cap) for x in (a0, a1, a2)]
        order = next((k for k in range(3) if v[k] < cap), None)
        wit = irreducible_witness(ainv, N, p)
        TABLE.append((name, p, ap, n, v, order, wit))
        print("%s, p = %d: a_p = %d, alpha = %d mod p, precision p^%d; v_p(a_0, a_1, a_2) = %s (%d means 0 to the "
              "precision); order of L_p at T = 0: %s; irreducibility witness (l, a_l): %s"
              % (name, p, ap, alp, cap, v, cap, order, wit), flush=True)
        if rank == 0:
            assert v[0] < cap                                                              # C
        if rank == 1:
            assert a0 == 0 and v[1] < cap                                                  # D
        if rank == 2:
            assert a0 == 0 and a1 == 0 and v[2] < cap                                      # E
        if not (name == "11a1" and p == 5):
            assert wit is not None, (name, p)                                              # F
        else:
            assert wit is None                                                             # F: 11a1 mod 5 reducible
        assert order == RANK[name]

p389 = [t[1] for t in TABLE if t[0] == "389a1"]
print("389a1: the p-adic L-function vanishes to order exactly 2 at p = %s, with rho-bar irreducible at each" % p389)
print("all assertions passed")
