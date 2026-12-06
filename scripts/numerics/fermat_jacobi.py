"""S42 stage 6(b): Jacobi sums count the points of the Fermat quartic and give the Hecke character psi.

X : x^4 + y^4 + z^4 + w^4 = 0 in P^3. For a prime p = 1 mod 4 let chi be a character of order 4 on
F_p^x (chi(g) = i for a primitive root g), with values in Z[i]. Gauss sums g(chi^a) = sum chi^a(t) e^(2 pi i t/p),
Jacobi sums J(chi^a, chi^b) = sum_{x + y = 1} chi^a(x) chi^b(y). Weil (1949):

  #X(F_p) = 1 + p + p^2 + sum_{a in A} j(a),   j(a) = (1/p) g(chi^a1) g(chi^a2) g(chi^a3) g(chi^a4),

A = the 21 characters of stage 6(a). Since g(chi^r) g(chi^s) = J(chi^r, chi^s) g(chi^(r+s)) when r + s != 0 and
g(chi^r) g(chi^-r) = chi^r(-1) p, every j(a) is an exact Gaussian integer:
  j(a) = J(chi^a1, chi^a2) J(chi^a3, chi^a4) chi^(a1+a2)(-1)    if a1 + a2 != 0 mod 4,
  j(a) = chi^a1(-1) chi^a3(-1) p                                 otherwise.

Asserts (exact arithmetic in Z[i], all odd p < 200):
A. For p = 1 mod 4 the Jacobi-sum formula equals the point count (convolution of the law of x^4);
   |j(a)|^2 = p^2 for all 21 characters. For p = 3 mod 4, x^4 and x^2 take the same values, X(F_p) is the
   split quadric and #X(F_p) = (p + 1)^2.
B. Weil and TauCeti: pi = -chi(-1) J(chi, chi) has norm p and is primary (pi = 1 mod (1 + i)^3), and chi is
   the quartic residue symbol at pi: g^((p-1)/4) = i mod pi. Then
     j(1,1,1,1) = J(chi, chi)^2 = pi^2 = psi(pi),   j(3,3,3,3) = conj,
   psi(alpha) = lambda(alpha) alpha^2 the Hecke character of eta(4z)^6, and
     j(1,1,1,1) + j(3,3,3,3) = a_p(eta(4z)^6)   (coefficients from q prod (1 - q^(4n))^6).
C. The 19 characters of level 2 give j(a) = p zeta with zeta in {1, i, -1, -i}, and
     sum over level 2 of j(a) = p (4 + 3 chi_-4(p) + 6 chi_8(p) + 6 chi_-8(p)),
   the trace of Frobenius on NS(X) minus the hyperplane class, with S41's multiplicities 5, 3, 6, 6 of
   1, chi_-4, chi_8, chi_-8 (fermat_quartic_ns.py). So for every odd p < 200:
     #X(F_p) = 1 + p^2 + p (5 + 3 chi_-4(p) + 6 chi_8(p) + 6 chi_-8(p)) + a_p(eta(4z)^6).
"""
from itertools import product
from math import isqrt

def is_prime(n): return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
PRIMES = [p for p in range(3, 200) if is_prime(p)]

# ---------------------------------------------------------------- Gaussian integers as pairs
def gmul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
def gadd(u, v): return (u[0] + v[0], u[1] + v[1])
def gconj(u): return (u[0], -u[1])
def gnorm(u): return u[0] * u[0] + u[1] * u[1]
IPOW = [(1, 0), (0, 1), (-1, 0), (0, -1)]                # i^0, i^1, i^2, i^3
def gdiv_exact(u, v):                                   # u / v if it lies in Z[i], else None
    n = gnorm(v); q = gmul(u, gconj(v))
    return (q[0] // n, q[1] // n) if q[0] % n == 0 and q[1] % n == 0 else None
def is_primary(u):                                      # u = 1 mod (1 + i)^3 = -2 + 2i
    return gdiv_exact((u[0] - 1, u[1]), (-2, 2)) is not None

# ---------------------------------------------------------------- point counts
def count_points(p):
    dist = [0] * p
    for x in range(p):
        dist[pow(x, 4, p)] += 1
    d2 = [0] * p
    for u in range(p):
        if dist[u]:
            for v in range(p):
                if dist[v]:
                    d2[(u + v) % p] += dist[u] * dist[v]
    n_aff = sum(d2[u] * d2[(-u) % p] for u in range(p))
    return (n_aff - 1) // (p - 1)

# ---------------------------------------------------------------- eta(4z)^6 and the Dirichlet characters
N = 200
eta = [0] * (N + 1); eta[1] = 1                          # q prod (1 - q^(4n))^6
for n in range(1, N // 4 + 1):
    for _ in range(6):
        for k in range(N, 4 * n, -1):
            eta[k] -= eta[k - 4 * n]
def chi_m4(n): return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
def chi_8(n): return {1: 1, 7: 1, 3: -1, 5: -1}.get(n % 8, 0)
def chi_m8(n): return {1: 1, 3: 1, 5: -1, 7: -1}.get(n % 8, 0)

# ---------------------------------------------------------------- the 21 characters
CHARS = [a for a in product((1, 2, 3), repeat=4) if sum(a) % 4 == 0]
assert len(CHARS) == 21
def level(a): return sum(a) // 4

def primitive_root(p):
    fac = [q for q in range(2, p) if (p - 1) % q == 0 and is_prime(q)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fac))

checked = 0
for p in PRIMES:
    total = count_points(p)
    if p % 4 == 3:
        assert total == (p + 1) ** 2, p                 # A, the split quadric
    else:
        g = primitive_root(p)
        ind = [0] * p
        x = 1
        for k in range(p - 1):
            ind[x] = k; x = x * g % p
        def chi_pow(r, t): return IPOW[(r * ind[t]) % 4]   # chi^r(t), t != 0
        def jacobi(r, s):
            c = [0, 0, 0, 0]
            for t in range(2, p):                       # t != 0, 1
                c[(r * ind[t] + s * ind[(1 - t) % p]) % 4] += 1
            return (c[0] - c[2], c[1] - c[3])
        J = {(r, s): jacobi(r, s) for r in (1, 2, 3) for s in (1, 2, 3)}
        m1 = p - 1                                      # -1 in F_p
        def j_of(a):
            a1, a2, a3, a4 = a
            if (a1 + a2) % 4:
                return gmul(gmul(J[a1, a2], J[a3, a4]), chi_pow((a1 + a2) % 4, m1))
            return gmul(gmul(chi_pow(a1, m1), chi_pow(a3, m1)), (p, 0))
        js = {a: j_of(a) for a in CHARS}
        assert all(gnorm(v) == p * p for v in js.values())
        s = (0, 0)
        for v in js.values():
            s = gadd(s, v)
        assert s[1] == 0 and total == 1 + p + p * p + s[0], p                       # A
        # B. the primary prime and psi
        Jcc = J[1, 1]
        pi = gmul(gmul((-1, 0), chi_pow(1, m1)), Jcc)
        assert gnorm(pi) == p and is_primary(pi), p
        e = pow(g, (p - 1) // 4, p)                     # chi(g) = i  <=>  g^((p-1)/4) = i mod pi
        assert gdiv_exact((e, -1), pi) is not None, p
        assert js[1, 1, 1, 1] == gmul(Jcc, Jcc) == gmul(pi, pi), p
        lam = 1 if (pi[0] % 2 == 1 and pi[1] % 2 == 0) else -1
        assert lam == 1                                 # a primary prime is (odd, even)
        assert js[3, 3, 3, 3] == gconj(js[1, 1, 1, 1])
        assert js[1, 1, 1, 1][0] + js[3, 3, 3, 3][0] == eta[p], p
        # C. the level-2 characters
        lev2 = [js[a] for a in CHARS if level(a) == 2]
        assert len(lev2) == 19 and all(v in {(p, 0), (0, p), (-p, 0), (0, -p)} for v in lev2)
        t2 = (0, 0)
        for v in lev2:
            t2 = gadd(t2, v)
        assert t2 == (p * (4 + 3 * chi_m4(p) + 6 * chi_8(p) + 6 * chi_m8(p)), 0), p
    assert total == 1 + p * p + p * (5 + 3 * chi_m4(p) + 6 * chi_8(p) + 6 * chi_m8(p)) + eta[p], p
    checked += 1
print(f"A. #X(F_p) = 1 + p + p^2 + sum of 21 Jacobi-sum terms j(a), |j(a)| = p (p = 1 mod 4); "
      f"(p + 1)^2 (p = 3 mod 4); {checked} odd primes < 200")
print("B. pi = -chi(-1) J(chi, chi) is primary of norm p, chi = (./pi)_4, and "
      "j(1,1,1,1) = J(chi, chi)^2 = pi^2 = psi(pi); j(1,1,1,1) + j(3,3,3,3) = a_p(eta(4z)^6)")
print("C. level 2: j(a) = p * (unit); their sum = p (4 + 3 chi_-4 + 6 chi_8 + 6 chi_-8)(p); so "
      "#X(F_p) = 1 + p^2 + p (5 + 3 chi_-4 + 6 chi_8 + 6 chi_-8)(p) + a_p(eta(4z)^6)")
# a worked example
p = 13
print(f"   p = 13: #X = {count_points(13)}, a_13(eta(4z)^6) = {eta[13]}")
print("all stage 6(b) assertions passed")
