"""S42 stage 10: the worked numbers quoted in docs/DICTIONARY.md. Standard library, exact.

Asserts:
A. Automorphic induction (CM form): psi((alpha)) = alpha^2 for alpha = 1 mod 2 (a odd, b even;
   generator unique up to sign) and eta(4z)^6 = q prod (1 - q^{4n})^6 = (1/2) sum_{alpha = 1 mod 2}
   alpha^2 q^{N alpha}, coefficients n <= 400.
B. Frobenius, weight, infinity type: at p = 5, the primary prime pi = -1 + 2i (pi = 1 mod (1+i)^3);
   psi(pi) = -3 - 4i, psi(pi bar) = -3 + 4i; trace -6 = a_5, determinant 25 = p^2, |psi(pi)| = p
   (weight 2). For every prime p < 1000: a_p = 0 if p = 3 mod 4, |a_p| <= 2p otherwise (Deligne's
   bound for weight 2: two eigenvalues of absolute value p^{2/2}).
C. Conductor: psi is defined modulo (2) (units = 1 mod 2 are +-1, and (-alpha)^2 = alpha^2) but not
   modulo (1+i) (i alpha has square -alpha^2); level |d_K| N(2) = 4 * 4 = 16.
D. Artin factorisation for K = Q(i): the number of ideals of norm n is (1 * chi_-4)(n) = r_2(n)/4,
   n <= 400, i.e. zeta_K = zeta * L(chi_-4).
E. Tate twist: #P^m(F_p) = 1 + p + ... + p^m for small p, m (by counting lines), the eigenvalue p on
   Q(-1) = H^2(P^1).
F. Mumford-Tate (Hodge group) of T: the norm-one torus z in U(1) acts on T_C = C omega + C omega-bar by
   z, z^{-1}. Its invariants: none in T, 2 in T (x) T, and in H^4(X x X) = 2 + 400 + (NS (x) T: 0)
   + (T (x) T: 2) = 404, the count of stage 9(d). For a generic K3 (Hodge group SO(T), rank T = 21),
   T (x) T has a single invariant (the form), so 2 + 1 + 1 = 4.
"""
from fractions import Fraction
from itertools import product

NMAX = 400

# A. eta(4z)^6 against the theta series of psi.
eta = [0] * (NMAX + 1)                               # q * prod (1 - q^{4n})^6
poly = [0] * (NMAX + 1)
poly[0] = 1
for n in range(1, NMAX // 4 + 1):
    for _ in range(6):
        for m in range(NMAX, 4 * n - 1, -1):
            poly[m] -= poly[m - 4 * n]
for m in range(NMAX):
    eta[m + 1] = poly[m]

theta = [0] * (NMAX + 1)                             # sum over alpha = a + bi, a odd, b even, of alpha^2
R = int(NMAX ** 0.5) + 1
for a, b in product(range(-R, R + 1), repeat=2):
    if a % 2 == 1 and b % 2 == 0 and a * a + b * b <= NMAX:
        sq = (a * a - b * b, 2 * a * b)              # alpha^2 = (a^2 - b^2) + 2ab i
        theta[a * a + b * b] += sq[0]
im = [0] * (NMAX + 1)
for a, b in product(range(-R, R + 1), repeat=2):
    if a % 2 == 1 and b % 2 == 0 and a * a + b * b <= NMAX:
        im[a * a + b * b] += 2 * a * b
assert all(v == 0 for v in im)                       # the imaginary parts cancel (alpha -> alpha-bar)
assert all(theta[n] % 2 == 0 for n in range(NMAX + 1))
assert [theta[n] // 2 for n in range(NMAX + 1)] == eta, "eta(4z)^6 != theta_psi / 2"
assert eta[1] == 1 and eta[5] == -6 and eta[9] == 9 and eta[13] == 10

# B. Frobenius at p = 5 and Deligne's bound.
def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


pi = (-1, 2)
assert ((pi[0] - 1) % 2 == 0 and pi[1] % 2 == 0)      # pi = 1 mod 2
# primary: pi - 1 divisible by (1+i)^3 = -2 + 2i, i.e. (pi - 1)(-2 - 2i)/8 is a Gaussian integer
d = gmul((pi[0] - 1, pi[1]), (-2, -2))
assert d[0] % 8 == 0 and d[1] % 8 == 0
psi_pi = gmul(pi, pi)
psi_pib = gmul((pi[0], -pi[1]), (pi[0], -pi[1]))
assert psi_pi == (-3, -4) and psi_pib == (-3, 4)
assert psi_pi[0] + psi_pib[0] == -6 == eta[5]                    # trace = a_5
assert gmul(psi_pi, psi_pib) == (25, 0)                          # det = p^2
assert psi_pi[0] ** 2 + psi_pi[1] ** 2 == 25                     # |psi(pi)|^2 = p^2


def primes(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = [False] * len(s[i * i::i])
    return [i for i in range(n + 1) if s[i]]


# coefficients of eta(4z)^6 up to 1000 for the bound
N2 = 1000
poly = [0] * (N2 + 1)
poly[0] = 1
for n in range(1, N2 // 4 + 1):
    for _ in range(6):
        for m in range(N2, 4 * n - 1, -1):
            poly[m] -= poly[m - 4 * n]
ap = {p: poly[p - 1] for p in primes(N2)}
for p, a in ap.items():
    if p % 4 == 3 or p == 2:
        assert a == 0, (p, a)
    else:
        assert a != 0 and abs(a) <= 2 * p, (p, a)
        assert a % 2 == 0                                         # a_p = 2 Re(pi^2) = 2(x^2 - y^2)

# C. Conductor.
units = [(1, 0), (-1, 0), (0, 1), (0, -1)]
one_mod_2 = [u for u in units if (u[0] - 1) % 2 == 0 and u[1] % 2 == 0]
assert one_mod_2 == [(1, 0), (-1, 0)]
alpha = (3, 2)
assert gmul(alpha, alpha) == gmul((-3, -2), (-3, -2))             # +-alpha: same square
ia = gmul((0, 1), alpha)
assert gmul(ia, ia) == tuple(-x for x in gmul(alpha, alpha))      # i alpha: square negated
assert 4 * 4 == 16

# D. Artin factorisation for Q(i).
def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


r2 = [0] * (NMAX + 1)
for a, b in product(range(-R, R + 1), repeat=2):
    if a * a + b * b <= NMAX:
        r2[a * a + b * b] += 1
for n in range(1, NMAX + 1):
    assert r2[n] == 4 * sum(chi4(k) for k in range(1, n + 1) if n % k == 0), n

# E. Tate twist: points of projective space over F_p by brute force.
for p in (2, 3, 5):
    for m in (1, 2):
        pts = set()
        for v in product(range(p), repeat=m + 1):
            if any(v):
                k = next(x for x in v if x)
                inv = pow(k, -1, p)
                pts.add(tuple(x * inv % p for x in v))
        assert len(pts) == sum(p ** j for j in range(m + 1)), (p, m)

# F. Mumford-Tate: torus characters (exponents of z) on each piece, and the invariants.
T = [1, -1]                                        # omega, omega-bar
NS = [0] * 20
H0, H4 = [0], [0]


def tensor(a, b):
    return [x + y for x in a for y in b]


def invariants(chars):
    return sum(1 for c in chars if c == 0)


assert invariants(T) == 0
assert invariants(tensor(T, T)) == 2
pieces = [tensor(H0, H4) + tensor(H4, H0), tensor(NS, NS), tensor(NS, T) + tensor(T, NS), tensor(T, T)]
assert [invariants(c) for c in pieces] == [2, 400, 0, 2]
assert sum(invariants(c) for c in pieces) == 404
assert sum(len(c) for c in pieces) == 486
assert 2 + 1 * 1 + 1 == 4                          # generic K3: rho = 1, End_Hdg(T) = Q

print("A. eta(4z)^6 = theta_psi/2 up to q^%d: 1, -6, 9, 10 at n = 1, 5, 9, 13" % NMAX)
print("B. p = 5: pi = -1+2i, psi(pi) = -3-4i, trace -6, det 25; Deligne bound for p < %d" % N2)
print("C. conductor (2): level 16")
print("D. zeta_Q(i) = zeta L(chi_-4): r_2(n) = 4(1*chi_-4)(n), n <= %d" % NMAX)
print("E. #P^m(F_p) = 1 + p + ... + p^m")
print("F. Hodge-group invariants on H^4(X x X): 2 + 400 + 0 + 2 = 404 of 486")
print("all assertions passed")
