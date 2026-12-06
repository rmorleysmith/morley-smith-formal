"""S41 stage 4b: Euler factors of T (x) T for the Fermat quartic.

T is the transcendental part of H^2(X), X : x^4 + y^4 + z^4 + w^4 = 0. At an odd prime p, Frobenius on T
has trace a_p = a_p(eta(4z)^6) and determinant chi_{-4}(p) p^2. Claim, at every odd p:

    det(1 - X Frob | T (x) T) = L_p(psi^2, X) * (1 - p^2 X)(1 - chi_{-4}(p) p^2 X),

i.e. L(T (x) T, s) = L(psi^2, s) zeta(s - 2) L(chi_{-4}, s - 2) up to the factor at 2, where psi is the
Hecke character of Q(i) with psi((alpha)) = alpha^2 for alpha = 1 (mod 2) (stage 3). The left side is
computed from a_p alone (power sums tr((A (x) A)^n) = tr(A^n)^2 and Newton's identities); the right side
from Gaussian integers alone. So zeta(s - 2) gives T (x) T exactly one pole at s = 3 (L(chi_{-4}, 1) = pi/4
and L(psi^2, 3) != 0), the one algebraic class in T (x) T over Q.
"""
from fractions import Fraction

P = 2000
M = P // 4
e = [0] * (M + 1); e[0] = 1                        # eta(4z)^6 = q prod (1 - q^{4n})^6
for _ in range(6):
    for n in range(1, M + 1):
        for i in range(M, n - 1, -1):
            e[i] -= e[i - n]
def a_eta(n): return e[(n - 1) // 4] if n % 4 == 1 else 0

def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def pmul(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            h[i + j] += x * y
    return h

def tensor_charpoly(a, d):
    """det(1 - X (A (x) A)) for a 2x2 A with trace a, det d, via power sums and Newton."""
    s = [2, a]
    for n in range(2, 5):
        s.append(a * s[-1] - d * s[-2])
    t = [None] + [s[n] ** 2 for n in range(1, 5)]      # tr((A (x) A)^n) = tr(A^n)^2
    c = [Fraction(1)]
    for k in range(1, 5):
        c.append(-sum(t[i] * c[k - i] for i in range(1, k + 1)) / k)
    assert all(x.denominator == 1 for x in c)
    return [int(x) for x in c]

def gmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

count = {1: 0, 3: 0}
for p in range(3, P):
    if not is_prime(p):
        continue
    chi = 1 if p % 4 == 1 else -1
    a, d = a_eta(p), chi * p * p
    lhs = tensor_charpoly(a, d)
    assert lhs == pmul([1, -(a * a - 2 * d), d * d], pmul([1, -d], [1, -d])), p   # closed form
    if p % 4 == 1:
        r = int(p ** 0.5) + 1
        (x, y), = [(x, y) for x in range(1, r, 2) for y in range(0, r, 2) if x * x + y * y == p]
        pi2 = gmul((x, y), (x, y))                     # psi(pi) = pi^2 (pi = 1 mod 2)
        pi4 = gmul(pi2, pi2)                           # psi(pi)^2 = pi^4, psi(pibar)^2 = its conjugate
        assert a == 2 * pi2[0], p                      # a_p = psi(pi) + psi(pibar)
        Lpsi2 = [1, -2 * pi4[0], p ** 4]               # (1 - pi^4 X)(1 - pibar^4 X)
    else:
        assert a == 0, p
        Lpsi2 = [1, 0, -p ** 4]                        # ideal (p) of norm p^2: 1 - psi((p))^2 X^2
    rhs = pmul(Lpsi2, pmul([1, -p * p], [1, -chi * p * p]))
    assert lhs == rhs, (p, lhs, rhs)
    count[p % 4] += 1
print(f"det(1 - X Frob | T(x)T) = L_p(psi^2) (1 - p^2 X)(1 - chi_-4(p) p^2 X) at all odd p < {P}:",
      f"{count[1]} split, {count[3]} inert")
