"""S54 stage 0(a): the CM triangle at levels 27 and 32, and H^2 of E x E, checked by exact arithmetic.

Curves: 27a3  y^2 + y = x^3        (CM by Z[rho], rho^2 + rho + 1 = 0)
        32a   y^2 = x^3 - x        (CM by Z[i])
Eta quotients: f27 = eta(3z)^2 eta(9z)^2,  f32 = eta(4z)^2 eta(8z)^2.

Checks, all exact (integers or Gaussian/Eisenstein integers):
 (1) a_p(E) = c(p) for the eta quotient, every good p < P.
 (2) The eta quotient is Hecke's theta series  sum_{alpha = 1 mod m} alpha q^{N alpha}
     (m = 3 in Z[rho], m = 2 + 2i in Z[i]) to q^Q.  Coefficients compared as complex integers.
 (3) a_p(E) = pi + conj(pi) with pi the generator of a prime above p that is = 1 mod m
     (p split); a_p = 0 at inert p.  TauCeti's primary normalisation at 27 (J = 2 mod 3) is
     -pi in this convention.
 (4) H^2(E x E): det(1 - T Frob) = (1 - pT)^2 det(1 - T Frob | H^1 (x) H^1) equals
     (1 - pT)^2 * (1 - pT)(1 - chi(p) p T) * L_p(psi^2, T)
     with chi = chi_{-3} (27) or chi_{-4} (32), L_p(psi^2) = (1 - pi^2 T)(1 - pibar^2 T) at split p and
     (1 - p^2 T^2) at inert p: L(H^2, s) = zeta(s-1)^2 zeta_K(s-1) L(psi^2, s).
 (5) Means of tr(Frob | H^2)/p over all good p and over split p: 3 and 4 (the classes over Q and
     over K), with standard errors.

Run: python3 scripts/numerics/s54_cm_ladder.py      (a few seconds)
"""

from math import isqrt

P = 3000      # primes for (1), (3), (4), (5)
Q = 3000      # q-expansion length for (2)


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def ap_27(p):
    # y^2 + y = x^3, p odd: number of y for given x is 1 + (1 + 4x^3 / p)
    if p == 3:
        return 0  # bad prime (additive), a_3 = 0
    if p == 2:
        # count directly
        n = sum(1 for x in range(2) for y in range(2) if (y * y + y - x ** 3) % 2 == 0)
        return 2 + 1 - (n + 1)
    return -sum(legendre(4 * x ** 3 + 1, p) for x in range(p))


def ap_32(p):
    if p == 2:
        return 0
    return -sum(legendre(x ** 3 - x, p) for x in range(p))


def eta_quotient(a, b, n):
    """Coefficients c[0..n] of q * prod (1 - q^{a k})^2 (1 - q^{b k})^2."""
    c = [0] * (n + 1)
    c[1] = 1
    for step in (a, b):
        for k in range(step, n + 1, step):
            for _ in range(2):
                for j in range(n, k - 1, -1):
                    c[j] -= c[j - k]
    return c


# Eisenstein integers x + y*rho as pairs; rho^2 = -1 - rho.
def e_norm(x, y):
    return x * x - x * y + y * y


def e_to_c(x, y):
    # x + y rho as a complex number with exact rational real part *2 and imaginary part * (2/sqrt3)
    # represented as (2*Re, 2*Im/sqrt3) = (2x - y, y)
    return (2 * x - y, y)


def theta_27(n):
    """sum over alpha = x + y rho, alpha = 1 mod 3, of alpha q^{N alpha}; returned as (2Re, 2Im/sqrt3)."""
    re = [0] * (n + 1)
    im = [0] * (n + 1)
    R = isqrt(4 * n) + 2
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if (x - 1) % 3 or y % 3:
                continue
            m = e_norm(x, y)
            if m <= n:
                u, v = e_to_c(x, y)
                re[m] += u
                im[m] += v
    return re, im


def theta_32(n):
    """sum over alpha = x + y i, alpha = 1 mod (2 + 2i), of alpha q^{N alpha}."""
    re = [0] * (n + 1)
    im = [0] * (n + 1)
    R = isqrt(n) + 1
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            # alpha - 1 divisible by 2 + 2i  <=>  (alpha - 1)(2 - 2i) / 8 in Z[i]
            u, v = x - 1, y
            a, b = 2 * u + 2 * v, 2 * v - 2 * u
            if a % 8 or b % 8:
                continue
            m = x * x + y * y
            if m <= n:
                re[m] += x
                im[m] += y
    return re, im


def split_pi_27(p):
    """(2Re pi) for pi = 1 mod 3 above a split p, i.e. pi + conj(pi)."""
    R = isqrt(4 * p) + 2
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if e_norm(x, y) == p and (x - 1) % 3 == 0 and y % 3 == 0:
                return 2 * x - y, (x, y)
    return None


def split_pi_32(p):
    R = isqrt(p) + 1
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x * x + y * y == p:
                u, v = x - 1, y
                if (2 * u + 2 * v) % 8 == 0 and (2 * v - 2 * u) % 8 == 0:
                    return 2 * x, (x, y)
    return None


def polymul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def run(label, N, ap, a, b, theta, split_pi, chi):
    ps = [p for p in primes(P) if N % p]
    c = eta_quotient(a, b, max(Q, P))
    # (1)
    bad1 = [p for p in ps if ap(p) != c[p]]
    assert not bad1, (label, bad1[:5])
    # (2)
    re, im = theta(Q)
    # theta_27 stores 2Re; theta_32 stores Re
    scale = 2 if label == "27" else 1
    ok2 = all(re[n] == scale * c[n] and im[n] == 0 for n in range(1, Q + 1))
    assert ok2, label
    # (3) and (4)
    sums_all, sums_split, n_all, n_split = [], [], 0, 0
    for p in ps:
        apv = ap(p)
        if chi(p) == 1:
            two_re, _ = split_pi(p)
            assert apv == two_re, (label, p)
            # pi^2 + pibar^2 = (pi + pibar)^2 - 2p
            t2 = apv * apv - 2 * p
            Lpsi2 = [1, -t2, p * p]
        else:
            assert apv == 0, (label, p)
            Lpsi2 = [1, 0, -p * p]
        # H^1 (x) H^1: eigenvalues alpha_i alpha_j. char poly of Frob on H^1 is 1 - a T + p T^2.
        # det(1 - T Frob | H1 (x) H1) = (1 - pT)^2 (1 - (a^2 - 2p) T + p^2 T^2)
        sym = [1, -(apv * apv - 2 * p), p * p]
        lhs = polymul(polymul([1, -p], [1, -p]), polymul(polymul([1, -p], [1, -p]), sym))
        rhs = polymul(polymul([1, -p], [1, -p]),
                      polymul(polymul([1, -p], [1, -chi(p) * p]), Lpsi2))
        assert lhs == rhs, (label, p)
        # (5) tr(Frob | H^2) / p = (2p + a^2) / p
        t = (2 * p + apv * apv) / p
        sums_all.append(t)
        if chi(p) == 1:
            sums_split.append(t)
    def mean_se(xs):
        m = sum(xs) / len(xs)
        v = sum((x - m) ** 2 for x in xs) / (len(xs) - 1)
        return m, (v / len(xs)) ** 0.5
    ma, sa = mean_se(sums_all)
    ms, ss = mean_se(sums_split)
    print(f"level {label}: (1) a_p(E) = c(p) at {len(ps)} good primes < {P}")
    print(f"           (2) eta quotient = Hecke theta series to q^{Q}")
    print(f"           (3) a_p = pi + pibar, pi = 1 mod m, at split p; a_p = 0 at inert p")
    print(f"           (4) L_p(H^2) = (1-pT)^2 zeta_K-factor L_p(psi^2) at every good p < {P}")
    print(f"           (5) mean tr(Frob|H^2)/p: all p {ma:.3f} +- {sa:.3f};  split p {ms:.3f} +- {ss:.3f}")


def chi3(p):
    return 0 if p == 3 else (1 if p % 3 == 1 else -1)


def chi4(p):
    return 0 if p == 2 else (1 if p % 4 == 1 else -1)


run("27", 27, ap_27, 3, 9, theta_27, split_pi_27, chi3)
run("32", 32, ap_32, 4, 8, theta_32, split_pi_32, chi4)
