"""The first non-abelian Artin L-function, numerically (roadmap S40(d); 24 Nov 2026).

The cubic x^3 - x - 1 has discriminant -23 and splitting field K with Gal(K/Q) = S3. The standard
two-dimensional representation rho of S3 has trace 2 on the identity, 0 on the transpositions and -1 on
the 3-cycles. For a prime p != 23 the Frobenius class is read from the cubic modulo p:

    3 roots  -> identity       -> tr rho(Frob_p) =  2
    1 root   -> transposition  -> tr rho(Frob_p) =  0
    0 roots  -> 3-cycle        -> tr rho(Frob_p) = -1

The statement tested (Hecke; the attribution is from memory and is to be checked against a source) is
that these traces are the Fourier coefficients a_p of the weight-one form

    eta(z) eta(23 z) = q prod_{n >= 1} (1 - q^n)(1 - q^{23 n}),

so that L(s, rho) = L(s, eta(z) eta(23 z)). The three classes have sizes 1, 3, 2, so by Chebotarev the
values 2, 0, -1 occur with frequencies 1/6, 1/2, 1/3.

Run: python3 scripts/numerics/artin_s3_level23.py
"""

N = 3000


def eta_product(n_max: int) -> list[int]:
    """Coefficients a[0..n_max] of q * prod (1 - q^n)(1 - q^{23n})."""
    c = [0] * (n_max + 1)
    c[0] = 1

    def mul_one_minus(k: int) -> None:
        for i in range(n_max, k - 1, -1):
            c[i] -= c[i - k]

    for n in range(1, n_max + 1):
        mul_one_minus(n)
        if 23 * n <= n_max:
            mul_one_minus(23 * n)
    return [0] + c[:n_max]


def is_prime(n: int) -> bool:
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def roots_mod(p: int) -> int:
    return sum(1 for x in range(p) if (x * x * x - x - 1) % p == 0)


TRACE = {3: 2, 1: 0, 0: -1}

a = eta_product(N)
counts = {2: 0, 0: 0, -1: 0}
for p in range(2, N):
    if not is_prime(p) or p == 23:
        continue
    assert a[p] == TRACE[roots_mod(p)], (p, a[p], roots_mod(p))
    counts[a[p]] += 1

# The form is a Hecke eigenform with character chi_{-23}: a(mn) = a(m) a(n) for coprime m, n.
for m in range(2, 60):
    for n in range(2, N // m):
        if all(m % d or n % d for d in range(2, m + 1)):
            assert a[m * n] == a[m] * a[n], (m, n)

total = sum(counts.values())
print(f"tr rho(Frob_p) = a_p(eta(z) eta(23z)) for all {total} primes p < {N}, p != 23")
print(f"a_p = 2, 0, -1 occurs {counts[2]}, {counts[0]}, {counts[-1]} times; "
      f"Chebotarev predicts {total / 6:.1f}, {total / 2:.1f}, {total / 3:.1f}")
print("primes that split completely in K:", [p for p in range(2, 400) if is_prime(p) and p != 23 and a[p] == 2])
