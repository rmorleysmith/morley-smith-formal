"""S41 stage 3: the Hecke character psi of Q(i) behind eta(4z)^6.

psi is defined on Gaussian integers alpha = a + bi by
    psi(alpha) = (-1)^b * alpha^2   if a + b is odd   (alpha prime to 1+i),
    psi(alpha) = 0                  otherwise.
Equivalently psi((alpha)) = alpha^2 for the generator alpha = 1 (mod 2): modulus (2), infinity type
z^2, so weight k = 3 and level |d_K| N(2) = 4 * 4 = 16.

Asserts:
  1. psi is multiplicative and invariant under the units {1, i, -1, -i} (so it is a function of ideals);
  2. eta(4z)^6 = q prod (1 - q^{4n})^6 equals the theta series (1/4) sum_alpha psi(alpha) q^{N alpha}
     coefficient by coefficient for n <= N;
  3. at primes: a_p = psi(pi) + psi(pibar) = 2(a^2 - b^2) for p = a^2 + b^2 (a odd), a_p = 0 for p = 3 mod 4,
     and a_{p^2} = a_p^2 - chi_{-4}(p) p^2 (weight 3, character chi_{-4}).
"""
N = 8000

def psi(a, b):
    if (a + b) % 2 == 0:
        return 0
    s = 1 if b % 2 == 0 else -1
    return complex(s * (a * a - b * b), s * 2 * a * b)

def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

# 1. multiplicativity and unit invariance on a grid
R = range(-12, 13)
for a in R:
    for b in R:
        for u in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
            assert psi(*mul(u, (a, b))) == psi(a, b), (a, b, u)
        for c in R:
            for d in R:
                assert psi(*mul((a, b), (c, d))) == psi(a, b) * psi(c, d), (a, b, c, d)
print("psi is multiplicative and unit-invariant on the box |a|, |b| <= 12")

# 2. eta(4z)^6 against the theta series of psi
M = N // 4
e = [0] * (M + 1); e[0] = 1                       # prod (1 - Q^n)^6, Q = q^4
for _ in range(6):
    for n in range(1, M + 1):
        for i in range(M, n - 1, -1):
            e[i] -= e[i - n]
def a_eta(n): return e[(n - 1) // 4] if n % 4 == 1 and (n - 1) // 4 <= M else 0

theta = [0j] * (N + 1)
r = int(N ** 0.5) + 1
for a in range(-r, r + 1):
    for b in range(-r, r + 1):
        n = a * a + b * b
        if 0 < n <= N:
            theta[n] += psi(a, b)
for n in range(1, N + 1):
    t = theta[n] / 4
    assert t.imag == 0 and t.real == int(t.real), (n, t)
    assert int(t.real) == a_eta(n), (n, t, a_eta(n))
print(f"eta(4z)^6 = (1/4) sum psi(alpha) q^(N alpha): all coefficients n <= {N} agree")

# 3. primes
def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
split = inert = 0
for p in range(3, N + 1):
    if not is_prime(p):
        continue
    reps = [(a, b) for a in range(1, r) for b in range(0, r) if a * a + b * b == p and a % 2 == 1]
    if p % 4 == 3:
        assert reps == [] and a_eta(p) == 0, p
        inert += 1
    else:
        assert len(reps) == 1, (p, reps)
        a, b = reps[0]
        assert psi(a, b) == complex(a, b) ** 2                     # pi = 1 (mod 2): psi(pi) = pi^2
        assert a_eta(p) == psi(a, b) + psi(a, -b) == 2 * (a * a - b * b), p
        assert abs(a_eta(p)) <= 2 * p                              # |a_p| <= 2 p^{(k-1)/2}, k = 3
        split += 1
    if p * p <= N:
        chi = 1 if p % 4 == 1 else -1
        assert a_eta(p * p) == a_eta(p) ** 2 - chi * p * p, p
print(f"a_p = psi(pi) + psi(pibar) at {split} split primes, a_p = 0 at {inert} inert primes, p <= {N}")
print("a_{p^2} = a_p^2 - chi_{-4}(p) p^2 for odd p with p^2 <=", N)
