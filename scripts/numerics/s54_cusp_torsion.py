"""S54, torsion read from the boundary: the cuspidal divisor classes of X_0(N) cut out by eta quotients.

For N in {11, 23, 27, 32}: the cusps of X_0(N) fall into classes indexed by d | N (phi(gcd(d, N/d)) cusps each).
An eta quotient prod eta(delta z)^{r_delta} of weight 0 satisfying Ligozat's conditions is a function on X_0(N)
with no zeros or poles in the upper half-plane; its order at every cusp of class d is
    (N / (24 * gcd(d, N/d) * d)) * sum_delta gcd(d, delta)^2 * r_delta / delta.
So its divisor is supported on the boundary.  The quotient
    (degree-0 divisors on the cusp classes) / (divisors of eta quotients)
is a finite group: torsion of the Jacobian that is visible from the cusps.  Exact integer arithmetic.

Checks (asserted): N = 11 gives Z/5 (S48 stage 5(a), 7(b): Lean) and N = 23 gives Z/11 (S48 stage 10).
Calibration; the group for all modular units is classical (Ogg, Ligozat, Takagi) [memory].
"""
from fractions import Fraction
from math import gcd

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def phi(n):
    return sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)

def restrict(basis, a, m):
    """Sublattice of span(basis) of vectors x with a(x) = 0 mod m (a: linear functional as a function)."""
    basis = [list(b) for b in basis]
    vals = [a(b) % m for b in basis]
    # Euclid on the values: make all but one zero
    while True:
        nz = [i for i, v in enumerate(vals) if v % m != 0]
        if len(nz) <= 1:
            break
        i = min(nz, key=lambda t: vals[t])
        for j in nz:
            if j != i:
                q = vals[j] // vals[i]
                basis[j] = [x - q * y for x, y in zip(basis[j], basis[i])]
                vals[j] = a(basis[j]) % m
    nz = [i for i, v in enumerate(vals) if v % m != 0]
    if nz:
        i = nz[0]
        k = m // gcd(vals[i], m)
        basis[i] = [k * x for x in basis[i]]
    return basis

def smith_invariants(rows):
    """Elementary divisors of an integer matrix (list of rows)."""
    A = [list(r) for r in rows]
    inv = []
    nr, nc = len(A), len(A[0])
    r = 0
    for c in range(nc):
        while True:
            piv = [(abs(A[i][j]), i, j) for i in range(r, nr) for j in range(c, nc) if A[i][j] != 0]
            if not piv:
                return inv
            _, i, j = min(piv)
            A[r], A[i] = A[i], A[r]
            for row in A:
                row[c], row[j] = row[j], row[c]
            done = True
            for i in range(r + 1, nr):
                q = A[i][c] // A[r][c]
                A[i] = [x - q * y for x, y in zip(A[i], A[r])]
                if A[i][c] != 0:
                    done = False
            for j in range(c + 1, nc):
                q = A[r][j] // A[r][c]
                for row in A:
                    row[j] -= q * row[c]
                if A[r][j] != 0:
                    done = False
            if done:
                bad = [(i, j) for i in range(r + 1, nr) for j in range(c + 1, nc) if A[i][j] % A[r][c] != 0]
                if not bad:
                    break
                i, _ = bad[0]
                A[r] = [x + y for x, y in zip(A[r], A[i])]
        inv.append(abs(A[r][c]))
        r += 1
        if r == nr:
            break
    return inv

def cuspidal_group(N):
    D = divisors(N)
    n = len(D)
    # exponent vectors r (indexed by D) with sum 0
    basis = [[(-1 if i == 0 else 0) + (1 if i == k else 0) for i in range(n)] for k in range(1, n)]
    basis = restrict(basis, lambda r: sum(d * x for d, x in zip(D, r)), 24)
    basis = restrict(basis, lambda r: sum((N // d) * x for d, x in zip(D, r)), 24)
    primes = [p for p in range(2, N + 1) if N % p == 0 and all(p % q for q in range(2, p))]
    def vp(p, d):
        k = 0
        while d % p == 0:
            d //= p; k += 1
        return k
    for p in primes:
        basis = restrict(basis, lambda r, p=p: sum(vp(p, d) * x for d, x in zip(D, r)), 2)
    def order(r, d):
        return Fraction(N, 24 * gcd(d, N // d) * d) * sum(Fraction(gcd(d, dl) ** 2 * x, dl) for dl, x in zip(D, r))
    rows = []
    for r in basis:
        o = [order(r, d) for d in D]
        assert all(x.denominator == 1 for x in o), (N, r, o)
        o = [int(x) for x in o]
        assert sum(x * phi(gcd(d, N // d)) for x, d in zip(o, D)) == 0     # a function has degree 0
        rows.append(o)
    inv = [x for x in smith_invariants(rows) if x != 1]
    return D, basis, rows, inv

results = {}
for N in (11, 23, 27, 32):
    D, basis, rows, inv = cuspidal_group(N)
    results[N] = inv
    ncusps = sum(phi(gcd(d, N // d)) for d in D)
    print(f"N = {N}: cusp classes d = {D}, {ncusps} cusps; group from eta quotients: "
          + (" x ".join(f"Z/{x}" for x in inv) if inv else "trivial"))
    for r, o in zip(basis, rows):
        print(f"    exponents {dict(zip(D, r))}  ->  orders at the cusp classes {dict(zip(D, o))}")
assert results[11] == [5]
assert results[23] == [11]
print("N = 11 and N = 23 agree with S48 (Z/5, Z/11).")
print("ALL CHECKS PASSED")
