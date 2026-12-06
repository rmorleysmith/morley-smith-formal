"""S42 stage 1(a): ideal classes as lattices; class-group L-functions at the level of coefficients.

A positive definite binary quadratic form Q = (a, b, c) = a x^2 + b x y + c y^2 of discriminant
D = b^2 - 4ac < 0 is a lattice in the plane with a chosen basis. Proper equivalence classes of
primitive forms of discriminant D form the class group; for D fundamental it is the ideal class
group of K = Q(sqrt D), and the Epstein zeta function Z_Q(s) = sum' Q(x, y)^-s is w times the partial
zeta function of one ideal class (w = number of units: 6, 4, 2 for D = -3, -4, other).

Asserts, with exact integer arithmetic unless stated:
A. Reduced forms and class numbers h(D) for every discriminant -100 <= D < 0. Checked against
   Dirichlet's class number formula h = -(w / 2|D|) sum_{n < |D|} n chi_D(n) for fundamental D, and
   against h(D_K f^2) = h(D_K) f prod_{p | f} (1 - chi_{D_K}(p)/p) / [O_K^x : O^x] otherwise.
B. zeta_K as a sum over classes: sum_Q r_Q(n) = w (1 * chi_D)(n) for fundamental D, n <= N.
C. Genus characters (Kronecker): for D = D_1 D_2 (fundamental discriminants, coprime) and the class
   character chi(Q) = chi_{D_1}(m), m represented by Q and prime to 2D,
     sum_Q chi(Q) r_Q(n) = w (chi_{D_1} * chi_{D_2})(n),
   i.e. L(s, chi) = L(s, chi_{D_1}) L(s, chi_{D_2}). D = -20 = (-4)(5) is the instance computed here.
D. Class number 3, where the class characters are no longer Dirichlet characters. For D = -23, -31,
   -59 and the cubic f = x^3 - x - 1, x^3 + x + 1, x^3 + 2x + 1 of that discriminant:
     a_n := (r_{Q_0}(n) - r_{Q_1}(n)) / 2 is multiplicative, and a_p = #{roots of f mod p} - 1 for p
   not dividing D (the Artin L-function of the 2-dimensional representation of S_3).
   For D = -23 also a_n = coefficient of q^n in eta(z) eta(23z).
E. Each class is its own dual (floating point, 1e-12): with Q~ = (2/sqrt|D|) Q of covolume 1,
     theta_Q~(1/t) = t theta_Q~(t).
   This is why each Epstein zeta function has its own functional equation s <-> 1 - s.
"""
from math import exp, gcd, isqrt, pi, sqrt

N = 400

# ---------------------------------------------------------------- arithmetic
def is_prime(n): return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out
def squarefree(n): return all(e == 1 for e in factor(abs(n)).values())
def is_fundamental(D):
    if D == 1:
        return True
    if D % 4 == 1:
        return squarefree(D)
    return D % 4 == 0 and (D // 4) % 4 in (2, 3) and squarefree(D // 4)
def kron(D, n):                                         # Kronecker symbol (D / n), n >= 1
    r = 1
    for p, e in factor(n).items():
        if p == 2:
            s = 0 if D % 2 == 0 else (1 if D % 8 in (1, 7) else -1)
        else:
            s = pow(D % p, (p - 1) // 2, p); s = -1 if s == p - 1 else s
        r *= s ** e
    return r
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
def units(D): return 6 if D == -3 else 4 if D == -4 else 2

# ---------------------------------------------------------------- A. reduced forms, class numbers
def reduced_forms(D):
    forms = []
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or gcd(gcd(a, b), c) != 1:
                continue
            if b < 0 and a == c:
                continue
            forms.append((a, b, c))
        a += 1
    return forms

def class_number_formula(D):                            # D fundamental
    s = sum(n * kron(D, n) for n in range(1, -D))
    h, rem = divmod(-units(D) * s, 2 * -D)
    assert rem == 0, D
    return h

DISCS = [D for D in range(-100, 0) if D % 4 in (0, 1)]
FORMS = {D: reduced_forms(D) for D in DISCS}
for D in DISCS:
    f = max(f for f in range(1, 11) if D % (f * f) == 0 and (D // (f * f)) % 4 in (0, 1)
            and is_fundamental(D // (f * f)))
    DK = D // (f * f)
    h = class_number_formula(DK) * f * units(D)
    for p in factor(f) if f > 1 else {}:
        h = h * (p - kron(DK, p))
        assert h % p == 0
        h //= p
    assert h % units(DK) == 0
    h //= units(DK)
    assert len(FORMS[D]) == h, (D, FORMS[D], h)
FUND = [D for D in DISCS if is_fundamental(D)]
h_table = ", ".join(f"{D}:{len(FORMS[D])}" for D in FUND)
print(f"A. reduced forms for {len(DISCS)} discriminants -100 <= D < 0 match the class number formulas")
print(f"   h(D), fundamental D: {h_table}")

# ---------------------------------------------------------------- representation numbers
def rep(Q, D, n_max=N):
    a, b, c = Q
    r = [0] * (n_max + 1)
    Y = isqrt(4 * a * n_max // -D) + 1
    X = isqrt(4 * c * n_max // -D) + 1
    for x in range(-X, X + 1):
        for y in range(-Y, Y + 1):
            n = a * x * x + b * x * y + c * y * y
            if n <= n_max:
                r[n] += 1
    return r
REP = {D: {Q: rep(Q, D) for Q in FORMS[D]} for D in FUND}

# ---------------------------------------------------------------- B. zeta_K = sum over classes
for D in FUND:
    w = units(D)
    for n in range(1, N + 1):
        assert sum(REP[D][Q][n] for Q in FORMS[D]) == w * sum(kron(D, d) for d in divisors(n)), (D, n)
print(f"B. sum over classes of r_Q(n) = w (1 * chi_D)(n): {len(FUND)} fundamental D, n <= {N}")

# ---------------------------------------------------------------- C. genus characters
def fundamental_divisors(D):
    out = []
    for d in range(-abs(D), abs(D) + 1):
        if d in (0, 1, D) or D % d:
            continue
        e = D // d
        if is_fundamental(d) and is_fundamental(e) and gcd(abs(d), abs(e)) == 1 and d < e:
            out.append((d, e))
    return out
pairs_tested = 0
genus_rows = []
for D in FUND:
    for D1, D2 in fundamental_divisors(D):
        chi = {}
        for Q in FORMS[D]:
            ms = [m for m in range(1, N + 1) if REP[D][Q][m] and gcd(m, 2 * D) == 1]
            assert ms and len({kron(D1, m) for m in ms}) == 1, (D, D1, Q)      # well defined on the class
            assert all(kron(D1, m) == kron(D2, m) for m in ms), (D, D1, Q)
            chi[Q] = kron(D1, ms[0])
        for n in range(1, N + 1):
            lhs = sum(chi[Q] * REP[D][Q][n] for Q in FORMS[D])
            rhs = units(D) * sum(kron(D1, d) * kron(D2, n // d) for d in divisors(n))
            assert lhs == rhs, (D, D1, D2, n, lhs, rhs)
        pairs_tested += 1
        genus_rows.append((D, D1, D2, [chi[Q] for Q in FORMS[D]]))
print(f"C. genus characters: L(s, chi) = L(s, chi_D1) L(s, chi_D2) at coefficient level for "
      f"{pairs_tested} pairs (D; D1, D2), n <= {N}")
row = next(r for r in genus_rows if r[0] == -20)
print(f"   D = -20 = ({row[1]})({row[2]}): forms {FORMS[-20]}, character {row[3]}")
r0, r1 = REP[-20][(1, 0, 5)], REP[-20][(2, 2, 3)]
print(f"   example n = 21 = 3 * 7: r_(1,0,5) = {r0[21]}, r_(2,2,3) = {r1[21]}; "
      f"n = 3: {r0[3]}, {r1[3]}; n = 7: {r0[7]}, {r1[7]}")
assert (r0[3], r1[3], r0[7], r1[7], r0[21], r1[21]) == (0, 4, 0, 4, 8, 0)

# ---------------------------------------------------------------- D. class number 3
def roots_mod(coeffs, p):                               # coeffs = (p3, p2, p1, p0)
    return sum(1 for x in range(p) if sum(c * pow(x, 3 - i, p) for i, c in enumerate(coeffs)) % p == 0)
CUBICS = {-23: (1, 0, -1, -1), -31: (1, 0, 1, 1), -59: (1, 0, 2, 1)}
for D, (_, _, p1, p0) in CUBICS.items():
    assert -4 * p1 ** 3 - 27 * p0 ** 2 == D            # discriminant of x^3 + p1 x + p0
    forms = FORMS[D]
    assert len(forms) == 3
    Q0 = next(Q for Q in forms if Q[0] == 1)
    Q1, Q2 = [Q for Q in forms if Q != Q0]
    assert REP[D][Q1] == REP[D][Q2]                    # the two non-principal classes are mirror images
    a = [0] * (N + 1)
    for n in range(1, N + 1):
        num = REP[D][Q0][n] - REP[D][Q1][n]
        assert num % 2 == 0
        a[n] = num // 2
    assert a[1] == 1
    for m in range(1, N + 1):
        for n in range(1, N // m + 1):
            if gcd(m, n) == 1:
                assert a[m * n] == a[m] * a[n], (D, m, n)
    for p in range(2, N + 1):
        if is_prime(p) and D % p:
            assert a[p] == roots_mod(CUBICS[D], p) - 1, (D, p, a[p])
    if D == -23:
        pr = [0] * (N + 1); pr[0] = 1
        for k in list(range(1, N + 1)) + [23 * k for k in range(1, N // 23 + 1)]:
            for i in range(N, k - 1, -1):
                pr[i] -= pr[i - k]
        assert a[1:] == pr[:N]
        a23 = a
print(f"D. D = -23, -31, -59: (r_Q0 - r_Q1)/2 is multiplicative with a_p = #roots(f mod p) - 1, "
      f"p <= {N}; for D = -23 it is eta(z)eta(23z)")
print("   D = -23, x^3 - x - 1: a_p for p = 2..61:",
      " ".join(f"{p}:{a23[p]}" for p in range(2, 62) if is_prime(p)))

# ---------------------------------------------------------------- E. each class is its own dual
worst = 0.0
for D in DISCS:
    for (a, b, c) in FORMS[D]:
        k = 2 / sqrt(-D)
        def theta(t):
            tot = 0.0
            R = int(sqrt(60 / (pi * t * k) * 4 * max(a, c) / -D * max(a, c))) + 3
            for x in range(-R, R + 1):
                for y in range(-R, R + 1):
                    tot += exp(-pi * t * k * (a * x * x + b * x * y + c * y * y))
            return tot
        for t in (1.5, 2.5):
            err = abs(theta(1 / t) - t * theta(t)) / theta(1 / t)
            worst = max(worst, err)
            assert err < 1e-12, (D, (a, b, c), t, err)
print(f"E. theta of each class is self-dual: theta(1/t) = t theta(t) for all "
      f"{sum(len(v) for v in FORMS.values())} reduced forms, relative error <= {worst:.1e}")
# ---------------------------------------------------------------- F. residues and the value at s = 1
# (stage 1(c)) Every class has the same residue 2 pi / (w sqrt|D|) at s = 1, so for D = -20 the
# residue of zeta_K is h times that, pi / sqrt 5, and the genus character L-function
# (Z_{Q0} - Z_{Q1}) / 2 = L(s, chi_-4) L(s, chi_5) has no pole: its value at s = 1 is
# (pi / 4) (2 log(phi) / sqrt 5), phi the golden ratio (class number formula of Q(sqrt 5)).
from math import log
def L1(D, blocks=200000):                               # sum chi_D(n)/n, one period at a time
    period = abs(D)
    vals = [kron(D, r) for r in range(1, period + 1)]
    tot = 0.0
    for k in range(blocks):
        tot += sum(v / (period * k + r) for r, v in enumerate(vals, start=1))
    return tot
phi = (1 + sqrt(5)) / 2
L1_m4, L1_5 = L1(-4), L1(5)
assert abs(L1_m4 - pi / 4) < 1e-6 and abs(L1_5 - 2 * log(phi) / sqrt(5)) < 1e-6, (L1_m4, L1_5)
value = L1_m4 * L1_5
assert abs(value - pi * log(phi) / (2 * sqrt(5))) < 1e-6
h20, w20 = len(FORMS[-20]), units(-20)
assert abs(h20 * 2 * pi / (w20 * sqrt(20)) - pi / sqrt(5)) < 1e-15
print(f"F. D = -20: residue of each partial zeta 2 pi/(w sqrt 20) = {2 * pi / (w20 * sqrt(20)):.6f}, "
      f"of zeta_K pi/sqrt 5 = {pi / sqrt(5):.6f}; L(1, genus character) = "
      f"pi log(phi)/(2 sqrt 5) = {value:.6f}")
print("all stage 1(a) assertions passed")
