"""Level 11: the weight-2 Haberland (Merel) formula and the Riemann bilinear relation.

For f = eta(z)^2 eta(11z)^2 with Manin symbols m(c:d) = int_{g0}^{g oo} f (bottom row (c:d) of g,
read in P^1(F_11)), checks numerically

    <f, f> = (1/6) Im sum_{x in P^1(F_11)} m(x) conj m(x . ST)        (PeterssonSymbols.lean)

against <f, f> = (lattice area of 11a1) / (4 pi^2) from level11_petersson.py, and that both equal
the area 5 kappa Re w = Im(conj(w) 5 I_0) of C/Lambda_f, Lambda_f = Z 5I_0 + Z w.
The symbol values are those proved in Level11Order.lean (x_values), with I_0 = i kappa and w from
level11_symbols.py.
"""
import math

I0 = 0.2020009345943163960j / 5          # int_0^{i oo} f, purely imaginary (kappa = Im I0)
w = complex(0.2321778756503574855687198, -0.101000467297158198036048)  # x 3
x = {0: -I0, 1: 0, 10: 0, 2: -5 * I0, 9: -5 * I0, 5: 5 * I0, 6: 5 * I0,
     3: w, 7: -w, 4: 5 * I0 + w, 8: -5 * I0 - w}
p = 11


def m(pt):
    return I0 if pt == 'inf' else x[pt]


def norm(c, d):
    c %= p
    d %= p
    return 'inf' if c == 0 else (d * pow(c, -1, p)) % p


def row(pt):
    return (0, 1) if pt == 'inf' else (1, pt)


def act(pt, M):
    c, d = row(pt)
    (a, b), (cc, dd) = M
    return norm(c * a + d * cc, c * b + d * dd)


S = ((0, -1), (1, 0))
ST = ((0, -1), (1, 1))
pts = ['inf'] + list(range(11))
print("two-term relation, max defect  ", max(abs(m(q) + m(act(q, S))) for q in pts))
print("three-term relation, max defect",
      max(abs(m(q) + m(act(q, ST)) + m(act(act(q, ST), ST))) for q in pts))
s = sum((m(q) * m(act(q, ST)).conjugate()).imag for q in pts)
area = 5 * I0.imag * w.real
pet = 1.85154362345595936590019659062 / (4 * math.pi ** 2)  # level11_petersson.py
print("(1/6) Im sum m(x) conj m(x ST) =", s / 6)
print("area 5 kappa Re w              =", area)
print("<f,f> (Rankin-Selberg script)  =", pet)
print("Im sum = 30 kappa Re w ?       ", abs(s - 30 * I0.imag * w.real))
