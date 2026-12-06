"""S68 cycles sheet: the Jacobian of the Picard curve C : y^3 = x^4 + 1 is built from E_rho and E_i.

Exact point counts (integers only). With one point at infinity, the trace of Frobenius on H^1(C) is
t_p = p + 1 - #C(F_p). Asserted for primes 5 <= p < 200:
  * p not 1 mod 12: t_p = a_p(y^2 = x^3 - 1), a twist of E_rho (and t_p = 0 at p = 2 mod 3);
  * p = 1 mod 12:   t_p - a_p(y^2 = x^3 - 1) = 2 * (trace of u * pi_i) for some u in mu_4, where
    pi_i is the Frobenius of E_i : y^2 = x^3 - x, so the remaining surface A has the traces of two
    copies of a quartic twist of E_i.
So Jac(C) ~ E_rho-twist x A with A ~ (E_i-twist)^2 over Q(zeta_12); geometrically Jac(C) ~ E_rho x E_i^2.
Laga-Shnidman (arXiv:2312.12965): the Ceresa cycle of C (t = 0 in y^3 = x^4 + 2tx^2 + 1) is torsion.
"""
def count_aff(p, f):
    return sum(1 for x in range(p) for y in range(p) if f(x, y) % p == 0)

def ap_short(p, a, b):
    return p - count_aff(p, lambda x, y: y * y - x ** 3 - a * x - b)

primes = [p for p in range(5, 200) if all(p % q for q in range(2, p))]
for p in primes:
    t = p + 1 - (count_aff(p, lambda x, y: y ** 3 - x ** 4 - 1) + 1)
    e = ap_short(p, 0, -1)
    if p % 12 != 1:
        assert t == e, p
    else:
        ai = ap_short(p, -1, 0)
        # pi_i = (ai + sqrt(ai^2 - 4p))/2 = alpha + beta*i with alpha = ai/2, alpha^2 + beta^2 = p
        alpha = ai // 2
        beta = next(b for b in range(p) if alpha * alpha + b * b == p)
        twists = {2 * alpha, -2 * alpha, 2 * beta, -2 * beta}   # traces of i^k * pi_i
        assert (t - e) % 2 == 0 and (t - e) // 2 in twists, (p, t, e, twists)
print("Jac(y^3 = x^4 + 1) ~ (y^2 = x^3 - 1) x (quartic twist of E_i)^2: checked for 5 <= p < 200")
