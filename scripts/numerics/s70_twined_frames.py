"""S70 side check: are our CM eta quotients the denominators of twined characters of lattice VOAs?

Mason's correspondence (1985; Dummit-Kisilevsky-McKay for multiplicative eta products): an
automorphism g of an even lattice L with characteristic polynomial prod_k (x^k - 1)^{a_k} (frame
shape prod k^{a_k}) gives eta_g = prod_k eta(kz)^{a_k}. The trace of g on the Fock space is 1/eta_g,
so the twined character of V_L is Theta_{L^g}(z)/eta_g(z) (L^g the fixed sublattice, up to the
phases of the lifted automorphism, ignored here).

The test: W(E8) acting on E8. Sample Weyl group elements (exact integer matrices in the simple-root
basis), read off the frame shapes, and for the frame shapes 2.6 and 4^2 report the Gram matrix of the
fixed sublattice. On E8^3 these give eta(2z)^3 eta(6z)^3 (= f_2 of S69) and eta(4z)^6 (S62's CM form).
Exact integer arithmetic throughout (sympy for characteristic polynomials and kernels).

Run: python3 scripts/numerics/s70_twined_frames.py
"""
import random
import sympy as sp

# E8 Cartan matrix (Bourbaki labelling)
C = sp.Matrix([
    [2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0],
    [0, -1, -1, 2, -1, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]])
n = 8
# simple reflection s_i in the root basis: s_i(a_j) = a_j - C[i,j]... column j = image of a_j
S = []
for i in range(n):
    M = sp.eye(n)
    for j in range(n):
        M[i, j] -= C[j, i]
    S.append(M)
x = sp.symbols('x')


def frame(M):
    """Write charpoly as prod (x^k - 1)^{a_k} (a_k may be negative), or None."""
    p = sp.Poly(M.charpoly(x).as_expr(), x)
    a = {}
    for k in range(1, 31):
        while True:
            q, r = sp.div(p, sp.Poly(x ** k - 1, x))
            # only divide if all cyclotomic Phi_k content is used; do it by Mobius below instead
            break
    # Mobius inversion over cyclotomic multiplicities
    fac = sp.factor_list(p.as_expr())[1]
    mult = {}
    for f, e in fac:
        for k in range(1, 61):
            if sp.expand(sp.cyclotomic_poly(k, x) - f) == 0:
                mult[k] = mult.get(k, 0) + e
                break
        else:
            return None
    ks = sorted(set(d for k in mult for d in sp.divisors(k)) | set(mult))
    a = {}
    for k in sorted(ks, reverse=True):
        # m_d = sum_{k: d | k} a_k  for each cyclotomic d
        pass
    # solve m_d = sum_{d | k} a_k by downward recursion
    top = max(mult)
    for k in range(top, 0, -1):
        m = mult.get(k, 0)
        s = sum(a.get(K, 0) for K in range(2 * k, top + 1, k))
        if m - s:
            a[k] = m - s
    return tuple(sorted(a.items()))


random.seed(1)
found = {}
want = {((2, 1), (6, 1)): '2.6', ((4, 2),): '4^2'}
G = C  # Gram matrix of E8 in the root basis
for trial in range(4000):
    M = sp.eye(n)
    for _ in range(random.randint(1, 40)):
        M = M * S[random.randrange(n)]
    fr = frame(M)
    if fr is None or fr in found:
        continue
    found[fr] = M
print(f'{len(found)} frame shapes found in W(E8) (sampled):')
print('  ' + ', '.join('.'.join(f'{k}^{e}' if e != 1 else f'{k}' for k, e in fr) for fr in sorted(found)))
for fr, name in want.items():
    assert fr in found, f'frame {name} not found'
    M = found[fr]
    import itertools
    A = M - sp.eye(n)
    K = A.nullspace()
    # the fixed lattice Z^8 cap Q-span(K): integer combinations t1 k1/D + t2 k2/D
    Ks = [k * sp.lcm([sp.fraction(c)[1] for c in k]) for k in K]
    D = 12
    vs = []
    for t1 in range(-3 * D, 3 * D + 1):
        for t2 in range(-3 * D, 3 * D + 1):
            v = (t1 * Ks[0] + t2 * Ks[1]) / D
            if any(v) and all(c.is_integer for c in v):
                vs.append(v)
    vs.sort(key=lambda v: (v.T * G * v)[0])
    best = None
    for u, v in itertools.combinations(vs[:60], 2):
        Gm = sp.Matrix.hstack(u, v).T * G * sp.Matrix.hstack(u, v)
        d = Gm.det()
        if d != 0 and (best is None or d < best[0]):
            best = (d, Gm)
    d, Gm = best
    print(f'frame {name}: fixed sublattice rank {len(K)}, reduced Gram {Gm.tolist()}, det {d}, '
          f'minimum norm {min((v.T*G*v)[0] for v in vs)}')
