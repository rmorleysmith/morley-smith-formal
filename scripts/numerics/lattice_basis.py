"""Is {P+, P-, e} a Z-basis of the integral period polynomials W_w(Z)?  Gram matrix of the bracket.
Exact arithmetic.  Not a proof."""
import importlib.util, io, contextlib, itertools
from fractions import Fraction as F
from math import gcd, factorial, comb
spec = importlib.util.spec_from_file_location("p2", "pairing_check.py")
p2 = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(p2)

def det3(m):
    return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
            + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
w = 10
def poly(d):
    v = [F(0)]*(w+1)
    for j, c in d.items(): v[j] = F(c)
    return v
Pp = poly({8: 1, 6: -3, 4: 3, 2: -1}); Pm = poly({9: 4, 7: -25, 5: 42, 3: -25, 1: 4}); e = poly({10: 1, 0: -1})
rows = [Pp, Pm, e]
g = 0
for cols in itertools.combinations(range(w+1), 3):
    d = det3([[int(r[c]) for c in cols] for r in rows]); g = gcd(g, abs(d))
print("w = 10: gcd of the 3x3 minors of [P+, P-, e] =", g, "(1 means they are a Z-basis of W_10(Z))")
def br(P, Q): return p2.B(p2.sub(p2.act(P, p2.T, w), p2.act(P, p2.Ti, w)), Q, w)
print("Gram matrix of the bracket on (P+, P-):", [[br(a, b) for b in (Pp, Pm)] for a in (Pp, Pm)])
# denominators of the invariant pairing and of the bracket on integral forms
def unit(j, w):
    v = [F(0)]*(w+1); v[j] = F(1); return v
for w2 in (4, 10, 12, 16):
    dens = set(); densb = set()
    for i in range(w2+1):
        for k in range(w2+1):
            dens.add(p2.B(unit(i, w2), unit(k, w2), w2).denominator)
            x = p2.B(p2.sub(p2.act(unit(i, w2), p2.T, w2), p2.act(unit(i, w2), p2.Ti, w2)), unit(k, w2), w2)
            densb.add(x.denominator)
    from math import lcm
    print(f"w = {w2}: lcm of denominators of <b_i, b_k> = {lcm(*dens)}  (lcm of C(w,k) = {lcm(*[comb(w2,k) for k in range(w2+1)])}); of the bracket on monomials = {lcm(*densb)}")
