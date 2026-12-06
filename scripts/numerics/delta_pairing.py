import importlib.util, sys, io, contextlib
spec = importlib.util.spec_from_file_location("p2", "pairing_check.py")
p2 = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(p2)
from fractions import Fraction as F
w = 10
def poly(d):  # d: {j: coeff} for X^j Y^(w-j)
    v = [F(0)]*(w+1)
    for j, c in d.items(): v[j] = F(c)
    return v
Pp = poly({8: 1, 6: -3, 4: 3, 2: -1})            # X^2 Y^2 (X^2 - Y^2)^3
Pm = poly({9: 4, 7: -25, 5: 42, 3: -25, 1: 4})   # 4X^9Y - 25X^7Y^3 + 42X^5Y^5 - 25X^3Y^7 + 4XY^9
e  = poly({10: 1, 0: -1})
def inW(P):
    a = p2.add(P, p2.act(P, p2.S, w)); u = p2.act(P, p2.U, w)
    b = p2.add(p2.add(P, u), p2.act(u, p2.U, w))
    return all(x == 0 for x in a) and all(x == 0 for x in b)
def br(P, Q): return p2.B(p2.sub(p2.act(P, p2.T, w), p2.act(P, p2.Ti, w)), Q, w)
Ppe = [x + F(36, 691)*y for x, y in zip([-t for t in Pp], e)]   # (36/691)(X^10 - Y^10) - X^2Y^2(X^2-Y^2)^3
print("P+ in W:", inW(Pp), " P- in W:", inW(Pm), " (36/691)e - P+ in W:", inW(Ppe), " e in W:", inW(e))
print("{P+,P-} =", br(Pp, Pm), " {P-,P+} =", br(Pm, Pp), " {P+,P+} =", br(Pp, Pp), " {P-,P-} =", br(Pm, Pm))
print("{P+,e} =", br(Pp, e), " {P-,e} =", br(Pm, e))
