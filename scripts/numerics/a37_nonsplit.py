"""S51 stage 11: witness for the named input a_37(37a1) = -1 (Modularity37.LFunction37_apply_37).

E: y^2 + y = x^3 - x, discriminant 37. Over F_37 the reduction has one singular point, a node (multiplicative
reduction, since c4 = 48 is a unit mod 37). The node is split when the two tangent slopes lie in F_37, and then
#E~(F_p) = p (with the node and infinity) and a_p = +1; non-split gives p + 2 points and a_p = -1. In both cases
a_p = p + 1 - #E~(F_p). Exact integer arithmetic; standard library.
"""
p = 37
a1, a2, a3, a4, a6 = 0, 0, 1, -1, 0
b2 = a1 * a1 + 4 * a2
b4 = 2 * a4 + a1 * a3
b6 = a3 * a3 + 4 * a6
b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
c4 = b2 * b2 - 24 * b4
assert disc == 37 and c4 == 48 and c4 % p != 0          # multiplicative reduction at 37
F = lambda x, y: (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p
pts = sum(1 for x in range(p) for y in range(p) if F(x, y) == 0) + 1
sing = [(x, y) for x in range(p) for y in range(p) if F(x, y) == 0
        and (2 * y + a1 * x + a3) % p == 0 and (a1 * y - 3 * x * x - 2 * a2 * x - a4) % p == 0]
assert len(sing) == 1
x0, y0 = sing[0]
# tangent cone at the node: with u = x - x0, v = y - y0, the quadratic part is v^2 + a1 u v - (3 x0 + a2) u^2
# (the cubic minus terms); split iff its discriminant a1^2 + 4(3 x0 + a2) is a nonzero square mod p
d = (a1 * a1 + 4 * (3 * x0 + a2)) % p
assert d != 0
is_square = pow(d, (p - 1) // 2, p) == 1
ap = p + 1 - pts
assert (ap == 1) == is_square and ap in (1, -1)
assert ap == -1
print("a_37(37a1) = %d: node at %s, tangent discriminant %d is a non-square mod 37 (non-split); #E~(F_37) = %d"
      % (ap, sing[0], d, pts))
