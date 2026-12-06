r"""S47 stage 8(b): the Fermat sixfold X^6_44, and the Hodge characters no known construction reaches.

X^6_44 : x_0^44 + ... + x_7^44 = 0 in P^7. Its primitive middle cohomology H^6_prim splits into one-dimensional
eigenspaces for the group mu_44^8 / mu_44, indexed by **characters** a = (a_0, ..., a_7), a_i in {1, ..., 43},
sum a_i = 0 mod 44 (Shioda; S42 `fermatChars`, S43 stage 3). A character spans a line of rational Hodge classes
(after Galois descent) iff **Shioda's criterion** holds: sum_i <t a_i> = 44 * 8 / 2 = 176 for every unit t mod 44
(<x> the representative in 1..43); the line then lies in H^{3,3}.

The classification uses S43's machinery (`fermat_hodge_characters.py`, MMRV's restatement, arXiv:2609.27301 sections
3-4), applied to **tuples** of any length l (Hodge: sum <t a_i> = 44 l / 2 for every unit t):
* **linear**: pairs a + b = 0 and singletons eps = (22): classes of linear subspaces (S43 stage 3);
* **decomposable**: a proper sub-multiset is a Hodge tuple (then the complement is one too): a **join** of two
  shorter Hodge tuples (Shioda-Katsura's inductive structure);
* an **atom** is an indecomposable Hodge tuple; it is **quasi-decomposable** in Shioda's sense if, for some pair
  (b, 44 - b), adding the pair lets it split into non-linear Hodge tuples (S43's reading);
* **standard**: Aoki's tuples (i, i + d/p, ..., i + (p-1) d/p, -p i) for p | d; for d = 44, p = 2: (i, i + 22, -2i).
A Hodge tuple is **reached** if it is linear, a quasi-decomposable or standard atom, or a join of reached tuples
(any decomposition). Aoki's theorem (MMRV Thm 4.2) makes reached characters algebraic; what remains are the
exceptional tuples (MMRV, [source, P]). The predicate "reached" is our reading of those criteria, not the theorems.

Asserts:
A. Hodge tuples of degree 44 by length l = 1..8: 1, 22, 42, 293, 743, 3164, 8814, 29610 multisets (enumerated with the
   exact t = 1 sum 22 l as a pruning bound; cross-checked against S43's enumeration of characters for
   l = 2, 4).
B. Atoms by length: 1, 21, 20, 20, 30, 50, 100, 220; the linear atoms are exactly those of length 1 and 2.
C. **The atoms that are not quasi-decomposable**: in length 3 exactly the 20 standard tuples (i, i + 22, -2i); in length
   7 exactly the 20 tuples t * xi_44, t in (Z/44)^x, xi_44 = (8, 11, 15, 19, 27, 31, 43) (MMRV Table 2): its Galois orbit,
   with trivial stabiliser; in lengths 4, 5, 6, 8 none.
D. **On X^6_44 (length 8) the unreached Hodge characters are exactly the 20 multisets t * xi_44 + (22)**: the join of
   the exceptional tuple with eps. Each has exactly two proper Hodge sub-multisets (t * xi_44 and (22)), so the join is
   the only decomposition. As ordered characters: 20 * 8! = 806400, a Galois-stable set, so they span a Q-subspace of
   dimension 806400 of the Hodge classes in H^{3,3}. At length 4 and 6 (the surface and fourfold of degree 44) every
   Hodge tuple is reached: the obstruction first appears in dimension 6 (MMRV Remark 4.15).
E. Totals: dim H^6_prim(X^6_44) = (43^8 + 43)/44 = 265640915401; the Hodge characters (ordered) and the linear ones are
   counted; the open ones are the fraction printed.
F. Type: every unreached character has level 4 under every unit, i.e. type (3, 3) in each Galois conjugate.
G. MMRV's set Q (products of an even number of distinct elements of {4} and the odd primes) up to 70, with the
   degrees of the open exceptional tuples 44 = 4 * 11, 51 = 3 * 17, 52 = 4 * 13, 68 = 4 * 17 in it: 4 plays the role of
   a prime.

Record: docs/batches/S47-progress.md, "Stage 8(b)".
"""
import contextlib
import importlib.util
import io
import math
import os
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("fh", os.path.join(HERE, "fermat_hodge_characters.py"))
fh = importlib.util.module_from_spec(_spec)
with contextlib.redirect_stdout(io.StringIO()):
    _spec.loader.exec_module(fh)                       # S43 stage 3: Shioda's criterion, linear, QD

D = 44
UNITS = fh.units(D)
XI = (8, 11, 15, 19, 27, 31, 43)                      # MMRV Table 2


def hodge_multisets(l):
    """Sorted Hodge tuples of length l, degree D: exact sum D l / 2 (t = 1), then the other units (t and -t give the
    same condition, so t < D/2 suffices)."""
    S = D * l // 2
    check = [t for t in UNITS if 1 < t < D // 2]
    tab = {t: [(t * a) % D for a in range(D)] for t in check}
    out = []

    def rec(prefix, start, s, k):
        if k == l - 1:
            last = S - s
            if start <= last <= D - 1:
                ms = prefix + [last]
                if all(sum(tab[t][a] for a in ms) == S for t in check):
                    out.append(tuple(ms))
            return
        rem = l - k - 1
        for a in range(start, D):
            if s + a * (rem + 1) > S:
                break
            if s + a + rem * (D - 1) < S:
                continue
            prefix.append(a)
            rec(prefix, a, s + a, k + 1)
            prefix.pop()

    rec([], 1, 0, 0)
    return out


def orderings(ms):
    return fh.orderings(ms)


def run():
    print("S47 stage 8(b): the Fermat sixfold X^6_44\n")
    # A. Hodge tuples by length
    H = {l: hodge_multisets(l) for l in range(1, 9)}
    counts = [len(H[l]) for l in range(1, 9)]
    assert counts == [1, 22, 42, 293, 743, 3164, 8814, 29610], counts
    for l in (2, 4):                                   # S43 enumerates characters (sum = 0 mod d): even lengths
        assert sorted(H[l]) == sorted(fh.hodge_multisets(D, l, UNITS)), (l, "agrees with S43's enumeration")
    assert all(sum(ms) == 22 * l for l in H for ms in H[l]), "odd lengths sum to d/2 mod d, even to 0"

    Hs = {l: set(v) for l, v in H.items()}
    print("A. Hodge tuples of degree 44 by length 1..8 (multisets):", counts)

    # B. atoms
    def proper_hodge_subs(ms):
        out = set()
        for r in range(1, len(ms)):
            for idx in combinations(range(len(ms)), r):
                s = tuple(ms[i] for i in idx)
                if s in Hs[r]:
                    out.add(s)
        return out

    subs = {ms: proper_hodge_subs(ms) for l in range(1, 9) for ms in H[l]}
    atoms = {l: [ms for ms in H[l] if not subs[ms]] for l in range(1, 9)}
    acounts = [len(atoms[l]) for l in range(1, 9)]
    assert acounts == [1, 21, 20, 20, 30, 50, 100, 220], acounts
    for l in range(1, 9):
        assert all(fh.is_linear(ms, D) == (l <= 2) for ms in atoms[l]), (l, "linear atoms are lengths 1, 2")
    print("B. atoms (indecomposable Hodge tuples) by length:", acounts, "; linear exactly in lengths 1, 2")

    # C. atoms that are not quasi-decomposable
    nonqd = {l: [ms for ms in atoms[l] if not fh.is_linear(ms, D) and not fh.is_quasi_decomposable(ms, D, UNITS)]
             for l in range(3, 9)}
    standard = sorted({tuple(sorted((i, (i + 22) % D, (-2 * i) % D))) for i in range(1, D) if (2 * i) % D != 22
                       and i % 22})
    assert sorted(nonqd[3]) == standard and len(standard) == 20, "length 3: the standard tuples (i, i+22, -2i)"
    orbit = sorted({tuple(sorted((t * a) % D for a in XI)) for t in UNITS})
    assert len(orbit) == len(UNITS) == 20, "trivial stabiliser"
    assert sorted(nonqd[7]) == orbit, "length 7: the Galois orbit of xi_44"
    assert all(not nonqd[l] for l in (4, 5, 6, 8))
    print("C. not quasi-decomposable: length 3 -> the 20 standard tuples (i, i+22, -2i); length 7 -> the 20 tuples"
          " t*xi_44 (Galois orbit, trivial stabiliser); lengths 4, 5, 6, 8 -> none")

    # D. reachability
    reached = {}
    std = set(standard)

    def is_reached(ms):
        if ms in reached:
            return reached[ms]
        l = len(ms)
        if fh.is_linear(ms, D):
            r = True
        elif not subs[ms]:
            r = ms in std or ms not in set(nonqd.get(l, []))
        else:
            r = False
            for s in subs[ms]:
                rest = fh.remove(ms, s)
                if is_reached(s) and is_reached(rest):
                    r = True
                    break
        reached[ms] = r
        return r

    unreached = {l: [ms for ms in H[l] if not is_reached(ms)] for l in range(1, 9)}
    target = sorted(tuple(sorted(o + (22,))) for o in orbit)
    assert sorted(unreached[8]) == target, "X^6_44: unreached = t*xi_44 + (22)"
    assert not unreached[4] and not unreached[6], "the surface and fourfold of degree 44: everything reached"
    for ms in target:
        o = tuple(a for a in ms if a != 22)
        assert subs[ms] == {o, (22,)}, (ms, "the join is the only decomposition")
        assert all(sum((t * a) % D for a in ms) == 4 * D for t in UNITS), "F. level 4 under every unit: type (3,3)"
    n_open = sum(orderings(ms) for ms in target)
    assert n_open == 20 * math.factorial(8) == 806400
    print("D. X^6_44 (length 8): unreached Hodge characters = the 20 multisets t*xi_44 + (22); each has exactly the two"
          " Hodge sub-tuples t*xi_44, (22)")
    print("   as ordered characters: 20 * 8! = %d; the surface (l = 4) and fourfold (l = 6) of degree 44: all reached"
          % n_open)
    print("   unreached by length 1..8:", [len(unreached[l]) for l in range(1, 9)])

    # E. totals
    dim_prim = (43 ** 8 + 43) // 44
    assert (43 ** 8 + 43) % 44 == 0 and dim_prim == 265640915401
    n_hodge = sum(orderings(ms) for ms in H[8])
    n_lin = sum(orderings(ms) for ms in H[8] if fh.is_linear(ms, D))
    print("E. dim H^6_prim = %d; Hodge characters %d (linear %d); unreached %d = %.4f%% of the Hodge characters"
          % (dim_prim, n_hodge, n_lin, n_open, 100 * n_open / n_hodge))
    print("F. every unreached character has level 4 under all 20 units: type (3,3)")

    # G. MMRV's set Q
    odd_primes = [p for p in range(3, 71) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    elems = [4] + odd_primes
    Q = set()
    for r in range(2, 5, 2):
        for c in combinations(elems, r):
            q = math.prod(c)
            if q <= 70:
                Q.add(q)
    Q = sorted(Q)
    assert {44, 51, 52, 68} <= set(Q) and 33 in Q
    print("G. Q up to 70 (even products of distinct elements of {4} and odd primes):", Q)
    print("   open exceptional degrees 44 = 4*11, 51 = 3*17, 52 = 4*13, 68 = 4*17 all lie in Q")
    print("\nall assertions passed")
    return dict(n_hodge=n_hodge, n_lin=n_lin, n_open=n_open)


if __name__ == "__main__":
    run()
