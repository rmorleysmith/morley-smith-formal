# S44 notes: after three

The motif (chosen by the author, 25 Nov 2026): a new phenomenon begins after 3, and its formula is already
in hand.

Written 25 Nov 2026, night, as the plan for the round after S43. Tags as in `docs/batches/S43-progress.md`; claims
from search summaries are marked as such and are for stage 0 to read and grade.

## 1. The motif, four times

| Where | Up to 3 | At 4 | The formula we already have | After 4 |
|---|---|---|---|---|
| **Siegel modular forms of weight 8** | one form (the Eisenstein series); `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺}` in degrees 1, 2, 3 | a second form appears, a cusp form | `J = Θ⁽⁴⁾_{E₈⊕E₈} − Θ⁽⁴⁾_{D₁₆⁺}`; its coefficients on root configurations are in the ratios `40 : −12 : 6 : 2 : −1 : 1`, `±1` unit at `D₄` (S42 5(c), `[script]`) | `J⁽ᵍ⁾` is defined in every degree |
| **Curves and their Jacobians (the Schottky problem)** | the Jacobians of curves of genus `g` fill `ℍ_g` up to the symmetries: `3g − 3 = g(g + 1)/2` for `g = 2, 3` | the Jacobians form a hypersurface (`9` inside `10`) | the same `J`: it cuts out the Jacobian locus (Igusa 1981, `[source, S]` in S42 5(c)) | at `g = 5` the same formula no longer vanishes on all Jacobians; its zero set among curves is the trigonal divisor (Grushevsky–Salvati Manni, arXiv:0809.1391, `[source, S via search summary]`) |
| **The Hodge conjecture** | a theorem in dimension `≤ 3` (Lefschetz `(1,1)` with hard Lefschetz `[source, S]`) | the first open degree is `H⁴` of fourfolds; on abelian fourfolds the first Hodge classes that no product of divisors explains (Weil classes) | the `ℚ(i)`-determinant `w = w₁ ∧ w₂ ∧ w₃ ∧ w₄` (S43 stage 6, `[script]`), and on surfaces `e₁₂ + e₃₄ = [E × 0] + [0 × E] − [Γ_i]` (`[Lean]`) | exotic classes on abelian varieties of higher dimension; Mumford's fourfolds with `End = ℤ` and extra Hodge classes `[memory]` |
| **Physics (analogy, with a real link)** | the `E₈ × E₈` and `Spin(32)/ℤ₂` heterotic strings have the same lattice partition function on every surface of genus `≤ 3` | at genus 4 they differ, but only off the Jacobian locus, so not on actual Riemann surfaces | `J` again | at genus 5 the difference survives on the trigonal divisor: the cosmological constant of a proposed superstring measure is a non-zero multiple of a modular form (Grushevsky–Salvati Manni `[source, S via search summary]`) |

The defect of the dimension count is itself a formula: `g(g + 1)/2 − (3g − 3) = (g − 2)(g − 3)/2`, zero exactly at
`g = 2, 3`, then `1, 3, 6, …`.

## 2. The objects, and how they relate to what we have

- **Theta constants with characteristics.** For `ε = (a, b) ∈ {0, 1}^{2g}`,
  `θ[ε](Z) = Σ_{n ∈ ℤ^g} exp(πi (n + a/2)ᵀ Z (n + a/2) + πi (n + a/2)ᵀ b)`; `ε` is even when `a·b` is even, and there are
  `2^{g−1}(2^g + 1)` even ones (3, 10, 36, 136 for `g = 1, …, 4`). `Θ_{E₈} = 2^{−g} Σ_{even} θ[ε]⁸` and
  `Θ_{D₁₆⁺} = 2^{−g} Σ_{even} θ[ε]¹⁶` `[memory; for g = 1 this is S42 5(c)'s formula]`, so
  `J = 2^{−2g}(Σ θ[ε]⁸)² − 2^{−g} Σ θ[ε]¹⁶`, a polynomial in theta constants that can be evaluated at any `Z`
  with sums over `ℤ^g` instead of over `ℤ^{16g}`.
- **The product principle** (Lean-reachable now). `siegelTheta_fromBlocks` `[Lean]` says a degree-`(n + m)` theta
  series at `diag(Z₁, Z₂)` is the product of the degree-`n` and degree-`m` ones. So two lattices with equal theta
  series in degrees `n` and `m` have equal degree-`(n + m)` series on block-diagonal matrices, and `J` vanishes on
  every product `A₁ × A₃` and `A₂ × A₂`. These are exactly the boundary of the Jacobian locus (products of
  Jacobians). Our four-curve point `E_i⁴ = diag(i, i, i, i)` is one of them.
- **Weil-type Jacobians.** For `C: y² = x·h(x²)`, `h` of degree 4, genus 4, the automorphism `σ(x, y) = (−x, iy)` has
  `σ² =` the hyperelliptic involution (`−1` on `H¹`) and acts on the differentials `xᵏ dx/y` (`k = 0, …, 3`) by
  `i, −i, i, −i`: **`ℚ(i)` acts on `J(C)` with signature `(2, 2)`** `[hand]`. By a Torelli criterion
  (as quoted in arXiv:1108.5393 `[source, S via search summary]`), Jacobians with such an automorphism come from
  curves of this kind. The family has dimension 3; the Weil family of S43 stage 6 has dimension 4, and the Jacobian
  locus is a hypersurface, so `4 + 9 − 10 = 3` is the expected dimension of their meeting. The Weil classes of these
  Jacobians are covered by Markman; whether the curve gives a direct construction is a question for stage 0.
- **What the curve gives, and what it cannot** `[hand]`. The classes built from `(J(C), θ, ℤ[i])` alone, such as
  the Abel–Jacobi images of symmetric powers and the images of `C` under endomorphisms, are `U(H)`-invariant. S43
  stage 6 shows the Weil classes are `SU(H)`- but not `U(H)`-invariant, so such classes cannot reach them. A
  construction has to break the `U(H)` symmetry, as Markman's sheaves do.
- **Our Siegel machinery.** All of this lives in `ℍ_g`: `siegelTheta` in every degree, `thetaE8 n`, inversion, the
  `Φ` operator, `Equivariance.lean` (`g_γ J_{γZ} = J_Z g_γ`: the Siegel action moves complex structures), and S43's
  `siegelPointN`. Missing: theta constants with characteristics, `D₁₆⁺` as a Lean lattice, period matrices of
  curves.

## 3. Literature anchors (for stage 0 to read and grade)

- Schottky (1888); Igusa, *Schottky's invariant and quadratic forms* (1981): `J` cuts out the Jacobian locus in
  genus 4 `[source, S]` (S42 5(c), through Oura–Poor–Salvati Manni–Yuen arXiv:0811.2259).
- Poor–Yuen (1996): cusp forms of weight 8 in degree 4 are spanned by `J` `[source, S]` (S42 5(c)).
- Grushevsky–Salvati Manni, *The superstring cosmological constant and the Schottky form in genus 5*,
  arXiv:0809.1391 (Amer. J. Math.) `[source, S via search summary]`; follow-ups arXiv:1208.2324 (NSR measures in
  genus 5), arXiv:0908.2113.
- The Schottky problem in general: Shiota (KP equation, 1986), Krichever (trisecants, 2010), Grushevsky's survey
  `[memory]`.
- Weil type: van Geemen's lectures on the Hodge conjecture for abelian varieties (§10 on Weil type) `[memory]`;
  *Abelian fourfolds of Weil type and certain K3 double planes*, arXiv:1209.5997 `[source, title]`; Lombardo,
  Paranjape (Kuga–Satake for K3 double planes) `[memory]`; the Torelli criterion in arXiv:1108.5393.
- Heterotic lattices: Dalla Piazza–Girola–Cacciatori, arXiv:1009.4133 `[source]` (S42 5(c)); arXiv:2112.05168
  `[source, S]`.
- Mumford, *A note of Shimura's paper* (Math. Ann. 1969): abelian fourfolds with `End = ℤ` whose Hodge group is not
  `Sp₈` `[memory]`.
