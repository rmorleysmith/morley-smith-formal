# S42 evidence: numerical results and the links between them

Recorded 25 Nov 2026. Everything below is asserted by one script,
`scripts/numerics/s42_evidence.py` (standard library, about 6 seconds, exits 0). Nothing here is a
proof. Each result is exact on the range tested, or holds to 45 digits.

## 1. Results

| # | Result | Strength | Theorem it is an instance of |
|---|---|---|---|
| A | The degree-two theta series of `ℤ[i]` counts Gaussian divisors: for `T = (a b; b c)`, `r(T) = 0` unless `det T = d²`, and then `r(T) = #{α : Nα = a, α ∣ b + id} + #{α : Nα = a, α ∣ b − id}` | exact, 14,667 matrices with entries ≤ 25 | representation of binary forms by binary forms (Gauss); Siegel |
| B1 | `D = −20`: `r_{x²+5y²} + r_{2x²+2xy+3y²} = 2(1 ∗ χ₋₂₀)` and the difference is `2(χ₋₄ ∗ χ₅)` | exact, `n ≤ 300` | genus theory (Gauss, Dirichlet) |
| B2 | `D = −23`: `θ_{x²+xy+6y²} − θ_{2x²+xy+3y²} = 2η(z)η(23z)` | exact, `n ≤ 300` | Hecke; the weight-one form of the `S₃` field of `x³ − x − 1` |
| C1 | `L(η(4z)⁶, 2) = ϖ²/8 = 0.85939822725254660343…` | 45 digits | Damerell; Deligne's period conjecture for a CM motive |
| C2 | `L(η(4z)⁶, 1) = ϖ²/(4π)` | 45 digits | the functional equation applied to C1 |
| C3 | `E₄(i) = 3ϖ⁴/π⁴`, that is `∑′_{α ∈ ℤ[i]} α⁻⁴ = ϖ⁴/15` | 45 digits | Hurwitz |
| D | Characters of `μ₄^m` on the Fermat quartic, by Hodge type: surface 1, 19, 1; fourfold 21, 141, 21 | exact (finite count) | Griffiths; Katz; Shioda |
| E1 | The 960 planes on the Fermat quartic fourfold `Y ⊂ ℙ⁵` span a lattice of rank 142 = 1 + 141, positive definite; the sum of all planes is `240·h²` | exact (rank modulo `2⁶¹ − 1`, bounded above by 142; signs by exact `LDLᵀ`) | Shioda, Ran: the Hodge conjecture for Fermat varieties of degree 4 |
| E2 | `Gal(ℚ(ζ₈)/ℚ)` acts on that lattice with character `(142, 0, 42, 0) = 46·1 ⊕ 46χ₋₄ ⊕ 25χ₈ ⊕ 25χ₋₈` | exact | — (our computation) |
| E3 | For every odd `p < 200`: `#Y(𝔽_p) = 1 + p + p² + p³ + p⁴ + p²(t(p) − 1) + s(p)·p·a_p(η(4z)⁶)`, with `t = 142, 0, 42, 0` and `s = 21, 0, 9, 0` for `p ≡ 1, 3, 5, 7 mod 8` | exact, 45 primes | Weil (Jacobi sums); Tate's conjecture for `Y` |

`ϖ = π/AGM(1, √2) = 2.62205755429211981046…` is the lemniscate constant (Gauss, 1799).

## 2. The table that E gives

| Field | Classes from planes | Pole of `L(H⁴(Y), s)` at `s = 3` |
|---|---|---|
| ℚ | 46 | 46 |
| ℚ(i) | 92 | 92 |
| ℚ(ζ₈) | 142 | 142 |

Reading of E3: `H⁴(Y) = (plane classes) ⊕ 15·T(−1) ⊕ 6·T(−1) ⊗ χ₈`, where `T` is the transcendental part
of the Fermat quartic **surface**. So
`L(H⁴(Y), s) = ζ(s−2)⁴⁶ L(χ₋₄, s−2)⁴⁶ L(χ₈, s−2)²⁵ L(χ₋₈, s−2)²⁵ · L(ψ, s−1)¹⁵ L(ψχ₈, s−1)⁶`
up to the factor at 2. The last two factors have no pole at `s = 3`, so the pole order is the number of
trivial characters over each field: 46, 92, 142. This is the analogue of 109 / 212 / 404 on a fourfold
that is not a product.

The split 15 + 6 is read from the numbers: `21 = 15 + 6` and `9 = 15 − 6` have one solution in signs.
There are 15 characters of shape `(1,1,1,1,2,2)` and 6 of shape `(1,1,1,1,1,3)` among the 21 of type
`(3,1)`. Deriving the signs from Jacobi sums is stage 8 of S42.

The intersection numbers used in E1 are derived, not looked up:
- `P·P = c₂(N_{P/Y}) = 7`, from `c(N) = (1 + h)³/(1 + 4h) = 1 − h + 7h²`;
- two planes meeting in a line `ℓ`: `P·P′ = c₁(T_Y|_ℓ) − c₁(T_P|_ℓ) − c₁(T_{P′}|_ℓ) + c₁(T_ℓ) = 2 − 3 − 3 + 2 = −2`;
- two planes meeting in one point are transverse: `P·P′ = 1`.
The same formulas give the known values 3 and −1 for a cubic fourfold. Positive definiteness of the
result is what the Hodge–Riemann relations require of `(2,2)` classes on a fourfold, and `∑P = 240h²`
checks against `h²·h² = 4` (`960 · 240 = 240² · 4`).

## 3. Links

1. **One Hecke character, three places.** `ψ(a + bi) = ±(a + bi)²` is the theta series `η(4z)⁶` (S41
   stage 3), the Frobenius on `T` of the surface (S41 stage 1), and now the whole transcendental part
   of `H⁴` of the fourfold, 21 times (E3).
2. **One period, three places.** `ϖ` is the arc length of the lemniscate and the period of the curve
   `ℂ/ℤ[i]`. It gives the lattice sum over `ℤ[i]` (C3), the values `L(η(4z)⁶, 1)` and `L(η(4z)⁶, 2)`
   (C1, C2), and, by the Beta integral, the integral of the holomorphic 2-form of the Fermat quartic
   over a cycle (expected: a root of unity times `ϖ²`; stage 6). The L-value of `T` at `s = 2` is a
   rational multiple of the period of `T`: Deligne's conjecture in a case we can compute by hand.
3. **One lattice, increasing degree.** For `ℤ[i]`, degree one is the convolution `1 ∗ χ₋₄` over `ℤ`
   (`r₂ = 4(1 ∗ χ₋₄)`); degree two is divisibility in `ℤ[i]` (A). Raising the degree is the step from
   Dirichlet's arithmetic to Hecke's.
4. **One sum of Euler products.** For `D = −20` the Epstein zeta function of `x² + 5y²` is
   `ζ(s)L(s, χ₋₂₀) + L(s, χ₋₄)L(s, χ₅)` (B1). Both terms satisfy GRH (now a theorem); the sum has zeros
   off the line (Davenport–Heilbronn). For `D = −23` the difference of two Epstein zeta functions is
   the first L-function in our work that is not built from Dirichlet characters (B2), and it is at
   once a Hecke, an Artin and a modular L-function.
5. **Four characters, two varieties.** The algebraic classes of the surface and of the fourfold are
   both sums of `1, χ₋₄, χ₈, χ₋₈`, the characters of `Gal(ℚ(ζ₈)/ℚ)`: `5, 3, 6, 6` on `NS(X)` and
   `46, 46, 25, 25` on `H⁴(Y)`. Pole orders are counts of the trivial character: 109 / 212 / 404 and
   46 / 92 / 142.
6. **Three counts agree twice.** Hodge classes (from characters: 20 and 142), algebraic classes (lines:
   rank 20; planes: rank 142) and Tate classes (point counts) agree for the surface and for the
   fourfold. That is the Hodge conjecture and the Tate conjecture in two cases, computed.

## 4. Standing

The identities are instances of the theorems named in the last column, which is why they can be built
on. All the numbers were computed here before any source was consulted. Stage 0 of S42 then
checked the literature (`docs/batches/S42-progress.md` §0.3, 25 Nov 2026):

- **In print:** the 960 planes, the intersection numbers `7, −2, 1, 0` (as
  `P·P′ = (1 − (1 − d)^{m+1})/d`), rank 142 and the stronger integral statement
  (Aljovin–Movasati–Villaflor, arXiv:1711.02628; Degtyarev–Shimada 2016); `L(η(4z)⁶, 2) = Γ(1/4)⁴/(64π)`
  (Rogers–Wan–Zucker, arXiv:1303.2259); the `D = −23` identity (Serre 2003, after Hecke); Hurwitz's sum.
  Our independent values agree with all of them.
- **Not found in that search:** the Galois character `(142, 0, 42, 0)` and the table 46 / 92 / 142; the
  point-count formula for `Y` with `s = 21, 9`; the Gaussian-divisor formula for the degree-two theta
  series of `ℤ[i]` (its frame, representation of binary forms by binary forms, is classical).
- **A discrepancy:** Rogers–Wan–Zucker print `L(η(4z)⁶, 1)` as twice our value. Ours satisfies the
  functional equation and the 45-digit check.

## 5. Sources

- Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. 245 (1979) 175–198:
  https://eudml.org/doc/163317
- Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. 42 (1980) 121–142:
  https://numdam.org/item/CM_1980__42_1_121_0/
- Surveys: https://arxiv.org/abs/2105.04695 (known cases of the Hodge conjecture);
  https://arxiv.org/abs/2101.04739 (notes on the Hodge conjecture for Fermat varieties)
- Weil, *Jacobi sums as "Grössencharaktere"*, Trans. AMS 73 (1952) 487–495:
  https://www.ams.org/tran/1952-073-03/S0002-9947-1952-0051263-0/
- Davenport–Heilbronn 1936, through Lee, *On the zeros of Epstein zeta functions*:
  https://arxiv.org/abs/1204.6297
- Rallis tower and stable range: https://arxiv.org/abs/1207.4709
- Buskin, *Every rational Hodge isometry between two K3 surfaces is algebraic*:
  https://arxiv.org/abs/1510.02852
- Aspinwall–Kallosh, *Fixing all moduli for M-theory on K3 × K3*: https://arxiv.org/abs/hep-th/0506014
- Moore, *Arithmetic and attractors*: https://arxiv.org/abs/hep-th/9807087
- Formal statement of the Hodge conjecture in Lean: https://github.com/Paul-Lez/HodgeConjecture
- RH and Dirichlet GRH in Lean: https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ ;
  https://github.com/leanprover-community/riemann-hypothesis ; https://math.mit.edu/~drew/grh/

Not yet checked against a source (from memory): Hurwitz 1899; Damerell 1970; Deligne 1979; Pham 1965;
Bombieri–Hejhal 1995.
