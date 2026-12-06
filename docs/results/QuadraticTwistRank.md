### `QuadraticTwistRank`: rank over a quadratic extension, packaged with a Mathlib-only statement

`Challenge.lean` states, with Mathlib definitions only, the rank formula over a quadratic extension and rank 0 over `ℚ(ζ₁₂)` for two CM curves; `Solution.lean` proves them from `Zeta12/RankTwistSum.lean` and the 2-descents of `ParityDescent/`. The formula is the classical decomposition through the quadratic twist (as in Silverman, *The Arithmetic of Elliptic Curves*, Ch. X); rank 0 of `y² = x³ − x` over `ℚ` is Fermat's theorem that 1 is not a congruent number, and rank 0 of `y² = x³ − 432` over `ℚ` is Euler's case `n = 3` of Fermat's last theorem.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| For a separable quadratic extension `L = K(z)`, `z² = d ∈ K`, `2 ≠ 0` in `K`, and `E : y² = x³ + ax + b` over `K` with twist `E_d : y² = x³ + d²ax + d³b`: `rank E(L) = rank E(K) + rank E_d(K)`. | `QuadraticTwistRank.rank_short_twist` | `QuadraticTwistRank/Solution.lean` | Lean | S67 |
| `y² = x³ − x` and `y² + y = x³` have rank 0 over `ℚ(ζ₁₂) = ℚ(i)(√−3)`: the formula, applied twice, reduces this to rank 0 over `ℚ` of six curves, each proved by a 2-descent. | `QuadraticTwistRank.finrank_curve32a`, `QuadraticTwistRank.finrank_curve27a3` | `QuadraticTwistRank/Solution.lean` | Lean | S67 |
