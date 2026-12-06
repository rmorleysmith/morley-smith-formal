### `SiegelSingularSeries`: the local factors of the genus-two Siegel series, packaged with a Mathlib-only statement

`Challenge.lean` states, with Mathlib definitions only, the exponential sums `S_T(a)` of the singular series of the degree-two Siegel Eisenstein series, written as sums over the Plücker coordinates of the bottom rows of `Sp₄(ℤ)` with `det C = a`, and Kaufhold's polynomials; `Solution.lean` proves the statements from `SingularSeries/` (`plSum_eq`, `kaufG_eq'`, `kaufF_eq`). The local factors are Kaufhold's (1959) and their divisor-sum forms are Maass's (1971) and Cohen's (1975), for the Fourier coefficients of Siegel's Eisenstein series (Siegel 1939); the proof counts points on the cone `bc = x²` of Plücker coordinates, modulo `p` through the Veronese map and modulo `p^j` by two lattice moves proved by Hensel lifting.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| `S_T(a)` is multiplicative in `a`. | `SiegelSingularSeries.plSum_mul` | `SiegelSingularSeries/Solution.lean` | Lean | S65 |
| For an odd prime `p` and `T = (n, r, m) ≢ 0` mod `p`: `S_T(p) = χ_p(r² − 4nm)·p − 1`. | `SiegelSingularSeries.plSum_prime` | `SiegelSingularSeries/Solution.lean` | Lean | S65 |
| For `T = p^α T₀`, `r² − 4nm = p^{2β}Δ₁` with `p² ∤ Δ₁` and `χ = (Δ₁/p)`: `(1 − χpX)·Σ_j S_T(p^j)X^j = (1 − X)(1 − p²X²)·F_{α, β+α}(X)` with Kaufhold's polynomial `F`; `G_b` has a closed form. | `SiegelSingularSeries.kaufhold`, `SiegelSingularSeries.kaufG_eq` | `SiegelSingularSeries/Solution.lean` | Lean | S65 F7 |
| At `X = p^{−k}` Kaufhold's polynomials give the `p`-parts of Cohen's divisor sum and of Maass's sum over the content of `T`. | `SiegelSingularSeries.cohen_G`, `SiegelSingularSeries.cohen_F` | `SiegelSingularSeries/Solution.lean` | Lean | S65 F7 |
