### `HeckeZeta12`: a Hecke `L`-function of `ℚ(ζ₁₂)`, packaged with a Mathlib-only statement

`Challenge.lean` states, with Mathlib definitions only, the character `ψ` on the ideals of `ℤ[ζ₁₂]` given on a generator `π` by `ψ(π) = Φ₁(N₁π)Φ₂(N₂π)` (relative norms to `ℚ(i)` and `ℚ(ρ)`; `ψ = 0` on ideals of norm not prime to 6), and `Solution.lean` proves the statements by identifying each definition with its counterpart in `PsiRankinSelberg/` (`psi_eq`). The analytic continuation and functional equation of Hecke `L`-functions are Hecke's (1918, 1920) and the root number is given by Tate's thesis (1950); the proof re-derives this case by the Rankin–Selberg method (Rankin 1939, Selberg 1940) in Shimura's form (1976).

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| `ψ` is completely multiplicative on ideals, with `ψ(ℤ[ζ₁₂]) = 1`. | `HeckeZeta12.psi_mul`, `HeckeZeta12.psi_top` | `HeckeZeta12/Solution.lean` | Lean | S69 |
| `Σ_𝔞 ψ(𝔞) N𝔞^{−t}` converges absolutely for `Re t > 5/2`. | `HeckeZeta12.summable_psi` | `HeckeZeta12/Solution.lean` | Lean | S69 |
| There is an entire function `Λ`, not identically zero, equal to `2·144^{t−1}π^{1−t}(4π)^{−t}Γ(t − 1)Γ(t)·Σ ψ(𝔞)N𝔞^{−t}` for `Re t > 7/2`, with `Λ(4 − t) = −Λ(t)`; so `Λ(2) = 0`. | `HeckeZeta12.functional_equation` | `HeckeZeta12/Solution.lean` | Lean | S69 |
