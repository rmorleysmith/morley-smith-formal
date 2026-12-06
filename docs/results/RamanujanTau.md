### `RamanujanTau`: Ramanujan's tau function as an integer-valued multiplicative function

`Basic.lean` bundles the coefficients `τ(n)` of the modular discriminant `Δ` as an arithmetic function with integer values and transfers TauCeti's statements on the complex coefficients (integrality, multiplicativity, the prime-power recursion) to the integers. The product formula is obtained from TauCeti's coefficient formula for the Hecke operators at level one, after showing with the Sturm bound that `Tₙ Δ = τ(n)Δ`. The congruence modulo 691 follows from the identity `E₄³ = E₁₂ + (720 − 65520/691)Δ`, also proved with the Sturm bound, and the integrality of the coefficients of `E₄³`. `Solution.lean` proves the single statement of `Challenge.lean`, which uses Mathlib definitions only.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| There is an arithmetic function `τ : ℕ → ℤ` whose value at `n` is the `n`-th `q`-expansion coefficient of `Δ`; `τ(1) = 1`. | `TauTrack.ramanujanTau`, `TauTrack.ramanujanTau_spec`, `TauTrack.ramanujanTau_one` | `RamanujanTau/Basic.lean` | Lean | C3 |
| `τ` is multiplicative: `τ(mn) = τ(m)τ(n)` for coprime `m`, `n` (conjectured by Ramanujan, proved by Mordell). | `TauTrack.ramanujanTau_isMultiplicative` | `RamanujanTau/Basic.lean` | Lean | C3 |
| `τ(p^{r+2}) = τ(p)τ(p^{r+1}) − p¹¹τ(p^r)` for every prime `p`. | `TauTrack.ramanujanTau_prime_pow` | `RamanujanTau/Basic.lean` | Lean | C3 |
| `Δ` is an eigenvector of every Hecke operator `Tₙ` of level one, `n ≥ 1`, with eigenvalue `τ(n)`. | `TauTrack.heckeTLevelOne_Δ₁₂` | `RamanujanTau/Basic.lean` | Lean | C3 |
| The product formula: `τ(m)τ(n) = ∑_{d ∣ (m, n)} d¹¹·τ(mn/d²)` for all `m`, `n`. | `TauTrack.ramanujanTau_mul` | `RamanujanTau/Basic.lean` | Lean | C3 |
| `E₄³ = E₁₂ + (720 − 65520/691)Δ` as modular forms of weight 12 and level one. | `TauTrack.E₄_cube_eq` | `RamanujanTau/Basic.lean` | Lean | C3 |
| Ramanujan's congruence: `τ(n) ≡ σ₁₁(n) (mod 691)` for every `n`. | `TauTrack.ramanujanTau_congr` | `RamanujanTau/Basic.lean` | Lean | C3 |
| Stated with Mathlib definitions only: there is an arithmetic function `τ : ℕ → ℤ` whose values are the coefficients of `Δ`, which is multiplicative, satisfies the prime-power recursion and the product formula, and satisfies `τ(n) ≡ σ₁₁(n) (mod 691)`. | `RamanujanTau.exists_tau` | `RamanujanTau/Solution.lean` | Lean | C3 |
