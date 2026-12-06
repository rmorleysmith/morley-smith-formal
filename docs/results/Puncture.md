### `Puncture`: the completed `L`-function of the Eisenstein series `E_k` at the cusp

The one file computes Mathlib's `L`-function and completed `L`-function `Λ(E_k, s)` of the normalised level-one Eisenstein series `E_k`, `k ≥ 4` even; `Λ(f, s)` is the regularised Mellin transform of `t ↦ f(it) − a₀`. The Dirichlet series is `−(2k/B_k)·ζ(s)ζ(s − k + 1)` on the half-plane of convergence, from the `q`-coefficients of `E_k`, and the identity is continued to `ℂ ∖ {0, 1, k}` by the identity theorem. The values at the integers `2 ≤ n ≤ k − 2` then follow from Mathlib's values of `ζ` at even positive and at negative integers, and the residue at `s = 0` from Mathlib's `WeakFEPair.Λ_residue_zero`.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| For `k ≥ 4` even and `s ∉ {0, 1, k}`: `L(E_k, s) = −(2k/B_k)·ζ(s)·ζ(s − k + 1)`. | `TauTrack.Puncture.L_E` | `Puncture/EisensteinMoments.lean` | Lean | S34(b) |
| For `k ≥ 4` even: `s·Λ(E_k, s) → −1` as `s → 0`, `s ≠ 0`; the completed `L`-function has a pole at `s = 0` with residue `−a₀ = −1`. | `TauTrack.Puncture.tendsto_mul_Λ_E_zero` | `Puncture/EisensteinMoments.lean` | Lean | S34(b) |
| For `k ≥ 4` even and `2 ≤ 2m ≤ k − 2`: `Λ(E_k, 2m) = (−1)^{m+1}·k·B_{2m}·B_{k−2m} / (2m·(k − 2m)·B_k)`, a rational number. | `TauTrack.Puncture.Λ_E_two_mul` | `Puncture/EisensteinMoments.lean` | Lean | S34(b) |
| For `k ≥ 4` even and `3 ≤ 2m + 1 ≤ k − 3`: `Λ(E_k, 2m + 1) = 0`. | `TauTrack.Puncture.Λ_E_two_mul_add_one` | `Puncture/EisensteinMoments.lean` | Lean | S34(b) |
