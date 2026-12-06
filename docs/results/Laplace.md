### `Laplace`: the heat equation for the Jacobi theta function

`ThetaHeat.lean` proves the heat equation for Mathlib's `jacobiTheta₂ z τ = ∑_{n ∈ ℤ} e^{2πinz + πin²τ}` on `Im τ > 0`. Both series of derivatives are obtained by differentiating term by term, using Mathlib's bounds for the terms and its theorem on locally uniform limits of holomorphic functions (`hasSum_deriv_of_summable_norm`); the equation then holds term by term because `(2πin)² = 4πi·πin²`. This is the rank-one case; the heat equation for the Jacobi theta function of a lattice of higher rank is not proved here.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| For `Im τ > 0`, the derivatives of the Jacobi theta function are given by the termwise series: `∂θ/∂τ = ∑_n πin²·e^{2πinz + πin²τ}` and `∂²θ/∂z² = ∑_n (2πin)²·e^{2πinz + πin²τ}`. | `TauTrack.hasSum_deriv_jacobiTheta₂_snd`, `TauTrack.hasSum_deriv_jacobiTheta₂'` | `Laplace/ThetaHeat.lean` | Lean | S20(a) |
| The heat equation: `∂²θ/∂z² = 4πi·∂θ/∂τ` for `θ(z, τ) = ∑_{n ∈ ℤ} e^{2πinz + πin²τ}`, `Im τ > 0`. | `TauTrack.jacobiTheta₂_heat`, `TauTrack.iteratedDeriv_two_jacobiTheta₂` | `Laplace/ThetaHeat.lean` | Lean | S20(a) |
