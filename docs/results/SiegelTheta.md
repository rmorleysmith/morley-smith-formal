### `SiegelTheta`: the theta series of an even unimodular lattice as a Siegel modular form, stated with Mathlib definitions only

`Challenge.lean` states, with definitions written out from Mathlib alone, that the theta series `Θ_L(Z) = ∑_{x ∈ Lⁿ} exp(πi·tr(G(x)Z))` of an even unimodular lattice `L` of rank `2k` is a Siegel modular form of weight `k` for `Sp(2n, ℤ)`: absolute convergence, holomorphy, the transformation law and boundedness. `Solution.lean` restates the four statements and proves them by identifying the series with `TauTrack.Siegel.siegelTheta` and applying the theorems of the `Siegel` folder (`summable_norm_thetaTerm`, `differentiableOn_siegelTheta`, `siegelTheta_smul`, `norm_siegelTheta_le`). The folder also holds `formalization.yaml` and `comparator.json` for the external checker.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| For a discrete subgroup `L` of a finite-dimensional Euclidean space and a complex `n × n` matrix `Z` with `Im Z` positive definite, the series `∑_{x ∈ Lⁿ} exp(πi·tr(G(x)Z))`, `G(x)_{ij} = ⟨x_i, x_j⟩`, converges absolutely. | `SiegelTheta.summable_norm` | `SiegelTheta/Solution.lean` | Lean | S3 |
| `Θ_L` is complex differentiable, as a function of the `n²` entries, on the open set of matrices whose symmetric part has positive definite imaginary part. | `SiegelTheta.differentiableOn` | `SiegelTheta/Solution.lean` | Lean | S3 |
| For `L` an even unimodular lattice of rank `2k`, `M = (A B; C D) ∈ Sp(2n, ℤ)` and `Z` symmetric with `Im Z` positive definite: `Θ_L((AZ + B)(CZ + D)⁻¹) = det(CZ + D)^k·Θ_L(Z)`. | `SiegelTheta.map_symplectic` | `SiegelTheta/Solution.lean` | Lean | S3 |
| For every `c > 0`, `Θ_L` is bounded on the region `Im Z ≥ c·1`. | `SiegelTheta.bounded` | `SiegelTheta/Solution.lean` | Lean | S3 |
