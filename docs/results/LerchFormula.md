### `LerchFormula`: Lerch's formula `∂_s ζ(0, a) = log Γ(a) − ½ log 2π`

Packaged Comparator entry (`Challenge.lean` imports only Mathlib; `Solution.lean` proves Lerch's formula via Stirling's periodic remainder kernel).

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| For `a ∈ (0, 1]`, Mathlib's Hurwitz zeta function satisfies `∂_s ζ(0, a) = log Γ(a) − ½ log 2π`. | `LerchFormula.deriv_hurwitzZeta_zero` | `LerchFormula/Solution.lean` | Lean | S75 |
