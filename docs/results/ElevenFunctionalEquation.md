### `ElevenFunctionalEquation`: the functional equation and the central value of `L(f, s)` at level 11

For the newform `f(z) = η(z)²η(11z)²` of weight 2 and level 11 the files prove the Fricke relation `f(−1/(11z)) = −11z²f(z)` from TauCeti's `η(−1/u)² = −iu·η(u)²`, so that the normalized Fricke operator acts on `f` by `−1`; TauCeti's functional equation for Fricke eigenvectors then gives the functional equation of the completed `L`-function with root number `+1`. `CentralValue.lean` shows that `f` is positive on the imaginary axis, hence `L(f, 1) > 0`, that `Λ(s̄)` is the conjugate of `Λ(s)`, and that `11^{s/2}Λ(s)` is real on the line `Re s = 1`. `Solution.lean` proves the two statements of `Challenge.lean`, which use Mathlib definitions only.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| The Fricke relation for `f = η(z)²η(11z)²`: `f(−1/w) = −(w²/11)·f(w/11)`, equivalently `f(−1/(11z)) = −11z²f(z)`, for `w`, `z` in the upper half-plane. | `TauTrack.eta11_S_smul`, `TauTrack.eta11_frickeGL_smul` | `ElevenFunctionalEquation/Fricke.lean` | Lean | S35(e) |
| The normalized Fricke operator `W₁₁` acts on `f` (as a cusp form on `Γ₁(11)`) by `−1`. | `TauTrack.normalizedFrickeOperatorCusp_eta11Form₁` | `ElevenFunctionalEquation/Fricke.lean` | Lean | S35(e) |
| The functional equation with root number `+1`: for `Λ₁₁(s) = 11^{s/2}(2π)^{−s}Γ(s)L(f, s)` (TauCeti's `frickeCompletedL`), `Λ₁₁(2 − s) = Λ₁₁(s)` for every complex `s`. | `TauTrack.frickeCompletedL_eta11_two_sub` | `ElevenFunctionalEquation/Fricke.lean` | Lean | S35(e) |
| In Mathlib's normalisation `Λ(s) = (2π)^{−s}Γ(s)L(f, s)`: `Λ(2 − s) = 11^{s−1}Λ(s)` for every complex `s`, for `f` on `Γ₁(11)` and on `Γ₀(11)`. | `TauTrack.Λ_eta11_two_sub`, `TauTrack.Λ_eta11Form_two_sub` | `ElevenFunctionalEquation/Fricke.lean` | Lean | S35(e) |
| `f(iy)` is a positive real number for `y > 0`. | `TauTrack.resToImagAxis_eta11Form_pos` | `ElevenFunctionalEquation/CentralValue.lean` | Lean | S35(e) |
| The central value is a positive real: `L(f, 1) = 2π∫₀^∞ f(iy) dy > 0`. | `TauTrack.L_one_eq_two_pi_integral`, `TauTrack.L_one_pos` | `ElevenFunctionalEquation/CentralValue.lean` | Lean | S35(e) |
| Reflection: `Λ(s̄) = conj Λ(s)` for every complex `s`. | `TauTrack.Λ_eta11Form_conj` | `ElevenFunctionalEquation/CentralValue.lean` | Lean | S35(e) |
| For real `t` and `s = 1 + it`, the number `11^{s/2}Λ(s)` is real. | `TauTrack.im_cpow_mul_Λ_eta11Form` | `ElevenFunctionalEquation/CentralValue.lean` | Lean | S35(e) |
| Stated with Mathlib definitions only: `η(−1/(11z))²η(−1/z)² = −11z²·η(z)²η(11z)²` for `Im z > 0`. | `ElevenFunctionalEquation.fricke_relation` | `ElevenFunctionalEquation/Solution.lean` | Lean | S35(e) |
| Stated with Mathlib definitions only: there is a cusp form `f` of weight 2 for `Γ₀(11)` with `f(z) = η(z)²η(11z)²` such that `Λ(2 − s) = 11^{s−1}Λ(s)` for every complex `s`, `L(f, 1)` is a positive real number, and `11^{s/2}Λ(s)` is real for `s = 1 + it`, `t` real. | `ElevenFunctionalEquation.exists_newform_functional_equation` | `ElevenFunctionalEquation/Solution.lean` | Lean | S35(e) |
| Weil's explicit formula for `L(f, s)` and for `L(Δ, s)`, with the zeros below height 32 located by sign changes on the critical line: the two sides agree to about `10⁻³⁰` for Gaussian test functions. | — | `scripts/numerics/explicit_formula.py` | script | S35(e) |
