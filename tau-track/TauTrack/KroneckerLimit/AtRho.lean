module

public import TauTrack.KroneckerLimit.AtI
public import TauTrack.Zeros.EisensteinLattice
public import TauTrack.Zeros.OddDerivative

/-!
# Kronecker's limit formula at the CM point `ρ`

At `z = ρ = e^{2πi/3}` the torus is `ℂ/ℤ[ρ]`: the Eisenstein integers, the zero of `E₄`,
the curve `y² + y = x³` of level 27. Its Epstein zeta function is
`E*(ρ, s) = 6(√3/2)^s ζ(s)L(s, χ₋₃)` (`Zeros/EisensteinLattice.lean`). With Kronecker's limit
formula and `laurent_of_mul_zeta` (`KroneckerLimit/AtI.lean`):

* `LFunction_chiThree_one`: **`3√3·L(1, χ₋₃) = π`**, the class number formula of `ℚ(ρ)`. TauCeti has
  the value as `DirichletCharacter.LFunction_one_eq_pi_div_three_mul_sqrt_three`; this is a second proof.
* `kronecker_at_rho`: **`2π(γ − log 2 − log(√(√3/2)·|η(ρ)|²)) = πγ + π log(√3/2) + 3√3·L′(1, χ₋₃)`**.

S54 strand K, K3 at `ρ` in Lean. It is the case `D = 3` of TauCeti's `chowlaSelberg_classMean` (on
`main`, not at the commit pinned here).
-/

@[expose] public section

open Complex Filter Topology ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.KroneckerLimit

open TauTrack

theorem hasDerivAt_rho_factor :
    HasDerivAt (fun s : ℝ ↦ (((Real.sqrt 3 / 2) ^ s : ℝ) : ℂ) * (6 * chiThree.LFunction s))
      ((((Real.sqrt 3 / 2) * Real.log (Real.sqrt 3 / 2) : ℝ) : ℂ) * (6 * chiThree.LFunction 1) +
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (6 * deriv chiThree.LFunction 1)) 1 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have h1 := ((Real.hasStrictDerivAt_const_rpow hpos 1).hasDerivAt).ofReal_comp
  have hd : DifferentiableAt ℂ chiThree.LFunction ((1 : ℝ) : ℂ) :=
    DirichletCharacter.differentiableAt_LFunction chiThree _ (Or.inr chiThree_ne_one)
  have h2 := (hd.hasDerivAt.comp_ofReal).const_mul (6 : ℂ)
  have h := h1.mul h2
  simp only [Real.rpow_one, Complex.ofReal_one] at h
  exact h

theorem kronecker_at_rho_aux :
    (((Real.sqrt 3 / 2 : ℝ) : ℂ) * (6 * chiThree.LFunction 1) = π) ∧
      ((2 * π * (Real.eulerMascheroniConstant - Real.log 2 -
        Real.log (Real.sqrt ρ.im * ‖η ((ρ : ℍ) : ℂ)‖ ^ 2)) : ℝ) : ℂ)
        = Real.eulerMascheroniConstant * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * (6 * chiThree.LFunction 1)) +
          ((((Real.sqrt 3 / 2) * Real.log (Real.sqrt 3 / 2) : ℝ) : ℂ) * (6 * chiThree.LFunction 1) +
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (6 * deriv chiThree.LFunction 1)) := by
  have h := laurent_of_mul_zeta
    (A := fun s : ℝ ↦ (((Real.sqrt 3 / 2) ^ s : ℝ) : ℂ) * (6 * chiThree.LFunction s))
    (F := fun s : ℝ ↦ (realEisenstein s ρ : ℂ)) hasDerivAt_rho_factor
    (fun s hs ↦ by rw [realEisenstein_ρ_eq hs]; ring)
    (tendsto_realEisenstein_sub_pole_complex ρ)
  simpa using h

/-- **`3√3·L(1, χ₋₃) = π`**, from the residue of the Epstein zeta function of the hexagonal
torus. -/
theorem LFunction_chiThree_one : 3 * (Real.sqrt 3 : ℂ) * chiThree.LFunction 1 = π := by
  have h := kronecker_at_rho_aux.1
  push_cast at h
  linear_combination h

/-- **Eta at the CM point `ρ`**:
`2π(γ − log 2 − log(√(√3/2)·|η(ρ)|²)) = πγ + π log(√3/2) + 3√3·L′(1, χ₋₃)`. -/
theorem kronecker_at_rho :
    ((2 * π * (Real.eulerMascheroniConstant - Real.log 2 -
        Real.log (Real.sqrt (Real.sqrt 3 / 2) * ‖η ((ρ : ℍ) : ℂ)‖ ^ 2)) : ℝ) : ℂ) =
      π * Real.eulerMascheroniConstant + π * Real.log (Real.sqrt 3 / 2) +
        3 * (Real.sqrt 3 : ℂ) * deriv chiThree.LFunction 1 := by
  obtain ⟨h1, h2⟩ := kronecker_at_rho_aux
  have him : ρ.im = Real.sqrt 3 / 2 := rfl
  rw [him] at h2
  rw [h2]
  have h3 := LFunction_chiThree_one
  push_cast
  linear_combination (Real.eulerMascheroniConstant + Real.log (Real.sqrt 3 / 2) : ℂ) * h3

end TauTrack.KroneckerLimit
