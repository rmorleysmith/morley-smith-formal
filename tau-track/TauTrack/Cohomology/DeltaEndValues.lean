module

public import TauTrack.Cohomology.DeltaLValues
public import TauTrack.Cohomology.HeckeTwo
public import TauTrack.RamanujanTau.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# The end values of Ramanujan's `L`-function and the prime `691`

The period relations alone determine the period polynomial `r_Δ` of `Δ` modulo `X¹⁰ − Y¹⁰`
(`TauTrack.Cohomology.DeltaLValues`). The coefficient of `X¹⁰ − Y¹⁰` is fixed by the Hecke
operator `T₂`: acting by Popa–Zagier's element `T̃₂` (`TauTrack.Cohomology.HeckeTwo`),

* `X¹⁰ − Y¹⁰ ↦ 2049 (X¹⁰ − Y¹⁰)` (`2049 = σ₁₁(2)`),
* `P⁺ = X²Y²(X² − Y²)³ ↦ −24 P⁺ + 108 (X¹⁰ − Y¹⁰)`,
* `P⁻ ↦ −24 P⁻`,

while `r_Δ ↦ r_{T₂Δ} = −24 r_Δ` (TauCeti's `PeriodRelation.periodAction_periodPolynomial`). Writing
`r_Δ = α(X¹⁰ − Y¹⁰) + a P⁺ + b P⁻` this forces `(2049 + 24) α + 108 a = 0`, and
`2073 = 3 · 691`. Comparing coefficients:

* `Λ_delta_one`: **`691 Λ(Δ, 1) = 1620 Λ(Δ, 3)`**;
* `Λ_delta_eleven`: `Λ(Δ, 11) = Λ(Δ, 1)`;
* `L_delta_one`: **`L(Δ, 1) = 810 / (691 π²) · L(Δ, 3)`**;
* `L_delta_eleven`: `L(Δ, 11) = (2π)¹⁰ / 10! · L(Δ, 1)`.

Batch S31(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix MulOpposite MvPolynomial ModularGroup Complex MonoidAlgebra
open scoped MatrixGroups ModularForm Real
open TauCeti TauCeti.TraceFormulaMatrixModule TauTrack.Cohomology.HeckeTwo

namespace TauTrack.Cohomology

/-! ## The action of `T̃₂` on three polynomials -/

/-- `T̃₂` acts on a binary form as the sum of its nine substitutions. -/
theorem coe_periodAction_heckeTwo (P : homogeneousSubmodule (Fin 2) ℂ 10) :
    (periodAction (by decide : Even 10) heckeTwo P : MvPolynomial (Fin 2) ℂ) =
      -(1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![1, 1; -1, 1]) P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![0, 2; -1, 1]) P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![0, 2; -1, 0]) P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![0, 1; -2, 1]) P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![0, 1; -2, 0]) P : MvPolynomial (Fin 2) ℂ) +
      -(1 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![1, -1; 2, 0]) P : MvPolynomial (Fin 2) ℂ) +
      (1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![1, 0; 0, 2]) P : MvPolynomial (Fin 2) ℂ) +
      (1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![1, 1; 0, 2]) P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2 : ℂ) • (TauCeti.binaryFormRep ℂ 10 (op !![2, -1; 2, 0]) P : MvPolynomial (Fin 2) ℂ) := by
  simp only [heckeTwo, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    periodAction_single, binaryFormAction_mk, m, val_mat, one_smul, Submodule.coe_add,
    Submodule.coe_smul]

/-- Evaluate the action of `T̃₂` at a point. -/
theorem eval_periodAction_heckeTwo (P : homogeneousSubmodule (Fin 2) ℂ 10) (x y : ℂ) :
    eval ![x, y] (periodAction (by decide : Even 10) heckeTwo P : MvPolynomial (Fin 2) ℂ) =
      -(1 / 2) * eval ![x + y, -x + y] (P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2) * eval ![2 * y, -x + y] (P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2) * eval ![2 * y, -x] (P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2) * eval ![y, -2 * x + y] (P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2) * eval ![y, -2 * x] (P : MvPolynomial (Fin 2) ℂ) +
      -1 * eval ![x - y, 2 * x] (P : MvPolynomial (Fin 2) ℂ) +
      (1 / 2) * eval ![x, 2 * y] (P : MvPolynomial (Fin 2) ℂ) +
      (1 / 2) * eval ![x + y, 2 * y] (P : MvPolynomial (Fin 2) ℂ) +
      -(1 / 2) * eval ![2 * x - y, 2 * x] (P : MvPolynomial (Fin 2) ℂ) := by
  rw [coe_periodAction_heckeTwo]
  simp only [map_add, smul_eval, eval_binaryFormRep]
  norm_num
  ring_nf

theorem eq_of_eval_two {P Q : homogeneousSubmodule (Fin 2) ℂ 10}
    (h : ∀ x y : ℂ, eval ![x, y] (P : MvPolynomial (Fin 2) ℂ) =
      eval ![x, y] (Q : MvPolynomial (Fin 2) ℂ)) : P = Q := by
  apply Subtype.ext
  apply MvPolynomial.funext
  intro v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  exact h _ _

theorem periodAction_heckeTwo_eisenstein :
    periodAction (by decide : Even 10) heckeTwo (TauCeti.eisensteinPeriodPolynomial ℂ 10) =
      (2049 : ℂ) • TauCeti.eisensteinPeriodPolynomial ℂ 10 := by
  refine eq_of_eval_two fun x y => ?_
  rw [eval_periodAction_heckeTwo, Submodule.coe_smul, smul_eval]
  simp only [TauCeti.coe_eisensteinPeriodPolynomial, map_sub, map_pow, eval_X]
  simp
  ring

theorem periodAction_heckeTwo_tenEven :
    periodAction (by decide : Even 10) heckeTwo (tenEven ℂ) =
      (-24 : ℂ) • tenEven ℂ + (108 : ℂ) • TauCeti.eisensteinPeriodPolynomial ℂ 10 := by
  refine eq_of_eval_two fun x y => ?_
  rw [eval_periodAction_heckeTwo, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    map_add, smul_eval, smul_eval]
  simp only [TauCeti.coe_eisensteinPeriodPolynomial, coe_tenEven, map_sub, map_mul, map_pow,
    eval_X]
  simp
  ring

theorem periodAction_heckeTwo_tenOddScaled :
    periodAction (by decide : Even 10) heckeTwo (tenOddScaled ℂ) = (-24 : ℂ) • tenOddScaled ℂ := by
  refine eq_of_eval_two fun x y => ?_
  rw [eval_periodAction_heckeTwo, Submodule.coe_smul, smul_eval]
  simp only [coe_tenOddScaled, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X]
  simp
  ring

/-! ## `T₂ Δ = −24 Δ` and the period polynomial of `Δ` -/

theorem heckeTwo_discriminant :
    TauCeti.heckeTCuspLevelOne 12 2 CuspForm.discriminant = (-24 : ℂ) • CuspForm.discriminant := by
  apply CuspForm.toModularFormₗ_injective
  rw [map_smul]
  have h := (TauCeti.heckeTLevelOne_coe_cuspForm 12 2 CuspForm.discriminant).symm.trans
    (heckeTLevelOne_Δ₁₂ 2)
  have h2 : (ramanujanTau 2 : ℂ) = -24 := by
    rw [← ramanujanTau_spec, ← TauCeti.ModularForm.discriminant_qExpansion_coeff_two]
  rw [h2] at h
  exact h

/-- **`r_Δ ∣ T̃₂ = −24 r_Δ`.** -/
theorem periodAction_heckeTwo_deltaPeriodPolynomial :
    periodAction (by decide : Even 10) heckeTwo
        (deltaPeriodPolynomial : homogeneousSubmodule (Fin 2) ℂ 10) =
      (-24 : ℂ) • (deltaPeriodPolynomial : homogeneousSubmodule (Fin 2) ℂ 10) := by
  rw [deltaPeriodPolynomial,
    periodRelation_heckeTwo.periodAction_periodPolynomial (by norm_num) (by decide) 2
      CuspForm.discriminant, heckeTwo_discriminant, map_smul]
  rfl

/-- **`(2049 + 24) α + 108 a = 0`** for `r_Δ = α(X¹⁰ − Y¹⁰) + a P⁺ + b P⁻`. -/
theorem deltaPeriod_eisenstein_coeff {α a b : ℂ}
    (h : (deltaPeriodPolynomial : homogeneousSubmodule (Fin 2) ℂ 10) =
      α • TauCeti.eisensteinPeriodPolynomial ℂ 10 + a • tenEven ℂ + b • tenOddScaled ℂ) :
    2073 * α + 108 * a = 0 := by
  have h1 := periodAction_heckeTwo_deltaPeriodPolynomial
  rw [h] at h1
  simp only [map_add, map_smul, periodAction_heckeTwo_eisenstein, periodAction_heckeTwo_tenEven,
    periodAction_heckeTwo_tenOddScaled, smul_add, smul_smul] at h1
  have h2 : (2073 * α + 108 * a) • TauCeti.eisensteinPeriodPolynomial ℂ 10 = 0 := by
    have h3 : ((2073 * α + 108 * a) • TauCeti.eisensteinPeriodPolynomial ℂ 10 : _) =
        (α * 2049) • TauCeti.eisensteinPeriodPolynomial ℂ 10 +
          ((a * -24) • tenEven ℂ + (a * 108) • TauCeti.eisensteinPeriodPolynomial ℂ 10) +
          (b * -24) • tenOddScaled ℂ -
        ((-24 * α) • TauCeti.eisensteinPeriodPolynomial ℂ 10 + (-24 * a) • tenEven ℂ +
          (-24 * b) • tenOddScaled ℂ) := by
      module
    rw [h3, h1, sub_self]
  exact (smul_eq_zero.mp h2).resolve_right eisensteinPeriodPolynomial_ten_ne_zero

/-! ## The end values -/

/-- **`691 Λ(Δ, 1) = 1620 Λ(Δ, 3)`** and `Λ(Δ, 11) = Λ(Δ, 1)`. -/
theorem Λ_delta_one_eleven : 691 * ΛΔ 1 = 1620 * ΛΔ 3 ∧ ΛΔ 11 = ΛΔ 1 := by
  obtain ⟨α, a, b, h⟩ := exists_ten_coords deltaPeriodPolynomial.2
  have hc := deltaPeriod_eisenstein_coeff h
  have hrepr : ∀ j : Fin 11, (TauCeti.binaryFormMonomialBasis ℂ 10).repr
      (deltaPeriodPolynomial : homogeneousSubmodule (Fin 2) ℂ 10) j =
      (TauCeti.binaryFormMonomialBasis ℂ 10).repr
        (α • TauCeti.eisensteinPeriodPolynomial ℂ 10 + a • tenEven ℂ + b • tenOddScaled ℂ) j := by
    intro j
    rw [h]
  have e10 := hrepr 10
  have e8 := hrepr 8
  have e0 := hrepr 0
  rw [repr_deltaPeriodPolynomial, eisensteinPeriodPolynomial_eq_basis, tenEven_eq_basis,
    tenOddScaled_eq_basis] at e10 e8 e0
  have h4 : I ^ 4 = 1 := Complex.I_pow_four
  have h3 : I ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq]; ring
  have h11 : I ^ 11 = -I := by
    rw [show (11 : ℕ) = 4 + 4 + 3 from rfl, pow_add, pow_add, h4, h3]; ring
  simp [Nat.choose, h3, h11] at e10 e8 e0
  norm_num at e10 e8 e0
  constructor
  · -- `α = I Λ(1)`, `a = −45 I Λ(3)`
    have hI : I ≠ 0 := Complex.I_ne_zero
    have key : I * (691 * ΛΔ 1 - 1620 * ΛΔ 3) = 0 := by
      linear_combination (1 / 3 : ℂ) * hc + (691 : ℂ) * e10 + (36 : ℂ) * e8
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hI)
  · have key : I * (ΛΔ 11 - ΛΔ 1) = 0 := by
      linear_combination e0 - e10
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left Complex.I_ne_zero)

theorem Λ_delta_one : 691 * ΛΔ 1 = 1620 * ΛΔ 3 := Λ_delta_one_eleven.1

theorem Λ_delta_eleven : ΛΔ 11 = ΛΔ 1 := Λ_delta_one_eleven.2

/-- **`L(Δ, 1) = 810 / (691 π²) · L(Δ, 3)`.** -/
theorem L_delta_one : LΔ 1 = 810 / (691 * (π : ℂ) ^ 2) * LΔ 3 := by
  have h1 := LΔ_natCast_add_one 0
  have h3 := LΔ_natCast_add_one 2
  norm_num [Nat.factorial] at h1 h3
  have hΛ : ΛΔ 1 = 1620 / 691 * ΛΔ 3 := by
    linear_combination (1 / 691 : ℂ) * Λ_delta_one
  rw [h1, h3, hΛ]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- **`L(Δ, 11) = (2π)¹⁰ / 10! · L(Δ, 1)`.** -/
theorem L_delta_eleven : LΔ 11 = (2 * π : ℂ) ^ 10 / (Nat.factorial 10 : ℂ) * LΔ 1 := by
  have h11 := LΔ_natCast_add_one 10
  have h1 := LΔ_natCast_add_one 0
  norm_num at h11 h1
  rw [h11, h1, Λ_delta_eleven]
  have hf : ((Nat.factorial 10 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 10)
  field_simp
  ring

end TauTrack.Cohomology
