module

public import TauTrack.Cohomology.DeltaPeriods
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.Finrank
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.LValue
import Mathlib.Tactic

/-!
# Rational ratios of the critical values of Ramanujan's `L`-function

The period polynomial `r_Δ` of `Δ` is a period polynomial of degree `10`, so modulo `X¹⁰ − Y¹⁰`
it is a complex combination of `P⁺ = X²Y²(X² − Y²)³` and
`P⁻ = 4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹` (`exists_deltaPeriod_coords`). Its coefficients are
the completed values `Λ(Δ, s) = (2π)^{−s} Γ(s) L(Δ, s)` at `s = 1, …, 11`
(TauCeti's `binaryFormMonomialBasis_repr_periodPolynomial`). Comparing coefficients:

* `Λ_delta_four`, `Λ_delta_six`: `48 Λ(Δ, 4) = 25 Λ(Δ, 2)` and `12 Λ(Δ, 6) = 5 Λ(Δ, 2)`;
* `Λ_delta_five`: `14 Λ(Δ, 5) = 9 Λ(Δ, 3)`;
* `Λ_delta_symm`: `Λ(Δ, 8) = Λ(Δ, 4)`, `Λ(Δ, 10) = Λ(Δ, 2)`, `Λ(Δ, 7) = Λ(Δ, 5)`,
  `Λ(Δ, 9) = Λ(Δ, 3)`.

For the `L`-function itself:

* `L_delta_four`: **`L(Δ, 4) = (25 π² / 72) L(Δ, 2)`**;
* `L_delta_six`: **`L(Δ, 6) = (π⁴ / 18) L(Δ, 2)`**;
* `L_delta_five`: **`L(Δ, 5) = (3 π² / 14) L(Δ, 3)`**.

These are instances of Manin's theorem on the periods of `Δ`; here they follow from the
period relations alone. The ratio of `L(Δ, 1)` to the other odd values (which involves `691`)
does not.

Sources, as recorded in `RamanujanLValues/formalization.yaml`: Yu. I. Manin, *Periods of parabolic
forms and p-adic Hecke series*, Mat. Sb. (N.S.) 92(134) (1973), 378–401; W. Kohnen and D. Zagier,
*Modular forms with rational periods*, in Modular Forms (R. A. Rankin, ed.), Ellis Horwood, 1984,
197–249, for period polynomials and the two period polynomials of `Δ`. Neither was consulted for
this file; the citations are the ones given in TauCeti's module on period polynomials and
`L`-values.

Batch S31(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix MulOpposite MvPolynomial ModularGroup Complex
open scoped MatrixGroups ModularForm Real

namespace TauTrack.Cohomology

/-- The completed `L`-function of `Δ`. -/
noncomputable abbrev ΛΔ : ℂ → ℂ :=
  ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant

/-- Ramanujan's `L`-function, continued to `ℂ`. -/
noncomputable abbrev LΔ : ℂ → ℂ :=
  ModularForm.L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant

/-- The period polynomial of `Δ`. -/
noncomputable def deltaPeriodPolynomial : TauCeti.periodPolynomials ℂ 10 :=
  TauCeti.periodPolynomial (k := 12) (w := 10) (by norm_num) CuspForm.discriminant

/-- The coefficient of `X^j Y^{10−j}` in `r_Δ`. -/
theorem repr_deltaPeriodPolynomial (j : Fin 11) :
    (TauCeti.binaryFormMonomialBasis ℂ 10).repr
        (deltaPeriodPolynomial : homogeneousSubmodule (Fin 2) ℂ 10) j =
      (-1) ^ (10 - j : ℕ) * (Nat.choose 10 j : ℂ) * I ^ (10 - j + 1 : ℕ) *
        ΛΔ ((10 - j : ℕ) + 1) :=
  TauCeti.binaryFormMonomialBasis_repr_periodPolynomial (k := 12) (w := 10) (by norm_num)
    CuspForm.discriminant j

/-! ## `W₁₀` is spanned by `X¹⁰ − Y¹⁰`, `P⁺` and `43545600 P⁻` -/

/-- `X¹⁰ − Y¹⁰` as a period polynomial over `ℂ`. -/
theorem eisensteinPeriodPolynomial_mem_ten :
    TauCeti.eisensteinPeriodPolynomial ℂ 10 ∈ TauCeti.periodPolynomials ℂ 10 :=
  (TauCeti.mem_evenPeriodPolynomials_iff.mp
    (TauCeti.mem_evenPeriodPolynomials_eisensteinPeriodPolynomial (by decide))).1

/-- **`dim W₁₀ = 3`.** -/
theorem finrank_periodPolynomials_ten : Module.finrank ℂ (TauCeti.periodPolynomials ℂ 10) = 3 := by
  have h := TauCeti.finrank_periodPolynomials_add_eq (K := ℂ) (w := 10) (by decide) (by decide)
  omega

theorem bracket_tenOddScaled_tenEven : bracket ℂ 10 (tenOddScaled ℂ) (tenEven ℂ) = 261273600 := by
  rw [bracket_antisymm (by decide), bracket_tenEven_tenOddScaled]
  norm_num

theorem bracket_self_ten (P : homogeneousSubmodule (Fin 2) ℂ 10) : bracket ℂ 10 P P = 0 := by
  have h := bracket_antisymm (K := ℂ) (by decide : Even 10) P P
  linear_combination (1 / 2 : ℂ) * h

/-- The three period polynomials, as binary forms. -/
noncomputable def tenBasisFun : Fin 3 → homogeneousSubmodule (Fin 2) ℂ 10 :=
  ![TauCeti.eisensteinPeriodPolynomial ℂ 10, tenEven ℂ, tenOddScaled ℂ]

theorem eisensteinPeriodPolynomial_ten_ne_zero : TauCeti.eisensteinPeriodPolynomial ℂ 10 ≠ 0 := by
  intro h
  have h1 := congrArg (fun P : homogeneousSubmodule (Fin 2) ℂ 10 =>
    eval ![1, 0] (P : MvPolynomial (Fin 2) ℂ)) h
  simp [TauCeti.coe_eisensteinPeriodPolynomial] at h1

/-- **`X¹⁰ − Y¹⁰`, `P⁺` and `43545600 P⁻` are linearly independent.** -/
theorem linearIndependent_tenBasisFun : LinearIndependent ℂ tenBasisFun := by
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  have hsum : g 0 • TauCeti.eisensteinPeriodPolynomial ℂ 10 + g 1 • tenEven ℂ +
      g 2 • tenOddScaled ℂ = 0 := by
    rw [Fin.sum_univ_three] at hg
    exact hg
  have he1 := bracket_eisenstein (K := ℂ) (w := 10) (by decide) (tenEven_mem ℂ)
  have he2 := bracket_eisenstein (K := ℂ) (w := 10) (by decide) (tenOddScaled_mem ℂ)
  have he1' : bracket ℂ 10 (TauCeti.eisensteinPeriodPolynomial ℂ 10) (tenEven ℂ) = 0 := by
    rw [bracket_antisymm (by decide), he1, neg_zero]
  have he2' : bracket ℂ 10 (TauCeti.eisensteinPeriodPolynomial ℂ 10) (tenOddScaled ℂ) = 0 := by
    rw [bracket_antisymm (by decide), he2, neg_zero]
  have h1 := congrArg (fun P => bracket ℂ 10 P (tenOddScaled ℂ)) hsum
  have h2 := congrArg (fun P => bracket ℂ 10 P (tenEven ℂ)) hsum
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    bracket_tenEven_tenOddScaled, bracket_tenOddScaled_tenEven, bracket_self_ten, he1', he2',
    map_zero, LinearMap.zero_apply, mul_zero, zero_add, add_zero] at h1 h2
  have hg1 : g 1 = 0 := by
    have : g 1 * (-261273600 : ℂ) = 0 := h1
    simpa using this
  have hg2 : g 2 = 0 := by
    have : g 2 * (261273600 : ℂ) = 0 := h2
    simpa using this
  rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at hsum
  have hg0 : g 0 = 0 := hsum.resolve_right eisensteinPeriodPolynomial_ten_ne_zero
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- **The three span `W₁₀`.** -/
theorem span_tenBasisFun :
    Submodule.span ℂ (Set.range tenBasisFun) = TauCeti.periodPolynomials ℂ 10 := by
  have hle : Submodule.span ℂ (Set.range tenBasisFun) ≤ TauCeti.periodPolynomials ℂ 10 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact eisensteinPeriodPolynomial_mem_ten
    · exact tenEven_mem ℂ
    · exact tenOddScaled_mem ℂ
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card linearIndependent_tenBasisFun, finrank_periodPolynomials_ten]
  rfl

/-- **Every period polynomial of degree 10 is `α(X¹⁰ − Y¹⁰) + a P⁺ + b · 43545600 P⁻`.** -/
theorem exists_ten_coords {P : homogeneousSubmodule (Fin 2) ℂ 10}
    (hP : P ∈ TauCeti.periodPolynomials ℂ 10) :
    ∃ α a b : ℂ,
      P = α • TauCeti.eisensteinPeriodPolynomial ℂ 10 + a • tenEven ℂ + b • tenOddScaled ℂ := by
  rw [← span_tenBasisFun] at hP
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hP
  refine ⟨c 0, c 1, c 2, ?_⟩
  rw [← hc, Fin.sum_univ_three]
  rfl

/-! ## Coefficients -/

theorem tenEven_eq_basis :
    tenEven ℂ = TauCeti.binaryFormMonomialBasis ℂ 10 8 -
      (3 : ℂ) • TauCeti.binaryFormMonomialBasis ℂ 10 6 +
      (3 : ℂ) • TauCeti.binaryFormMonomialBasis ℂ 10 4 -
      TauCeti.binaryFormMonomialBasis ℂ 10 2 := by
  apply Subtype.ext
  simp only [coe_tenEven, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    TauCeti.coe_binaryFormMonomialBasis, smul_eq_C_mul]
  rw [show (C (3 : ℂ) : MvPolynomial (Fin 2) ℂ) = 3 from rfl]
  norm_num
  ring

theorem tenOddScaled_eq_basis :
    tenOddScaled ℂ = (43545600 : ℂ) • ((4 : ℂ) • TauCeti.binaryFormMonomialBasis ℂ 10 9 -
      (25 : ℂ) • TauCeti.binaryFormMonomialBasis ℂ 10 7 +
      (42 : ℂ) • TauCeti.binaryFormMonomialBasis ℂ 10 5 -
      (25 : ℂ) • TauCeti.binaryFormMonomialBasis ℂ 10 3 +
      (4 : ℂ) • TauCeti.binaryFormMonomialBasis ℂ 10 1) := by
  apply Subtype.ext
  simp only [coe_tenOddScaled, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    TauCeti.coe_binaryFormMonomialBasis, smul_eq_C_mul]
  rw [show (C (43545600 : ℂ) : MvPolynomial (Fin 2) ℂ) = 43545600 from rfl,
    show (C (4 : ℂ) : MvPolynomial (Fin 2) ℂ) = 4 from rfl,
    show (C (25 : ℂ) : MvPolynomial (Fin 2) ℂ) = 25 from rfl,
    show (C (42 : ℂ) : MvPolynomial (Fin 2) ℂ) = 42 from rfl]
  norm_num
  ring

theorem eisensteinPeriodPolynomial_eq_basis :
    TauCeti.eisensteinPeriodPolynomial ℂ 10 =
      TauCeti.binaryFormMonomialBasis ℂ 10 10 - TauCeti.binaryFormMonomialBasis ℂ 10 0 := by
  apply Subtype.ext
  simp [TauCeti.coe_eisensteinPeriodPolynomial, TauCeti.coe_binaryFormMonomialBasis]

/-- **`r_Δ` in terms of `X¹⁰ − Y¹⁰`, `P⁺` and `P⁻`**: for `0 < j < 10` its coefficient of
`X^j Y^{10−j}` is `a` times that of `P⁺` plus `b` times that of `P⁻`. -/
theorem exists_deltaPeriod_coords :
    ∃ α a b : ℂ, ∀ j : Fin 11,
      (TauCeti.binaryFormMonomialBasis ℂ 10).repr
          (deltaPeriodPolynomial : homogeneousSubmodule (Fin 2) ℂ 10) j =
        α * ((if j = 10 then 1 else 0) - (if j = 0 then 1 else 0)) +
        a * ((if j = 8 then 1 else 0) - 3 * (if j = 6 then 1 else 0) +
          3 * (if j = 4 then 1 else 0) - (if j = 2 then 1 else 0)) +
        b * ((4 * (if j = 9 then 1 else 0) - 25 * (if j = 7 then 1 else 0) +
          42 * (if j = 5 then 1 else 0) - 25 * (if j = 3 then 1 else 0) +
          4 * (if j = 1 then 1 else 0))) := by
  obtain ⟨α, a, b, h⟩ := exists_ten_coords deltaPeriodPolynomial.2
  refine ⟨α, a, b * 43545600, fun j => ?_⟩
  rw [h, eisensteinPeriodPolynomial_eq_basis, tenEven_eq_basis, tenOddScaled_eq_basis]
  simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  simp only [eq_comm (a := j)]
  ring

/-- The five odd coefficients. -/
theorem exists_odd_coords :
    ∃ b : ℂ, 10 * ΛΔ 2 = 4 * b ∧ 120 * ΛΔ 4 = 25 * b ∧ 252 * ΛΔ 6 = 42 * b ∧
      120 * ΛΔ 8 = 25 * b ∧ 10 * ΛΔ 10 = 4 * b := by
  obtain ⟨α, a, b, h⟩ := exists_deltaPeriod_coords
  have h4 : I ^ 4 = 1 := Complex.I_pow_four
  have h2 : I ^ 2 = -1 := Complex.I_sq
  have h6 : I ^ 6 = -1 := by rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, h4, h2, one_mul]
  have h8 : I ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add, h4, one_mul]
  have h10 : I ^ 10 = -1 := by rw [show (10 : ℕ) = 8 + 2 from rfl, pow_add, h8, h2, one_mul]
  have e9 := h 9
  have e7 := h 7
  have e5 := h 5
  have e3 := h 3
  have e1 := h 1
  rw [repr_deltaPeriodPolynomial] at e9 e7 e5 e3 e1
  simp [Nat.choose, h2, h4, h6, h8, h10] at e9 e7 e5 e3 e1
  norm_num at e9 e7 e5 e3 e1
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e9
  · linear_combination e7
  · linear_combination e5
  · linear_combination e3
  · linear_combination e1

/-- The four even coefficients. -/
theorem exists_even_coords :
    ∃ a : ℂ, -(45 * I * ΛΔ 3) = a ∧ 210 * I * ΛΔ 5 = -(3 * a) ∧ -(210 * I * ΛΔ 7) = 3 * a ∧
      45 * I * ΛΔ 9 = -a := by
  obtain ⟨α, a, b, h⟩ := exists_deltaPeriod_coords
  have h4 : I ^ 4 = 1 := Complex.I_pow_four
  have h3 : I ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq]; ring
  have h5 : I ^ 5 = I := by rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, h4]; ring
  have h7 : I ^ 7 = -I := by rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, h4, h3]; ring
  have h9 : I ^ 9 = I := by rw [show (9 : ℕ) = 4 + 5 from rfl, pow_add, h4, h5]; ring
  have e8 := h 8
  have e6 := h 6
  have e4 := h 4
  have e2 := h 2
  rw [repr_deltaPeriodPolynomial] at e8 e6 e4 e2
  simp [Nat.choose, h3, h5, h7, h9] at e8 e6 e4 e2
  norm_num at e8 e6 e4 e2
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · linear_combination e8
  · linear_combination e6
  · linear_combination e4
  · linear_combination e2

/-! ## Ratios of the completed values -/

/-- **`48 Λ(Δ, 4) = 25 Λ(Δ, 2)`.** -/
theorem Λ_delta_four : 48 * ΛΔ 4 = 25 * ΛΔ 2 := by
  obtain ⟨b, h2, h4, -, -, -⟩ := exists_odd_coords
  linear_combination (2 / 5 : ℂ) * h4 - (5 / 2 : ℂ) * h2

/-- **`12 Λ(Δ, 6) = 5 Λ(Δ, 2)`.** -/
theorem Λ_delta_six : 12 * ΛΔ 6 = 5 * ΛΔ 2 := by
  obtain ⟨b, h2, -, h6, -, -⟩ := exists_odd_coords
  linear_combination (1 / 21 : ℂ) * h6 - (1 / 2 : ℂ) * h2

/-- **`14 Λ(Δ, 5) = 9 Λ(Δ, 3)`.** -/
theorem Λ_delta_five : 14 * ΛΔ 5 = 9 * ΛΔ 3 := by
  obtain ⟨a, h3, h5, -, -⟩ := exists_even_coords
  linear_combination (-I / 15) * h5 + (-I / 5) * h3 + (14 * ΛΔ 5 - 9 * ΛΔ 3) * Complex.I_mul_I

/-- The symmetry `s ↔ 12 − s` at the interior critical integers. -/
theorem Λ_delta_symm :
    ΛΔ 8 = ΛΔ 4 ∧ ΛΔ 10 = ΛΔ 2 ∧ ΛΔ 7 = ΛΔ 5 ∧ ΛΔ 9 = ΛΔ 3 := by
  obtain ⟨b, h2, h4, -, h8, h10⟩ := exists_odd_coords
  obtain ⟨a, h3, h5, h7, h9⟩ := exists_even_coords
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 120 : ℂ) * h8 - (1 / 120 : ℂ) * h4
  · linear_combination (1 / 10 : ℂ) * h10 - (1 / 10 : ℂ) * h2
  · linear_combination (I / 210) * h7 + (I / 210) * h5 + (ΛΔ 7 - ΛΔ 5) * Complex.I_mul_I
  · linear_combination (-I / 45) * h9 + (-I / 45) * h3 + (ΛΔ 9 - ΛΔ 3) * Complex.I_mul_I

/-! ## Ratios of the values of `L(Δ, s)` -/

/-- `L(Δ, n + 1) = Λ(Δ, n + 1) (2π)^{n+1} / n!`. -/
theorem LΔ_natCast_add_one (n : ℕ) :
    LΔ ((n : ℂ) + 1) = ΛΔ ((n : ℂ) + 1) * ((2 * π : ℂ) ^ (n + 1) / (n.factorial : ℂ)) := by
  have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : (2 * π : ℂ) ^ (-((n : ℂ) + 1)) = ((2 * π : ℂ) ^ (n + 1))⁻¹ := by
    rw [Complex.cpow_neg, ← Nat.cast_succ, Complex.cpow_natCast]
  rw [LΔ, ModularForm.L_apply_of_ne_zero _ _ hne, Complex.Gammaℂ_def, hpow,
    Complex.Gamma_nat_eq_factorial]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp : (2 * π : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hpi
  field_simp

/-- **`L(Δ, 4) = (25 π² / 72) L(Δ, 2)`.** -/
theorem L_delta_four : LΔ 4 = 25 * (π : ℂ) ^ 2 / 72 * LΔ 2 := by
  have h4 := LΔ_natCast_add_one 3
  have h2 := LΔ_natCast_add_one 1
  norm_num [Nat.factorial] at h4 h2
  rw [h4, h2]
  linear_combination ((π : ℂ) ^ 4 / 18 : ℂ) * Λ_delta_four

/-- **`L(Δ, 6) = (π⁴ / 18) L(Δ, 2)`.** -/
theorem L_delta_six : LΔ 6 = (π : ℂ) ^ 4 / 18 * LΔ 2 := by
  have h6 := LΔ_natCast_add_one 5
  have h2 := LΔ_natCast_add_one 1
  norm_num [Nat.factorial] at h6 h2
  rw [h6, h2]
  linear_combination (2 * (π : ℂ) ^ 6 / 45 : ℂ) * Λ_delta_six

/-- **`L(Δ, 5) = (3 π² / 14) L(Δ, 3)`.** -/
theorem L_delta_five : LΔ 5 = 3 * (π : ℂ) ^ 2 / 14 * LΔ 3 := by
  have h5 := LΔ_natCast_add_one 4
  have h3 := LΔ_natCast_add_one 2
  norm_num [Nat.factorial] at h5 h3
  rw [h5, h3]
  linear_combination (2 * (π : ℂ) ^ 5 / 21 : ℂ) * Λ_delta_five

end TauTrack.Cohomology
