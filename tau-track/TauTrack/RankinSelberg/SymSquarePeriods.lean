module

public import TauTrack.RankinSelberg.SymSquare
public import TauTrack.Haberland.Positivity
public import TauTrack.Cohomology.DeltaLValues
public import TauTrack.Cohomology.HodgeHecke
import Mathlib.Tactic

/-!
# The symmetric square at `s = k` through the periods (Sturm, Zagier)

Combining the special value `L(Sym² f, k) = (π/2)(4π)ᵏ/Γ(k) ⟨f, f⟩` (`SymSquare.lean`) with
Haberland's formula `i^{w+1}{r_f, r̄_f} = 6 · 2^{w+1}⟨f, f⟩` (`Haberland/Positivity.lean`):

* `tendsto_LSeries_symSq_bracket`: for a normalised level-one eigenform of weight `k = w + 2`,
  `L(Sym² f, k) = 2^{w+1}π^{w+3}/(3 (w+1)!) · i^{w+1}{r_f, r̄_f}`, a polynomial with rational
  coefficients in the periods of `f`;
* `peterssonInner_discriminant`: **`⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)`**, from
  `r_Δ ≡ −45iΛ(Δ, 3) P⁺ + (5/2)Λ(Δ, 2) P⁻` and `r̄_Δ = −r_Δ ∣ ε` (Δ has real coefficients);
* `tendsto_LSeries_symSq_discriminant`: **`L(Sym² Δ, 12) = π⁸ L(Δ, 2) L(Δ, 3)/693
  = (4π²/33) L(Δ, 5) L(Δ, 6)`**.

The rationality of `L(Sym² f, k)/(π^{k+1} ω₊ ω₋)` is due to Sturm and Zagier (from memory). The
numerical values (`scripts/numerics/sym_square_periods.py`) agree to 28 digits.

Part of S34(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex Filter Topology MulOpposite MvPolynomial
open UpperHalfPlane hiding I
open scoped MatrixGroups Real ComplexConjugate
open TauCeti TauTrack.Cohomology TauTrack.Haberland CuspForm HeckeRing.GL2

namespace TauTrack.RankinSelberg

variable {k : ℤ}

theorem peterssonInner_self_eq_ofReal_re (f : CuspForm 𝒮ℒ k) :
    peterssonInner k ModularGroup.fd f f = ((peterssonInner k ModularGroup.fd f f).re : ℂ) := by
  rw [← peterssonInnerFd_def]
  exact Complex.ext (by simp) (by simp [peterssonInnerFd_self_im])

/-- **`L(Sym² f, k)` in terms of the period polynomial**:
`L(Sym² f, s) → 2^{w+1}π^{w+3}/(3 (w+1)!) · i^{w+1}{r_f, r̄_f}` as `s → k⁺`, `k = w + 2`. -/
theorem tendsto_LSeries_symSq_bracket {w : ℕ} (hk : k = w + 2) (hw : Even w) (F : Newform 1 k) :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ symSq F n) s) (𝓝[>] (k : ℝ))
      (𝓝 (2 ^ (w + 1) * (π : ℂ) ^ (w + 3) / (3 * ((w + 1).factorial : ℂ)) *
        (I ^ (w + 1) * bracket ℂ w (periodPolynomial hk (levelOneNewformBasis k F))
          (binaryConj w (periodPolynomial hk (levelOneNewformBasis k F)))))) := by
  have hk0 : 0 < k := by omega
  have h := tendsto_LSeries_symSq hk0 F
  rw [I_pow_mul_bracket_self hk hw, peterssonInner_self_eq_ofReal_re]
  convert h using 2
  subst hk
  have hG : Real.Gamma ((((w : ℤ) + 2 : ℤ) : ℝ)) = ((w + 1).factorial : ℝ) := by
    rw [show ((((w : ℤ) + 2 : ℤ) : ℝ)) = ((w + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hP : (4 * π) ^ ((((w : ℤ) + 2 : ℤ) : ℝ)) = 2 ^ (w + 2) * 2 ^ (w + 2) * π ^ (w + 2) := by
    rw [show ((((w : ℤ) + 2 : ℤ) : ℝ)) = ((w + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      show (4 : ℝ) * π = 2 * 2 * π by ring, mul_pow, mul_pow]
  rw [hG, hP]
  have hf : ((w + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

/-! ## Δ -/

/-- The unique normalised eigenform of weight 12 is `Δ`. -/
theorem levelOneNewformBasis_twelve (F : Newform 1 12) :
    levelOneNewformBasis 12 F = CuspForm.discriminant := by
  have h2 := eq_discriminantEigenform_toCuspForm_of_coeff_one F.isNorm
  ext z
  rw [coe_levelOneNewformBasis_apply, h2, coe_discriminantEigenform]
  rfl

theorem binaryFormRep_eps_eisenstein :
    binaryFormRep ℂ 10 (op !![-1, 0; 0, 1]) (eisensteinPeriodPolynomial ℂ 10) =
      eisensteinPeriodPolynomial ℂ 10 := by
  apply Subtype.ext
  rw [coe_binaryFormRep_explicit, coe_eisensteinPeriodPolynomial]
  simp
  ring

theorem binaryFormRep_eps_tenEven :
    binaryFormRep ℂ 10 (op !![-1, 0; 0, 1]) (tenEven ℂ) = tenEven ℂ := by
  apply Subtype.ext
  rw [coe_binaryFormRep_explicit, coe_tenEven]
  simp

theorem binaryFormRep_eps_tenOddScaled :
    binaryFormRep ℂ 10 (op !![-1, 0; 0, 1]) (tenOddScaled ℂ) = -tenOddScaled ℂ := by
  apply Subtype.ext
  simp only [coe_binaryFormRep_explicit, Submodule.coe_neg, coe_tenOddScaled, map_mul, map_pow,
    map_sub, map_add, map_ofNat, aeval_X]
  simp
  ring

/-- **The Petersson norm of `Δ` is a product of two critical values**:
`⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)`. -/
theorem peterssonInner_discriminant :
    peterssonInner 12 ModularGroup.fd CuspForm.discriminant CuspForm.discriminant =
      225 / 2048 * ΛΔ 2 * ΛΔ 3 := by
  set r : ↥(homogeneousSubmodule (Fin 2) ℂ 10) := deltaPeriodPolynomial.1
  have hH := I_pow_mul_bracket_self (k := 12) (w := 10) (by norm_num) (by decide)
    CuspForm.discriminant
  have hconj := binaryConj_periodPolynomial (k := 12) (w := 10) (by norm_num) (by decide)
    CuspForm.discriminant
  rw [conjForm_discriminant] at hconj
  change binaryConj 10 r = -binaryFormRep ℂ 10 (op !![-1, 0; 0, 1]) r at hconj
  change I ^ (10 + 1) * bracket ℂ 10 r (binaryConj 10 r) = _ at hH
  obtain ⟨α, a, b, hr⟩ := exists_ten_coords deltaPeriodPolynomial.2
  change r = _ at hr
  -- the coefficients at `X⁹Y` and `X⁸Y²`
  have hcoef : ∀ j : Fin 11, (binaryFormMonomialBasis ℂ 10).repr r j =
      (binaryFormMonomialBasis ℂ 10).repr (α • eisensteinPeriodPolynomial ℂ 10 +
        a • tenEven ℂ + b • tenOddScaled ℂ) j := fun j ↦ by rw [← hr]
  have e9 := hcoef 9
  have e8 := hcoef 8
  rw [repr_deltaPeriodPolynomial, eisensteinPeriodPolynomial_eq_basis, tenEven_eq_basis,
    tenOddScaled_eq_basis] at e9 e8
  simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul] at e9 e8
  norm_num [Nat.choose] at e9 e8
  -- the bracket
  rw [hconj, hr] at hH
  simp only [map_add, map_smul, map_neg, binaryFormRep_eps_eisenstein, binaryFormRep_eps_tenEven,
    binaryFormRep_eps_tenOddScaled, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_neg] at hH
  have hE := eisensteinPeriodPolynomial_mem_ten
  have bPE := bracket_eisenstein (K := ℂ) (by decide : Even 10) (tenEven_mem ℂ)
  have bDE := bracket_eisenstein (K := ℂ) (by decide : Even 10) (tenOddScaled_mem ℂ)
  have bEE := bracket_self_ten (eisensteinPeriodPolynomial ℂ 10)
  have bEP : bracket ℂ 10 (eisensteinPeriodPolynomial ℂ 10) (tenEven ℂ) = 0 := by
    rw [bracket_antisymm (by decide), bPE, neg_zero]
  have bED : bracket ℂ 10 (eisensteinPeriodPolynomial ℂ 10) (tenOddScaled ℂ) = 0 := by
    rw [bracket_antisymm (by decide), bDE, neg_zero]
  rw [bPE, bDE, bEE, bEP, bED, bracket_self_ten, bracket_self_ten,
    bracket_tenEven_tenOddScaled, bracket_tenOddScaled_tenEven] at hH
  have hI : I ^ (10 + 1) = -I := by
    rw [show (10 + 1 : ℕ) = 4 * 2 + 3 by norm_num, pow_add, pow_mul, Complex.I_pow_four, one_pow,
      one_mul, pow_succ, Complex.I_sq]
    ring
  rw [hI] at hH
  have hb : b = 10 * ΛΔ 2 / (4 * 43545600) := by
    rw [eq_div_iff (by norm_num)]
    linear_combination -e9
  have ha : a = -(45 * I * ΛΔ 3) := by linear_combination -e8
  rw [ha, hb] at hH
  linear_combination (-1 / 12288 : ℂ) * hH - (225 / 2048 * ΛΔ 2 * ΛΔ 3) * Complex.I_sq

/-- **`L(Sym² Δ, 12) = π⁸ L(Δ, 2) L(Δ, 3)/693`** (as the limit from the right). -/
theorem tendsto_LSeries_symSq_discriminant (F : Newform 1 12) :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ symSq F n) s) (𝓝[>] (12 : ℝ))
      (𝓝 ((π : ℂ) ^ 8 * LΔ 2 * LΔ 3 / 693)) := by
  have h := tendsto_LSeries_symSq (by norm_num) F
  rw [levelOneNewformBasis_twelve] at h
  push_cast at h
  rw [← peterssonInner_self_eq_ofReal_re, peterssonInner_discriminant] at h
  convert h using 2
  have h2 := LΔ_natCast_add_one 1
  have h3 := LΔ_natCast_add_one 2
  norm_num at h2 h3
  have hG : Real.Gamma 12 = 39916800 := by
    rw [show (12 : ℝ) = ((11 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hP : (4 * π) ^ (12 : ℝ) = (4 * π) ^ (12 : ℕ) := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hG, hP, h2, h3]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp
  ring

/-- The same value through `L(Δ, 5)`, `L(Δ, 6)`: `π⁸ L(Δ, 2) L(Δ, 3)/693 = (4π²/33) L(Δ, 5) L(Δ, 6)`. -/
theorem symSq_discriminant_value_eq :
    (π : ℂ) ^ 8 * LΔ 2 * LΔ 3 / 693 = 4 * (π : ℂ) ^ 2 / 33 * LΔ 5 * LΔ 6 := by
  rw [L_delta_five, L_delta_six]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring

end TauTrack.RankinSelberg
