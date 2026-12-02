module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Transformation
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.ModularGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import Mathlib.Tactic

/-!
# The vector-valued Eichler integral

For a cusp form `f` of weight `k = w + 2` and `z ∈ ℍ`, the **vector-valued Eichler integral** is
the linear functional on binary forms of degree `w`

`𝓡_f(z) : P ↦ ∫_z^{i∞} f(τ) P(τ, 1) dτ`,

the integral taken along the vertical ray from `z`. Its value at `(X − τY)ʷ`, as a binary form
through `TauCeti.binaryFormDual`, is `∫_z^{i∞} f(τ) (X − τY)ʷ dτ`; letting `z` run down to the
cusp `0` gives TauCeti's period polynomial `r_f`.

This file proves the three properties of `𝓡_f` that Haberland's formula needs.

* **Holomorphy** (`hasDerivAt_eichlerFunctional`): `d/dz 𝓡_f(z)(P) = −f(z) P(z, 1)`. The scalar
  pieces are the moments `A_m(z) = ∫_z^{i∞} f(τ) τᵐ dτ`; the binomial theorem writes them through
  TauCeti's Eichler integrals `e_j(z) = ∫_z^{i∞} f(τ) (τ − z)ʲ dτ`, whose derivatives are
  `e_j' = −j e_{j−1}` and `e_0' = −f` (`TauCeti.normalizedDerivOfComplex_eichlerIntegral_add_two`
  and `_one`), and the derivative of the sum telescopes.
* **The transformation law** (`eichlerFunctional_binaryFormRep`): for `γ ∈ SL(2, ℤ)`,
  `𝓡_f(z)(P ∣ γ) = 𝓡_f(γ z)(P) + ∫_{i∞}^{γ ∞} f(τ) P(τ, 1) dτ`. This is TauCeti's substitution
  `z ↦ γ z` (`TauCeti.integral_Ioi_slash_eq_add_cuspIntegral`) applied to the period integrand.
  For `γ = T` the correction vanishes; for `γ = S` it is minus the period functional of `f`.

## Status

Part of S34(c) in `docs/ROADMAP.md` (Haberland's formula through the standard fundamental
domain). The plan is in `docs/PROOF-OUTLINES.md`.
-/

@[expose] public section

open Complex Filter Function MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real Nat Manifold MatrixGroups ModularForm Topology Derivative

namespace TauTrack.Haberland

variable {h : ℝ} {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-! ## The scalar Eichler integrals along vertical rays -/

/-- `e_j(z) = ∫_z^{i∞} f(τ) (τ − z)ʲ dτ` along the vertical ray `τ = z + it`. -/
noncomputable def rayEichler (f : ℍ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f (ofComplex (z + t * I)) * (t * I) ^ j * I

/-- The moment `A_m(z) = ∫_z^{i∞} f(τ) τᵐ dτ` along the vertical ray `τ = z + it`. -/
noncomputable def rayMoment (f : ℍ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f (ofComplex (z + t * I)) * (z + t * I) ^ m * I

theorem two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

theorem neg_two_pi_I_ne_zero : (-2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- `e_j` is `j! / (−2πi)ʲ⁺¹` times TauCeti's Eichler integral `E_{j+1} f`. -/
theorem rayEichler_eq [CuspFormClass F Γ k] (f : F) (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (j : ℕ) (τ : ℍ) :
    rayEichler f j τ = j ! / (-2 * π * I) ^ (j + 1) * TauCeti.eichlerIntegral h (j + 1) f τ := by
  rw [TauCeti.CuspFormClass.eichlerIntegral_eq_integral f hh hΓ, rayEichler]
  have h1 : ((-2 * π * I) ^ (j + 1) : ℂ) ≠ 0 := pow_ne_zero _ neg_two_pi_I_ne_zero
  have h2 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have key : ∀ J : ℂ, J = j ! / (-2 * π * I) ^ (j + 1) * ((-2 * π * I) ^ (j + 1) / j ! * J) := by
    intro J
    field_simp
  exact key _

/-- Near a point of the upper half-plane, `e_j` is a multiple of `E_{j+1} f` read on `ℂ`. -/
theorem rayEichler_eventuallyEq [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    rayEichler f j =ᶠ[𝓝 z] fun u ↦ j ! / (-2 * π * I) ^ (j + 1) *
      (TauCeti.eichlerIntegral h (j + 1) f ∘ ofComplex) u := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with u hu
  have := rayEichler_eq f hh hΓ j ⟨u, hu⟩
  simpa [comp_apply, ofComplex_apply_of_im_pos hu] using this

/-- The derivative of `E_{n+1} f`, read on `ℂ`, is `2πi E_n f`, with `E_0 f = f`. -/
private theorem hasDerivAt_eichlerIntegral [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (TauCeti.eichlerIntegral h (n + 1) f ∘ ofComplex)
      (2 * π * I * TauCeti.eichlerIntegral h n f (ofComplex z)) z := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f hΓ
  have hhol := ModularFormClass.holo f
  have hbdd := ModularFormClass.bdd_at_infty f
  set τ : ℍ := ⟨z, hz⟩
  have hτ : ofComplex z = τ := ofComplex_apply_of_im_pos hz
  have hdiff : DifferentiableAt ℂ (TauCeti.eichlerIntegral h (n + 1) f ∘ ofComplex) z :=
    UpperHalfPlane.mdifferentiableAt_iff.mp
      (TauCeti.mdifferentiable_eichlerIntegral hh hper hhol hbdd (n + 1) τ)
  refine hdiff.hasDerivAt.congr_deriv ?_
  have hD : D (TauCeti.eichlerIntegral h (n + 1) f) τ = TauCeti.eichlerIntegral h n f τ := by
    rcases n with _ | n
    · rw [TauCeti.normalizedDerivOfComplex_eichlerIntegral_one hh hper hhol hbdd,
        _root_.CuspFormClass.qExpansion_coeff_zero f hh hΓ,
        TauCeti.eichlerIntegral_order_zero hh hper hhol hbdd]
      exact sub_zero _
    · exact congrFun (TauCeti.normalizedDerivOfComplex_eichlerIntegral_add_two hh hper hhol hbdd n) τ
  simp only [Derivative.normalizedDerivOfComplex] at hD
  rw [hτ, ← hD, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]

/-- `e_{j+1}' = −(j + 1) e_j`. -/
theorem hasDerivAt_rayEichler_succ [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (rayEichler f (j + 1)) (-((j : ℂ) + 1) * rayEichler f j z) z := by
  refine (((hasDerivAt_eichlerIntegral f hh hΓ (j + 1) hz).const_mul
    ((j + 1) ! / (-2 * π * I) ^ (j + 1 + 1))).congr_of_eventuallyEq
    (rayEichler_eventuallyEq f hh hΓ (j + 1) hz)).congr_deriv ?_
  have hz' := rayEichler_eq f hh hΓ j ⟨z, hz⟩
  have hτ : ofComplex z = ⟨z, hz⟩ := ofComplex_apply_of_im_pos hz
  rw [hz', hτ]
  have h1 : (-2 * π * I : ℂ) ≠ 0 := neg_two_pi_I_ne_zero
  push_cast [Nat.factorial_succ]
  field_simp
  ring

/-- `e_0' = −f`. -/
theorem hasDerivAt_rayEichler_zero [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (rayEichler f 0) (-f (ofComplex z)) z := by
  refine (((hasDerivAt_eichlerIntegral f hh hΓ 0 hz).const_mul
    ((0 : ℕ) ! / (-2 * π * I) ^ (0 + 1))).congr_of_eventuallyEq
    (rayEichler_eventuallyEq f hh hΓ 0 hz)).congr_deriv ?_
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f hΓ
  rw [TauCeti.eichlerIntegral_order_zero hh hper (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f)]
  have h1 : (-2 * π * I : ℂ) ≠ 0 := neg_two_pi_I_ne_zero
  field_simp
  ring

/-- Both cases at once: `e_j' = −j e_{j−1}` for `j ≥ 1`, `e_0' = −f`. -/
theorem hasDerivAt_rayEichler [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (rayEichler f j)
      (if j = 0 then -f (ofComplex z) else -(j : ℂ) * rayEichler f (j - 1) z) z := by
  rcases j with _ | j
  · simpa using hasDerivAt_rayEichler_zero f hh hΓ hz
  · simpa using hasDerivAt_rayEichler_succ f hh hΓ j hz

/-- The integrand of `e_j` is integrable along the ray. -/
theorem integrableOn_rayEichler [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ ↦ f (ofComplex (z + t * I)) * (t * I) ^ j * I) (Ioi 0) := by
  simpa using TauCeti.CuspFormClass.integrableOn_eichlerIntegrand f hh hΓ j ⟨z, hz⟩

/-- Pointwise binomial expansion of the moment integrand. -/
private theorem rayMoment_integrand_eq (f : ℍ → ℂ) (m : ℕ) (z : ℂ) (t : ℝ) :
    f (ofComplex (z + t * I)) * (z + t * I) ^ m * I =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * z ^ (m - j) *
        (f (ofComplex (z + t * I)) * (t * I) ^ j * I) := by
  rw [add_comm z, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm (t * I) z]
  ring

/-- The moment integrand is integrable along the ray. -/
theorem integrableOn_rayMoment [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ ↦ f (ofComplex (z + t * I)) * (z + t * I) ^ m * I) (Ioi 0) := by
  simp_rw [rayMoment_integrand_eq]
  exact integrable_finsetSum _ fun j _ ↦ (integrableOn_rayEichler f hh hΓ j hz).const_mul _

/-- **The moments through the Eichler integrals**: `A_m(z) = ∑ⱼ (m choose j) z^{m−j} e_j(z)`. -/
theorem rayMoment_eq_sum [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    rayMoment f m z =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * z ^ (m - j) * rayEichler f j z := by
  rw [rayMoment]
  simp_rw [rayMoment_integrand_eq]
  rw [integral_finsetSum _ fun j _ ↦ (integrableOn_rayEichler f hh hΓ j hz).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, rayEichler]

/-- The telescoping identity behind `A_m' = −f zᵐ`. -/
private theorem telescope (m : ℕ) (z c : ℂ) (e : ℕ → ℂ) :
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
        (((m - j : ℕ) : ℂ) * z ^ (m - j - 1) * e j +
          z ^ (m - j) * (if j = 0 then -c else -(j : ℂ) * e (j - 1))) = -c * z ^ m := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j ↦ (m.choose j : ℂ) * (z ^ (m - j) *
    (if j = 0 then -c else -(j : ℂ) * e (j - 1))))]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, ite_true, Nat.sub_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  have : ∀ j ∈ Finset.range m, (m.choose j : ℂ) * (((m - j : ℕ) : ℂ) * z ^ (m - j - 1) * e j) +
      (m.choose (j + 1) : ℂ) * (z ^ (m - (j + 1)) * (-((j + 1 : ℕ) : ℂ) * e j)) = 0 := by
    intro j _
    have hc : ((m.choose (j + 1) * (j + 1) : ℕ) : ℂ) = ((m.choose j * (m - j) : ℕ) : ℂ) := by
      rw [Nat.choose_succ_right_eq]
    push_cast at hc ⊢
    rw [Nat.sub_sub]
    linear_combination (-(z ^ (m - (j + 1)) * e j)) * hc
  rw [Finset.sum_congr rfl this, Finset.sum_const_zero, zero_add]
  ring

/-- **The moments are holomorphic primitives**: `A_m' = −f(z) zᵐ`. -/
theorem hasDerivAt_rayMoment [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (rayMoment f m) (-f (ofComplex z) * z ^ m) z := by
  have hev : rayMoment f m =ᶠ[𝓝 z] fun u ↦
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * u ^ (m - j) * rayEichler f j u := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with u hu
    exact rayMoment_eq_sum f hh hΓ m hu
  refine (HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pow (m - j) z).const_mul
    (m.choose j : ℂ)).mul (hasDerivAt_rayEichler f hh hΓ j hz)).congr_of_eventuallyEq hev
    |>.congr_deriv ?_
  rw [← telescope m z (f (ofComplex z)) (fun j ↦ rayEichler f j z)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The moment integrand without the factor `i` is integrable along the ray. -/
theorem integrableOn_rayMoment' [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ ↦ f (ofComplex (z + t * I)) * (z + t * I) ^ m) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ f (ofComplex (z + t * I)) * (z + t * I) ^ m * I * -I)
      (Ioi 0) := (integrableOn_rayMoment f hh hΓ m hz).mul_const (-I)
  refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one]

/-- Along the ray from a point of `ℍ`, `ofComplex` is the identity. -/
theorem coe_ofComplex_ray {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 < t) :
    ((ofComplex (z + t * I) : ℍ) : ℂ) = z + t * I := by
  rw [ofComplex_apply_of_im_pos (by simpa using add_pos hz ht)]

/-! ## The vector-valued Eichler integral -/

section Vector

open MvPolynomial TauCeti TauCeti.ModularSymbols MulOpposite OnePoint Matrix.SpecialLinearGroup

variable (w : ℕ)

/-- **The vector-valued Eichler integral** `𝓡_f(z) : P ↦ ∫_z^{i∞} f(τ) P(τ, 1) dτ`, defined on the
monomial basis `Xʲ Yʷ⁻ʲ` by the moments `A_j(z)`. -/
noncomputable def eichlerFunctional (f : ℍ → ℂ) (z : ℂ) :
    homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ :=
  (binaryFormMonomialBasis ℂ w).constr ℂ fun j ↦ rayMoment f j z

variable {w}

theorem eichlerFunctional_apply (f : ℍ → ℂ) (z : ℂ) (P : homogeneousSubmodule (Fin 2) ℂ w) :
    eichlerFunctional w f z P =
      ∑ j, (binaryFormMonomialBasis ℂ w).equivFun P j * rayMoment f j z := by
  simp [eichlerFunctional]

/-- `P(z, 1) = ∑ⱼ pⱼ zʲ` in the monomial basis. -/
theorem aeval_eq_sum (P : homogeneousSubmodule (Fin 2) ℂ w) (z : ℂ) :
    aeval ![z, 1] (P : MvPolynomial (Fin 2) ℂ) =
      ∑ j, (binaryFormMonomialBasis ℂ w).equivFun P j * z ^ (j : ℕ) := by
  conv_lhs => rw [← (binaryFormMonomialBasis ℂ w).sum_equivFun P]
  rw [Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.coe_smul, _root_.map_smul, coe_binaryFormMonomialBasis]
  simp

/-- The period integrand along the ray, in the monomial basis. -/
theorem periodIntegrand_ray_eq (f : ℍ → ℂ) {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 < t)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    periodIntegrand f P (ofComplex (z + t * I)) =
      ∑ j, (binaryFormMonomialBasis ℂ w).equivFun P j *
        (f (ofComplex (z + t * I)) * (z + t * I) ^ (j : ℕ)) := by
  rw [periodIntegrand_apply, coe_ofComplex_ray hz ht, aeval_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The period integrand of a cusp form is integrable along the vertical ray from any point. -/
theorem integrableOn_periodIntegrand_ray [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {z : ℂ} (hz : 0 < z.im) (P : homogeneousSubmodule (Fin 2) ℂ w) :
    IntegrableOn (fun t : ℝ ↦ periodIntegrand f P (ofComplex (z + t * I))) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ ∑ j, (binaryFormMonomialBasis ℂ w).equivFun P j *
      (f (ofComplex (z + t * I)) * (z + t * I) ^ (j : ℕ))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ (integrableOn_rayMoment' f hh hΓ j hz).const_mul _
  exact h1.congr_fun (fun t ht ↦ (periodIntegrand_ray_eq f hz ht P).symm) measurableSet_Ioi

/-- **`𝓡_f(z)` is the integral of the period integrand along the ray from `z`.** -/
theorem eichlerFunctional_eq_integral [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {z : ℂ} (hz : 0 < z.im) (P : homogeneousSubmodule (Fin 2) ℂ w) :
    eichlerFunctional w f z P =
      ∫ t in Ioi (0 : ℝ), periodIntegrand f P (ofComplex (z + t * I)) * I := by
  set g : Fin (w + 1) → ℝ → ℂ := fun j t ↦ (binaryFormMonomialBasis ℂ w).equivFun P j *
    (f (ofComplex (z + t * I)) * (z + t * I) ^ (j : ℕ) * I) with hg
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (w + 1))), Integrable (g j)
      (volume.restrict (Ioi 0)) := fun j _ ↦ (integrableOn_rayMoment f hh hΓ j hz).const_mul _
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      periodIntegrand f P (ofComplex (z + t * I)) * I = ∑ j ∈ Finset.univ, g j t := by
    intro t ht
    rw [periodIntegrand_ray_eq f hz ht P, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hg]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ hint,
    eichlerFunctional_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hg, integral_const_mul, rayMoment]

/-- **`𝓡_f` is holomorphic**: `d/dz 𝓡_f(z)(P) = −f(z) P(z, 1)`. -/
theorem hasDerivAt_eichlerFunctional [CuspFormClass F Γ k] (f : F) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (P : homogeneousSubmodule (Fin 2) ℂ w) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun u ↦ eichlerFunctional w f u P)
      (-f (ofComplex z) * aeval ![z, 1] (P : MvPolynomial (Fin 2) ℂ)) z := by
  simp_rw [eichlerFunctional_apply]
  refine (HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (j : Fin (w + 1)) u ↦ (binaryFormMonomialBasis ℂ w).equivFun P j *
      rayMoment f j u) fun j _ ↦
    (hasDerivAt_rayMoment f hh hΓ j hz).const_mul _).congr_deriv ?_
  rw [aeval_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A level-one cusp form is invariant under `SL(2, ℤ)`. -/
theorem slash_SL_eq {k : ℤ} (f : CuspForm 𝒮ℒ k) (γ : SL(2, ℤ)) : ⇑f ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    SlashInvariantFormClass.slash_action_eq f _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)]

/-- **The transformation law of `𝓡_f`.** For a level-one cusp form `f` of weight `w + 2`,
`γ ∈ SL(2, ℤ)` and `z ∈ ℍ`,

`𝓡_f(z)(P ∣ γ) = 𝓡_f(γ z)(P) + ∫_{i∞}^{γ ∞} f(τ) P(τ, 1) dτ`. -/
theorem eichlerFunctional_binaryFormRep {k : ℤ} (hk : k = w + 2) (f : CuspForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (z : ℍ) (P : homogeneousSubmodule (Fin 2) ℂ w) :
    eichlerFunctional w f z (binaryFormRep ℂ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) =
      eichlerFunctional w f (γ • z : ℍ) P +
        cuspIntegral (periodIntegrand f P) ∞ (mapGL ℚ γ • ∞) := by
  have hslash : periodIntegrand f P ∣[(2 : ℤ)] mapGL ℚ γ =
      periodIntegrand f (binaryFormRep ℂ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
    rw [periodIntegrand_slash_mapGL hk, slash_SL_eq]
  have hsmul : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ γ) • z : ℍ) = γ • z := by
    rw [Matrix.SpecialLinearGroup.map_mapGL,
      ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularGroup.sl_moeb]
  have hh : (0 : ℝ) < 1 := one_pos
  have hΓ : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := one_mem_strictPeriods_SL
  have key := integral_Ioi_slash_eq_add_cuspIntegral
    (mdifferentiable_periodIntegrand (ModularFormClass.holo f) P)
    (fun _ hg ↦ integrableOn_resToImagAxis_periodIntegrand_slash_Ici f hk P hg)
    (fun _ hg ↦ tendsto_periodIntegrand_slash f hk P hg)
    (Matrix.SpecialLinearGroup.det_coe_mapGL_pos ℚ γ) z
    (by rw [hslash]; exact integrableOn_periodIntegrand_ray f hh hΓ z.im_pos _)
    (by rw [hsmul]; exact integrableOn_periodIntegrand_ray f hh hΓ (γ • z).im_pos P)
  rw [hslash, hsmul] at key
  rw [eichlerFunctional_eq_integral f hh hΓ z.im_pos,
    eichlerFunctional_eq_integral f hh hΓ (γ • z).im_pos, key]

/-- **The law under `T`**: `𝓡_f(z)(P ∣ T) = 𝓡_f(z + 1)(P)`. -/
theorem eichlerFunctional_T {k : ℤ} (hk : k = w + 2) (f : CuspForm 𝒮ℒ k) (z : ℍ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    eichlerFunctional w f z (binaryFormRep ℂ w (op (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) P) =
      eichlerFunctional w f (ModularGroup.T • z : ℍ) P := by
  rw [eichlerFunctional_binaryFormRep hk, mapGL_T_smul_infty, cuspIntegral_same, add_zero]

/-- **The law under `S`**: `𝓡_f(z)(P ∣ S) = 𝓡_f(−1/z)(P) − ∫₀^{i∞} f(τ) P(τ, 1) dτ`. -/
theorem eichlerFunctional_S {k : ℤ} (hk : k = w + 2) (f : CuspForm 𝒮ℒ k) (z : ℍ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    eichlerFunctional w f z (binaryFormRep ℂ w (op (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) P) =
      eichlerFunctional w f (ModularGroup.S • z : ℍ) P -
        cuspIntegral (periodIntegrand f P) ((0 : ℚ) : OnePoint ℚ) ∞ := by
  rw [eichlerFunctional_binaryFormRep hk, mapGL_S_smul_infty, cuspIntegral_symm, sub_eq_add_neg]

end Vector

end TauTrack.Haberland
