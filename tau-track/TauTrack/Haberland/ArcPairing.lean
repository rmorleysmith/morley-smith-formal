module

public import TauTrack.Haberland.VectorEichler
public import TauTrack.Haberland.ShearGreen
public import TauTrack.Cohomology.HaberlandAlgebra
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.CuspForm
import Mathlib.Tactic

/-!
# The vector-valued Eichler integral at `i` and `ρ`, and the integral along the arc

Let `g` be a level-one cusp form of weight `k = w + 2`, `w` even, with period polynomial `r_g`,
and write `R_z` for the binary form of the vector-valued Eichler integral
`P ↦ ∫_z^{i∞} g(τ) P(τ, 1) dτ` (`TauTrack.Haberland.eichlerForm`).

* `eichlerForm_T`, `eichlerForm_S`: `R_{z+1} = R_z ∣ T⁻¹` and `R_{−1/z} = (R_z − r_g) ∣ S`.
* At the two elliptic points, `S i = i` and `S T ρ = ρ` give
  `R_i = (R_i − r_g) ∣ S` and `R_ρ = (R_ρ ∣ T⁻¹ − r_g) ∣ S`, the hypotheses of
  `TauTrack.Cohomology.six_mul_pairing_sub`. Hence (`six_mul_eichler_sub`), for every period
  polynomial `P`,

  `6 (𝓡_g(ρ)(P) − 𝓡_g(i)(P)) = −{P, r_g}`.
* `integral_arc`: along the arc `z(u) = u + i√(1 − u²)` of the unit circle from `ρ` to `i`,
  `∫ g(z) P(z, 1) dz = 𝓡_g(ρ)(P) − 𝓡_g(i)(P)` (the fundamental theorem of calculus, with the
  primitive `−𝓡_g(z)(P)`).

Together: **`6 ∫_ρ^i g(z) P(z, 1) dz = −{P, r_g}`** for every period polynomial `P`
(`six_mul_integral_arc`). This is the arc half of Haberland's formula (S34(c) in
`docs/ROADMAP.md`).
-/

@[expose] public section

open Complex MvPolynomial MulOpposite OnePoint Matrix.SpecialLinearGroup ModularGroup Set
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Cohomology
open scoped MatrixGroups ModularForm

namespace TauTrack.Haberland

variable {k : ℤ} {w : ℕ}

/-! ## The period functional -/

/-- A level-one cusp form, as a cusp form for the image of `⊤ : Subgroup SL(2, ℤ)`. -/
noncomputable abbrev toTopForm (g : CuspForm 𝒮ℒ k) :
    CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) k :=
  CuspForm.mcast rfl g (MonoidHom.range_eq_map _).symm

/-- The period functional `P ↦ ∫₀^{i∞} g(τ) P(τ, 1) dτ`. -/
noncomputable def periodFunctional (hk : k = w + 2) (g : CuspForm 𝒮ℒ k) :
    homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ :=
  periodMap ℂ ⊤ hk (toTopForm g) ∘ₗ symbol ⊤ ∞ ((0 : ℚ) : OnePoint ℚ)

theorem periodFunctional_apply (hk : k = w + 2) (g : CuspForm 𝒮ℒ k)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    periodFunctional hk g P = cuspIntegral (periodIntegrand g P) ((0 : ℚ) : OnePoint ℚ) ∞ := by
  rw [periodFunctional, LinearMap.comp_apply, periodMap_symbol]
  rfl

theorem periodPolynomial_eq_dual (hk : k = w + 2) (g : CuspForm 𝒮ℒ k) :
    (periodPolynomial hk g : homogeneousSubmodule (Fin 2) ℂ w) =
      binaryFormDual ℂ w (periodFunctional hk g) :=
  coe_periodPolynomial_eq_binaryFormDual hk g rfl

/-! ## The binary form `R_z` and its transformation laws -/

/-- The vector-valued Eichler integral `R_z(X, Y) = ∫_z^{i∞} g(τ) (X − τY)ʷ dτ`, as a binary
form. -/
noncomputable def eichlerForm (w : ℕ) (g : ℍ → ℂ) (z : ℂ) : homogeneousSubmodule (Fin 2) ℂ w :=
  binaryFormDual ℂ w (eichlerFunctional w g z)

/-- The action on binary forms attached to functionals. -/
theorem sl_binaryFormDual (γ : SL(2, ℤ)) (φ : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) :
    sl ℂ w γ (binaryFormDual ℂ w φ) = binaryFormDual ℂ w (φ ∘ₗ sl ℂ w γ⁻¹) := by
  rw [sl, binaryFormRep_binaryFormDual]
  congr 2
  ext P : 1
  rw [binaryFormAdjugateRep_apply, sl, Matrix.SpecialLinearGroup.coe_inv]

theorem S_inv_eq_neg_S : (S⁻¹ : SL(2, ℤ)) = -S :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, S_mul_S_SL, neg_neg])

/-- **`R_{z+1} = R_z ∣ T⁻¹`.** -/
theorem eichlerForm_T (hk : k = w + 2) (g : CuspForm 𝒮ℒ k) (z : ℍ) :
    eichlerForm w g ((T • z : ℍ) : ℂ) = sl ℂ w T⁻¹ (eichlerForm w g z) := by
  rw [eichlerForm, eichlerForm, sl_binaryFormDual, inv_inv]
  congr 1
  ext P
  exact (eichlerFunctional_T hk g z P).symm

/-- The period polynomial is anti-invariant under `S`. -/
theorem sl_S_periodPolynomial (hk : k = w + 2) (g : CuspForm 𝒮ℒ k) :
    sl ℂ w S (periodPolynomial hk g) = -(periodPolynomial hk g : homogeneousSubmodule (Fin 2) ℂ w) :=
  eq_neg_of_add_eq_zero_right (mem_periodPolynomials_iff.mp (periodPolynomial hk g).2).1

/-- The period functional is anti-invariant under `S`. -/
theorem periodFunctional_sl_S (hk : k = w + 2) (hw : Even w) (g : CuspForm 𝒮ℒ k)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    periodFunctional hk g (sl ℂ w S P) = -periodFunctional hk g P := by
  have h := sl_S_periodPolynomial hk g
  rw [periodPolynomial_eq_dual, sl_binaryFormDual, ← map_neg] at h
  have h' := congrArg (fun φ : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ ↦ φ P)
    (binaryFormDual_injective_field h)
  simpa [S_inv_eq_neg_S, sl_neg hw] using h'

/-- **`R_{−1/z} = (R_z − r_g) ∣ S`.** -/
theorem eichlerForm_S (hk : k = w + 2) (hw : Even w) (g : CuspForm 𝒮ℒ k) (z : ℍ) :
    eichlerForm w g ((S • z : ℍ) : ℂ) =
      sl ℂ w S (eichlerForm w g z - periodPolynomial hk g) := by
  rw [eichlerForm, eichlerForm, periodPolynomial_eq_dual, ← map_sub, sl_binaryFormDual]
  congr 1
  ext P
  rw [LinearMap.comp_apply, LinearMap.sub_apply, S_inv_eq_neg_S, sl_neg hw,
    periodFunctional_sl_S hk hw, sub_neg_eq_add]
  simp only [sl]
  rw [eichlerFunctional_S hk g z P, periodFunctional_apply]
  ring

/-! ## The elliptic points -/

/-- The point `ρ = −1/2 + (√3/2) i` of `ℍ`, fixed by `ST`. -/
noncomputable def rhoPt : ℍ := ⟨⟨-1 / 2, √3 / 2⟩, by show (0 : ℝ) < √3 / 2; positivity⟩

theorem coe_rhoPt : (rhoPt : ℂ) = -1 / 2 + (√3 / 2 : ℝ) * I := by
  apply Complex.ext <;> simp [rhoPt]

theorem S_smul_I : S • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul]
  simp

theorem S_smul_T_smul_rhoPt : S • T • rhoPt = rhoPt := by
  apply UpperHalfPlane.ext
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hmul : ((rhoPt : ℂ) + 1) * -(rhoPt : ℂ) = 1 := by
    rw [coe_rhoPt]
    apply Complex.ext <;> simp <;> nlinarith
  have hinv : ((rhoPt : ℂ) + 1)⁻¹ = -(rhoPt : ℂ) := inv_eq_of_mul_eq_one_right hmul
  rw [modular_S_smul, modular_T_smul]
  simp only [coe_vadd, ofReal_one]
  rw [← neg_inv, add_comm, hinv, neg_neg]

/-- **`R_i = (R_i − r_g) ∣ S`.** -/
theorem eichlerForm_I (hk : k = w + 2) (hw : Even w) (g : CuspForm 𝒮ℒ k) :
    eichlerForm w g (UpperHalfPlane.I : ℂ) =
      sl ℂ w S (eichlerForm w g (UpperHalfPlane.I : ℂ) - periodPolynomial hk g) := by
  conv_lhs => rw [← S_smul_I]
  exact eichlerForm_S hk hw g _

/-- **`R_ρ = (R_ρ ∣ T⁻¹ − r_g) ∣ S`.** -/
theorem eichlerForm_rho (hk : k = w + 2) (hw : Even w) (g : CuspForm 𝒮ℒ k) :
    eichlerForm w g (rhoPt : ℂ) =
      sl ℂ w S (sl ℂ w T⁻¹ (eichlerForm w g rhoPt) - periodPolynomial hk g) := by
  conv_lhs => rw [← S_smul_T_smul_rhoPt]
  rw [eichlerForm_S hk hw g, eichlerForm_T hk g]

/-- The pairing against `R_z` is the functional `𝓡_g(z)`. -/
theorem invariantPairing_eichlerForm (hw : Even w) (g : ℍ → ℂ) (z : ℂ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    invariantPairing ℂ w P (eichlerForm w g z) = eichlerFunctional w g z P := by
  rw [invariantPairing_symm, hw.neg_one_pow, one_mul, eichlerForm]
  have h : invariantPairing ℂ w (binaryFormDual ℂ w (eichlerFunctional w g z)) =
      eichlerFunctional w g z :=
    (binaryFormDualEquiv ℂ w).symm_apply_apply (eichlerFunctional w g z)
  rw [h]

/-- **The elliptic points and the bracket**: for a period polynomial `P`,
`6 (𝓡_g(ρ)(P) − 𝓡_g(i)(P)) = −{P, r_g}`. -/
theorem six_mul_eichler_sub (hk : k = w + 2) (hw : Even w) (g : CuspForm 𝒮ℒ k)
    {P : homogeneousSubmodule (Fin 2) ℂ w} (hP : P ∈ periodPolynomials ℂ w) :
    6 * (eichlerFunctional w g rhoPt P - eichlerFunctional w g UpperHalfPlane.I P) =
      -bracket ℂ w P (periodPolynomial hk g) := by
  rw [← six_mul_pairing_sub hw hP (sl_S_periodPolynomial hk g) (eichlerForm_I hk hw g)
    (eichlerForm_rho hk hw g), map_sub, invariantPairing_eichlerForm hw,
    invariantPairing_eichlerForm hw]

/-! ## The integral along the arc -/

/-- The arc `z(u) = u + i√(1 − u²)` of the unit circle; `z(−1/2) = ρ`, `z(0) = i`,
`z(1/2) = ρ + 1`. -/
noncomputable def arcPt (u : ℝ) : ℂ := u + (arcHeight u : ℂ) * I

theorem continuous_arcPt : Continuous arcPt := by
  unfold arcPt arcHeight
  fun_prop

theorem arcPt_im_pos {u : ℝ} (hu : u ^ 2 < 1) : 0 < (arcPt u).im := by
  simpa [arcPt] using arcHeight_pos hu

theorem hasDerivAt_arcPt {u : ℝ} (hu : u ^ 2 < 1) :
    HasDerivAt arcPt (1 + ((deriv arcHeight u : ℝ) : ℂ) * I) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  exact h1.add ((hasDerivAt_arcHeight hu).ofReal_comp.mul_const I)

theorem arcPt_zero : arcPt 0 = (UpperHalfPlane.I : ℂ) := by
  simp [arcPt, arcHeight]

theorem arcHeight_neg_half : arcHeight (-(1 / 2)) = √3 / 2 := by
  have h : (√3 / 2) ^ 2 = 1 - (-(1 / 2 : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [arcHeight, ← h, Real.sqrt_sq (by positivity)]

theorem arcPt_neg_half : arcPt (-(1 / 2)) = (rhoPt : ℂ) := by
  rw [arcPt, arcHeight_neg_half, coe_rhoPt]
  push_cast
  ring

theorem sq_lt_one_of_mem_uIcc {u : ℝ} (hu : u ∈ uIcc (-(1 / 2) : ℝ) 0) : u ^ 2 < 1 := by
  rw [uIcc_of_le (by norm_num)] at hu
  nlinarith [hu.1, hu.2]

/-- `P(z, 1)` is continuous in `z`. -/
theorem continuous_aeval (P : homogeneousSubmodule (Fin 2) ℂ w) :
    Continuous fun z : ℂ ↦ aeval ![z, 1] (P : MvPolynomial (Fin 2) ℂ) := by
  simp_rw [aeval_eq_sum]
  fun_prop

/-- **The integral along the arc from `ρ` to `i`**:
`∫_ρ^i g(z) P(z, 1) dz = 𝓡_g(ρ)(P) − 𝓡_g(i)(P)`. -/
theorem integral_arc (g : CuspForm 𝒮ℒ k) (P : homogeneousSubmodule (Fin 2) ℂ w) :
    ∫ u in (-(1 / 2) : ℝ)..0, g (ofComplex (arcPt u)) *
        aeval ![arcPt u, 1] (P : MvPolynomial (Fin 2) ℂ) * (1 + ((deriv arcHeight u : ℝ) : ℂ) * I) =
      eichlerFunctional w g rhoPt P - eichlerFunctional w g UpperHalfPlane.I P := by
  have hderiv : ∀ u ∈ uIcc (-(1 / 2) : ℝ) 0,
      HasDerivAt (fun u ↦ -eichlerFunctional w g (arcPt u) P)
        (g (ofComplex (arcPt u)) * aeval ![arcPt u, 1] (P : MvPolynomial (Fin 2) ℂ) *
          (1 + ((deriv arcHeight u : ℝ) : ℂ) * I)) u := by
    intro u hu
    have hu' := sq_lt_one_of_mem_uIcc hu
    have h := (hasDerivAt_eichlerFunctional g one_pos one_mem_strictPeriods_SL P
      (arcPt_im_pos hu')).comp u (hasDerivAt_arcPt hu')
    convert h.neg using 1
    · funext x
      rfl
    · ring
  have hcont : ContinuousOn (fun u ↦ g (ofComplex (arcPt u)) *
      aeval ![arcPt u, 1] (P : MvPolynomial (Fin 2) ℂ) * (1 + ((deriv arcHeight u : ℝ) : ℂ) * I))
      (uIcc (-(1 / 2) : ℝ) 0) := by
    have hg : ContinuousOn (fun u ↦ g (ofComplex (arcPt u))) (uIcc (-(1 / 2) : ℝ) 0) :=
      (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo g)).continuousOn.comp
        continuous_arcPt.continuousOn fun u hu ↦ arcPt_im_pos (sq_lt_one_of_mem_uIcc hu)
    have hd : ContinuousOn (deriv arcHeight) (uIcc (-(1 / 2) : ℝ) 0) := fun u hu ↦
      (hasDerivAt_deriv_arcHeight (sq_lt_one_of_mem_uIcc hu)).continuousAt.continuousWithinAt
    refine (hg.mul ((continuous_aeval P).comp continuous_arcPt).continuousOn).mul ?_
    exact continuousOn_const.add ((continuous_ofReal.comp_continuousOn hd).mul continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    arcPt_zero, arcPt_neg_half]
  ring

/-- **The arc half of Haberland's formula**: for a period polynomial `P`,
`6 ∫_ρ^i g(z) P(z, 1) dz = −{P, r_g}`. -/
theorem six_mul_integral_arc (hk : k = w + 2) (hw : Even w) (g : CuspForm 𝒮ℒ k)
    {P : homogeneousSubmodule (Fin 2) ℂ w} (hP : P ∈ periodPolynomials ℂ w) :
    6 * ∫ u in (-(1 / 2) : ℝ)..0, g (ofComplex (arcPt u)) *
        aeval ![arcPt u, 1] (P : MvPolynomial (Fin 2) ℂ) * (1 + ((deriv arcHeight u : ℝ) : ℂ) * I) =
      -bracket ℂ w P (periodPolynomial hk g) := by
  rw [integral_arc, six_mul_eichler_sub hk hw g hP]

end TauTrack.Haberland
