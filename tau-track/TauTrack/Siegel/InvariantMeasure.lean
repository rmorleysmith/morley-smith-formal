module

public import TauTrack.Siegel.SymCongruence
public import TauTrack.Siegel.FundamentalDomain
public import TauTrack.Siegel.KaehlerCalculus
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# The invariant measure on `ℍ_m`

Write a point of `ℍ_m` by its entries on and above the diagonal, `s ∈ ℂ^{m(m+1)/2}`
(`symOfUpper s`, `SymCongruence.lean`). The measure

  `dμ = det(Im Z)^{−(m+1)} ∏_{i ≤ j} dx_{ij} dy_{ij}`

is the Lebesgue measure on these coordinates, restricted to `ℍ_m` (`siegelSet m`), with density
`siegelDensity s = det(Im Z)^{−(m+1)}`. Siegel (1943) showed that it is invariant under
`Sp(2m, ℝ)`. This file proves that in Lean:

  `∫ g(γZ) dμ(Z) = ∫ g(Z) dμ(Z)` for every `γ ∈ Sp(2m, ℝ)` and every `g ≥ 0`
  (`lintegral_comp_act`).

## Proof

* The map `Z ↦ γZ = (AZ + B)(CZ + D)⁻¹` is complex differentiable on `ℍ_m`. Its derivative is
  congruence `U ↦ W U Wᵀ` by `W = (CZ + D)⁻ᵀ` (`hasFDerivAt_act`; the directional form is
  `TauTrack.Siegel.hasDerivAt_act`).
* As a real-linear map of `ℂ^{m(m+1)/2}`, this has determinant `|det W|^{2(m+1)}`, which is
  `|det(CZ + D)|^{−2(m+1)}` (`det_restrictScalars_congMap`).
* `det Im(γZ) = det Im Z / |det(CZ + D)|²` (`height_smul`). So the density changes by
  `|det(CZ + D)|^{2(m+1)}`, which cancels the Jacobian (`jacobian_mul_density`).
* `γ` maps `ℍ_m` bijectively onto itself. The change of variables formula
  (`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`) finishes the proof.

## Main results

* `siegelSet`, `isOpen_siegelSet`, `actCoord`, `image_actCoord`, `injOn_actCoord`.
* `hasFDerivAt_act`: the Fréchet derivative of `Z ↦ γZ` on `ℍ_m`.
* `det_actDeriv`, `jacobian_mul_density`.
* `lintegral_comp_act`, `siegelMeasure`, `lintegral_siegelMeasure_comp_act`, and the
  `Sp(2m, ℤ)` case `lintegral_siegelMeasure_comp_act_int`.

The whole group is handled at once; no generators are needed. In genus one this is the
invariance of `dx dy/y²` (Mathlib, `UpperHalfPlane/Measure.lean`, for `GL(2, ℝ)`).

## Status (29 Nov 2026)

* Proved: invariance in integral form, for all of `Sp(2m, ℝ)` and for `Sp(2m, ℤ)`.
* Not proved: the pushforward form `Measure.map (γ ·) μ = μ`. It needs `actCoord` to be
  measurable on all of the coordinate space, not only on `siegelSet` (for example by extending
  it by the identity off `siegelSet`). Routine; not done.
* Not proved: comparison with TauCeti's `symmetricLebesgue` coordinates. Not needed so far.
* Open: `μ(F_m) < ∞` and `μ(F_m) = V_m`; see `Volume.lean`.
-/

@[expose] public section

open Matrix MeasureTheory TauCeti Set
open scoped ENNReal

namespace TauTrack.Siegel

variable {m : ℕ}

set_option linter.unusedSectionVars false

/-! ## Coordinates -/

/-- `ℍ_m` in the coordinates on and above the diagonal. -/
def siegelSet (m : ℕ) : Set (upperTriangle m → ℂ) := {s | IsSiegel (symOfUpper s)}

/-- The position of the entry `(i, j)` among the coordinates. -/
def triIdx (i j : Fin m) : upperTriangle m :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), (lt_of_not_ge h).le⟩

theorem symOf_eq_triIdx {K : Type*} (s : upperTriangle m → K) (i j : Fin m) :
    symOfUpper s i j = s (triIdx i j) := by
  unfold symOfUpper triIdx
  split_ifs <;> rfl

theorem continuous_symOf :
    Continuous (fun s : upperTriangle m → ℂ ↦ Matrix.of.symm (symOfUpper s)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.of_symm_apply, symOf_eq_triIdx]
  exact continuous_apply _

theorem symPart_eq_self {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z.IsSymm) : symPart Z = Z := by
  rw [symPart, hZ.eq, ← two_smul ℂ Z, smul_smul]
  norm_num

theorem isOpen_siegelSet : IsOpen (siegelSet m) := by
  have : siegelSet m = (fun s : upperTriangle m → ℂ ↦ Matrix.of.symm (symOfUpper s)) ⁻¹'
      domain (Fin m) := by
    ext s
    change IsSiegel (symOfUpper s) ↔ IsSiegel (symPart (Matrix.of (Matrix.of.symm (symOfUpper s))))
    rw [Equiv.apply_symm_apply, symPart_eq_self (symOfUpper_isSymm s)]
  rw [this]
  exact isOpen_domain.preimage continuous_symOf

theorem measurableSet_siegelSet : MeasurableSet (siegelSet m) := isOpen_siegelSet.measurableSet

/-- The point of `ℍ_m` with coordinates `s`. -/
def toSiegelPt (s : upperTriangle m → ℂ) (hs : s ∈ siegelSet m) : SiegelUpperHalfSpace (Fin m) :=
  ⟨symOfUpper s, hs⟩

/-- The action of `Sp(2m, ℝ)` in coordinates. -/
noncomputable def actCoord (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (s : upperTriangle m → ℂ) : upperTriangle m → ℂ :=
  upperOf (act M (symOfUpper s))

theorem symOf_actCoord (M : symplecticGroup (Fin m) ℝ) {s : upperTriangle m → ℂ}
    (hs : s ∈ siegelSet m) : symOfUpper (actCoord M.1 s) = (M • toSiegelPt s hs).1 := by
  rw [actCoord, smul_val]
  exact symOf_upperOf (isSiegel_act M.2 hs).1

theorem actCoord_mem (M : symplecticGroup (Fin m) ℝ) {s : upperTriangle m → ℂ}
    (hs : s ∈ siegelSet m) : actCoord M.1 s ∈ siegelSet m := by
  show IsSiegel _
  rw [symOf_actCoord M hs]
  exact (M • toSiegelPt s hs).2

theorem injOn_actCoord (M : symplecticGroup (Fin m) ℝ) : InjOn (actCoord M.1) (siegelSet m) := by
  intro s hs t ht h
  have h1 := congrArg symOfUpper h
  rw [symOf_actCoord M hs, symOf_actCoord M ht] at h1
  have h2 : toSiegelPt s hs = toSiegelPt t ht :=
    MulAction.injective M (Subtype.ext h1)
  have h3 : symOfUpper s = symOfUpper t := congrArg Subtype.val h2
  rw [← upperOf_symOf s, ← upperOf_symOf t, h3]

theorem image_actCoord (M : symplecticGroup (Fin m) ℝ) :
    actCoord M.1 '' siegelSet m = siegelSet m := by
  refine Subset.antisymm (image_subset_iff.mpr fun s hs ↦ actCoord_mem M hs) fun t ht ↦ ?_
  set W := M⁻¹ • toSiegelPt t ht
  have hW : upperOf W.1 ∈ siegelSet m := by
    show IsSiegel _
    rw [symOf_upperOf W.2.1]
    exact W.2
  refine ⟨upperOf W.1, hW, ?_⟩
  have hP : toSiegelPt (upperOf W.1) hW = W := Subtype.ext (symOf_upperOf W.2.1)
  have := symOf_actCoord M hW
  rw [hP, smul_inv_smul] at this
  rw [← upperOf_symOf (actCoord M.1 (upperOf W.1)), this]
  exact upperOf_symOf t

/-! ## The derivative of the action -/

section Deriv

open scoped Matrix.Norms.Operator

/-- `symOfUpper` as a continuous linear map. -/
noncomputable def symOfL : (upperTriangle m → ℂ) →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap symOfₗ

/-- `upperOf` as a continuous linear map. -/
noncomputable def upperOfL : Matrix (Fin m) (Fin m) ℂ →L[ℂ] (upperTriangle m → ℂ) :=
  LinearMap.toContinuousLinearMap upperOfₗ

theorem hasFDerivAt_inv_den {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hM : M ∈ symplecticGroup (Fin m) ℝ) {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : IsSiegel Z) :
    HasFDerivAt (fun W ↦ (den M W)⁻¹)
      (-(ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin m) (Fin m) ℂ) (den M Z)⁻¹ (den M Z)⁻¹)
        ∘L ContinuousLinearMap.mul ℂ _ (cx M.toBlocks₂₁)) Z := by
  obtain ⟨u, hu⟩ := isUnit_den hM hZ
  have hden : HasFDerivAt (fun W ↦ den M W) (ContinuousLinearMap.mul ℂ _ (cx M.toBlocks₂₁)) Z :=
    ((ContinuousLinearMap.mul ℂ (Matrix (Fin m) (Fin m) ℂ) (cx M.toBlocks₂₁)).hasFDerivAt).add_const
      (cx M.toBlocks₂₂)
  have h2 : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin m) (Fin m) ℂ) ↑u⁻¹ ↑u⁻¹) (den M Z) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have e : (fun W ↦ (den M W)⁻¹) = Ring.inverse ∘ fun W ↦ den M W := by
    funext W; simp [Matrix.nonsing_inv_eq_ringInverse]
  have e' : (den M Z)⁻¹ = ((u⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  rw [e, e']
  exact h2.comp Z hden

/-- **The derivative of `Z ↦ γZ` is congruence by `(CZ + D)⁻ᵀ`.** -/
theorem hasFDerivAt_act {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hM : M ∈ symplecticGroup (Fin m) ℝ) {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : IsSiegel Z) :
    HasFDerivAt (act M)
      (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin m) (Fin m) ℂ) ((den M Z)⁻¹)ᵀ (den M Z)⁻¹)
      Z := by
  have hnum : HasFDerivAt (fun W ↦ num M W) (ContinuousLinearMap.mul ℂ _ (cx M.toBlocks₁₁)) Z :=
    ((ContinuousLinearMap.mul ℂ (Matrix (Fin m) (Fin m) ℂ) (cx M.toBlocks₁₁)).hasFDerivAt).add_const
      (cx M.toBlocks₁₂)
  have h := hnum.mul' (hasFDerivAt_inv_den hM hZ)
  have e : (fun W ↦ num M W) * (fun W ↦ (den M W)⁻¹) = act M := rfl
  rw [e] at h
  convert h using 1
  ext1 U
  have key : cx M.toBlocks₁₁ * U * (den M Z)⁻¹ +
      num M Z * -((den M Z)⁻¹ * (cx M.toBlocks₂₁ * U) * (den M Z)⁻¹) =
        ((den M Z)⁻¹)ᵀ * U * (den M Z)⁻¹ := by
    rw [← sub_act_mul_eq hM hZ, act]
    simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  rw [ContinuousLinearMap.mulLeftRight_apply, ← key]
  simp [MulOpposite.smul_eq_mul_unop, Matrix.mul_assoc, add_comm]

/-- The derivative of the action in coordinates. -/
noncomputable def actDeriv (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (s : upperTriangle m → ℂ) : (upperTriangle m → ℂ) →L[ℂ] (upperTriangle m → ℂ) :=
  upperOfL.comp ((ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin m) (Fin m) ℂ)
    ((den M (symOfUpper s))⁻¹)ᵀ (den M (symOfUpper s))⁻¹).comp symOfL)

theorem hasFDerivAt_actCoord {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hM : M ∈ symplecticGroup (Fin m) ℝ) {s : upperTriangle m → ℂ} (hs : s ∈ siegelSet m) :
    HasFDerivAt (actCoord M) (actDeriv M s) s :=
  (upperOfL.hasFDerivAt.comp _ (hasFDerivAt_act hM hs)).comp s symOfL.hasFDerivAt

/-- In coordinates the derivative is congruence by `(CZ + D)⁻ᵀ`. -/
theorem actDeriv_restrictScalars (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (s : upperTriangle m → ℂ) :
    (((actDeriv M s).restrictScalars ℝ : (upperTriangle m → ℂ) →L[ℝ] _) :
        (upperTriangle m → ℂ) →ₗ[ℝ] _) =
      (congMap ((den M (symOfUpper s))⁻¹)ᵀ).restrictScalars ℝ := by
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearMap.restrictScalars_apply, congMap_apply, transpose_transpose]
  rfl

end Deriv

/-! ## The density and the Jacobian -/

/-- The density `det(Im Z)^{−(m+1)}`. -/
noncomputable def siegelDensity (s : upperTriangle m → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((symOfUpper s).map Complex.im).det⁻¹ ^ (m + 1))

/-- The real Jacobian of the action at `Z` is `|det(CZ + D)|^{−2(m+1)}`. -/
theorem det_actDeriv (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (s : upperTriangle m → ℂ) :
    ((actDeriv M s).restrictScalars ℝ).det = (Complex.normSq (j M (symOfUpper s)))⁻¹ ^ (m + 1) := by
  rw [ContinuousLinearMap.det, actDeriv_restrictScalars, det_restrictScalars_congMap,
    det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, j]

/-- **The Jacobian cancels the change in the density.** -/
theorem jacobian_mul_density (M : symplecticGroup (Fin m) ℝ) {s : upperTriangle m → ℂ}
    (hs : s ∈ siegelSet m) :
    ENNReal.ofReal |((actDeriv M.1 s).restrictScalars ℝ).det| *
      siegelDensity (actCoord M.1 s) = siegelDensity s := by
  rw [det_actDeriv, siegelDensity, siegelDensity, symOf_actCoord M hs]
  change ENNReal.ofReal |(Complex.normSq (j M.1 (symOfUpper s)))⁻¹ ^ (m + 1)| *
      ENNReal.ofReal ((height (M • toSiegelPt s hs))⁻¹ ^ (m + 1)) =
    ENNReal.ofReal ((height (toSiegelPt s hs))⁻¹ ^ (m + 1))
  have hpos := height_pos (toSiegelPt s hs)
  have hN : 0 < Complex.normSq (j M.1 (symOfUpper s)) :=
    Complex.normSq_pos.mpr (j_ne_zero M.2 hs)
  rw [height_smul, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), ← mul_pow]
  congr 2
  change (Complex.normSq (j M.1 (symOfUpper s)))⁻¹ *
    (height (toSiegelPt s hs) / Complex.normSq (j M.1 (symOfUpper s)))⁻¹ = (height (toSiegelPt s hs))⁻¹
  field_simp

/-! ## Invariance -/

/-- **The measure `det(Im Z)^{−(m+1)} dX dY` on `ℍ_m` is invariant under `Sp(2m, ℝ)`**
(Siegel 1943): `∫ g(γZ) dμ = ∫ g(Z) dμ` for every `g ≥ 0`. -/
theorem lintegral_comp_act (M : symplecticGroup (Fin m) ℝ) (g : (upperTriangle m → ℂ) → ℝ≥0∞) :
    ∫⁻ s in siegelSet m, g (actCoord M.1 s) * siegelDensity s =
      ∫⁻ s in siegelSet m, g s * siegelDensity s := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_siegelSet
    (fun s hs ↦ ((hasFDerivAt_actCoord M.2 hs).restrictScalars ℝ).hasFDerivWithinAt)
    (injOn_actCoord M) (fun t ↦ g t * siegelDensity t)
  rw [image_actCoord] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_siegelSet fun s hs ↦ ?_
  rw [mul_left_comm, jacobian_mul_density M hs]

/-! ## The measure -/

theorem continuous_det_im_symOf :
    Continuous fun s : upperTriangle m → ℂ ↦ ((symOfUpper s).map Complex.im).det := by
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  simp only [Matrix.map_apply, symOf_eq_triIdx]
  exact Complex.continuous_im.comp (continuous_apply _)

theorem measurable_siegelDensity : Measurable (siegelDensity (m := m)) :=
  ((continuous_det_im_symOf.measurable.inv).pow_const _).ennreal_ofReal

/-- **The invariant measure** `det(Im Z)^{−(m+1)} ∏_{i ≤ j} dx_{ij} dy_{ij}` on `ℍ_m`, in the
coordinates on and above the diagonal. -/
noncomputable def siegelMeasure (m : ℕ) : Measure (upperTriangle m → ℂ) :=
  (volume.restrict (siegelSet m)).withDensity siegelDensity

theorem lintegral_siegelMeasure (g : (upperTriangle m → ℂ) → ℝ≥0∞) :
    ∫⁻ s, g s ∂siegelMeasure m = ∫⁻ s in siegelSet m, g s * siegelDensity s := by
  rw [siegelMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    measurable_siegelDensity (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply, mul_comm]

/-- **Invariance of `siegelMeasure` under `Sp(2m, ℝ)`**: `∫ g(γZ) dμ = ∫ g dμ`. -/
theorem lintegral_siegelMeasure_comp_act (M : symplecticGroup (Fin m) ℝ)
    (g : (upperTriangle m → ℂ) → ℝ≥0∞) :
    ∫⁻ s, g (actCoord M.1 s) ∂siegelMeasure m = ∫⁻ s, g s ∂siegelMeasure m := by
  rw [lintegral_siegelMeasure, lintegral_siegelMeasure, lintegral_comp_act]

/-- In particular `siegelMeasure` is invariant under `Sp(2m, ℤ)`. -/
theorem lintegral_siegelMeasure_comp_act_int (γ : symplecticGroup (Fin m) ℤ)
    (g : (upperTriangle m → ℂ) → ℝ≥0∞) :
    ∫⁻ s, g (actCoord (ofInt γ).1 s) ∂siegelMeasure m = ∫⁻ s, g s ∂siegelMeasure m :=
  lintegral_siegelMeasure_comp_act (ofInt γ) g

end TauTrack.Siegel
