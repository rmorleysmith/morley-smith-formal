module

public import TauTrack.Siegel.ComplexStructure
public import TauCeti.Geometry.Hodge.WeightOne.Standard

/-!
# Every point of the Siegel upper half-space is a polarized Hodge structure of weight one

TauCeti's `Geometry/Hodge/WeightOne/Standard.lean` constructs one principally polarized Hodge
structure of weight one on `ℤ^{2n}`: the one of the torus `ℂⁿ / (ℤⁿ + i ℤⁿ)`, the point `Z = i·1`.
This file does the same for every `Z ∈ ℍ_n`. The lattice `ℤ^{n ⊕ n}` and the symplectic form
`Matrix.J` stay fixed; only the complex structure `J_Z` (`complexStructure`) moves. This is the
map from the Siegel upper half-space to the period domain.

* `matrixACS M`: the almost complex structure on `ℝ ⊗ ℤ^{n ⊕ n}` of a real matrix with `M² = −1`.
* `isRiemannForm_matrixACS`: the standard symplectic form is a Riemann form for it when
  `Mᵀ J M = J` and `(M v) · (J v) > 0` for `v ≠ 0`.
* `siegelACS Z`, `isRiemannForm_siegelACS`: the case `M = J_Z`, `Z ∈ ℍ_n`.
* `siegelHodgeStructure Z`, `siegelPolarization Z`: the polarized effective Hodge structure of
  weight one attached to `Z`, in TauCeti's sense.

The coordinate lemmas `realCoord`, `baseChange_riemannForm_apply` repeat private declarations of
TauCeti's `Standard.lean` (Apache-2.0), for a general matrix in place of `Matrix.J`.

Batch S11(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public noncomputable section

open Matrix TauCeti TauCeti.Hodge IsBaseChange
open scoped TensorProduct

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coordinates on the realification `ℝ ⊗ ℤ^{n ⊕ n}`. -/
def realCoord (n : Type*) [Fintype n] : Realification (n ⊕ n → ℤ) ≃ₗ[ℝ] (n ⊕ n → ℝ) :=
  (IsBaseChange.finitePow (n ⊕ n) (IsBaseChange.linearMap ℤ ℝ)).equiv

theorem realCoord_one_tmul (x : n ⊕ n → ℤ) :
    realCoord n (1 ⊗ₜ[ℤ] x) = fun i => (x i : ℝ) := by
  rw [realCoord, IsBaseChange.equiv_tmul, one_smul]
  rfl

/-- The almost complex structure on `ℝ ⊗ ℤ^{n ⊕ n}` given in coordinates by a real matrix `M`
with `M² = −1`. -/
def matrixACS (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hM : M * M = -1) :
    AlmostComplexStructure (Realification (n ⊕ n → ℤ)) where
  toLinearMap := (realCoord n).symm.conj (toLin' M)
  square_neg := by
    rw [← LinearEquiv.conj_comp, ← toLin'_mul, hM, map_neg, toLin'_one, map_neg,
      LinearEquiv.conj_id]

theorem realCoord_matrixACS (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hM : M * M = -1)
    (x : Realification (n ⊕ n → ℤ)) :
    realCoord n (matrixACS M hM x) = M *ᵥ realCoord n x := by
  simp [matrixACS, LinearEquiv.conj_apply_apply]

theorem J_mulVec_comp_cast (x : n ⊕ n → ℤ) :
    J n ℝ *ᵥ (fun i => (x i : ℝ)) = fun i => ((J n ℤ *ᵥ x) i : ℝ) := by
  ext i
  have h := RingHom.map_mulVec (Int.castRingHom ℝ) (J n ℤ) x i
  rw [map_J] at h
  exact h.symm

/-- The real scalar extension of the standard symplectic form, in coordinates. -/
theorem baseChange_riemannForm_apply (x y : Realification (n ⊕ n → ℤ)) :
    (StandardWeightOne.riemannForm n).baseChange ℝ x y =
      toBilin' (J n ℝ) (realCoord n x) (realCoord n y) := by
  have h := TensorProduct.isBaseChange ℤ (n ⊕ n → ℤ) ℝ
  suffices (StandardWeightOne.riemannForm n).baseChange ℝ =
      (toBilin' (J n ℝ)).compl₁₂ (realCoord n).toLinearMap (realCoord n).toLinearMap by
    rw [this]
    rfl
  refine h.algHom_ext _ _ fun x => h.algHom_ext _ _ fun y => ?_
  simpa [StandardWeightOne.riemannForm_def, LinearMap.BilinForm.baseChange_tmul,
    realCoord_one_tmul, toBilin'_apply', J_mulVec_comp_cast, Function.comp_def] using
    RingHom.map_dotProduct (Int.castRingHom ℝ) x _

/-- **The Riemann bilinear relations in matrix form.** If `M² = −1`, `Mᵀ J M = J` and
`(M v) · (J v) > 0` for `v ≠ 0`, then the standard symplectic form on `ℤ^{n ⊕ n}` is a Riemann
form for the complex structure `M`. -/
theorem isRiemannForm_matrixACS (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hM : M * M = -1)
    (hinv : Mᵀ * J n ℝ * M = J n ℝ)
    (hpos : ∀ v : n ⊕ n → ℝ, v ≠ 0 → 0 < (M *ᵥ v) ⬝ᵥ (J n ℝ *ᵥ v)) :
    (matrixACS M hM).IsRiemannForm (StandardWeightOne.riemannForm n) where
  isAlt := (StandardWeightOne.isRiemannForm_riemannForm n).isAlt
  invariant x y := by
    rw [baseChange_riemannForm_apply, baseChange_riemannForm_apply, realCoord_matrixACS,
      realCoord_matrixACS, ← toLin'_apply, ← toLin'_apply, ← LinearMap.BilinForm.comp_apply,
      toBilin'_comp, hinv]
  positive x hx := by
    rw [baseChange_riemannForm_apply, realCoord_matrixACS, toBilin'_apply']
    exact hpos _ (by simpa using hx)

/-! ## The point of the period domain attached to `Z ∈ ℍ_n` -/

theorem isSymm_map_re {Z : Matrix n n ℂ} (hZ : Z.IsSymm) : (Z.map Complex.re).IsSymm := by
  ext i j
  simp only [transpose_apply, map_apply]
  rw [hZ.apply i j]

/-- The complex structure on `ℝ ⊗ ℤ^{n ⊕ n}` attached to `Z ∈ ℍ_n`: multiplication by `i` under
`(x, y) ↦ x + Z y`. -/
def siegelACS (Z : SiegelUpperHalfSpace n) :
    AlmostComplexStructure (Realification (n ⊕ n → ℤ)) :=
  matrixACS (complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im))
    (complexStructure_mul_self Z.2.2.det_pos.ne'.isUnit)

/-- **For every `Z ∈ ℍ_n` the standard symplectic form on `ℤ^{2n}` is a Riemann form for the
complex structure of `Z`.** This is the datum of the principally polarized abelian variety
`ℂⁿ / (ℤⁿ + Z ℤⁿ)`. -/
theorem isRiemannForm_siegelACS (Z : SiegelUpperHalfSpace n) :
    (siegelACS Z).IsRiemannForm (StandardWeightOne.riemannForm n) := by
  have hYs : (Z.1.map Complex.im).IsSymm := by
    have h := Z.2.2.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  exact isRiemannForm_matrixACS _ _
    (transpose_mul_J_mul_complexStructure (isSymm_map_re Z.2.1) hYs Z.2.2.det_pos.ne'.isUnit)
    fun v hv => complexStructure_pos (isSymm_map_re Z.2.1) Z.2.2 hv

/-- The effective Hodge structure of weight one on `ℤ^{n ⊕ n}` attached to `Z ∈ ℍ_n`. -/
def siegelHodgeStructure (Z : SiegelUpperHalfSpace n) :
    HodgeStructure (StandardWeightOne.isBaseChange_latticeToComplex n) 1 :=
  (siegelACS Z).latticeHodgeStructure (StandardWeightOne.isBaseChange_latticeToComplex n)

/-- The polarization of the Hodge structure of `Z ∈ ℍ_n` by the standard symplectic form. -/
def siegelPolarization (Z : SiegelUpperHalfSpace n) :
    Polarization (StandardWeightOne.isBaseChange_latticeToComplex n) (siegelHodgeStructure Z) :=
  (isRiemannForm_siegelACS Z).polarization (StandardWeightOne.isBaseChange_latticeToComplex n)

@[simp] theorem siegelPolarization_Qint (Z : SiegelUpperHalfSpace n) :
    (siegelPolarization Z).Qint = StandardWeightOne.riemannForm n :=
  AlmostComplexStructure.IsRiemannForm.polarization_Qint _ _

end TauTrack.Siegel
