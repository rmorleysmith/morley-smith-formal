module

public import TauTrack.HodgeStructures.WeightTwoPlucker
public import TauTrack.Siegel.Hodge
public import TauTrack.Siegel.FourierExpansion
import Mathlib.Tactic

/-!
# `H^{1,0}` of `siegelHodgeStructure (i·1₂)`, and `Λ²` of it

TauCeti's weight-one Hodge structure of an almost complex structure `J` has `F¹ = H^{1,0}` = the
`i`-eigenspace of `J` transported to the abstract complexification (`latticeHodgeStructure_F`). For our
`siegelHodgeStructure Z` on `ℤ^{n ⊕ n}` (with the coordinate complexification `ℂ^{n ⊕ n}`) we compute the
transported `J` in coordinates:

* `realificationComplexEquiv_one_tmul_std`: a real vector `1 ⊗ r` goes to its real coordinates.
* `latticeComplexification_siegel`: **the transported complex structure of `Z` acts on `ℂ^{n ⊕ n}` by the
  matrix `complexStructure (Re Z) (Im Z)`** (with complex entries).
* `mem_F_one_siegel_iff`: so `v ∈ H^{1,0}(siegelHodgeStructure Z)` iff that matrix sends `v` to `i v`.
* `omega_mem_F_one`: at `Z = i·1₂` (`basePointTwo`) the vectors `ω₁ = e₁ − ie₃`, `ω₂ = e₂ − ie₄` lie in
  `H^{1,0}`; so `Ω₀ = ω₁ ∧ ω₂` (`plucker_omega`, stage 9(b)) spans `Λ²H^{1,0}`, the `(2,0)`-line of the
  weight-two structure `hodgeI` on `Λ²ℤ⁴`, whose Hodge classes have rank 4
  (`finrank_hodgeClasses_omegaI`).

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeStructures

open TauCeti TauCeti.Hodge TauCeti.Hodge.StandardWeightOne TauTrack.Siegel Matrix Complex
open scoped TensorProduct

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real vector of `ℝ ⊗ ℤ^{n ⊕ n}` goes to its coordinates in `ℂ^{n ⊕ n}`. -/
theorem realificationComplexEquiv_one_tmul_std (r : Realification (n ⊕ n → ℤ)) :
    realificationComplexEquiv (isBaseChange_latticeToComplex n) ((1 : ℂ) ⊗ₜ[ℝ] r) =
      fun i ↦ ((realCoord n r i : ℝ) : ℂ) := by
  induction r using TensorProduct.inductionOn with
  | tmul s x =>
    rw [realificationComplexEquiv_tmul_tmul, one_mul]
    have h : realCoord n (s ⊗ₜ[ℤ] x) = s • realCoord n (1 ⊗ₜ[ℤ] x) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, realCoord_one_tmul]
    funext i
    simp
  | add r r' hr hr' =>
    rw [TensorProduct.tmul_add, map_add, hr, hr', map_add]
    funext i
    simp

/-- **The transported complex structure of `Z` is the matrix `complexStructure (Re Z) (Im Z)`.** -/
theorem latticeComplexification_siegel (Z : SiegelUpperHalfSpace n) (v : n ⊕ n → ℂ) :
    (siegelACS Z).latticeComplexification (isBaseChange_latticeToComplex n) v =
      ((complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im)).map Complex.ofRealHom) *ᵥ v := by
  set M := complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im)
  have hlin : (siegelACS Z).latticeComplexification (isBaseChange_latticeToComplex n) =
      Matrix.mulVecLin (M.map Complex.ofRealHom) := by
    refine (isBaseChange_latticeToComplex n).algHom_ext _ _ fun x ↦ ?_
    rw [← realificationComplexEquiv_one_tmul_realificationMap (isBaseChange_latticeToComplex n) x,
      AlmostComplexStructure.latticeComplexification_realificationComplexEquiv_one_tmul,
      realificationComplexEquiv_one_tmul_std, realificationComplexEquiv_one_tmul_realificationMap,
      Matrix.mulVecLin_apply]
    funext i
    have hJ : realCoord n (siegelACS Z (realificationMap x)) =
        M *ᵥ fun j ↦ (x j : ℝ) := by
      rw [siegelACS, realCoord_matrixACS, realificationMap_apply, realCoord_one_tmul]
    rw [hJ]
    have h := RingHom.map_mulVec Complex.ofRealHom M (fun j ↦ (x j : ℝ)) i
    rw [Complex.ofRealHom_eq_coe] at h
    rw [h]
    congr 1
    funext j
    simp
  rw [hlin, Matrix.mulVecLin_apply]

/-- **`v ∈ H^{1,0}(siegelHodgeStructure Z)` iff the complex structure matrix sends `v` to `i v`.** -/
theorem mem_F_one_siegel_iff (Z : SiegelUpperHalfSpace n) (v : n ⊕ n → ℂ) :
    v ∈ (siegelHodgeStructure Z).F 1 ↔
      ((complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im)).map Complex.ofRealHom) *ᵥ v =
        I • v := by
  rw [siegelHodgeStructure, AlmostComplexStructure.latticeHodgeStructure_F]
  simp only [show ¬ ((1 : ℤ) ≤ 0) by norm_num, ite_false, ite_true, Module.End.mem_eigenspace_iff,
    latticeComplexification_siegel]

/-- The base point `Z = i·1₂` of the Siegel upper half-space of degree 2. -/
noncomputable def basePointTwo : SiegelUpperHalfSpace (Fin 2) :=
  ⟨(I : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), isSiegel_basePoint⟩

theorem complexStructure_basePointTwo :
    complexStructure (basePointTwo.1.map Complex.re) (basePointTwo.1.map Complex.im) =
      Matrix.J (Fin 2) ℝ := by
  have hre : basePointTwo.1.map Complex.re = 0 := by
    ext i j
    by_cases h : i = j <;> simp [basePointTwo, h]
  have him : basePointTwo.1.map Complex.im = 1 := map_im_I_smul_one
  rw [hre, him, complexStructure_zero_one]

/-- **`ω₁, ω₂ ∈ H^{1,0}(siegelHodgeStructure (i·1₂))`.** With `plucker_omega`, `Ω₀ = ω₁ ∧ ω₂` spans
`Λ²H^{1,0}`: the weight-two structure `hodgeI` on `Λ²ℤ⁴` is `Λ²` of `siegelHodgeStructure (i·1₂)` on its
`(2,0)` part. -/
theorem omega_mem_F_one :
    omega1 ∈ (siegelHodgeStructure basePointTwo).F 1 ∧
      omega2 ∈ (siegelHodgeStructure basePointTwo).F 1 := by
  rw [mem_F_one_siegel_iff, mem_F_one_siegel_iff, complexStructure_basePointTwo,
    Matrix.map_J (Fin 2) Complex.ofRealHom]
  exact J_mulVec_omega

end TauTrack.HodgeStructures
