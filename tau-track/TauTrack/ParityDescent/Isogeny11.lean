module

public import TauTrack.ParityDescent.Rank11
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Isogeny
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# The 5-isogeny `X₁(11) → X₀(11)`, and rank 0 for 11a1

`E₃ : y² + y = x³ − x²` (Cremona's 11a3, TauCeti's `curve11a3`) has the rational subgroup
`Φ = {∞, (0, 0), (0, −1), (1, 0), (1, −1)}` of order 5. Vélu's formulas for `Φ` give

* `X′ = x + 1/x² + 2/(x − 1) + 1/(x − 1)²`,
* `Y′ = y − (2y + 1)·(1/x³ + 1/(x − 1)³ + 1/(x − 1)²)`,

and `(X′, Y′)` satisfies `Y′² + Y′ = X′³ − X′² − 10X′ − 20`, the equation of
`E₁` (Cremona's 11a1, TauCeti's `curve11a2`, S48's `E11Q`).

* `equation_veluX11_veluY11`: the identity, in the function field of `E₃`. Over the common
  denominator `D = x(x − 1)` it is a polynomial identity modulo the equation of `E₃`, with an
  explicit cofactor of degree 12 in `x`.
* `isogeny11 : Isogeny E₃ E₁`: the pullback `ℚ(E₁) → ℚ(E₃)`, `(x, y) ↦ (X′, Y′)`. `X′` has a double
  pole at infinity, so it is transcendental and the map sends infinity to infinity.
* `finrank_point_curve11a2`: **the rank of 11a1 over `ℚ` is 0**, from `finrank_point_curve11a3`
  and TauCeti's `finrank_pointModTorsion_eq` (isogenous curves have the same rank).

S52 step 1(b) (`docs/batches/S52-progress.md`, CS-R1b).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti Module
open TauCeti.WorkedExamples (curve11a2 curve11a3)

namespace TauTrack.ParityDescent

/-- 11a3 over `ℚ`, as an affine curve. -/
noncomputable abbrev W3 : Affine ℚ := (curve11a3.baseChange ℚ).toAffine

/-- 11a1 over `ℚ` (TauCeti's `curve11a2`), as an affine curve. -/
noncomputable abbrev W1 : Affine ℚ := (curve11a2.baseChange ℚ).toAffine

local notation "𝐱" => W3.genericX
local notation "𝐲" => W3.genericY

/-- The equation of 11a3 at its generic point. -/
theorem generic_eq_W3 : 𝐲 ^ 2 + 𝐲 = 𝐱 ^ 3 - 𝐱 ^ 2 := by
  have h := W3.equation_genericX_genericY
  rw [Affine.equation_iff] at h
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h
  linear_combination h

theorem genericX_W3_ne_zero : 𝐱 ≠ 0 := by
  intro h
  have hv := W3.infinityPlace_genericX
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

theorem genericX_W3_sub_one_ne_zero : 𝐱 - 1 ≠ 0 := by
  intro h
  have hv := W3.infinityPlace_genericX
  rw [sub_eq_zero.mp h, map_one, ← WithZero.exp_zero] at hv
  exact absurd (WithZero.exp_injective hv) (by norm_num)

/-- The common denominator `D = x(x − 1)`. -/
noncomputable def velD11 : W3.FunctionField := 𝐱 * (𝐱 - 1)

/-- The numerator of Vélu's `X′`: `x⁵ − 2x⁴ + 3x³ − 2x + 1`. -/
noncomputable def velNX11 : W3.FunctionField := 𝐱 ^ 5 - 2 * 𝐱 ^ 4 + 3 * 𝐱 ^ 3 - 2 * 𝐱 + 1

/-- The numerator of Vélu's `Y′`. -/
noncomputable def velNY11 : W3.FunctionField :=
  𝐲 * (𝐱 * (𝐱 - 1)) ^ 3 - (2 * 𝐲 + 1) * ((𝐱 - 1) ^ 3 + 𝐱 ^ 3 + 𝐱 ^ 3 * (𝐱 - 1))

/-- Vélu's `X′ = x + 1/x² + 2/(x − 1) + 1/(x − 1)²`. -/
noncomputable def veluX11 : W3.FunctionField := velNX11 / velD11 ^ 2

/-- Vélu's `Y′ = y − (2y + 1)(1/x³ + 1/(x − 1)³ + 1/(x − 1)²)`. -/
noncomputable def veluY11 : W3.FunctionField := velNY11 / velD11 ^ 3

theorem velD11_ne_zero : velD11 ≠ 0 :=
  mul_ne_zero genericX_W3_ne_zero genericX_W3_sub_one_ne_zero

/-- `X′` in Vélu's form. -/
theorem veluX11_eq : veluX11 = 𝐱 + 1 / 𝐱 ^ 2 + 2 / (𝐱 - 1) + 1 / (𝐱 - 1) ^ 2 := by
  have h0 := genericX_W3_ne_zero
  have h1 := genericX_W3_sub_one_ne_zero
  rw [veluX11, velNX11, velD11]
  field_simp
  ring

/-- **Vélu's identity, cleared of denominators**: modulo the equation of 11a3, with cofactor
`c(x)` of degree 12. -/
theorem velu11_cleared :
    velNY11 ^ 2 + velNY11 * velD11 ^ 3 =
      velNX11 ^ 3 - velNX11 ^ 2 * velD11 ^ 2 - 10 * velNX11 * velD11 ^ 4 - 20 * velD11 ^ 6 := by
  rw [velNX11, velNY11, velD11]
  linear_combination (4 - 24 * 𝐱 + 60 * 𝐱 ^ 2 - 84 * 𝐱 ^ 3 + 76 * 𝐱 ^ 4 - 60 * 𝐱 ^ 5 + 61 * 𝐱 ^ 6 -
    54 * 𝐱 ^ 7 + 31 * 𝐱 ^ 8 - 12 * 𝐱 ^ 9 + 11 * 𝐱 ^ 10 - 6 * 𝐱 ^ 11 + 𝐱 ^ 12) * generic_eq_W3

/-- **Vélu's coordinates satisfy the equation of 11a1.** -/
theorem equation_veluX11_veluY11 :
    (W1⁄W3.FunctionField).toAffine.Equation veluX11 veluY11 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hD := velD11_ne_zero
  have key := velu11_cleared
  have e : veluY11 ^ 2 + veluY11 - (veluX11 ^ 3 - veluX11 ^ 2 - 10 * veluX11 - 20) =
      (velNY11 ^ 2 + velNY11 * velD11 ^ 3 - (velNX11 ^ 3 - velNX11 ^ 2 * velD11 ^ 2 -
        10 * velNX11 * velD11 ^ 4 - 20 * velD11 ^ 6)) / velD11 ^ 6 := by
    rw [veluX11, veluY11]
    field_simp
  rw [key, sub_self, zero_div] at e
  simp
  linear_combination e

/-- `X′` has a double pole at infinity. -/
theorem infinityPlace_veluX11 : W3.infinityPlace veluX11 = WithZero.exp 2 := by
  have hN : velNX11 = algebraMap ℚ[X] W3.FunctionField (X ^ 5 - 2 * X ^ 4 + 3 * X ^ 3 - 2 * X + 1) := by
    rw [velNX11, genericX_eq_algebraMap]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hD : velD11 ^ 2 = algebraMap ℚ[X] W3.FunctionField (X ^ 4 - 2 * X ^ 3 + X ^ 2) := by
    rw [velD11, genericX_eq_algebraMap]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hNdeg : (X ^ 5 - 2 * X ^ 4 + 3 * X ^ 3 - 2 * X + 1 : ℚ[X]).natDegree = 5 := by compute_degree!
  have hDdeg : (X ^ 4 - 2 * X ^ 3 + X ^ 2 : ℚ[X]).natDegree = 4 := by compute_degree!
  rw [veluX11, map_div₀, hN, hD,
    W3.infinityPlace_algebraMap_polynomial (ne_zero_of_natDegree_gt (n := 0) (by rw [hNdeg]; norm_num)),
    W3.infinityPlace_algebraMap_polynomial (ne_zero_of_natDegree_gt (n := 0) (by rw [hDdeg]; norm_num)),
    hNdeg, hDdeg, ← WithZero.exp_sub]
  norm_num

theorem veluX11_ne_zero : veluX11 ≠ 0 := by
  intro h
  have hv := infinityPlace_veluX11
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

/-- `X′` is transcendental over `ℚ`. -/
theorem transcendental_veluX11 : Transcendental ℚ veluX11 := by
  refine (Place.infinity W3).transcendental_of_ord_ne_zero ?_
  have hord : (Place.infinity W3).ord veluX11 = -2 := by
    rw [(Place.infinity W3).ord_eq_iff_valuation_eq_exp_neg veluX11_ne_zero, Place.valuation_infinity,
      infinityPlace_veluX11]
    norm_num
  rw [hord]
  norm_num

/-- **The 5-isogeny `X₁(11) → X₀(11)`**, as the pullback of function fields `(x, y) ↦ (X′, Y′)`. -/
noncomputable def isogeny11 : Isogeny W3 W1 where
  pullback := (functionFieldLift (W := W1) equation_veluX11_veluY11 transcendental_veluX11).comp
    (IsScalarTower.toAlgHom ℚ _ _)
  mapsInfinity := by
    refine CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
      (algebraMap ℚ[X] W1.CoordinateRing Polynomial.X) ?_
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply,
      ← genericX_eq_algebraMap, functionFieldLift_genericX, infinityPlace_veluX11,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num

/-- **The rank of 11a1 over `ℚ` is 0** (TauCeti's `curve11a2`, S48's `E11Q`): it is isogenous to
11a3, whose rank is 0. -/
theorem finrank_point_curve11a2 : finrank ℤ (curve11a2.baseChange ℚ).toAffine.Point = 0 := by
  have hfg1 : AddGroup.FG W1.Point := fg_point_of_numberField (W := W1)
  have : Module.Finite ℤ W1.Point := Module.Finite.iff_addGroup_fg.mpr hfg1
  have h := Isogeny.Hom.finrank_pointModTorsion_eq (Isogeny.Hom.ofIsogeny_ne_zero isogeny11)
  have h3 : finrank ℤ (PointModTorsion W3) = 0 := by
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ W3.Point)
    have h0 : finrank ℤ W3.Point = 0 := finrank_point_curve11a3
    change finrank ℤ (W3.Point ⧸ Submodule.torsion ℤ W3.Point) = 0
    omega
  rw [h3] at h
  have hq := Submodule.finrank_quotient_add_finrank (Submodule.torsion ℤ W1.Point)
  have ht : finrank ℤ (Submodule.torsion ℤ W1.Point) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr (Submodule.torsion_isTorsion (R := ℤ) (M := W1.Point))
  have h1 : finrank ℤ (W1.Point ⧸ Submodule.torsion ℤ W1.Point) = 0 := h.symm
  change finrank ℤ W1.Point = 0
  omega

end TauTrack.ParityDescent
