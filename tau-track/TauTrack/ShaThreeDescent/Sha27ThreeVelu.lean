module

public import TauTrack.BirchSwinnertonDyerCM.ShaTransfer
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# Vélu's 3-isogeny out of `27a3`, explicitly

S56, Ш[3] batch (stage A1). On `E : y² + y = x³` (Cremona's 27a3, `E27Q`)
the point `T = (0, 0)` has order 3: `T + T = (0, -1) = -T`. Let `Φ = {O, T, -T}`. TauCeti's
Vélu construction (`TauCeti.veluIsogeny`, after Vélu 1971) gives an isogeny `E → veluCurve E Φ`
of degree 3 with kernel `Φ`, but leaves the coefficients of the quotient curve uncomputed. Here
they are computed. Vélu's coordinates are

`X = x + 1 / x²`,  `Y = y - (2y + 1) / x³`,

and they satisfy `Y² + Y = X³ - 7`: the quotient curve is **`E' : y² + y = x³ - 7`** (Cremona's
27a1).

## Main results

* `two_nsmul_pointT`, `three_nsmul_pointT`: `2T = -T`, `3T = 0`.
* `veluX_curve27`, `veluY_curve27`: Vélu's coordinates in closed form.
* `veluCurve_curve27`: `veluCurve E Φ = E'`.
* `phi27`, `degree_phi27`, `pullbackDifferential_phi27`: `φ : E → E'` of degree 3 with `φ^*ω' = ω`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent

/-- The curve `y² + y = x³ - 7` (Cremona's 27a1), as an integral Weierstrass model. -/
abbrev curve27a1 : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, -7⟩

/-- `27a1` over `ℚ`. -/
noncomputable abbrev E27Q' : WeierstrassCurve ℚ := curve27a1.baseChange ℚ

theorem Δ_E27Q' : E27Q'.Δ = -19683 := by
  show (curve27a1.map (algebraMap ℤ ℚ)).Δ = _
  rw [map_Δ]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : E27Q'.IsElliptic := by
  rw [isElliptic_iff, Δ_E27Q']
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- `E` as an affine curve, the object Vélu's construction takes. -/
noncomputable abbrev WE : Affine ℚ := E27Q.toAffine

theorem nonsingular_pointT : (WE⁄ℚ).toAffine.Nonsingular 0 0 := nonsingular_zero_zero

theorem nonsingular_pointNegT : (WE⁄ℚ).toAffine.Nonsingular 0 (-1) := by
  show (curve27a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 0 (-1)
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp

/-- The point `T = (0, 0)` of `E`. -/
noncomputable def pointT : (WE⁄ℚ).toAffine.Point := .some 0 0 nonsingular_pointT

/-- The point `(0, -1) = -T`. -/
noncomputable def pointNegT : (WE⁄ℚ).toAffine.Point := .some 0 (-1) nonsingular_pointNegT

theorem neg_pointT : -pointT = pointNegT := by
  rw [pointT, pointNegT, Point.neg_some]
  congr 1
  simp [Affine.negY]

/-- **`2T = -T`**: the tangent at `T` is the line `y = 0`, which meets `E` again only at `T`. -/
theorem two_nsmul_pointT : pointT + pointT = -pointT := by
  rw [neg_pointT, pointT, pointNegT, Point.add_some (by simp [Affine.negY])]
  simp only [Point.some.injEq]
  constructor
  · simp [Affine.addX, Affine.slope]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY]

theorem three_nsmul_pointT : 3 • pointT = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, two_nsmul_pointT, one_nsmul,
    neg_add_cancel]

theorem neg_pointNegT : -pointNegT = pointT := by rw [← neg_pointT, neg_neg]

theorem pointNegT_add_pointNegT : pointNegT + pointNegT = pointT := by
  rw [← neg_pointT, ← neg_add, two_nsmul_pointT, neg_neg]

theorem pointT_add_pointT : pointT + pointT = pointNegT := by rw [two_nsmul_pointT, neg_pointT]

theorem pointT_add_pointNegT : pointT + pointNegT = 0 := by rw [← neg_pointT, add_neg_cancel]

theorem pointNegT_add_pointT : pointNegT + pointT = 0 := by rw [← neg_pointT, neg_add_cancel]

theorem pointT_ne_zero : pointT ≠ 0 := Point.some_ne_zero _

theorem pointNegT_ne_zero : pointNegT ≠ 0 := Point.some_ne_zero _

theorem pointT_ne_pointNegT : pointT ≠ pointNegT := by
  rw [pointT, pointNegT, Ne, Point.some.injEq]
  norm_num

/-- **The kernel `Φ = {O, T, -T}`** of Vélu's isogeny, as a subgroup of `E(ℚ)`. -/
noncomputable def kerΦ : AddSubgroup (WE⁄ℚ).toAffine.Point where
  carrier := {0, pointT, pointNegT}
  zero_mem' := by simp
  add_mem' := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
      simp [pointT_add_pointT, pointT_add_pointNegT, pointNegT_add_pointT,
        pointNegT_add_pointNegT]
  neg_mem' := by
    rintro a (rfl | rfl | rfl) <;> simp [neg_pointT, neg_pointNegT]

theorem mem_kerΦ {P : (WE⁄ℚ).toAffine.Point} : P ∈ kerΦ ↔ P = 0 ∨ P = pointT ∨ P = pointNegT :=
  Iff.rfl

instance : Finite kerΦ := Set.finite_coe_iff.2 (Set.toFinite {0, pointT, pointNegT})

attribute [local instance] Fintype.ofFinite

open Classical in
/-- A sum over `Φ` is the sum of its three terms. -/
theorem sum_kerΦ {M : Type*} [AddCommMonoid M] (f : (WE⁄ℚ).toAffine.Point → M) :
    ∑ Q : kerΦ, f Q = f 0 + f pointT + f pointNegT := by
  rw [← Finset.sum_subtype ({0, pointT, pointNegT} : Finset _) (fun x => by
    simp [mem_kerΦ])]
  rw [Finset.sum_insert (by simp [pointT_ne_zero.symm, pointNegT_ne_zero.symm]),
    Finset.sum_insert (by simpa using pointT_ne_pointNegT), Finset.sum_singleton, add_assoc]

/-! ### Vélu's coordinates -/

theorem genericX_ne_zero : genericX WE ≠ 0 := by
  simpa using genericX_ne_algebraMap WE 0

/-- The generic point satisfies `y² + y = x³`. -/
theorem genericY_sq_add : genericY WE ^ 2 + genericY WE = genericX WE ^ 3 := by
  have h := equation_genericX_genericY WE
  rw [Affine.equation_iff] at h
  simpa using h

theorem translation_pointT_genericX :
    translation WE pointT (genericX WE) = (genericY WE / genericX WE) ^ 2 - genericX WE := by
  rw [pointT, translation_apply_genericX_some, Affine.slope_of_X_ne
    (genericX_ne_algebraMap WE 0)]
  simp [Affine.addX]

theorem translation_pointNegT_genericX :
    translation WE pointNegT (genericX WE) =
      ((genericY WE + 1) / genericX WE) ^ 2 - genericX WE := by
  rw [pointNegT, translation_apply_genericX_some, Affine.slope_of_X_ne
    (genericX_ne_algebraMap WE 0)]
  simp [Affine.addX]

theorem translation_pointT_genericY :
    translation WE pointT (genericY WE) =
      -(genericY WE / genericX WE * ((genericY WE / genericX WE) ^ 2 - genericX WE - genericX WE)
        + genericY WE) - 1 := by
  rw [pointT, translation_apply_genericY_some, Affine.slope_of_X_ne
    (genericX_ne_algebraMap WE 0)]
  simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]

theorem translation_pointNegT_genericY :
    translation WE pointNegT (genericY WE) =
      -((genericY WE + 1) / genericX WE *
          (((genericY WE + 1) / genericX WE) ^ 2 - genericX WE - genericX WE) + genericY WE) - 1 := by
  rw [pointNegT, translation_apply_genericY_some, Affine.slope_of_X_ne
    (genericX_ne_algebraMap WE 0)]
  simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]

/-- **Vélu's `x`-coordinate** for `Φ = {O, T, -T}`: `X = x + 1 / x²`. -/
theorem veluX_curve27 : veluX WE kerΦ = genericX WE + (genericX WE ^ 2)⁻¹ := by
  rw [Affine.veluX_def, map_sum, ← Finset.sum_sub_distrib,
    sum_kerΦ (fun Q => translation WE Q (genericX WE) -
    algebraMap ℚ WE.FunctionField (Point.xCoord Q))]
  rw [translation_pointT_genericX, translation_pointNegT_genericX]
  have hx := genericX_ne_zero
  have hE := genericY_sq_add
  simp only [translation_zero, AlgEquiv.one_apply, pointT, pointNegT]
  simp only [Point.xCoord_zero, Point.xCoord_some, map_zero, sub_zero]
  field_simp
  linear_combination (2 : WE.FunctionField) * hE

/-- **Vélu's `y`-coordinate** for `Φ = {O, T, -T}`: `Y = y - (2y + 1) / x³`. -/
theorem veluY_curve27 :
    veluY WE kerΦ = genericY WE - (2 * genericY WE + 1) / genericX WE ^ 3 := by
  rw [Affine.veluY_def, map_sum, ← Finset.sum_sub_distrib,
    sum_kerΦ (fun Q => translation WE Q (genericY WE) -
    algebraMap ℚ WE.FunctionField (Point.yCoord Q))]
  rw [translation_pointT_genericY, translation_pointNegT_genericY]
  have hx := genericX_ne_zero
  have hE := genericY_sq_add
  simp only [translation_zero, AlgEquiv.one_apply, pointT, pointNegT]
  simp only [Point.yCoord_zero, Point.yCoord_some, map_zero, map_neg, map_one, sub_zero]
  field_simp
  linear_combination (-(2 * genericY WE + 1)) * hE

/-- **The quotient curve is `27a1`**: Vélu's coordinates satisfy `Y² + Y = X³ - 7`. -/
theorem veluCurve_curve27 : veluCurve WE kerΦ = E27Q' := by
  refine (eq_veluCurve_of_equation WE kerΦ ?_).symm
  rw [Affine.equation_iff, veluX_curve27, veluY_curve27]
  have hx := genericX_ne_zero
  have hE := genericY_sq_add
  simp
  field_simp
  linear_combination (genericX WE ^ 3 - 2) ^ 2 * hE

/-! ### The invariant differential -/

theorem genericX_pow_three_ne_two : genericX WE ^ 3 ≠ 2 := by
  intro h
  apply transcendental_genericX WE
  refine ⟨Polynomial.X ^ 3 - Polynomial.C 2, fun h0 => ?_, ?_⟩
  · have := congrArg (Polynomial.natDegree) h0
    rw [Polynomial.natDegree_X_pow_sub_C] at this
    simp at this
  · simp [h]

theorem two_mul_genericY_add_one_ne_zero : 2 * genericY WE + 1 ≠ 0 := by
  have h := invariantDifferentialDenom_ne_zero WE
  rw [invariantDifferentialDenom_def] at h
  simpa using h

/-- **Vélu's isogeny preserves the invariant differential**: `φ^*(dX / (2Y + 1)) = dx / (2y + 1)`.
With `X = x + x⁻²` one has `dX = (1 - 2/x³) dx`, and `2Y + 1 = (2y + 1)(1 - 2/x³)`. -/
theorem pullbackDifferential_veluIsogeny_curve27 :
    (veluIsogeny WE kerΦ).pullbackDifferential
        (invariantDifferential (veluCurve WE kerΦ).toAffine) = invariantDifferential WE := by
  have ha₁ : (veluCurve WE kerΦ).a₁ = 0 := by rw [veluCurve_curve27]; simp
  have ha₃ : (veluCurve WE kerΦ).a₃ = 1 := by rw [veluCurve_curve27]; simp
  rw [invariantDifferential_def, invariantDifferential_def, Isogeny.pullbackDifferential_smul,
    Isogeny.pullbackDifferential_D, map_inv₀, invariantDifferentialDenom_def,
    invariantDifferentialDenom_def]
  simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, fieldPullback_veluIsogeny_genericX,
    fieldPullback_veluIsogeny_genericY, veluX_curve27, veluY_curve27]
  rw [ha₁, ha₃]
  have hx := genericX_ne_zero
  have hx3 : genericX WE ^ 3 - 2 ≠ 0 := sub_ne_zero.2 genericX_pow_three_ne_two
  have hy := two_mul_genericY_add_one_ne_zero
  have hWa₁ : (WE.a₁ : ℚ) = 0 := by simp
  have hWa₃ : (WE.a₃ : ℚ) = 1 := by simp
  have key : KaehlerDifferential.D ℚ WE.FunctionField (genericX WE) +
      KaehlerDifferential.D ℚ WE.FunctionField (genericX WE ^ 2)⁻¹ =
      (1 - (genericX WE ^ 2)⁻¹ ^ 2 * (2 * genericX WE)) •
        KaehlerDifferential.D ℚ WE.FunctionField (genericX WE) := by
    rw [Derivation.leibniz_inv, Derivation.leibniz_pow]
    simp only [Nat.add_one_sub_one, pow_one, ← Nat.cast_smul_eq_nsmul WE.FunctionField,
      smul_smul]
    nth_rw 1 [← one_smul WE.FunctionField (KaehlerDifferential.D ℚ WE.FunctionField (genericX WE))]
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [hWa₁, hWa₃, key, smul_smul]
  congr 1
  simp only [map_zero, map_one, zero_mul, add_zero]
  have hA : 2 * (genericY WE - (2 * genericY WE + 1) / genericX WE ^ 3) + 1 =
      (2 * genericY WE + 1) * (genericX WE ^ 3 - 2) / genericX WE ^ 3 := by
    field_simp
    ring
  rw [hA]
  field_simp

/-! ### The isogeny `φ : E → E'` with target the integral model of 27a1 -/

theorem one_smul_veluCurve : (1 : VariableChange ℚ) • (veluCurve WE kerΦ).toAffine = E27Q'.toAffine := by
  rw [one_smul, veluCurve_curve27]

/-- **The 3-isogeny `φ : E → E'`**, `E : y² + y = x³`, `E' : y² + y = x³ - 7`: Vélu's isogeny for
`Φ = {O, T, -T}`, followed by the identity change of variables onto `E'`. -/
noncomputable def phi27 : Isogeny WE E27Q'.toAffine :=
  (Isogeny.variableChangeIsogeny 1 one_smul_veluCurve).comp (veluIsogeny WE kerΦ)

/-- **`φ^*ω' = ω`.** -/
theorem pullbackDifferential_phi27 :
    phi27.pullbackDifferential (invariantDifferential E27Q'.toAffine) = invariantDifferential WE := by
  rw [phi27, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp only [map_smul, pullbackDifferential_veluIsogeny_curve27]
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl, one_smul]

/-- **`φ` has degree 3.** -/
theorem degree_phi27 : phi27.degree = 3 := by
  rw [phi27, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, degree_veluIsogeny,
    one_mul, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones,
    sum_kerΦ (fun _ => 1)]

end TauTrack.ShaThreeDescent.Sha27Three
