module

public import TauTrack.EisensteinLine.LambdaLine
public import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula

/-!
# Bulk and boundary on the line `E₄³ − λE₆²`

The weight-12 forms `f_λ = E₄³ − λE₆²` (`lineForm λ`) have `q`-expansion
`(1 − λ) + (720 + 1008λ)q + …`. TauCeti's valence formula (`valence_formula_weighted`,
`LevelOne/ValenceFormula.lean`) says that the zeros of a nonzero form of weight `k` in the
half-plane, each orbit weighted by the reciprocal of its elliptic order, plus its order at the
cusp, add up to `k/12`. On this line `k/12 = 1`:

* `bulk_add_boundary_lineForm`: **(zeros in the bulk) + (order at the cusp) = 1** for every `λ`;
* `orderAtCusp_lineForm_of_ne_one`, `bulk_lineForm_of_ne_one`: for `λ ≠ 1` the order at the cusp
  is `0`, so the whole weight sits in the bulk;
* `orderAtCusp_lineForm_one`, `bulk_lineForm_one`: at `λ = 1`, `f_1 = 1728Δ`, the order at the cusp
  is `1` and nothing is left in the bulk. The zero has left through the cusp.

`s54_bulk_boundary.py` showed this by a numerical contour integral; here it is the valence
formula on the line. `E₁₂` is the point `λ = −250/441` (`smul_lineForm_E_twelve`).

S55 step 8(ii) (`docs/batches/S55-progress.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped MatrixGroups

namespace TauTrack.EisensteinLine

open TauTrack

/-- The line `E₄³ − λE₆²` of level-one forms of weight 12. -/
noncomputable def lineForm (l : ℂ) : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - l • ModularForm.mcast (by decide) (E₆.pow 2)

theorem lineForm_apply (l : ℂ) (z : ℍ) : lineForm l z = E₄ z ^ 3 - l * E₆ z ^ 2 := by
  simp only [lineForm, sub_apply, smul_apply, smul_eq_mul, mcast_apply]
  rw [ModularForm.coe_pow, ModularForm.coe_pow]
  rfl

theorem qExpansion_lineForm (l : ℂ) :
    qExpansion 1 (lineForm l) = qExpansion 1 E₄ ^ 3 - l • qExpansion 1 E₆ ^ 2 := by
  simp only [lineForm, FunLike.coe_sub]
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

theorem coeff_zero_lineForm (l : ℂ) : (qExpansion 1 (lineForm l)).coeff 0 = 1 - l := by
  rw [qExpansion_lineForm, map_sub, PowerSeries.coeff_smul]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, smul_eq_mul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  ring

theorem coeff_one_lineForm (l : ℂ) :
    (qExpansion 1 (lineForm l)).coeff 1 = 720 + 1008 * l := by
  rw [qExpansion_lineForm, map_sub, PowerSeries.coeff_smul, pow_succ, pow_two, pow_two]
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
    E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  ring

theorem lineForm_ne_zero (l : ℂ) : lineForm l ≠ 0 := by
  intro h
  have hq : qExpansion 1 (lineForm l) = 0 :=
    (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL _).mpr h
  have h0 := coeff_zero_lineForm l
  have h1 := coeff_one_lineForm l
  rw [hq, map_zero] at h0 h1
  have : l = 1 := by linear_combination h0
  subst this
  norm_num at h1

theorem coe_lineForm_ne_zero (l : ℂ) : (⇑(lineForm l) : ℍ → ℂ) ≠ 0 := fun h ↦
  lineForm_ne_zero l (DFunLike.coe_injective (by simpa using h))

/-- **Bulk plus boundary is one** on the whole line: the valence formula in weight 12. -/
theorem bulk_add_boundary_lineForm (l : ℂ) :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
        TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit (lineForm l) q)
      + (TauCeti.qExpansionOrderAtCusp 1 (lineForm l) : ℚ) = 1 := by
  have h := TauCeti.ModularForm.valence_formula_weighted (lineForm l) (coe_lineForm_ne_zero l)
  rw [h]
  norm_num

theorem orderAtCusp_lineForm_of_ne_one {l : ℂ} (hl : l ≠ 1) :
    TauCeti.qExpansionOrderAtCusp 1 (lineForm l) = 0 := by
  rw [TauCeti.qExpansionOrderAtCusp_def]
  have : (qExpansion 1 (lineForm l)).order = 0 := by
    have h := (PowerSeries.order_eq_nat (φ := qExpansion 1 (lineForm l)) (n := 0)).mpr
      ⟨by rw [coeff_zero_lineForm]; exact sub_ne_zero.mpr (Ne.symm hl), fun i hi ↦ absurd hi (by omega)⟩
    simpa using h
  simp [this]

theorem orderAtCusp_lineForm_one : TauCeti.qExpansionOrderAtCusp 1 (lineForm 1) = 1 := by
  rw [TauCeti.qExpansionOrderAtCusp_def]
  have : (qExpansion 1 (lineForm 1)).order = (1 : ℕ) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨by rw [coeff_one_lineForm]; norm_num, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    rw [coeff_zero_lineForm]; ring
  simp [this]

/-- For `λ ≠ 1` the whole weight is in the bulk. -/
theorem bulk_lineForm_of_ne_one {l : ℂ} (hl : l ≠ 1) :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
        TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit (lineForm l) q) = 1 := by
  have h := bulk_add_boundary_lineForm l
  rw [orderAtCusp_lineForm_of_ne_one hl] at h
  simpa using h

/-- At `λ = 1` (`1728Δ`) nothing is left in the bulk: the zero is at the cusp. -/
theorem bulk_lineForm_one :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
        TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit (lineForm 1) q) = 0 := by
  have h := bulk_add_boundary_lineForm 1
  rw [orderAtCusp_lineForm_one] at h
  push_cast at h
  linarith

/-- `E₁₂` on the line: `441·f_{−250/441} = 691·E₁₂`. -/
theorem smul_lineForm_E_twelve (z : ℍ) :
    441 * lineForm (-250 / 441) z = 691 * (E (by norm_num : 3 ≤ 12) : ModularForm 𝒮ℒ 12) z := by
  rw [lineForm_apply, E_twelve_eq]
  ring

end TauTrack.EisensteinLine
