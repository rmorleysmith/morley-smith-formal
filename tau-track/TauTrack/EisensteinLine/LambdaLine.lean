module

public import TauTrack.RamanujanTau.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# `E₁₂` on the line `E₄³ − λE₆²`

**`691·E₁₂ = 441·E₄³ + 250·E₆²`** (`E_twelve_eq`). So on the line of weight-12 forms
`E₄³ − λE₆²` (normalised to constant term `1 − λ`), `E₁₂` sits at `λ = −250/441`, and
`Δ = (E₄³ − E₆²)/1728` at `λ = 1` (Mathlib's `discriminant_eq_E₄_cube_sub_E₆_sq`). These are the two
Hecke eigenforms on the line, and they are congruent modulo 691 (`ramanujanTau_congr`).

From this library's `E₄³ = E₁₂ + (720 − 65520/691)·Δ` (`RamanujanTau/Basic.lean`) and Mathlib's
`Δ = (E₄³ − E₆²)/1728`: `(720·691 − 65520)/1728 = 250`.

S55 step 7 (the unpublished plan of S55).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups CongruenceSubgroup

namespace TauTrack.EisensteinLine

open TauTrack

/-- **`691·E₁₂ = 441·E₄³ + 250·E₆²`.** -/
theorem E_twelve_eq (z : ℍ) :
    691 * (E (by norm_num : 3 ≤ 12) : ModularForm 𝒮ℒ 12) z = 441 * E₄ z ^ 3 + 250 * E₆ z ^ 2 := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦ f z) E₄_cube_eq
  have hΔ := discriminant_eq_E₄_cube_sub_E₆_sq z
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  have hp : (ModularForm.mcast (by norm_num) (E₄.pow 3) : ModularForm 𝒮ℒ 12) z = E₄ z ^ 3 := by
    rw [ModularForm.mcast_apply, ModularForm.coe_pow]
    rfl
  have hd : (Δ₁₂ : ModularForm 𝒮ℒ 12) z = discriminant z := rfl
  rw [hp, hd, hΔ] at h
  rw [← h]
  ring

end TauTrack.EisensteinLine
