module

public import TauTrack.Siegel.SiegelPhiTheta
public import TauTrack.Schottky.ProductPrinciple
import Mathlib.Tactic

/-!
# The Schottky form as a cusp form: born in `ker Φ`

The Schottky form `J⁽ⁿ⁾ = Θ_{E₈}^{(n)}² − Θ_{D₁₆⁺}^{(n)} = Θ_{E₈⊕E₈}^{(n)} − Θ_{D₁₆⁺}^{(n)}` (weight 8), as a Siegel modular form
in every degree (`schottky n`), with S44's `schottkyForm` as its values (`schottky_apply`).

* `phi_schottky`: **`ΦJ⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`** in every degree (stage 2, `ΦΘ = Θ`).
* `schottky_one`: **`J⁽¹⁾ = 0`** (TauCeti: `Θ_{E₈}² = E₄² = Θ_{D₁₆⁺}` in degree one).
* `isCusp_schottky_iff`: **`J⁽ⁿ⁺¹⁾` is a cusp form iff `J⁽ⁿ⁾ = 0`** (`ker Φ = cusp forms`, stage 1(c′)).
* `isCusp_schottky_two`: `J⁽²⁾` is a cusp form, unconditionally.
* `isCusp_schottky_four`: **`J⁽⁴⁾` is a cusp form**, under S44's named degree-3 hypothesis
  `SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 3)` (Igusa, Kneser 1967: the two theta series agree in degree 3).

So "up to 3 / at 4" (S44's motif) reads: `J` vanishes in degrees `≤ 3`, and in degree 4 it lies in the kernel of Φ, a
cusp form, which is not zero (`[script]`, S44 and `scripts/numerics/schottky_birth.py`).

S46 stage 3 (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix TauTrack.Siegel TauTrack.Schottky TauCeti.IntegralLattice Module

namespace TauTrack.Schottky

set_option linter.unusedSectionVars false

/-- The real model of the `E₈` root lattice (TauCeti), as in `Schottky/ProductPrinciple.lean`. -/
local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
/-- The real model of `D₁₆⁺` (TauCeti), as in `Schottky/ProductPrinciple.lean`. -/
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The theta series of `D₁₆⁺` in degree `n`**, a Siegel modular form of weight 8. -/
noncomputable def thetaD16 (n : Type*) [Fintype n] [DecidableEq n] : SiegelModularForm n ((8 : ℕ) : ℤ) :=
  thetaModularForm (k := 8)
    (((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).isEven_realModel_iff
      (isPosDef_checkerboardPlusLattice _ _)).mpr (isEven_checkerboardPlusLattice _ _))
    (((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).isUnimodular_realModel_iff
      (isPosDef_checkerboardPlusLattice _ _)).mpr (isUnimodular_checkerboardPlusLattice _ _))
    (by simp [RealModelSpace.finrank_eq, finrank_carrier])

/-- `Θ_{E₈}² = Θ_{E₈⊕E₈}` in degree `n`, weight 8. -/
noncomputable def thetaE8sq (n : Type*) [Fintype n] [DecidableEq n] : SiegelModularForm n ((8 : ℕ) : ℤ) :=
  SiegelModularForm.mcast (by norm_num) ((thetaE8 n).mul (thetaE8 n))

/-- **The Schottky form `J⁽ⁿ⁾ = Θ_{E₈}² − Θ_{D₁₆⁺}` in degree `n`.** -/
noncomputable def schottky (n : Type*) [Fintype n] [DecidableEq n] : SiegelModularForm n ((8 : ℕ) : ℤ) :=
  thetaE8sq n - thetaD16 n

/-- Its values are S44's `schottkyForm`. -/
theorem schottky_apply (Z : SiegelUpperHalfSpace n) : schottky n Z = schottkyForm ΛE₈ ΛD₁₆ Z.1 := by
  rw [schottky, SiegelModularForm.coe_sub, Pi.sub_apply, thetaE8sq, SiegelModularForm.mcast_apply,
    SiegelModularForm.coe_mul, Pi.mul_apply, thetaD16, thetaModularForm_apply, thetaE8, thetaModularForm_apply,
    schottkyForm, sq]

/-- **`ΦJ⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`.** -/
theorem phi_schottky : (schottky (n ⊕ Fin 1)).phi = schottky n := by
  ext Z
  refine SiegelModularForm.phi_eq_of_tendsto _ Z ?_
  have hE := (thetaE8 (n ⊕ Fin 1)).tendsto_phi Z
  have hD := (thetaD16 (n ⊕ Fin 1)).tendsto_phi Z
  rw [thetaE8, phi_thetaModularForm] at hE
  rw [thetaD16, phi_thetaModularForm] at hD
  have hv : schottky n Z = thetaE8 n Z * thetaE8 n Z - thetaD16 n Z := by
    rw [schottky, SiegelModularForm.coe_sub, Pi.sub_apply, thetaE8sq, SiegelModularForm.mcast_apply,
      SiegelModularForm.coe_mul, Pi.mul_apply]
  have h : ∀ t, schottky (n ⊕ Fin 1) (pinch Z t) =
      thetaE8 (n ⊕ Fin 1) (pinch Z t) * thetaE8 (n ⊕ Fin 1) (pinch Z t) - thetaD16 (n ⊕ Fin 1) (pinch Z t) :=
    fun t => by
      rw [schottky, SiegelModularForm.coe_sub, Pi.sub_apply, thetaE8sq, SiegelModularForm.mcast_apply,
        SiegelModularForm.coe_mul, Pi.mul_apply]
  simp_rw [h]
  rw [hv]
  exact (hE.mul hE).sub hD

/-- **`J⁽¹⁾ = 0`.** -/
theorem schottky_one : schottky (Fin 1) = 0 := by
  ext Z
  rw [schottky_apply, SiegelModularForm.coe_zero, Pi.zero_apply]
  exact schottkyVanishes_E8_D16_one Z.1 Z.2

/-- `J⁽ⁿ⁾ = 0` is S44's `SchottkyVanishes` in degree `n`. -/
theorem schottky_eq_zero_iff : schottky n = 0 ↔ SchottkyVanishes ΛE₈ ΛD₁₆ n := by
  constructor
  · intro h Z hZ
    have h1 := schottky_apply (n := n) (⟨Z, hZ⟩ : SiegelUpperHalfSpace n)
    rw [h] at h1
    exact h1.symm
  · intro h
    ext Z
    rw [schottky_apply, SiegelModularForm.coe_zero, Pi.zero_apply]
    exact h Z.1 Z.2

/-- **`J⁽ⁿ⁺¹⁾` is a cusp form iff `J⁽ⁿ⁾ = 0`.** -/
theorem isCusp_schottky_iff : (schottky (n ⊕ Fin 1)).IsCusp ↔ schottky n = 0 := by
  rw [← SiegelModularForm.phi_eq_zero_iff_isCusp', phi_schottky]

/-- **`J⁽²⁾` is a cusp form.** -/
theorem isCusp_schottky_two : (schottky (Fin 1 ⊕ Fin 1)).IsCusp :=
  isCusp_schottky_iff.2 schottky_one

/-- **`J⁽⁴⁾` is a cusp form**, given that the theta series of `E₈ ⊕ E₈` and `D₁₆⁺` agree in degree 3 (Igusa, Kneser). -/
theorem isCusp_schottky_four (h3 : SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 3)) : (schottky (Fin 3 ⊕ Fin 1)).IsCusp :=
  isCusp_schottky_iff.2 (schottky_eq_zero_iff.2 h3)

end TauTrack.Schottky
