module

public import TauTrack.LevelThirtySeven.Shells
public import TauTrack.ManinSymbols.HeckeRelation
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp

/-!
# `form37a` is a cusp form

`Γ₀(37)` has two cusps, `∞` and `0`. Half the difference of two theta series of the genus vanishes
at both.

* `Gram37.tendsto_thetaForm`: a theta series tends to 1 at `i∞` (only the zero vector survives).
* `Gram37.thetaForm_S_smul`: **inversion.** `θ_L(−1/τ) = −(1/37)·τ²·θ_{L^∨}(τ)`: the theta series
  of the dual lattice, divided by the covolume `√(37²) = 37` (TauCeti's
  `ZLattice.thetaSeries_S_smul`, Poisson summation).
* `Gram37.isZeroAtImInfty_halfDiff`, `Gram37.isZeroAtImInfty_halfDiff_slash_S`: the half-difference
  vanishes at `i∞`, and so does its transform under `S`: the two constant terms are `1` and `1`
  at `∞`, and `−1/37` and `−1/37` at `0`.
* `exists_row`, `rowMat_eq`: every `γ ∈ SL₂(ℤ)` outside `Γ₀(37)` is `δ·S·U` with `δ ∈ Γ₀(37)` and
  `U` a translation.
* `Gram37.halfDiffCusp`: the half-difference as a `CuspForm` on `Γ₀(37)`.
* `cusp37a`, `cusp37b`: **`form37a` and `form37b` are cusp forms**, with the coefficients of step
  3(b) (`qExpansion_cusp37a_coeff_eq`).

S52 step 3(c) (`docs/batches/S52-progress.md`, CS-L37).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open Filter Topology
open scoped MatrixGroups

namespace TauTrack.LevelThirtySeven

open TauTrack.ManinSymbols

open TauCeti.IntegralLattice

/-- The translation `τ ↦ τ + j`. -/
def transMat (j : ℤ) : SL(2, ℤ) := ⟨!![1, j; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- `(0 −1; 1 j) = S·(1 j; 0 1)`. -/
theorem rowMat_eq (j : ℤ) : rowMat j = ModularGroup.S * transMat j := by
  ext i k
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [rowMat, ModularGroup.S, transMat]

/-- A bottom row `(c, d)` with `37 ∤ c` is proportional to `(1, j)` modulo 37. -/
theorem exists_row (γ : SL(2, ℤ)) (h : ¬ (37 : ℤ) ∣ γ 1 0) :
    ∃ j : ℤ, γ * (rowMat j)⁻¹ ∈ Gamma0 37 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hu : ((γ 1 0 : ℤ) : ZMod 37) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  refine ⟨((((γ 1 1 : ℤ) : ZMod 37) / ((γ 1 0 : ℤ) : ZMod 37)).val : ℤ), ?_⟩
  rw [Gamma0_mem]
  have h10 : ∀ j : ℤ, (γ * (rowMat j)⁻¹) 1 0 = γ 1 0 * j - γ 1 1 := by
    intro j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    simp [rowMat]
    ring
  rw [h10]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hu, sub_self]

namespace Gram37

open TauTrack.ManinSymbols

variable (c : Gram37)

/-- The theta series of the dual lattice. -/
noncomputable def dualTheta : ℍ → ℂ :=
  ZLattice.thetaSeries (ZLattice.dual (c.lattice.realModel c.isPosDef_lattice))

/-- A theta series tends to 1 at `i∞`. -/
theorem tendsto_thetaForm : Tendsto c.thetaForm atImInfty (𝓝 1) := by
  rw [coe_thetaForm]
  exact ZLattice.tendsto_thetaSeries_atImInfty _

theorem tendsto_dualTheta : Tendsto c.dualTheta atImInfty (𝓝 1) :=
  ZLattice.tendsto_thetaSeries_atImInfty _

/-- **Inversion**: `θ_L(−1/τ) = −(1/37)·τ²·θ_{L^∨}(τ)`. -/
theorem thetaForm_S_smul (τ : ℍ) :
    c.thetaForm (ModularGroup.S • τ) = -(37 : ℂ)⁻¹ * (τ : ℂ) ^ 2 * c.dualTheta τ := by
  borelize (c.lattice.RealModelSpace c.isPosDef_lattice)
  have hcov : ZLattice.covolume (c.lattice.realModel c.isPosDef_lattice) = 37 := by
    rw [(c.lattice.isIntegral_realModel c.isPosDef_lattice).covolume_eq_sqrt_card_discriminantGroup,
      natCard_discriminantGroup_realModel, c.lattice.natCard_discriminantGroup, discriminant_def,
      determinant_lattice]
    rw [show ((Int.natAbs 1369 : ℕ) : ℝ) = 37 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := ZLattice.thetaSeries_S_smul (c.lattice.realModel c.isPosDef_lattice) (k := 2)
    (by simp [finrank_carrier]) τ
  rw [congrFun c.coe_thetaForm _, h, hcov, dualTheta]
  have hI : ((-Complex.I) ^ 2 : ℂ) = -1 := by simp
  rw [hI]
  push_cast
  ring

/-- The half-difference vanishes at `i∞`. -/
theorem isZeroAtImInfty_halfDiff (d : Gram37) : IsZeroAtImInfty (c.halfDiff d) := by
  have h := (c.tendsto_thetaForm.sub d.tendsto_thetaForm).const_mul (1 / 2 : ℂ)
  have h0 : (1 / 2 : ℂ) * (1 - 1) = 0 := by norm_num
  rw [h0] at h
  exact h.congr fun τ ↦ rfl

/-- The transform of the half-difference under `S` vanishes at `i∞`: the half-difference vanishes
at the cusp 0. -/
theorem isZeroAtImInfty_halfDiff_slash_S (d : Gram37) :
    IsZeroAtImInfty ((c.halfDiff d : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.S) := by
  have h := (c.tendsto_dualTheta.sub d.tendsto_dualTheta).const_mul (-(37 : ℂ)⁻¹ / 2)
  have h0 : (-(37 : ℂ)⁻¹ / 2) * (1 - 1) = 0 := by norm_num
  rw [h0] at h
  refine h.congr fun τ ↦ ?_
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
  have e : (c.halfDiff d) (ModularGroup.S • τ) =
      (1 / 2 : ℂ) * (c.thetaForm (ModularGroup.S • τ) - d.thetaForm (ModularGroup.S • τ)) := rfl
  rw [e, thetaForm_S_smul, thetaForm_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The half-difference vanishes at every cusp: for every `γ ∈ SL₂(ℤ)`, its transform under `γ`
vanishes at `i∞`. -/
theorem isZeroAtImInfty_halfDiff_slash (d : Gram37) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((c.halfDiff d : ℍ → ℂ) ∣[(2 : ℤ)] γ) := by
  have hinv : ∀ δ ∈ Gamma0 37, (c.halfDiff d : ℍ → ℂ) ∣[(2 : ℤ)] δ = c.halfDiff d := by
    intro δ hδ
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact (c.halfDiff d).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hδ)
  by_cases h37 : (37 : ℤ) ∣ γ 1 0
  · have hγ : γ ∈ Gamma0 37 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h37
    rw [hinv γ hγ]
    exact c.isZeroAtImInfty_halfDiff d
  · obtain ⟨j, hj⟩ := exists_row γ h37
    have hγ : γ = (γ * (rowMat j)⁻¹) * ModularGroup.S * transMat j := by
      rw [mul_assoc, ← rowMat_eq, inv_mul_cancel_right]
    rw [hγ, SlashAction.slash_mul, SlashAction.slash_mul, hinv _ hj, ModularForm.SL_slash]
    refine IsZeroAtImInfty.slash 2 ?_ (c.isZeroAtImInfty_halfDiff_slash_S d)
    change (Int.castRingHom ℝ) ((transMat j) 1 0) = 0
    simp [transMat]

/-- **The half-difference of two theta series of the genus is a cusp form.** -/
noncomputable def halfDiffCusp (d : Gram37) : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2 where
  toSlashInvariantForm := (c.halfDiff d).toSlashInvariantForm
  holo' := (c.halfDiff d).holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ c.isZeroAtImInfty_halfDiff_slash d γ

theorem coe_halfDiffCusp (d : Gram37) : ⇑(c.halfDiffCusp d) = ⇑(c.halfDiff d) := rfl

end Gram37

/-- **`form37a = (θ_C − θ_D)/2` as a cusp form of weight 2 on `Γ₀(37)`.** -/
noncomputable def cusp37a : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2 := gramC.halfDiffCusp gramD

/-- **`form37b = (θ_A − θ_B)/2` as a cusp form of weight 2 on `Γ₀(37)`.** -/
noncomputable def cusp37b : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2 := gramA.halfDiffCusp gramB

theorem coe_cusp37a : ⇑cusp37a = ⇑form37a := rfl

theorem coe_cusp37b : ⇑cusp37b = ⇑form37b := rfl

/-- The `q`-expansion of the cusp form `cusp37a` begins
`q − 2q² − 3q³ + 2q⁴ − 2q⁵ + 6q⁶ − q⁷ + 6q⁹ + 4q¹⁰ − 5q¹¹ − 6q¹²`. -/
theorem qExpansion_cusp37a_coeff_eq (m : ℕ) (hm : m < 13) :
    (qExpansion 1 cusp37a).coeff m = (coeffs37a.getD m 0 : ℤ) := by
  rw [coe_cusp37a]
  exact qExpansion_form37a_coeff_eq m hm

theorem qExpansion_cusp37b_coeff_eq (m : ℕ) (hm : m < 13) :
    (qExpansion 1 cusp37b).coeff m = (coeffs37b.getD m 0 : ℤ) := by
  rw [coe_cusp37b]
  exact qExpansion_form37b_coeff_eq m hm

end TauTrack.LevelThirtySeven
