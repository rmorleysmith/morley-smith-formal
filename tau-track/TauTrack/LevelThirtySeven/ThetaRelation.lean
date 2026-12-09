module

public import TauTrack.LevelThirtySeven.HeckeTwo

/-!
# `θ_A + θ_B = θ_C + θ_D` at level 37, and the same for every representation number

Step 3(b) counted the shells of the four quaternary lattices of level 37 up to norm 24 and found
`r_A(2m) + r_B(2m) = r_C(2m) + r_D(2m)` for `m ≤ 12` (`shells_add_eq`). The difference
`(θ_A − θ_C)/2 + (θ_B − θ_D)/2` is a cusp form of weight 2 on `Γ₀(37)` (step 3(c)), and a cusp form
there whose first seven coefficients vanish is zero (the Sturm bound, step 3(d)). So the relation
holds for every `m`.

* `thetaRel37`: the cusp form `(θ_A − θ_C)/2 + (θ_B − θ_D)/2`.
* `thetaRel37_eq_zero`: it is zero.
* `representationNumber_add_eq`: **`r_A(2m) + r_B(2m) = r_C(2m) + r_D(2m)` for every `m`.**
* `thetaForm_add_eq`: **`θ_A + θ_B = θ_C + θ_D`** as functions on the upper half-plane.

S52 queue row 10 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti

namespace TauTrack.LevelThirtySeven

open TauTrack.ManinSymbols

/-- The cusp form `(θ_A − θ_C)/2 + (θ_B − θ_D)/2` of weight 2 on `Γ₀(37)`. -/
noncomputable def thetaRel37 : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2 :=
  gramA.halfDiffCusp gramC + gramB.halfDiffCusp gramD

theorem qExpansion_thetaRel37_coeff (m : ℕ) :
    (qExpansion 1 thetaRel37).coeff m =
      (((gramA.lattice.representationNumber (2 * m) : ℂ) -
          gramC.lattice.representationNumber (2 * m)) +
        ((gramB.lattice.representationNumber (2 * m) : ℂ) -
          gramD.lattice.representationNumber (2 * m))) / 2 := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map 37
  have ha := ModularFormClass.analyticAt_cuspFunction_zero (gramA.halfDiff gramC) one_pos h1
  have hb := ModularFormClass.analyticAt_cuspFunction_zero (gramB.halfDiff gramD) one_pos h1
  have e : (⇑thetaRel37 : ℍ → ℂ) = ⇑(gramA.halfDiff gramC) + ⇑(gramB.halfDiff gramD) := rfl
  rw [e, UpperHalfPlane.qExpansion_add ha hb, map_add, Gram37.qExpansion_halfDiff_coeff,
    Gram37.qExpansion_halfDiff_coeff]
  ring

/-- **The relation is zero as a cusp form**: its first seven coefficients vanish (step 3(b)), and
the Sturm bound at level 37 is 6. -/
theorem thetaRel37_eq_zero : thetaRel37 = 0 := by
  apply cuspForm37_eq_zero_of_coeff
  intro i hi
  have h := shells_add_eq i (by omega)
  have hc : (gramA.lattice.representationNumber (2 * i) : ℂ) +
      gramB.lattice.representationNumber (2 * i) =
      gramC.lattice.representationNumber (2 * i) + gramD.lattice.representationNumber (2 * i) := by
    exact_mod_cast h
  rw [qExpansion_thetaRel37_coeff]
  linear_combination hc / 2

/-- **`r_A(2m) + r_B(2m) = r_C(2m) + r_D(2m)` for every `m`.** -/
theorem representationNumber_add_eq (m : ℕ) :
    gramA.lattice.representationNumber (2 * m) + gramB.lattice.representationNumber (2 * m) =
      gramC.lattice.representationNumber (2 * m) + gramD.lattice.representationNumber (2 * m) := by
  have h := qExpansion_thetaRel37_coeff m
  rw [thetaRel37_eq_zero] at h
  have h0 : (qExpansion 1 (0 : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2)).coeff m = 0 := by
    rw [show (⇑(0 : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 from rfl,
      qExpansion_zero]
    simp
  rw [h0] at h
  have hc : (gramA.lattice.representationNumber (2 * m) : ℂ) +
      gramB.lattice.representationNumber (2 * m) =
      gramC.lattice.representationNumber (2 * m) + gramD.lattice.representationNumber (2 * m) := by
    linear_combination -2 * h
  exact_mod_cast hc

/-- **`θ_A + θ_B = θ_C + θ_D`** on the upper half-plane. -/
theorem thetaForm_add_eq (τ : ℍ) :
    gramA.thetaForm τ + gramB.thetaForm τ = gramC.thetaForm τ + gramD.thetaForm τ := by
  have h : thetaRel37 τ = 0 := by
    rw [thetaRel37_eq_zero]
    rfl
  have e : thetaRel37 τ = (1 / 2 : ℂ) * (gramA.thetaForm τ - gramC.thetaForm τ) +
      (1 / 2 : ℂ) * (gramB.thetaForm τ - gramD.thetaForm τ) := rfl
  rw [e] at h
  linear_combination 2 * h

end TauTrack.LevelThirtySeven
