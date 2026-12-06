module

public import TauTrack.FermatVarieties.KunnethCount
public import TauTrack.CyclesOnTori.AbelJacobiClass
import Mathlib.Tactic

/-!
# Witnesses for named inputs (S51 stage 15)

`docs/batches/S51-inputs.md` asks of every named input that it can hold and that it is not vacuous. This file supplies the
witnesses that were missing.

* Row 1, S42's `hKunneth : hodgeClasses H 2 ≃ₗ[ℤ] hodgeClasses kunnethModel 2`: it holds for the model itself
  (`kunnethInput_model`), and it fails for a Hodge structure with no Hodge classes (`not_kunnethInput_off`). So
  `finrank_hodgeClasses_of_equiv_kunnethModel` says something only through the identification of `H` with the model.
* Row 5, S48's `PoincareFormula g Jac Alg`: it holds with `Alg = ⊤` (`poincareFormula_top`), and it fails with
  `Alg = ⊥` on a non-empty locus (`not_poincareFormula_bot`), because `γ⁰/0! = 1 ≠ 0`.
-/

@[expose] public section

namespace TauTrack.CyclesOnTori

open TauCeti.Hodge TauTrack.HodgeStructures TauTrack.FermatVarieties TauTrack.CyclesOnTori TauTrack.Siegel

/-! ### Row 1: the Künneth identification -/

/-- `hKunneth` can hold: the model is identified with itself. -/
theorem kunnethInput_model : Nonempty (hodgeClasses kunnethModel 2 ≃ₗ[ℤ] hodgeClasses kunnethModel 2) :=
  ⟨LinearEquiv.refl ℤ _⟩

/-- `hKunneth` can fail: `offHodgeStructure (Fin 40) 2` has no non-zero Hodge class, the model has 404. -/
theorem not_kunnethInput_off :
    IsEmpty (hodgeClasses (offHodgeStructure (Fin 40) 2) 2 ≃ₗ[ℤ] hodgeClasses kunnethModel 2) := by
  refine ⟨fun e => ?_⟩
  haveI := subsingleton_hodgeClasses_off (l := Fin 40) 2
  have h := e.finrank_eq
  rw [finrank_hodgeClasses_kunnethModel, Module.finrank_zero_of_subsingleton] at h
  exact absurd h (by norm_num)

/-! ### Row 5: Poincaré's formula on the Jacobian locus -/

variable {g : ℕ}

/-- `PoincareFormula` can hold: with every class algebraic. -/
theorem poincareFormula_top (Jac : Set (SiegelUpperHalfSpace (Fin g))) :
    PoincareFormula g Jac (fun _ => ⊤) :=
  fun _ _ _ => AddSubgroup.mem_top _

/-- `PoincareFormula` is not vacuous: with no class algebraic it fails on any non-empty locus, at `d = 0`
(`γ⁰/0! = 1`). -/
theorem not_poincareFormula_bot {Jac : Set (SiegelUpperHalfSpace (Fin g))} (hJ : Jac.Nonempty) :
    ¬ PoincareFormula g Jac (fun _ => ⊥) := by
  intro h
  obtain ⟨Z, hZ⟩ := hJ
  have h0 := h Z hZ 0
  rw [AddSubgroup.mem_bot] at h0
  have h1 : esymmClass g 0 = 1 := by
    simp [esymmClass, esymmF_zero]
  rw [h1] at h0
  exact one_ne_zero h0

end TauTrack.CyclesOnTori
