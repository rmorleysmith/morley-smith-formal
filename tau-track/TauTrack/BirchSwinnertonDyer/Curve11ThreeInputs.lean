module

public import TauTrack.BirchSwinnertonDyer.Curve11
public import TauTrack.BirchSwinnertonDyer.ManinLattice11
public import TauTrack.ParityDescent.Isogeny11
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# BSD for 11a1 from three named inputs

S48's `birchSwinnertonDyer_11a1` takes `BSDInputs11`: modularity, the Manin constant, rank 0, and `Ш` trivial.
S51 restated the Manin input as a statement about the period lattice (`ManinBSDInputs11.maninLattice`), because the
equation `Ω = 5·L(f, 1)` was the leading-coefficient half of the conclusion (S51 finding F2). Rank 0 is now a theorem
(`finrank_point_curve11a2`: the parity descent on 11a3 and the 5-isogeny `X₁(11) → X₀(11)`), so three inputs remain.

* `card_point_curve11a2`: `#E(ℚ) = 5` for 11a1.
* `BSDInputs11Three`: modularity, Manin's statement in lattice form, `Ш` trivial.
* `bsdInputs11Three_iff`: what the three inputs say, with the Manin input written as the one equation
  `Ω = 10πκ` between the real period of the curve and a period of the modular form.
* `BSDInputs11Three.toManinBSDInputs11`, `BSDInputs11Three.toBSDInputs11`: the four inputs of S51 and of S48, with
  the rank filled in and the equation `Ω = 5·L(f, 1)` derived (`realPeriod_eq_five_mul_Lf_one`).
* `birchSwinnertonDyer_11a1_of_three`: **BSD for 11a1, in TauCeti's form, from the three inputs.**

None of the three inputs is proved here. Modularity is a theorem (Wiles; Taylor–Wiles; for this curve classical),
the Manin constant of 11a1 is 1, and `Ш(11a1)` is trivial (Miller, building on Kolyvagin and Mazur): sources in
`docs/batches/S51-inputs.md`, rows 6, 7′, 9. S52 step 1(b) (`docs/batches/S52-progress.md`).

The Manin input is the lattice statement `maninLattice`; the equation `(Ω : ℂ) = 5 * Lf 1` is derived from it.
Given the proved `Lf_one_eq`, the two are equivalent, and the equation is the leading-coefficient clause of the
conclusion (finding F2 of `docs/batches/S51-inputs.md`). The history of this choice is in `docs/batches/S52-progress.md`.
-/

@[expose] public section

open TauCeti TauCeti.WorkedExamples

namespace TauTrack.BirchSwinnertonDyer

open TauTrack.ParityDescent

open TauTrack.BirchSwinnertonDyer TauTrack.Descent TauTrack.Manin
open scoped Real

/-- **`E(ℚ)` of 11a1 has exactly five elements**: rank 0 makes every point torsion, and S48's
`card_torsion_curve11a2` counts the torsion. -/
theorem card_point_curve11a2 : Nat.card (curve11a2.baseChange ℚ).toAffine.Point = 5 := by
  have hfg : AddGroup.FG (curve11a2.baseChange ℚ).toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := (curve11a2.baseChange ℚ).toAffine)
  have : Module.Finite ℤ (curve11a2.baseChange ℚ).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ (curve11a2.baseChange ℚ).toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_curve11a2
  have htop : AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point = ⊤ := by
    rw [eq_top_iff]
    intro P _
    exact (isAddTorsion_iff_isTorsion_int.mpr htors) P
  rw [← card_torsion_curve11a2, htop, AddSubgroup.card_top]

/-- **The three inputs** that remain for BSD at 11a1 once the rank is proved. -/
structure BSDInputs11Three : Prop where
  /-- **Modularity**: the Dirichlet coefficients of `L(E, s)` are the coefficients of `f = η(z)²η(11z)²`. -/
  modularity : ∀ n : ℕ, E11Q.LFunction n = newform11 n
  /-- **Manin**: the real period of the minimal model is the real period of the lattice `2πi·Λ_f` of the
  differential `2πi·f(z)dz` on `X₀(11)`. No `L`-value, torsion order or Tamagawa number appears. -/
  maninLattice : IsRealPeriod omegaLattice11 E11Q.minimalRealPeriod
  /-- **The Shafarevich–Tate group is trivial.** -/
  sha : Nat.card E11Q.sha = 1

/-- **What the three inputs say.** The Manin input is the one equation `Ω = 10πκ`, where
`κ = Im ∫₀^{i∞} f(z)dz` (`isRealPeriod_omegaLattice11_iff`). -/
theorem bsdInputs11Three_iff : BSDInputs11Three ↔
    (∀ n : ℕ, E11Q.LFunction n = newform11 n) ∧ E11Q.minimalRealPeriod = 10 * π * κ ∧
      Nat.card E11Q.sha = 1 :=
  ⟨fun h ↦ ⟨h.modularity, isRealPeriod_omegaLattice11_iff.mp h.maninLattice, h.sha⟩,
    fun h ↦ ⟨h.1, isRealPeriod_omegaLattice11_iff.mpr h.2.1, h.2.2⟩⟩

/-- The four inputs of S51 (Manin's in lattice form), with the rank supplied by
`finrank_point_curve11a2`. -/
theorem BSDInputs11Three.toManinBSDInputs11 (h : BSDInputs11Three) : ManinBSDInputs11 where
  modularity := h.modularity
  maninLattice := h.maninLattice
  rank := finrank_point_curve11a2
  sha := h.sha

/-- The four inputs of S48: the rank is a theorem and the equation `Ω = 5·L(f, 1)` is derived from the
lattice statement. -/
theorem BSDInputs11Three.toBSDInputs11 (h : BSDInputs11Three) : BSDInputs11 :=
  h.toManinBSDInputs11.toBSDInputs11

/-- **The equation that used to be the input**, now a consequence: `Ω = 5·L(f, 1)`. -/
theorem BSDInputs11Three.realPeriod_eq (h : BSDInputs11Three) :
    (E11Q.minimalRealPeriod : ℂ) = 5 * Lf 1 :=
  realPeriod_eq_five_mul_Lf_one h.maninLattice

/-- **The Birch and Swinnerton-Dyer conjecture for 11a1, from three inputs**, in TauCeti's form. -/
theorem birchSwinnertonDyer_11a1_of_three (h : BSDInputs11Three) : E11Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_11a1_of_lattice h.toManinBSDInputs11

end TauTrack.BirchSwinnertonDyer
