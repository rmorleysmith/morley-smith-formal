module

public import TauTrack.Cohomology.DeltaPeriods
public import TauTrack.Cohomology.LatticePairing
import Mathlib.Tactic

/-!
# The pairing on `H¹_par(SL(2, ℤ), V₁₀)`: the two period polynomials of `Δ`

Over a field `K` of characteristic zero, in degree `w = 10`:

* `tenEven K = X²Y²(X² − Y²)³` and
  `tenOddScaled K = 43545600 · (4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹)`
  are period polynomials (`tenEven_mem`, `tenOddScaled_mem`). They are the even and odd period
  polynomials of `Δ` up to scalars (numerically; not proved here). `tenOddScaled` is defined as an
  integer combination of tenth powers of linear forms, so that the reproducing property of the
  invariant pairing computes brackets with it.
* `bracket_tenEven_tenOddScaled`: `{tenEven, tenOddScaled} = −6 · 43545600`.
* `parabolicPairing_ten_leftSeparating`: **the pairing on `H¹_par(SL(2, ℤ), V₁₀ ⊗ ℂ)` is
  nondegenerate.**
* `latticePairing_delta`: on the lattice, the integral pairing of the two classes is
  `10! · (−6 · 43545600)`.

The first two items are proved in `DeltaPeriods.lean`.

Batch S31(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

@[expose] public section
open Matrix MulOpposite MvPolynomial ModularGroup
open scoped MatrixGroups

namespace TauTrack.Cohomology

/-! ## Nondegeneracy on `H¹_par(SL(2, ℤ), V₁₀ ⊗ ℂ)` -/

/-- The class of `X²Y²(X² − Y²)³` in `H¹_par(SL(2, ℤ), V₁₀ ⊗ ℂ)`. -/
noncomputable def tenEvenClass : PeriodSpace ℂ 10 ⧸ eisensteinLine (w := 10) (by decide) :=
  Submodule.Quotient.mk ((periodSpaceEquiv ℂ 10).symm ⟨tenEven ℂ, tenEven_mem ℂ⟩)

/-- The class of `43545600 · (4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹)`. -/
noncomputable def tenOddClass : PeriodSpace ℂ 10 ⧸ eisensteinLine (w := 10) (by decide) :=
  Submodule.Quotient.mk ((periodSpaceEquiv ℂ 10).symm ⟨tenOddScaled ℂ, tenOddScaled_mem ℂ⟩)

theorem parabolicPairing_deltaClasses :
    parabolicPairing (K := ℂ) (w := 10) (by decide) tenEvenClass tenOddClass = -261273600 := by
  rw [tenEvenClass, tenOddClass, parabolicPairing_mk, periodPairing_apply]
  exact bracket_tenEven_tenOddScaled ℂ

theorem parabolicPairing_self {w : ℕ} (hw : Even w) (x : PeriodSpace ℂ w ⧸ eisensteinLine hw) :
    parabolicPairing (K := ℂ) hw x x = 0 := by
  have h := parabolicPairing_antisymm (K := ℂ) hw x x
  linear_combination (1 / 2 : ℂ) * h

theorem parabolicPairing_deltaClasses' :
    parabolicPairing (K := ℂ) (w := 10) (by decide) tenOddClass tenEvenClass = 261273600 := by
  rw [parabolicPairing_antisymm, parabolicPairing_deltaClasses, neg_neg]

/-- The two classes are linearly independent. -/
theorem linearIndependent_deltaClasses :
    LinearIndependent ℂ ![tenEvenClass, tenOddClass] := by
  have hc := parabolicPairing_deltaClasses
  have hc' := parabolicPairing_deltaClasses'
  have huu := parabolicPairing_self (w := 10) (by decide) tenEvenClass
  have hvv := parabolicPairing_self (w := 10) (by decide) tenOddClass
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg (fun z => parabolicPairing (K := ℂ) (w := 10) (by decide) z tenOddClass) hab
  have h2 := congrArg (fun z => parabolicPairing (K := ℂ) (w := 10) (by decide) z tenEvenClass) hab
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hc, hc',
    huu, hvv, map_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add] at h1 h2
  refine ⟨?_, ?_⟩
  · have : a * (-261273600 : ℂ) = 0 := h1
    simpa using this
  · have : b * (261273600 : ℂ) = 0 := h2
    simpa using this

/-- **The two classes span `H¹_par(SL(2, ℤ), V₁₀ ⊗ ℂ)`.** -/
theorem exists_deltaClasses_coords (x : PeriodSpace ℂ 10 ⧸ eisensteinLine (w := 10) (by decide)) :
    ∃ a b : ℂ, a • tenEvenClass + b • tenOddClass = x := by
  have htop : Submodule.span ℂ (Set.range ![tenEvenClass, tenOddClass]) = ⊤ :=
    linearIndependent_deltaClasses.span_eq_top_of_card_eq_finrank'
      (by rw [finrank_parabolic_ten]; rfl)
  have hmem : x ∈ Submodule.span ℂ (Set.range ![tenEvenClass, tenOddClass]) := by
    rw [htop]
    trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hmem
  exact hmem

/-- **The pairing on `H¹_par(SL(2, ℤ), V₁₀ ⊗ ℂ)` is nondegenerate.** -/
theorem parabolicPairing_ten_leftSeparating
    (x : PeriodSpace ℂ 10 ⧸ eisensteinLine (w := 10) (by decide))
    (hx : ∀ y, parabolicPairing (K := ℂ) (w := 10) (by decide) x y = 0) : x = 0 := by
  have hc := parabolicPairing_deltaClasses
  have hc' := parabolicPairing_deltaClasses'
  have huu := parabolicPairing_self (w := 10) (by decide) tenEvenClass
  have hvv := parabolicPairing_self (w := 10) (by decide) tenOddClass
  obtain ⟨a, b, rfl⟩ := exists_deltaClasses_coords x
  have h1 := hx tenOddClass
  have h2 := hx tenEvenClass
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hc, hc',
    huu, hvv, mul_zero, add_zero, zero_add] at h1 h2
  have ha : a = 0 := by
    have : a * (-261273600 : ℂ) = 0 := h1
    simpa using this
  have hb : b = 0 := by
    have : b * (261273600 : ℂ) = 0 := h2
    simpa using this
  rw [ha, hb, zero_smul, zero_smul, add_zero]

/-! ## On the lattice -/

/-- `X²Y²(X² − Y²)³` with integer coefficients. -/
noncomputable def tenEvenInt : homogeneousSubmodule (Fin 2) ℤ 10 :=
  ⟨X 0 ^ 2 * X 1 ^ 2 * (X 0 ^ 2 - X 1 ^ 2) ^ 3,
    ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X_pow 1 2)).mul
      (((isHomogeneous_X_pow 0 2).sub (isHomogeneous_X_pow 1 2)).pow 3)⟩

/-- `43545600 · (4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹)` with integer coefficients. -/
noncomputable def tenOddInt : homogeneousSubmodule (Fin 2) ℤ 10 :=
  (-18456438 : ℤ) • (TauCeti.linearFormPow ℤ 10 1 1 - TauCeti.linearFormPow ℤ 10 1 (-1)) +
    (7193472 : ℤ) • (TauCeti.linearFormPow ℤ 10 1 2 - TauCeti.linearFormPow ℤ 10 1 (-2)) +
    (-1947753 : ℤ) • (TauCeti.linearFormPow ℤ 10 1 3 - TauCeti.linearFormPow ℤ 10 1 (-3)) +
    (334912 : ℤ) • (TauCeti.linearFormPow ℤ 10 1 4 - TauCeti.linearFormPow ℤ 10 1 (-4)) +
    (-27203 : ℤ) • (TauCeti.linearFormPow ℤ 10 1 5 - TauCeti.linearFormPow ℤ 10 1 (-5))

theorem coeffMap_tenEvenInt : coeffMap 10 tenEvenInt = tenEven ℂ := by
  apply Subtype.ext
  rw [coe_coeffMap]
  simp [tenEvenInt, coe_tenEven]

theorem coeffMap_linearFormPow (x y : ℤ) :
    coeffMap 10 (TauCeti.linearFormPow ℤ 10 x y) = TauCeti.linearFormPow ℂ 10 (x : ℂ) (y : ℂ) := by
  apply Subtype.ext
  rw [coe_coeffMap]
  simp

theorem coeffMap_tenOddInt : coeffMap 10 tenOddInt = tenOddScaled ℂ := by
  simp only [tenOddInt, tenOddScaled, map_add, map_sub, map_zsmul, coeffMap_linearFormPow,
    ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

/-- The class of `X²Y²(X² − Y²)³` in the lattice. -/
noncomputable def tenEvenLattice : PeriodPolyLattice 10 (by decide) :=
  Submodule.Quotient.mk ((periodSpaceEquiv ℤ 10).symm ⟨tenEvenInt,
    coeffMap_mem_periodPolynomials_iff.mp (coeffMap_tenEvenInt ▸ tenEven_mem ℂ)⟩)

/-- The class of `43545600 · (4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹)` in the lattice. -/
noncomputable def tenOddLattice : PeriodPolyLattice 10 (by decide) :=
  Submodule.Quotient.mk ((periodSpaceEquiv ℤ 10).symm ⟨tenOddInt,
    coeffMap_mem_periodPolynomials_iff.mp (coeffMap_tenOddInt ▸ tenOddScaled_mem ℂ)⟩)

theorem latticeMap_tenEvenLattice :
    latticeMap (w := 10) (by decide) tenEvenLattice = tenEvenClass := by
  rw [tenEvenLattice, latticeMap_mk, tenEvenClass]
  congr 1
  apply (periodSpaceEquiv ℂ 10).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_periodSpaceMap]
  exact coeffMap_tenEvenInt

theorem latticeMap_tenOddLattice :
    latticeMap (w := 10) (by decide) tenOddLattice = tenOddClass := by
  rw [tenOddLattice, latticeMap_mk, tenOddClass]
  congr 1
  apply (periodSpaceEquiv ℂ 10).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_periodSpaceMap]
  exact coeffMap_tenOddInt

/-- **The lattice pairing of the two classes**: `10! · (−6 · 43545600)`. In particular the
integral form on the rank-two lattice `H¹_par(SL(2, ℤ), V₁₀)` is not zero. -/
theorem latticePairing_delta :
    latticePairing (w := 10) (by decide) tenEvenLattice tenOddLattice =
      -261273600 * (Nat.factorial 10 : ℤ) := by
  have h := latticePairing_cast (w := 10) (by decide) tenEvenLattice tenOddLattice
  rw [latticeMap_tenEvenLattice, latticeMap_tenOddLattice, parabolicPairing_deltaClasses] at h
  have h' : ((latticePairing (w := 10) (by decide) tenEvenLattice tenOddLattice : ℤ) : ℂ) =
      ((-261273600 * (Nat.factorial 10 : ℤ) : ℤ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

end TauTrack.Cohomology
