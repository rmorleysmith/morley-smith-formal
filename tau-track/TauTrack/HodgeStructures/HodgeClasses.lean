module

public import TauCeti.Geometry.Hodge.Decomposition
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic

/-!
# Hodge classes of a Hodge structure on a lattice

For a pure Hodge structure `hs` of weight `n` on the complexification `Vℂ` of an abelian group `V`
(TauCeti's `HodgeStructure hℂ n`, with Hodge components `hs.piece p = H^{p, n−p}`), the **Hodge classes
of type `(k, n − k)`** are the lattice vectors whose image in `Vℂ` lies in `H^{k, n−k}`:

`hodgeClasses hs k = {x ∈ V : ιℂ x ∈ H^{k, n−k}}`.

The definition is modelled on `HodgeStructure.Pure.hodgeClasses` of `Paul-Lez/HodgeConjecture`
(Apache-2.0; Copyright 2026 The Formal Conjectures Authors), which uses a rational structure; here it
is stated on TauCeti's integral `HodgeStructure` and no code is copied.

* `mem_hodgeClasses_iff_F`: **for `n = 2k`, `x` is a Hodge class iff `ιℂ x ∈ F^k`** (a lattice vector is
  fixed by conjugation, so it lies in `F^k ∩ conj F^k` as soon as it lies in `F^k`).
* `iota_eq_zero_of_mem_hodgeClasses`, `hodgeClasses_eq_bot`: **off the middle (`n ≠ 2k`) there are no
  non-zero Hodge classes**: conjugation would put the vector in `H^{k,n−k}` and `H^{n−k,k}`, which meet
  only in `0`.
* `hodgeClasses_eq_bot_of_odd`: **a Hodge structure of odd weight has no Hodge classes.**
* `iota_injective_of_flat`: a flat lattice embeds in its complexification.
* `mem_hodgeClasses_of_smul`: **the Hodge classes are saturated**: if `m • x` is a Hodge class with
  `m ≠ 0`, so is `x`. So `hodgeClasses` is a primitive subgroup of `V` (used for `NS(X)` in stage 7 and
  for the plane lattice of the fourfold in stage 8(e)).

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeStructures

open TauCeti.Hodge
open scoped TensorProduct

variable {V : Type*} {Vℂ : Type*} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}

/-- **The Hodge classes of type `(k, n − k)`**: lattice vectors whose image lies in `H^{k, n−k}`. -/
noncomputable def hodgeClasses (hs : HodgeStructure hℂ n) (k : ℤ) : Submodule ℤ V :=
  Submodule.comap ιℂ ((hs.piece k).restrictScalars ℤ)

theorem mem_hodgeClasses (hs : HodgeStructure hℂ n) (k : ℤ) (x : V) :
    x ∈ hodgeClasses hs k ↔ ιℂ x ∈ hs.piece k :=
  Iff.rfl

/-- A lattice vector is fixed by the lattice conjugation. -/
theorem latticeConjugation_ι (x : V) : (latticeConjugation hℂ).toEquiv (ιℂ x) = ιℂ x := by
  rw [latticeConjugation_toEquiv_apply, latticeConj_ι]

/-- **For `n = 2k`, a lattice vector is a Hodge class iff it lies in `F^k`.** -/
theorem mem_hodgeClasses_iff_F (hs : HodgeStructure hℂ n) {k : ℤ} (hn : n = 2 * k) (x : V) :
    x ∈ hodgeClasses hs k ↔ ιℂ x ∈ hs.F k := by
  rw [mem_hodgeClasses, hs.mem_piece_iff_of_conj_eq k (latticeConjugation_ι x)]
  have hk : n - k = k := by omega
  rw [hk, and_self]

/-- **Off the middle the image of a Hodge class is `0`**: it would lie in `H^{k,n−k}` and, by
conjugation, in `H^{n−k,k}`. -/
theorem iota_eq_zero_of_mem_hodgeClasses (hs : HodgeStructure hℂ n) {k : ℤ} (hn : n ≠ 2 * k)
    {x : V} (hx : x ∈ hodgeClasses hs k) : ιℂ x = 0 := by
  have h1 : ιℂ x ∈ hs.piece k := hx
  have h2 : ιℂ x ∈ hs.piece (n - k) := by
    have h := hs.conj_mem_piece h1
    rwa [latticeConjugation_ι] at h
  have hne : k ≠ n - k := by omega
  exact (Submodule.disjoint_def.mp (hs.piece_iSupIndep.pairwiseDisjoint hne)) _ h1 h2

/-- A flat (for instance free) lattice embeds in its complexification. -/
theorem iota_injective_of_flat [Module.Flat ℤ V] (hℂ : IsBaseChange ℂ ιℂ) :
    Function.Injective ιℂ := by
  intro x y hxy
  have h : hℂ.equiv ((1 : ℂ) ⊗ₜ[ℤ] x) = hℂ.equiv ((1 : ℂ) ⊗ₜ[ℤ] y) := by
    rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, one_smul, one_smul, hxy]
  exact Module.Flat.tensorProduct_mk_injective ℤ V ℂ (by simpa using hℂ.equiv.injective h)

/-- **No non-zero Hodge classes off the middle** (for a lattice that embeds in its
complexification). -/
theorem hodgeClasses_eq_bot (hs : HodgeStructure hℂ n) (hinj : Function.Injective ιℂ) {k : ℤ}
    (hn : n ≠ 2 * k) : hodgeClasses hs k = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact hinj (by rw [iota_eq_zero_of_mem_hodgeClasses hs hn hx, map_zero])

/-- **Odd weight: no Hodge classes at all.** -/
theorem hodgeClasses_eq_bot_of_odd (hs : HodgeStructure hℂ n) (hinj : Function.Injective ιℂ)
    (hn : Odd n) (k : ℤ) : hodgeClasses hs k = ⊥ :=
  hodgeClasses_eq_bot hs hinj fun h ↦ by
    obtain ⟨m, hm⟩ := hn
    omega

/-- **The Hodge classes are saturated**: if `m • x` is a Hodge class and `m ≠ 0`, so is `x`. -/
theorem mem_hodgeClasses_of_smul (hs : HodgeStructure hℂ n) {k : ℤ} {m : ℤ} (hm : m ≠ 0) {x : V}
    (h : m • x ∈ hodgeClasses hs k) : x ∈ hodgeClasses hs k := by
  rw [mem_hodgeClasses] at h ⊢
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at h
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have h2 := (hs.piece k).smul_mem (m : ℂ)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hm', one_smul] at h2

end TauTrack.HodgeStructures
