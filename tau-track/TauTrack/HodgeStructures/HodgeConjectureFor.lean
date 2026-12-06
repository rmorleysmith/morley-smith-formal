module

public import TauTrack.HodgeStructures.HodgeClasses
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# The Hodge conjecture as a statement about a Hodge structure and a sublattice

The Hodge conjecture for a smooth projective variety `M` says that the **algebraic classes** (classes
of subvarieties, a sublattice `Alg` of `V = H^{2k}(M, ℤ)/torsion`) span the **Hodge classes**
(`hodgeClasses hs k`, S42 9(a)) over `ℚ`. No library we can import has a cycle class map into a TauCeti
Hodge structure (S43 stage 0(a), search of 25 Nov 2026: `cycleClass` occurs in 32 files of TauCeti at pin
`522d48f`, none under `Geometry/Hodge/`, and in no file of its Mathlib; the count was repeated by `grep`
on 28 Nov 2026), so here `Alg` is an input, and the statement is about the pair `(hs, Alg)`.

* `HodgeConjectureFor hs k Alg`: `Alg ⊆ hodgeClasses hs k`, and every Hodge class has a nonzero integer
  multiple in `Alg` (that is, `Alg` spans the Hodge classes over `ℚ`).
* `IntegralHodgeConjectureFor hs k Alg`: `Alg = hodgeClasses hs k` (span over `ℤ`); it implies the
  rational form (`IntegralHodgeConjectureFor.hodgeConjectureFor`).
* `hodgeConjectureFor_iff_finrank`: **for a finite lattice the rational form is an equality of ranks**,
  `rank Alg = rank (hodgeClasses hs k)`: the quotient of the Hodge classes by `Alg` has rank zero exactly
  when it is torsion (Mathlib's rank–nullity for domains, `rank_quotient_add_rank_of_isDomain`).
* `hodgeConjectureFor_of_equiv`: the rank of the Hodge classes is all that matters, so the conjecture
  transfers along any isomorphism of the Hodge classes with those of a model.
* The instances for `X × X` and `Y` are in `TauTrack.FermatVarieties.HodgeConjectureInstances`.

Batch S43 (`docs/batches/S43-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeStructures

open TauTrack.HodgeStructures TauCeti.Hodge Module

variable {V Vℂ : Type*} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}

/-- **The Hodge conjecture for `(hs, Alg)` in degree `2k`**: the algebraic classes `Alg` are Hodge
classes, and they span the Hodge classes over `ℚ` (every Hodge class has a nonzero multiple in `Alg`). -/
def HodgeConjectureFor (hs : HodgeStructure hℂ n) (k : ℤ) (Alg : Submodule ℤ V) : Prop :=
  Alg ≤ hodgeClasses hs k ∧ ∀ x ∈ hodgeClasses hs k, ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Alg

/-- **The integral Hodge conjecture for `(hs, Alg)`**: the algebraic classes are exactly the Hodge
classes. False for many varieties (Atiyah–Hirzebruch, Kollár); true for divisors. -/
def IntegralHodgeConjectureFor (hs : HodgeStructure hℂ n) (k : ℤ) (Alg : Submodule ℤ V) : Prop :=
  Alg = hodgeClasses hs k

theorem IntegralHodgeConjectureFor.hodgeConjectureFor {hs : HodgeStructure hℂ n} {k : ℤ}
    {Alg : Submodule ℤ V} (h : IntegralHodgeConjectureFor hs k Alg) : HodgeConjectureFor hs k Alg :=
  ⟨h.le, fun x hx ↦ ⟨1, one_ne_zero, by rw [one_smul, h]; exact hx⟩⟩

/-- **For a finite lattice, the rational Hodge conjecture is an equality of ranks.** -/
theorem hodgeConjectureFor_iff_finrank [Module.Finite ℤ V] (hs : HodgeStructure hℂ n) (k : ℤ)
    {Alg : Submodule ℤ V} (hle : Alg ≤ hodgeClasses hs k) :
    HodgeConjectureFor hs k Alg ↔ finrank ℤ Alg = finrank ℤ (hodgeClasses hs k) := by
  set H := hodgeClasses hs k
  set A : Submodule ℤ H := Alg.comap H.subtype
  have hA : A ≃ₗ[ℤ] Alg := Submodule.comapSubtypeEquivOfLe hle
  have hrank := rank_quotient_add_rank_of_isDomain A
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at hrank
  norm_cast at hrank
  rw [hA.finrank_eq] at hrank
  constructor
  · rintro ⟨-, htors⟩
    have h0 : Module.rank ℤ (H ⧸ A) = 0 := by
      rw [rank_eq_zero_iff]
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective A q
      obtain ⟨m, hm, hmx⟩ := htors x x.2
      refine ⟨m, hm, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hmx
    rw [← Module.finrank_eq_rank] at h0
    norm_cast at h0
    omega
  · intro heq
    refine ⟨hle, fun x hx ↦ ?_⟩
    have h0 : finrank ℤ (H ⧸ A) = 0 := by omega
    have h0' : Module.rank ℤ (H ⧸ A) = 0 := by
      rw [← Module.finrank_eq_rank, h0, Nat.cast_zero]
    obtain ⟨m, hm, hmx⟩ := rank_eq_zero_iff.mp h0' (Submodule.Quotient.mk ⟨x, hx⟩)
    refine ⟨m, hm, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmx
    exact hmx

/-- **The conjecture transfers along an isomorphism of Hodge classes with a model**: only the rank of
the Hodge classes enters. -/
theorem hodgeConjectureFor_of_equiv [Module.Finite ℤ V] {W Wℂ : Type*} [AddCommGroup W]
    [AddCommGroup Wℂ] [Module ℂ Wℂ] {κℂ : W →ₗ[ℤ] Wℂ} {h'ℂ : IsBaseChange ℂ κℂ} {n' : ℤ}
    (hs : HodgeStructure hℂ n) (model : HodgeStructure h'ℂ n') (k k' : ℤ)
    (e : hodgeClasses hs k ≃ₗ[ℤ] hodgeClasses model k') {Alg : Submodule ℤ V}
    (hle : Alg ≤ hodgeClasses hs k) (hrank : finrank ℤ Alg = finrank ℤ (hodgeClasses model k')) :
    HodgeConjectureFor hs k Alg :=
  (hodgeConjectureFor_iff_finrank hs k hle).mpr (hrank.trans e.finrank_eq.symm)

end TauTrack.HodgeStructures
