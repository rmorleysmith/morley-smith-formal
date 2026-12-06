module

public import TauTrack.Cohomology.BinaryPairing
public import TauTrack.Cohomology.IntegralStructure
import Mathlib.Tactic

/-!
# The pairing on parabolic cohomology

The bracket `{P, Q} = ⟨P ∣ T − P ∣ T⁻¹, Q⟩` of `TauTrack.Cohomology.BinaryPairing`, restricted to
period polynomials (`periodPairing`), has `X^w − Y^w` in both radicals, so it descends to an
antisymmetric bilinear form on `W_w ⧸ ⟨X^w − Y^w⟩ = H¹_par` (`parabolicPairing`,
`parabolicPairing_mk`, `parabolicPairing_antisymm`).

Batch S31(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

@[expose] public section
open Matrix MulOpposite MvPolynomial ModularGroup
open scoped MatrixGroups

namespace TauTrack.Cohomology

variable {K : Type*} [Field K] [CharZero K] {w : ℕ}

/-! ## The pairing on period polynomials and on parabolic cohomology -/

variable (K w) in
/-- The bracket restricted to period polynomials. -/
noncomputable def periodPairing : PeriodSpace K w →ₗ[K] PeriodSpace K w →ₗ[K] K :=
  (bracket K w).compl₁₂ (periodIncl K w) (periodIncl K w)

theorem periodPairing_apply (P Q : PeriodSpace K w) :
    periodPairing K w P Q = bracket K w (periodIncl K w P) (periodIncl K w Q) :=
  rfl

theorem periodPairing_antisymm (hw : Even w) (P Q : PeriodSpace K w) :
    periodPairing K w Q P = -periodPairing K w P Q :=
  bracket_antisymm hw _ _

omit [CharZero K] in
theorem periodIncl_mem (P : PeriodSpace K w) : periodIncl K w P ∈ TauCeti.periodPolynomials K w :=
  (periodSpaceEquiv K w P).2

/-- `X^w − Y^w` is in the right radical of the pairing on period polynomials. -/
theorem periodPairing_eisenstein_right (hw : Even w) (P : PeriodSpace K w) :
    periodPairing K w P ((periodSpaceEquiv K w).symm (eisensteinPeriod K w hw)) = 0 :=
  bracket_eisenstein hw (periodIncl_mem P)

/-- `X^w − Y^w` is in the left radical of the pairing on period polynomials. -/
theorem periodPairing_eisenstein_left (hw : Even w) (Q : PeriodSpace K w) :
    periodPairing K w ((periodSpaceEquiv K w).symm (eisensteinPeriod K w hw)) Q = 0 := by
  rw [periodPairing_antisymm hw, periodPairing_eisenstein_right, neg_zero]

/-- **The pairing on parabolic cohomology** `W_w ⧸ ⟨X^w − Y^w⟩`. -/
noncomputable def parabolicPairing (hw : Even w) :
    (PeriodSpace K w ⧸ K ∙ (periodSpaceEquiv K w).symm (eisensteinPeriod K w hw)) →ₗ[K]
      (PeriodSpace K w ⧸ K ∙ (periodSpaceEquiv K w).symm (eisensteinPeriod K w hw)) →ₗ[K] K :=
  ((K ∙ (periodSpaceEquiv K w).symm (eisensteinPeriod K w hw)).liftQ
    ((K ∙ (periodSpaceEquiv K w).symm (eisensteinPeriod K w hw)).liftQ (periodPairing K w) (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact LinearMap.ext fun Q => periodPairing_eisenstein_left hw Q)).flip (by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    refine LinearMap.ext fun x => ?_
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact periodPairing_eisenstein_right hw P)).flip

@[simp]
theorem parabolicPairing_mk (hw : Even w) (P Q : PeriodSpace K w) :
    parabolicPairing hw (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) =
      periodPairing K w P Q :=
  rfl

/-- **The pairing on parabolic cohomology is antisymmetric.** -/
theorem parabolicPairing_antisymm (hw : Even w)
    (x y : PeriodSpace K w ⧸ K ∙ (periodSpaceEquiv K w).symm (eisensteinPeriod K w hw)) :
    parabolicPairing hw y x = -parabolicPairing hw x y := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [parabolicPairing_mk, parabolicPairing_mk, periodPairing_antisymm hw]

end TauTrack.Cohomology
