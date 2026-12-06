module

public import TauTrack.CauchyDirichlet.CuspModule
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic

/-!
# At level one, cusp forms are a free graded module of rank one, on `Δ`

* `cuspToModular`: the inclusion `S_* → M_*`, additive.
* `cuspToModular_smul`: it is `M_*`-linear, `ι(f • s) = f · ι(s)`.
* `smul_discriminant_eq_zero_iff`: `f • Δ = 0` only for `f = 0`.
* `discriminantModuleEquiv`: `M_* ≃ S_*`, `f ↦ f • Δ`, an isomorphism of `M_*`-modules.

The freeness uses that `M_*` is an integral domain: it is `ℂ[E₄, E₆]` (Mathlib's
`ModularForm.mvPolynomialEquiv` and the `IsDomain` instance of
`Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean`).

Batch S16(c) (`docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open scoped MatrixGroups DirectSum
open UpperHalfPlane ModularForm

namespace TauTrack.CauchyDirichlet

/-- The inclusion of the cusp forms of all weights into the graded ring of modular forms. -/
noncomputable def cuspToModular : (⨁ k, CuspForm 𝒮ℒ k) →+ (⨁ k, ModularForm 𝒮ℒ k) :=
  DirectSum.map fun k => (CuspForm.toModularFormₗ (Γ := 𝒮ℒ) (k := k)).toAddMonoidHom

theorem cuspToModular_of (k : ℤ) (g : CuspForm 𝒮ℒ k) :
    cuspToModular (DirectSum.of (CuspForm 𝒮ℒ) k g) =
      DirectSum.of (ModularForm 𝒮ℒ) k (CuspForm.toModularFormₗ g) := by
  rw [cuspToModular, DirectSum.map_of]
  rfl

/-- The inclusion `S_* → M_*` is `M_*`-linear. -/
theorem cuspToModular_smul (f : ⨁ k, ModularForm 𝒮ℒ k) (s : ⨁ k, CuspForm 𝒮ℒ k) :
    cuspToModular (f • s) = f * cuspToModular s := by
  induction s using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]
  | of j b =>
    induction f using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_smul, map_add, add_mul, hx, hy]
    | of i a =>
      rw [DirectSum.Gmodule.of_smul_of, cuspToModular_of, cuspToModular_of, DirectSum.of_mul_of]
      refine DirectSum.of_eq_of_gradedMonoid_eq (ModularForm.gradedMonoid_eq_of_cast rfl ?_)
      exact DFunLike.ext _ _ fun z => gsmul_apply a b z

theorem cuspToModular_injective : Function.Injective cuspToModular := by
  rw [cuspToModular]
  exact DirectSum.map_injective _ |>.mpr fun k => CuspForm.toModularFormₗ_injective

theorem cuspToModular_discriminant_ne_zero :
    cuspToModular (DirectSum.of (CuspForm 𝒮ℒ) 12 CuspForm.discriminant) ≠ 0 := by
  intro h
  have h0 : DirectSum.of (CuspForm 𝒮ℒ) 12 CuspForm.discriminant = 0 :=
    cuspToModular_injective (h.trans (map_zero _).symm)
  have h1 : CuspForm.discriminant = 0 := DirectSum.of_injective (β := CuspForm 𝒮ℒ) 12
    (h0.trans (map_zero _).symm)
  have h2 := congrArg (fun F : CuspForm 𝒮ℒ 12 => F UpperHalfPlane.I) h1
  exact discriminant_ne_zero UpperHalfPlane.I h2

/-- **No nonzero modular form kills `Δ`.** -/
theorem smul_discriminant_eq_zero_iff (f : ⨁ k, ModularForm 𝒮ℒ k) :
    f • DirectSum.of (CuspForm 𝒮ℒ) 12 CuspForm.discriminant = 0 ↔ f = 0 := by
  constructor
  · intro h
    have h' := congrArg cuspToModular h
    rw [cuspToModular_smul, map_zero] at h'
    exact (mul_eq_zero.mp h').resolve_right cuspToModular_discriminant_ne_zero
  · rintro rfl
    exact zero_smul _ _

/-- **At level one, `S_*` is the free `M_*`-module of rank one on `Δ`.** -/
noncomputable def discriminantModuleEquiv :
    (⨁ k, ModularForm 𝒮ℒ k) ≃ₗ[⨁ k, ModularForm 𝒮ℒ k] (⨁ k, CuspForm 𝒮ℒ k) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton _ _ (DirectSum.of (CuspForm 𝒮ℒ) 12 CuspForm.discriminant))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro f hf
      exact (smul_discriminant_eq_zero_iff f).mp hf,
     by
      intro s
      have hs : s ∈ Submodule.span (⨁ k, ModularForm 𝒮ℒ k)
          {DirectSum.of (CuspForm 𝒮ℒ) 12 CuspForm.discriminant} := by
        rw [span_discriminant_eq_top]; exact Submodule.mem_top
      obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hs
      exact ⟨f, hf⟩⟩

theorem discriminantModuleEquiv_apply (f : ⨁ k, ModularForm 𝒮ℒ k) :
    discriminantModuleEquiv f = f • DirectSum.of (CuspForm 𝒮ℒ) 12 CuspForm.discriminant := rfl

end TauTrack.CauchyDirichlet
