module

public import TauTrack.ExteriorBridge.HodgeExteriorPower
public import TauCeti.LinearAlgebra.ExteriorPower.AlmostComplexType
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The classes killed by `J` are the rational classes of type `(p, p)`

TauCeti defines the type `(p, q)` of a complexified `k`-vector for an endomorphism `J` of a real
vector space (`exteriorPower.typeSubmodule`: the eigenspace of the derivation of `J`, extended to
`ℂ ⊗ ⋀ᵏ V`, for the eigenvalue `(p − q)i`). S51 and S52 work over `ℚ`, with "killed by the
derivation of `J`" as the definition of a Hodge class of `E_iⁿ`. This file proves that the two
agree.

* `equivBaseChange_symm_lieMap`: **`exteriorPower.lieMap` commutes with extension of scalars**,
  under TauCeti's `equivBaseChange : ⋀[A]^n (A ⊗ M) ≃ A ⊗ ⋀[R]^n M` (any commutative rings).
* `complexClass k x`: the class `1 ⊗ x_ℝ` of a rational `k`-vector `x` in
  `ℂ ⊗[ℝ] ⋀[ℝ]^k (ℝ ⊗[ℚ] M)`.
* `complexClass_mem_typeSubmodule_iff`: **a rational class of degree `2p` has type `(p, p)` for
  `J ⊗ ℝ` exactly when `lieMap (2p) J` kills it.**
* `rationalHodge J p`: the rational classes of type `(p, p)`; `rationalHodge_eq_ker`.
* `complexJ_mul_self`: `J² = −1` for the operator `J` of `E_iⁿ`.
* `finrank_rationalHodge_Ei_four_one`, `finrank_rationalHodge_Ei_four_two`,
  `rationalHodge_Ei_four_two_eq_span`: **on `E_i⁴`, the rational classes of type `(1, 1)` and
  `(2, 2)` have dimensions 16 and 36, and those of type `(2, 2)` are spanned by products of two of
  type `(1, 1)`.**

TauCeti (pin `522d48f`) has no Hodge structure on an exterior power as a `HodgeStructureOn`, and no
predicate for a Hodge class; `typeSubmodule` is what it has, and the statements here are about it.
(Searched on 27 Nov 2026: `LinearAlgebra/ExteriorPower/AlmostComplexType.lean`,
`LinearAlgebra/ExteriorPower/BaseChange.lean` and `Geometry/Hodge/`; by `grep` on 28 Nov 2026, no file of
`Geometry/Hodge/` mentions `exteriorPower`, no file of `LinearAlgebra/ExteriorPower/` mentions
`HodgeStructure`, and no file of TauCeti contains `hodgeClass` or `IsHodgeClass`.)
S52 queue row 8(d) (`docs/batches/S52-progress.md`, sheet CS-Bridge).
-/

@[expose] public section

open scoped TensorProduct
open TauTrack.HodgeOnPowers.CodimTwo Module

namespace TauTrack.ExteriorBridge

open TauTrack.HodgeOnPowers

/-! ### The infinitesimal action commutes with extension of scalars -/

section BaseChange

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- **`lieMap` commutes with extension of scalars**: under TauCeti's comparison
`⋀[A]^n (A ⊗ M) ≃ A ⊗ ⋀[R]^n M`, the action of `f ⊗ A` is the extension of the action of `f`. -/
theorem equivBaseChange_symm_lieMap (n : ℕ) (f : Module.End R M) (y : A ⊗[R] ⋀[R]^n M) :
    exteriorPower.lieMap n (f.baseChange A) ((TauCeti.exteriorPower.equivBaseChange A n).symm y) =
      (TauCeti.exteriorPower.equivBaseChange A n).symm
        ((exteriorPower.lieMap n f).baseChange A y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a x =>
    have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := M))) := by
      rw [exteriorPower.ιMulti_span]
      exact Submodule.mem_top
    revert a
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      intro a
      rw [LinearMap.baseChange_tmul, exteriorPower.lieMap_apply_ιMulti, TensorProduct.tmul_sum,
        map_sum, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, map_smul,
        exteriorPower.lieMap_apply_ιMulti, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, LinearMap.baseChange_tmul]
      congr 2
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Function.update_of_ne hij]
    | zero =>
      intro a
      simp
    | add x y _ _ hx hy =>
      intro a
      simp only [TensorProduct.tmul_add, map_add, hx a, hy a]
    | smul r x _ hx =>
      intro a
      rw [← TensorProduct.smul_tmul, hx (r • a)]

end BaseChange

/-! ### Rational classes of type `(p, p)` -/

section HodgeType

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The class of a rational `k`-vector in the complexified exterior power of the real space
`ℝ ⊗ M`: the element `1 ⊗ x_ℝ` of `ℂ ⊗[ℝ] ⋀[ℝ]^k (ℝ ⊗[ℚ] M)`. -/
noncomputable def complexClass (k : ℕ) (x : ⋀[ℚ]^k M) : ℂ ⊗[ℝ] ⋀[ℝ]^k (ℝ ⊗[ℚ] M) :=
  (1 : ℂ) ⊗ₜ[ℝ] (TauCeti.exteriorPower.equivBaseChange ℝ k).symm ((1 : ℝ) ⊗ₜ[ℚ] x)

/-- **A rational class of degree `2p` has type `(p, p)` for `J` exactly when the derivation of `J`
kills it.** The type is TauCeti's `exteriorPower.typeSubmodule`, for the real endomorphism
`J ⊗ ℝ`. -/
theorem complexClass_mem_typeSubmodule_iff (J : Module.End ℚ M) (p : ℕ) (x : ⋀[ℚ]^(p + p) M) :
    complexClass (p + p) x ∈ exteriorPower.typeSubmodule (p + p) (J.baseChange ℝ) p p ↔
      exteriorPower.lieMap (p + p) J x = 0 := by
  rw [exteriorPower.mem_typeSubmodule rfl, sub_self, zero_mul, zero_smul, complexClass,
    LinearMap.baseChange_tmul, equivBaseChange_symm_lieMap, LinearMap.baseChange_tmul,
    Module.FaithfullyFlat.one_tmul_eq_zero_iff, LinearEquiv.map_eq_zero_iff,
    Module.FaithfullyFlat.one_tmul_eq_zero_iff]

/-- **The rational classes of type `(p, p)` for `J`**, a rational subspace of `⋀^{2p} M`. -/
noncomputable def rationalHodge (J : Module.End ℚ M) (p : ℕ) : Submodule ℚ (⋀[ℚ]^(p + p) M) where
  carrier := {x | complexClass (p + p) x ∈
    exteriorPower.typeSubmodule (p + p) (J.baseChange ℝ) p p}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, complexClass_mem_typeSubmodule_iff] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, complexClass_mem_typeSubmodule_iff, map_zero]
  smul_mem' r x hx := by
    rw [Set.mem_ofPred_eq, complexClass_mem_typeSubmodule_iff] at hx ⊢
    rw [map_smul, hx, smul_zero]

theorem mem_rationalHodge {J : Module.End ℚ M} {p : ℕ} {x : ⋀[ℚ]^(p + p) M} :
    x ∈ rationalHodge J p ↔ complexClass (p + p) x ∈
      exteriorPower.typeSubmodule (p + p) (J.baseChange ℝ) p p := Iff.rfl

/-- The rational classes of type `(p, p)` are the kernel of the derivation of `J`. -/
theorem rationalHodge_eq_ker (J : Module.End ℚ M) (p : ℕ) :
    rationalHodge J p = LinearMap.ker (exteriorPower.lieMap (p + p) J) := by
  ext x
  rw [mem_rationalHodge, complexClass_mem_typeSubmodule_iff, LinearMap.mem_ker]

end HodgeType

/-! ### The complex structure of `E_iⁿ` -/

/-- **`J` is a complex structure**: `J² = −1` on `H¹(E_iⁿ, ℚ) = ℚ^{2n}`. -/
theorem complexJ_mul_self (n : ℕ) : complexJ n * complexJ n = -1 := by
  refine (Pi.basisFun ℚ (Fin (2 * n))).ext fun u ↦ ?_
  have hπ : (⟨πJ (πJ u.val), πJ_lt n ⟨πJ u.val, πJ_lt n u⟩⟩ : Fin (2 * n)) = u := by
    apply Fin.ext
    change (if (if u.val % 2 = 0 then u.val + 1 else u.val - 1) % 2 = 0 then
      (if u.val % 2 = 0 then u.val + 1 else u.val - 1) + 1 else
      (if u.val % 2 = 0 then u.val + 1 else u.val - 1) - 1) = u.val
    split_ifs <;> omega
  have hc : (cJ (πJ u.val) : ℚ) * (cJ u.val : ℚ) = -1 := by
    have : cJ (πJ u.val) * cJ u.val = -1 := by
      change (if (if u.val % 2 = 0 then u.val + 1 else u.val - 1) % 2 = 0 then (1 : ℤ) else -1) *
        (if u.val % 2 = 0 then 1 else -1) = -1
      split_ifs <;> omega
    exact_mod_cast this
  rw [mul_apply_eq_comp, complexJ, monomialEnd_apply_basis, map_smul, monomialEnd_apply_basis,
    smul_smul]
  change ((cJ u.val : ℚ) * (cJ (πJ u.val) : ℚ)) •
    (Pi.basisFun ℚ (Fin (2 * n))) ⟨πJ (πJ u.val), πJ_lt n ⟨πJ u.val, πJ_lt n u⟩⟩ = _
  rw [mul_comm (cJ u.val : ℚ), hc, hπ]
  simp

/-! ### The Hodge classes of `E_i⁴` -/

/-- **On `E_i⁴`, the rational classes of type `(1, 1)` form a space of dimension 16.** -/
theorem finrank_rationalHodge_Ei_four_one : finrank ℚ (rationalHodge (complexJ 4) 1) = 16 := by
  rw [rationalHodge_eq_ker]
  exact finrank_hodge_Ei_four_degree_two

/-- **On `E_i⁴`, the rational classes of type `(2, 2)` form a space of dimension 36.** -/
theorem finrank_rationalHodge_Ei_four_two : finrank ℚ (rationalHodge (complexJ 4) 2) = 36 := by
  rw [rationalHodge_eq_ker]
  exact finrank_hodge_Ei_four_degree_four

/-- **On `E_i⁴`, the rational classes of type `(2, 2)` are spanned by the products of two rational
classes of type `(1, 1)`.** -/
theorem rationalHodge_Ei_four_two_eq_span :
    rationalHodge (complexJ 4) 2 =
      Submodule.span ℚ {z | ∃ p ∈ rationalHodge (complexJ 4) 1,
        ∃ q ∈ rationalHodge (complexJ 4) 1,
          z = exteriorPower.wedge ℚ (Fin (2 * 4) → ℚ) 2 2 p q} := by
  rw [rationalHodge_eq_ker, rationalHodge_eq_ker]
  exact ker_lieMap_complexJ_four_eq_span

end TauTrack.ExteriorBridge
