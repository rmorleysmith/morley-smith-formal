module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Hodge classes on a complex torus, in every dimension: the fixed points of the Deligne circle

A complex torus `A = V/Λ` has `H₁(A, ℝ) = V`, a real vector space with a complex structure `J` (`J² = −1`), and its
homology is the exterior algebra `Λ^*V`. The **Deligne circle** `h(θ) = cos θ + sin θ·J` (`deligneCircle`) acts on
`V ⊗ ℂ = V^{1,0} ⊕ V^{0,1}` by `e^{iθ}` and `e^{−iθ}`, hence on a vector of type `(a, b)` in `Λ^{a+b}V ⊗ ℂ` by `e^{iθ(a−b)}`.
So the real classes fixed by every `Λ(h(θ))` are exactly those of type `(p, p)`: the Hodge classes (the classical
description of Hodge classes as the invariants of the circle, the Deligne torus restricted to `U(1)`; the identification
with the type decomposition is `[source, S]` and is not formalised here).

* `hodgeSubalgebra J`: **the Hodge classes**, the elements of `ExteriorAlgebra ℝ V` fixed by `map (h(θ))` for every `θ`.
  Each `map (h(θ))` is an algebra homomorphism, so the fixed points form a subalgebra: **the wedge product of Hodge
  classes is a Hodge class** (`Subalgebra.mul_mem`), with no Leibniz rule to prove. On homology `Λ^*V` the wedge product
  is the Pontryagin product (the class of the sum of two cycles under the group law); on cohomology `Λ^*V^*` it is the
  cup product, and the same statements hold there with the transposed `J`.
* `planeClass_mem`: **a complex line gives a Hodge class**: for `J² = −1`, `u ∧ Ju` is fixed, because
  `(cu + sJu) ∧ (cJu − su) = (c² + s²)·u ∧ Ju`.
* `subtorusClass`, `subtorusClass_mem`: for `u₁, …, u_d`, the class `(u₁ ∧ Ju₁) ∧ ⋯ ∧ (u_d ∧ Ju_d)`, the homology class
  of the complex subtorus spanned by `u₁, Ju₁, …, u_d, Ju_d` (an abelian subvariety when it is rational), is Hodge.
* For `E_i × E_i` (`J = Matrix.J`, S43's convention `Je₁ = e₃`, `Je₂ = e₄`): `fourCurves_mem`: the classes of `E × 0`,
  `0 × E`, the diagonal and the graph of `i` are planes `u ∧ Ju` and hence Hodge, now as an instance of a statement in
  every dimension.

This generalises S43's `CyclesOnTori/Subtori.lean` (which works in Plücker coordinates for `g = 2`) to every dimension. S47 stage 2
(`docs/batches/S47-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeStructures

open ExteriorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The Deligne circle** `h(θ) = cos θ + sin θ·J`. -/
noncomputable def deligneCircle (J : V →ₗ[ℝ] V) (θ : ℝ) : V →ₗ[ℝ] V :=
  Real.cos θ • LinearMap.id + Real.sin θ • J

theorem deligneCircle_apply (J : V →ₗ[ℝ] V) (θ : ℝ) (v : V) :
    deligneCircle J θ v = Real.cos θ • v + Real.sin θ • J v := rfl

/-- **The Hodge classes** of the complex torus with complex structure `J`: the elements of the exterior algebra fixed
by every `Λ(h(θ))`. A subalgebra, so wedge products of Hodge classes are Hodge classes. -/
noncomputable def hodgeSubalgebra (J : V →ₗ[ℝ] V) : Subalgebra ℝ (ExteriorAlgebra ℝ V) where
  carrier := {x | ∀ θ : ℝ, ExteriorAlgebra.map (deligneCircle J θ) x = x}
  mul_mem' := fun {a b} ha hb θ => by rw [map_mul, ha θ, hb θ]
  add_mem' := fun {a b} ha hb θ => by rw [map_add, ha θ, hb θ]
  algebraMap_mem' := fun r θ => AlgHom.commutes _ r

theorem mem_hodgeSubalgebra {J : V →ₗ[ℝ] V} {x : ExteriorAlgebra ℝ V} :
    x ∈ hodgeSubalgebra J ↔ ∀ θ : ℝ, ExteriorAlgebra.map (deligneCircle J θ) x = x :=
  Iff.rfl

/-- **The wedge product of Hodge classes is a Hodge class** (Pontryagin product on homology, cup product on
cohomology). -/
theorem mul_mem_hodgeSubalgebra {J : V →ₗ[ℝ] V} {x y : ExteriorAlgebra ℝ V} (hx : x ∈ hodgeSubalgebra J)
    (hy : y ∈ hodgeSubalgebra J) : x * y ∈ hodgeSubalgebra J :=
  Subalgebra.mul_mem _ hx hy

/-- **A complex line gives a Hodge class**: if `J² = −1`, then `u ∧ Ju` is fixed by the Deligne circle. -/
theorem planeClass_mem (J : V →ₗ[ℝ] V) (hJ : ∀ v, J (J v) = -v) (u : V) :
    ι ℝ u * ι ℝ (J u) ∈ hodgeSubalgebra J := by
  intro θ
  have hJu : deligneCircle J θ (J u) = Real.cos θ • J u - Real.sin θ • u := by
    rw [deligneCircle_apply, hJ, smul_neg, ← sub_eq_add_neg]
  rw [map_mul, map_apply_ι, map_apply_ι, deligneCircle_apply, hJu, map_add, map_sub, map_smul, map_smul,
    map_smul, map_smul]
  set a := ι ℝ u
  set b := ι ℝ (J u)
  have haa : a * a = 0 := ι_sq_zero u
  have hbb : b * b = 0 := ι_sq_zero (J u)
  have hba : b * a = -(a * b) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact ι_add_mul_swap u (J u)
  have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    rw [← sq, ← sq]
    exact Real.cos_sq_add_sin_sq θ
  rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, haa, hbb, hba, smul_zero, smul_zero, sub_zero, zero_sub, smul_neg, neg_neg, ← add_smul,
    hcs, one_smul]

/-- The class of the complex subtorus spanned by `u₁, Ju₁, …, u_d, Ju_d`: `(u₁ ∧ Ju₁) ∧ ⋯ ∧ (u_d ∧ Ju_d)`. -/
noncomputable def subtorusClass (J : V →ₗ[ℝ] V) (us : List V) : ExteriorAlgebra ℝ V :=
  (us.map fun u => ι ℝ u * ι ℝ (J u)).prod

/-- **The class of a complex subtorus is a Hodge class.** -/
theorem subtorusClass_mem (J : V →ₗ[ℝ] V) (hJ : ∀ v, J (J v) = -v) (us : List V) :
    subtorusClass J us ∈ hodgeSubalgebra J := by
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
  exact planeClass_mem J hJ u

/-! ## `E_i × E_i`: the four curves -/

/-- `H₁(E_i × E_i, ℝ) = ℝ⁴` with S43's coordinates `e₁ = inl 0`, `e₂ = inl 1`, `e₃ = inr 0`, `e₄ = inr 1`. -/
abbrev V4 := Fin 2 ⊕ Fin 2 → ℝ

/-- The complex structure of `E_i × E_i` (`Z = i·1₂`): `Matrix.J`, with `Je₁ = e₃`, `Je₂ = e₄`. -/
noncomputable def J4 : V4 →ₗ[ℝ] V4 := (Matrix.J (Fin 2) ℝ).mulVecLin

theorem J4_J4 (v : V4) : J4 (J4 v) = -v := by
  simp only [J4, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec,
    Matrix.one_mulVec]

/-- The basis vector `e_k`. -/
def e4 (k : Fin 2 ⊕ Fin 2) : V4 := Pi.single k 1

theorem J4_e₁ : J4 (e4 (Sum.inl 0)) = e4 (Sum.inr 0) := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [J4, e4, Matrix.J, Matrix.mulVec, dotProduct,
    Matrix.fromBlocks, Pi.single_apply]

theorem J4_e₂ : J4 (e4 (Sum.inl 1)) = e4 (Sum.inr 1) := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [J4, e4, Matrix.J, Matrix.mulVec, dotProduct,
    Matrix.fromBlocks, Pi.single_apply]

theorem J4_e₄ : J4 (e4 (Sum.inr 1)) = -e4 (Sum.inl 1) := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [J4, e4, Matrix.J, Matrix.mulVec, dotProduct,
    Matrix.fromBlocks, Pi.single_apply]

/-- **The four curves are complex lines, hence Hodge classes**, as instances of `planeClass_mem`:
`E × 0 = e₁ ∧ e₃`, `0 × E = e₂ ∧ e₄`, `Δ = (e₁ + e₂) ∧ (e₃ + e₄)`, `Γ_i = (e₁ + e₄) ∧ (e₃ − e₂)`. -/
theorem fourCurves_mem :
    ι ℝ (e4 (.inl 0)) * ι ℝ (e4 (.inr 0)) ∈ hodgeSubalgebra J4 ∧
    ι ℝ (e4 (.inl 1)) * ι ℝ (e4 (.inr 1)) ∈ hodgeSubalgebra J4 ∧
    ι ℝ (e4 (.inl 0) + e4 (.inl 1)) * ι ℝ (e4 (.inr 0) + e4 (.inr 1)) ∈ hodgeSubalgebra J4 ∧
    ι ℝ (e4 (.inl 0) + e4 (.inr 1)) * ι ℝ (e4 (.inr 0) - e4 (.inl 1)) ∈ hodgeSubalgebra J4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := planeClass_mem J4 J4_J4 (e4 (.inl 0))
    rwa [J4_e₁] at this
  · have := planeClass_mem J4 J4_J4 (e4 (.inl 1))
    rwa [J4_e₂] at this
  · have := planeClass_mem J4 J4_J4 (e4 (.inl 0) + e4 (.inl 1))
    rwa [map_add J4, J4_e₁, J4_e₂] at this
  · have := planeClass_mem J4 J4_J4 (e4 (.inl 0) + e4 (.inr 1))
    rwa [map_add J4, J4_e₁, J4_e₄, ← sub_eq_add_neg] at this

end TauTrack.HodgeStructures
