module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.Tactic

/-!
# The exterior algebra as a spinor module: wedge and contraction

For a module `M` over a commutative ring `R`, the space `Module.Dual R M × M` carries the hyperbolic quadratic form
`Q (d, v) = d v` (Mathlib's `QuadraticForm.dualProd`). The exterior algebra `Λ M` is a module over its Clifford
algebra: `v ∈ M` acts by the wedge product `x ↦ v ∧ x` (a *creation* operator), and `d ∈ M*` acts by contraction
`x ↦ d ⌟ x` (an *annihilation* operator). This is the spinor module.

In Markman's construction (the unpublished plan of S48) `M = H¹(X)`, `M* = H¹(X̂)`, `Λ M = H*(X)`, and
`V = H¹(X) ⊕ H¹(X̂)` with the pairing `((w₁, t₁), (w₂, t₂)) = t₁(w₂) + t₂(w₁)`.

**TauCeti already has the general theory**: `TauCeti.spinAction` for any polarised quadratic space, with the split
case `SpinPolarizationData.hyperbolic` for `dualProd`, the half-spin summands, surjectivity and irreducibility
(`TauCeti/RepresentationTheory/Spin/`). There the spinor module is the exterior algebra of a submodule copy of `M`.
This file writes the same action directly on `ExteriorAlgebra R M`, which is what the computations with explicit
spinors need, and adds the facts about annihilators:

* `spinorGen (d, v) x = v ∧ x + d ⌟ x`, and `spinorGen_sq : spinorGen p ∘ spinorGen p = Q p`.
* `spinorRep : CliffordAlgebra (dualProd R M) →ₐ[R] End (Λ M)`: the Clifford module structure.
* `spinorGen_anticomm`: `c(p)c(q) + c(q)c(p) = p.1 q.2 + q.1 p.2` (Markman's pairing).
* `smul_eq_zero_of_spinorGen_eq_zero`, `polar_smul_eq_zero_of_spinorGen_eq_zero`: **the annihilator of a spinor is
  isotropic** (up to the spinor's own torsion).
* `spinorGen_one`, `spinorGen_one_eq_zero_iff`: **the spinor `1` is annihilated exactly by `M* × 0`.**
* `spinorGen_one_add_wedge`: **the spinor `1 + a ∧ b = exp(a ∧ b)` is annihilated by the graph
  `{(d, d(b)·a − d(a)·b)}`**, which is isotropic (`dualProd_graph_wedge`). These are the first pure spinors.

S48 stage 3(b) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open ExteriorAlgebra

namespace TauTrack.WeilClasses

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The generators of the spinor module: `(d, v)` acts on `Λ M` by `x ↦ v ∧ x + d ⌟ x`. -/
noncomputable def spinorGen : (Module.Dual R M × M) →ₗ[R] Module.End R (ExteriorAlgebra R M) :=
  (LinearMap.mul R (ExteriorAlgebra R M)).comp ((ι R).comp (LinearMap.snd R (Module.Dual R M) M)) +
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M))).comp
      (LinearMap.fst R (Module.Dual R M) M)

theorem spinorGen_apply (p : Module.Dual R M × M) (x : ExteriorAlgebra R M) :
    spinorGen p x = ι R p.2 * x + CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) p.1 x :=
  rfl

/-- **The Clifford relation**: `c(d, v)² = d(v)`. -/
theorem spinorGen_sq (p : Module.Dual R M × M) :
    spinorGen p * spinorGen p =
      algebraMap R (Module.End R (ExteriorAlgebra R M)) (QuadraticForm.dualProd R M p) := by
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, spinorGen_apply, spinorGen_apply, Module.algebraMap_end_apply,
    QuadraticForm.dualProd_apply, map_add, mul_add, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_contractLeft, ← mul_assoc, ι_sq_zero, zero_mul]
  abel

/-- **The spinor module**: `Λ M` as a module over the Clifford algebra of `M* × M`. -/
noncomputable def spinorRep :
    CliffordAlgebra (QuadraticForm.dualProd R M) →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  CliffordAlgebra.lift (QuadraticForm.dualProd R M) ⟨spinorGen, spinorGen_sq⟩

@[simp]
theorem spinorRep_ι (p : Module.Dual R M × M) :
    spinorRep (CliffordAlgebra.ι (QuadraticForm.dualProd R M) p) = spinorGen p :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- The anticommutator of two generators is Markman's pairing `t₁(w₂) + t₂(w₁)`. -/
theorem spinorGen_anticomm (p q : Module.Dual R M × M) :
    spinorGen p * spinorGen q + spinorGen q * spinorGen p =
      algebraMap R (Module.End R (ExteriorAlgebra R M)) (p.1 q.2 + q.1 p.2) := by
  have h := spinorGen_sq (p + q)
  rw [map_add, add_mul, mul_add, mul_add, spinorGen_sq, spinorGen_sq] at h
  have hQ : QuadraticForm.dualProd R M (p + q) =
      QuadraticForm.dualProd R M p + QuadraticForm.dualProd R M q + (p.1 q.2 + q.1 p.2) := by
    simp only [QuadraticForm.dualProd_apply, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
    ring
  rw [hQ, map_add, map_add] at h
  have h2 : spinorGen p * spinorGen q + spinorGen q * spinorGen p =
      (algebraMap R (Module.End R (ExteriorAlgebra R M)) (QuadraticForm.dualProd R M p) +
        spinorGen p * spinorGen q +
        (spinorGen q * spinorGen p +
          algebraMap R (Module.End R (ExteriorAlgebra R M)) (QuadraticForm.dualProd R M q))) -
      (algebraMap R (Module.End R (ExteriorAlgebra R M)) (QuadraticForm.dualProd R M p) +
        algebraMap R (Module.End R (ExteriorAlgebra R M)) (QuadraticForm.dualProd R M q)) := by
    abel
  rw [h2, h]
  abel

/-! ### Annihilators are isotropic -/

/-- If `c(p)` kills a spinor `s`, then `Q(p)·s = 0`. -/
theorem smul_eq_zero_of_spinorGen_eq_zero {p : Module.Dual R M × M} {s : ExteriorAlgebra R M}
    (hp : spinorGen p s = 0) : (p.1 p.2) • s = 0 := by
  have h := congrArg (fun f : Module.End R (ExteriorAlgebra R M) => f s) (spinorGen_sq p)
  simp only [mul_apply_eq_comp, hp, map_zero, Module.algebraMap_end_apply,
    QuadraticForm.dualProd_apply] at h
  exact h.symm

/-- **The annihilator of a spinor is isotropic**: if `c(p)` and `c(q)` both kill `s`, the pairing of `p` and `q`
kills `s`. Over a field, with `s ≠ 0`, the pairing vanishes. -/
theorem polar_smul_eq_zero_of_spinorGen_eq_zero {p q : Module.Dual R M × M} {s : ExteriorAlgebra R M}
    (hp : spinorGen p s = 0) (hq : spinorGen q s = 0) : (p.1 q.2 + q.1 p.2) • s = 0 := by
  have h := congrArg (fun f : Module.End R (ExteriorAlgebra R M) => f s) (spinorGen_anticomm p q)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hp, hq, map_zero, add_zero,
    Module.algebraMap_end_apply] at h
  exact h.symm

/-! ### The first pure spinors -/

/-- On the spinor `1`, the generator `(d, v)` gives `v`. -/
theorem spinorGen_one (p : Module.Dual R M × M) : spinorGen p (1 : ExteriorAlgebra R M) = ι R p.2 := by
  rw [spinorGen_apply, mul_one, CliffordAlgebra.contractLeft_one, add_zero]

/-- **The spinor `1` is annihilated exactly by `M* × 0`**: the maximal isotropic subspace `H¹(X̂)`. -/
theorem spinorGen_one_eq_zero_iff (p : Module.Dual R M × M) :
    spinorGen p (1 : ExteriorAlgebra R M) = 0 ↔ p.2 = 0 := by
  rw [spinorGen_one, ← (ι R).map_zero, ι_inj]

/-- The graph `{(d, d(b)·a − d(a)·b)}` is isotropic. -/
theorem dualProd_graph_wedge (d : Module.Dual R M) (a b : M) :
    QuadraticForm.dualProd R M (d, d b • a - d a • b) = 0 := by
  simp only [QuadraticForm.dualProd_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- **The spinor `1 + a ∧ b` is annihilated by the graph `{(d, d(b)·a − d(a)·b)}`.** Since `(a ∧ b)² = 0`, this spinor
is `exp(a ∧ b)`: the vacuum `1` moved by the 2-form `a ∧ b`. -/
theorem spinorGen_one_add_wedge (d : Module.Dual R M) (a b : M) :
    spinorGen (d, d b • a - d a • b) (1 + ι R a * ι R b) = 0 := by
  have haa : ι R a * ι R a = 0 := ι_sq_zero a
  have hbb : ι R b * ι R b = 0 := ι_sq_zero b
  have hba : ι R b * ι R a = -(ι R a * ι R b) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap b a)
  have hbab : ι R b * (ι R a * ι R b) = 0 := by
    rw [← mul_assoc, hba, neg_mul, mul_assoc, hbb, mul_zero, neg_zero]
  have haab : ι R a * (ι R a * ι R b) = 0 := by rw [← mul_assoc, haa, zero_mul]
  rw [spinorGen_apply]
  simp only [map_sub, map_smul, map_add, CliffordAlgebra.contractLeft_one,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, mul_add, mul_one, sub_mul,
    smul_mul_assoc, haab, hbab, smul_zero, sub_zero, add_zero, zero_add]
  rw [← Algebra.commutes, ← Algebra.smul_def]
  abel

end TauTrack.WeilClasses
