module

public import TauTrack.CyclesOnTori.Degenerations
import Mathlib.Tactic

/-!
# Intersection numbers on `E_i × E_i` as wedges: `Γ_φ · Γ_ψ = deg(φ − ψ)`

On an abelian surface the intersection number of two curves is the wedge of their classes in `Λ⁴ H¹ = ℤ`, read
against the complex orientation. In S43's coordinates on `H₁(E_i × E_i, ℝ) = ℝ⁴` (`e₁ = inl 0`, `e₂ = inl 1`,
`e₃ = inr 0`, `e₄ = inr 1`, `Je₁ = e₃`, `Je₂ = e₄`) the first factor is `span(e₁, e₃)`, the second `span(e₂, e₄)`, and
the complex orientation is `ω = e₁ ∧ e₃ ∧ e₂ ∧ e₄`.

For `φ = a + b i` (multiplication on `E_i = ℂ/ℤ[i]`, or any real `a, b` on the real torus) the graph
`Γ_φ = {(z, φ z)}` is spanned by the images of `1` and `i`, `(1, φ) = e₁ + a e₂ + b e₄` and
`(i, φ i) = e₃ − b e₂ + a e₄`. Then `E × 0 = Γ_0` and `Δ = Γ_1`, and with `0 × E = e₂ ∧ e₄`:

* `alternatingMap_eq_basis_det_smul`: a top-degree alternating map with values in any vector space satisfies
  `f v = det_b(v) · f(b)`.
* `ιMulti_four_eq_det_smul`, `omegaC_ne_zero`: every 4-fold wedge in `Λ⁴ ℝ⁴` is `det · ω`, and `ω ≠ 0`, so the
  coefficient (the intersection number) is well defined (`smul_omegaC_injective`).
* `endoGraph_mem`: every graph class is a Hodge class (`planeClass_mem`: `Γ_φ = v ∧ Jv`).
* `endoGraph_mul_endoGraph`: **`Γ_φ · Γ_ψ = |φ − ψ|² = deg(φ − ψ)`**; `vertClass_mul_endoGraph`:
  `(0 × E) · Γ_φ = 1`.
* The torsion counts: `(E × 0) · Γ_φ = deg φ = #ker φ`, `Δ · Γ_φ = 1 − tr φ + deg φ = deg(1 − φ)` (the Lefschetz number
  of `φ`; for Frobenius it is `#E(𝔽_p)`), and `Δ · Γ_i = 2 = #ker(1 − i)`.
* `fourCurves_gram`: S43's four curves have Gram matrix `[[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0]]`.
* `reduced_mul_reduced`: `D_φ = Γ_φ − (E × 0) − deg φ · (0 × E)` is orthogonal to both factors and
  `D_φ · D_ψ = −2 Re(φ ψ̄)`. So the span of the graphs is `U ⊕ End(E)(−2)`, negative definite off the hyperbolic plane
  `U`: the Hodge index theorem on `E × E`, the inequality behind Weil's proof of the Riemann hypothesis for curves.

S47 stage 7(d) (`docs/batches/S47-progress.md`); the point counts are `[script]`
(`scripts/numerics/torsion_tamagawa.py`). Hasse is TauCeti's (`HasseBound.lean`, by positivity of the
degree on `ℤ[π]`); the argument on the four curves over `𝔽_q` is `GaussianSurface/WeilFrobenius.lean`.
-/

@[expose] public section

namespace TauTrack.CyclesOnTori

open TauTrack.HodgeStructures

open ExteriorAlgebra

section General

variable {K : Type*} [Field K] {W P : Type*} [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]

/-- A top-degree alternating map with values in any vector space is `det_b · f(b)`. -/
theorem alternatingMap_eq_basis_det_smul {k : ℕ} (b : Module.Basis (Fin k) K W) (f : W [⋀^Fin k]→ₗ[K] P)
    (v : Fin k → W) : f v = b.det v • f b := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h := congrArg (fun F => F v) ((φ.compAlternatingMap f).eq_smul_basis_det b)
  simp only [LinearMap.compAlternatingMap_apply, smul_apply, smul_eq_mul] at h
  rw [map_sub, map_smul, h, smul_eq_mul]
  ring

end General

local notation "e₁" => e4 (Sum.inl 0)
local notation "e₂" => e4 (Sum.inl 1)
local notation "e₃" => e4 (Sum.inr 0)
local notation "e₄" => e4 (Sum.inr 1)

/-- The complex order `(e₁, e₃, e₂, e₄)` of the coordinates: real and imaginary parts of `z₁`, then of `z₂`. -/
def complexOrder : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![.inl 0, .inr 0, .inl 1, .inr 1]
  invFun := fun | .inl k => ![0, 2] k | .inr k => ![1, 3] k
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; rcases x with k | k <;> fin_cases k <;> rfl

/-- The standard basis of `V4` in the complex order. -/
noncomputable def basisC : Module.Basis (Fin 4) ℝ V4 :=
  (Pi.basisFun ℝ (Fin 2 ⊕ Fin 2)).reindex complexOrder.symm

theorem basisC_apply (i : Fin 4) : basisC i = e4 (complexOrder i) := by
  simp [basisC, e4]

theorem basisC_repr (v : V4) (i : Fin 4) : basisC.repr v i = v (complexOrder i) := by
  simp [basisC]

/-- The complex orientation `ω = e₁ ∧ e₃ ∧ e₂ ∧ e₄` of `E × E`. -/
noncomputable def omegaC : ExteriorAlgebra ℝ V4 := ιMulti ℝ 4 ![e₁, e₃, e₂, e₄]

theorem omegaC_eq : omegaC = ιMulti ℝ 4 basisC := by
  rw [omegaC]
  congr 1
  funext i
  fin_cases i <;> simp [basisC_apply, complexOrder]

/-- `ω ≠ 0`, so the coefficient of `ω` (the intersection number) is well defined. -/
theorem omegaC_ne_zero : omegaC ≠ 0 := by
  rw [omegaC_eq]
  exact ιMulti_ne_zero_of_linearIndependent basisC.linearIndependent

theorem smul_omegaC_injective {c c' : ℝ} (h : c • omegaC = c' • omegaC) : c = c' :=
  smul_left_injective ℝ omegaC_ne_zero h

/-- Every 4-fold wedge is a multiple of the orientation: `v₁ ∧ v₂ ∧ v₃ ∧ v₄ = det(v) · ω`. -/
theorem ιMulti_four_eq_det_smul (v : Fin 4 → V4) : ιMulti ℝ 4 v = basisC.det v • omegaC := by
  rw [omegaC_eq]
  exact alternatingMap_eq_basis_det_smul basisC (ιMulti ℝ 4) v

theorem ιMulti_two_mul (u₁ u₂ w₁ w₂ : V4) :
    ιMulti ℝ 2 ![u₁, u₂] * ιMulti ℝ 2 ![w₁, w₂] = ιMulti ℝ 4 ![u₁, u₂, w₁, w₂] := by
  simp [ιMulti_apply, mul_assoc]

/-- The determinant in the complex order, entry by entry. -/
theorem basisC_det_apply (v : Fin 4 → V4) :
    basisC.det v = Matrix.det (Matrix.of fun i j => v j (complexOrder i)) := by
  rw [Module.Basis.det_apply]
  congr 1

/-! ## The graph classes -/

/-- The class of the graph `Γ_φ = {(z, φ z)}` of `φ = a + b i`: the wedge of `(1, φ)` and `(i, φ i)`. -/
noncomputable def endoGraph (a b : ℝ) : ExteriorAlgebra ℝ V4 :=
  ιMulti ℝ 2 ![e₁ + a • e₂ + b • e₄, e₃ - b • e₂ + a • e₄]

/-- The class of the vertical curve `0 × E`. -/
noncomputable def vertClass : ExteriorAlgebra ℝ V4 := ιMulti ℝ 2 ![e₂, e₄]

theorem endoGraph_zero : endoGraph 0 0 = ι ℝ e₁ * ι ℝ e₃ := by
  simp [endoGraph]

theorem endoGraph_one : endoGraph 1 0 = ι ℝ (e₁ + e₂) * ι ℝ (e₃ + e₄) := by
  simp [endoGraph]

theorem endoGraph_i : endoGraph 0 1 = ι ℝ (e₁ + e₄) * ι ℝ (e₃ - e₂) := by
  simp [endoGraph]

theorem vertClass_eq : vertClass = ι ℝ e₂ * ι ℝ e₄ := by
  simp [vertClass]

/-- **Every graph class is a Hodge class**: `Γ_φ = v ∧ Jv` with `v = e₁ + a e₂ + b e₄`. -/
theorem endoGraph_mem (a b : ℝ) : endoGraph a b ∈ hodgeSubalgebra J4 := by
  have h := planeClass_mem J4 J4_J4 (e₁ + a • e₂ + b • e₄)
  have hJ : J4 (e₁ + a • e₂ + b • e₄) = e₃ - b • e₂ + a • e₄ := by
    rw [map_add, map_add, map_smul, map_smul, J4_e₁, J4_e₂, J4_e₄]
    module
  rwa [hJ, ← ιMulti_two] at h

/-- **`Γ_φ · Γ_ψ = |φ − ψ|² = deg(φ − ψ)`** for `φ = a + b i`, `ψ = c + d i`. -/
theorem endoGraph_mul_endoGraph (a b c d : ℝ) :
    endoGraph a b * endoGraph c d = ((a - c) ^ 2 + (b - d) ^ 2) • omegaC := by
  rw [endoGraph, endoGraph, ιMulti_two_mul, ιMulti_four_eq_det_smul, basisC_det_apply]
  congr 1
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, complexOrder, e4, Pi.single_apply, Fin.succAbove]
  ring

/-- `(0 × E) · Γ_φ = 1`: the vertical fibre meets each graph once. -/
theorem vertClass_mul_endoGraph (a b : ℝ) : vertClass * endoGraph a b = omegaC := by
  rw [vertClass, endoGraph, ιMulti_two_mul, ιMulti_four_eq_det_smul, basisC_det_apply]
  convert one_smul ℝ omegaC using 2
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, complexOrder, e4, Pi.single_apply, Fin.succAbove]

theorem endoGraph_mul_vertClass (a b : ℝ) : endoGraph a b * vertClass = omegaC := by
  rw [vertClass, endoGraph, ιMulti_two_mul, ιMulti_four_eq_det_smul, basisC_det_apply]
  convert one_smul ℝ omegaC using 2
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, complexOrder, e4, Pi.single_apply, Fin.succAbove]

theorem vertClass_mul_self : vertClass * vertClass = 0 := by
  rw [vertClass, ιMulti_two_mul]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 2) (by simp) (by decide)

theorem endoGraph_mul_self (a b : ℝ) : endoGraph a b * endoGraph a b = 0 := by
  rw [endoGraph_mul_endoGraph]
  simp

/-! ## Torsion counts as intersection numbers -/

/-- `(E × 0) · Γ_φ = deg φ = #ker φ`. -/
theorem blockClass_mul_endoGraph (a b : ℝ) :
    endoGraph 0 0 * endoGraph a b = (a ^ 2 + b ^ 2) • omegaC := by
  rw [endoGraph_mul_endoGraph]
  congr 1
  ring

/-- **`Δ · Γ_φ = 1 − tr φ + deg φ = deg(1 − φ)`**: the Lefschetz number of `φ`, the number of its fixed points.
For the Frobenius `π` of `E_i` over `𝔽_p` (`p ≡ 1 mod 4`, `π = a + b i`, `a² + b² = p`) it is `#E(𝔽_p) = p + 1 − 2a`
(`[script]`, `torsion_tamagawa.py`). -/
theorem diag_mul_endoGraph (a b : ℝ) :
    endoGraph 1 0 * endoGraph a b = (1 - 2 * a + (a ^ 2 + b ^ 2)) • omegaC := by
  rw [endoGraph_mul_endoGraph]
  congr 1
  ring

/-- `Δ · Γ_i = |1 − i|² = 2 = #ker(1 − i)`: the automorphism `i` of `E_i` has two fixed points. -/
theorem diag_mul_graph_i : endoGraph 1 0 * endoGraph 0 1 = (2 : ℝ) • omegaC := by
  rw [endoGraph_mul_endoGraph]
  norm_num

/-- **The four curves' Gram matrix** (S43): `E × 0`, `0 × E`, `Δ`, `Γ_i` pair as
`[[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0]]`, of determinant `−4 = disc NS(E_i × E_i)` (`[script]`). -/
theorem fourCurves_gram :
    let C : Fin 4 → ExteriorAlgebra ℝ V4 := ![endoGraph 0 0, vertClass, endoGraph 1 0, endoGraph 0 1]
    let G : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 2; 1, 1, 2, 0]
    ∀ s t, C s * C t = G s t • omegaC := by
  intro C G s t
  fin_cases s <;> fin_cases t <;>
    simp [C, G, endoGraph_mul_endoGraph, vertClass_mul_endoGraph, endoGraph_mul_vertClass,
      vertClass_mul_self] <;> norm_num

/-! ## The Hodge index theorem on the graphs -/

/-- The graph class with its projection to the hyperbolic plane `U = ⟨E × 0, 0 × E⟩` removed. -/
noncomputable def reducedClass (a b : ℝ) : ExteriorAlgebra ℝ V4 :=
  endoGraph a b - endoGraph 0 0 - (a ^ 2 + b ^ 2) • vertClass

theorem blockClass_mul_reduced (a b : ℝ) : endoGraph 0 0 * reducedClass a b = 0 := by
  simp only [reducedClass, mul_sub, mul_smul_comm, endoGraph_mul_endoGraph, endoGraph_mul_vertClass]
  module

theorem vertClass_mul_reduced (a b : ℝ) : vertClass * reducedClass a b = 0 := by
  simp only [reducedClass, mul_sub, mul_smul_comm, vertClass_mul_endoGraph, vertClass_mul_self, smul_zero]
  module

/-- **`D_φ · D_ψ = −2 Re(φ ψ̄)`**: on the complement of `U` the graphs carry `−2` times the norm form of `End(E)`. -/
theorem reduced_mul_reduced (a b c d : ℝ) :
    reducedClass a b * reducedClass c d = (-2 * (a * c + b * d)) • omegaC := by
  simp only [reducedClass, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, endoGraph_mul_endoGraph,
    endoGraph_mul_vertClass, vertClass_mul_endoGraph, vertClass_mul_self, smul_zero]
  module

/-- **The Hodge index theorem on the graphs**: `D_φ² = −2 deg φ ≤ 0`, with equality only for `φ = 0`. -/
theorem reduced_mul_self (a b : ℝ) :
    reducedClass a b * reducedClass a b = (-2 * (a ^ 2 + b ^ 2)) • omegaC ∧ -2 * (a ^ 2 + b ^ 2) ≤ 0 := by
  refine ⟨by rw [reduced_mul_reduced]; congr 1; ring, by nlinarith [sq_nonneg a, sq_nonneg b]⟩

end TauTrack.CyclesOnTori
