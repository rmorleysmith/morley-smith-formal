module

public import TauTrack.CyclesOnTori.Intersections
import Mathlib.Tactic

/-!
# The isogeny cycles `T_n` on `E_i × E_i`

`End(E_i) = ℤ[i]`, and an endomorphism `φ = a + bi` has degree `a² + b²`. For `n ≥ 0` let

`T_n = ∑_{φ ∈ ℤ[i], deg φ = n} Γ_φ`,

the sum of the graphs of the endomorphisms of degree `n`, by analogy with the Hecke correspondence `T_n` of the
modular curve read at the CM point `E_i` (the relation is not stated or proved here; the declarations are named
`isogenyCycle` after it). The number of terms is `r₂(n)`, the number of ways to write `n` as a sum of two squares.

S47 (`CyclesOnTori/Intersections.lean`) has the classes `Γ_φ = endoGraph a b` and their intersection numbers. Here:

* `reducedClass_eq`: the part of `Γ_φ` orthogonal to the two factors is **linear in `φ`**:
  `D_φ = a·D₁ + b·D_i`.
* `sum_fst_gaussNorm`, `sum_snd_gaussNorm`: the coordinates sum to zero over the elements of norm `n` (`φ ↦ −φ`).
* `isogenyCycle_eq`: **`[T_n] = r₂(n)·([E × 0] + n·[0 × E])`**: the cross terms cancel.
* `diag_mul_isogenyCycle`: **`Δ · T_n = (n + 1)·r₂(n)`**, the total number of fixed points of the endomorphisms of
  degree `n`.
* `isogenyCycle_mul_isogenyCycle`: **`T_m · T_n = (m + n)·r₂(m)·r₂(n)`**.
* `isogenyCycle_mem`: each `T_n` is a Hodge class.
* `r₂` at `0, …, 5`: `1, 4, 4, 0, 4, 8`.

So the generating series of the classes is `∑ [T_n] qⁿ = θ(q)·[E × 0] + (q d/dq θ)(q)·[0 × E]`, with
`θ = ∑ r₂(n) qⁿ` the theta series of `ℤ[i]`.

Batch S48 (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open ExteriorAlgebra TauTrack.CyclesOnTori TauTrack.HodgeStructures

namespace TauTrack.CyclesOnTori

local notation "e₁" => e4 (Sum.inl 0)
local notation "e₂" => e4 (Sum.inl 1)
local notation "e₃" => e4 (Sum.inr 0)
local notation "e₄" => e4 (Sum.inr 1)

/-! ### The reduced class is linear -/

/-- **`D_φ` is linear in `φ = a + bi`.** -/
theorem reducedClass_eq (a b : ℝ) : reducedClass a b = a • reducedClass 1 0 + b • reducedClass 0 1 := by
  have h22 : ι ℝ e₂ * ι ℝ e₂ = 0 := ι_sq_zero _
  have h44 : ι ℝ e₄ * ι ℝ e₄ = 0 := ι_sq_zero _
  have h42 : ι ℝ e₄ * ι ℝ e₂ = -(ι ℝ e₂ * ι ℝ e₄) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  simp only [reducedClass, endoGraph, vertClass, ιMulti_two, map_add, map_sub, map_smul, mul_add, add_mul,
    mul_sub, smul_mul_assoc, mul_smul_comm, h22, h44, h42, one_smul, zero_smul, smul_zero,
    add_zero, sub_zero, smul_neg]
  module

/-! ### Gaussian integers of norm `n` -/

/-- The Gaussian integers `a + bi` of norm `n`, as pairs `(a, b)`. -/
def gaussNorm (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter fun p => p.1 ^ 2 + p.2 ^ 2 = n

theorem mem_gaussNorm {n : ℕ} {p : ℤ × ℤ} : p ∈ gaussNorm n ↔ p.1 ^ 2 + p.2 ^ 2 = n := by
  simp only [gaussNorm, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have h1 := Int.le_self_sq p.1
  have h2 := Int.le_self_sq p.2
  have h3 := Int.le_self_sq (-p.1)
  have h4 := Int.le_self_sq (-p.2)
  rw [neg_sq] at h3 h4
  have h5 := sq_nonneg p.1
  have h6 := sq_nonneg p.2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `r₂(n)`: the number of ways to write `n` as a sum of two squares of integers (with signs and order). -/
def r₂ (n : ℕ) : ℕ := (gaussNorm n).card

theorem neg_mem_gaussNorm {n : ℕ} {p : ℤ × ℤ} : -p ∈ gaussNorm n ↔ p ∈ gaussNorm n := by
  simp [mem_gaussNorm]

/-- The real parts of the elements of norm `n` sum to zero. -/
theorem sum_fst_gaussNorm (n : ℕ) : ∑ p ∈ gaussNorm n, (p.1 : ℝ) = 0 := by
  have h : ∑ p ∈ gaussNorm n, (p.1 : ℝ) = ∑ p ∈ gaussNorm n, -(p.1 : ℝ) :=
    Finset.sum_equiv (Equiv.neg (ℤ × ℤ)) (fun _ => by simp [neg_mem_gaussNorm])
      (fun _ _ => by simp)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- The imaginary parts of the elements of norm `n` sum to zero. -/
theorem sum_snd_gaussNorm (n : ℕ) : ∑ p ∈ gaussNorm n, (p.2 : ℝ) = 0 := by
  have h : ∑ p ∈ gaussNorm n, (p.2 : ℝ) = ∑ p ∈ gaussNorm n, -(p.2 : ℝ) :=
    Finset.sum_equiv (Equiv.neg (ℤ × ℤ)) (fun _ => by simp [neg_mem_gaussNorm])
      (fun _ _ => by simp)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-! ### The isogeny cycle -/

/-- **The isogeny cycle** `T_n`: the sum of the graphs of the endomorphisms of `E_i` of degree `n`. -/
noncomputable def isogenyCycle (n : ℕ) : ExteriorAlgebra ℝ V4 :=
  ∑ p ∈ gaussNorm n, endoGraph (p.1 : ℝ) (p.2 : ℝ)

/-- Each `T_n` is a Hodge class. -/
theorem isogenyCycle_mem (n : ℕ) : isogenyCycle n ∈ hodgeSubalgebra J4 :=
  Subalgebra.sum_mem _ fun _ _ => endoGraph_mem _ _

/-- **`[T_n] = r₂(n)·([E × 0] + n·[0 × E])`**: the parts orthogonal to the two factors cancel in pairs `±φ`. -/
theorem isogenyCycle_eq (n : ℕ) :
    isogenyCycle n = (r₂ n : ℝ) • endoGraph 0 0 + ((n : ℝ) * r₂ n) • vertClass := by
  have hdecomp : ∀ p ∈ gaussNorm n, endoGraph (p.1 : ℝ) (p.2 : ℝ) =
      endoGraph 0 0 + (n : ℝ) • vertClass +
        ((p.1 : ℝ) • reducedClass 1 0 + (p.2 : ℝ) • reducedClass 0 1) := by
    intro p hp
    have hn : ((p.1 : ℝ)) ^ 2 + ((p.2 : ℝ)) ^ 2 = n := by exact_mod_cast mem_gaussNorm.1 hp
    rw [← reducedClass_eq, reducedClass, hn]
    abel
  rw [isogenyCycle, Finset.sum_congr rfl hdecomp]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, sum_fst_gaussNorm, sum_snd_gaussNorm,
    Finset.sum_const, zero_smul, add_zero, r₂, nsmul_eq_mul]
  have h1 : ((gaussNorm n).card : ExteriorAlgebra ℝ V4) * endoGraph 0 0 =
      ((gaussNorm n).card : ℝ) • endoGraph 0 0 := by
    rw [← nsmul_eq_mul]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  rw [h1, mul_comm]

/-- **`Δ · T_n = (n + 1)·r₂(n)`**: the endomorphisms of degree `n` have `(n + 1)·r₂(n)` fixed points in all. -/
theorem diag_mul_isogenyCycle (n : ℕ) :
    endoGraph 1 0 * isogenyCycle n = (((n : ℝ) + 1) * r₂ n) • omegaC := by
  rw [isogenyCycle_eq, mul_add, mul_smul_comm, mul_smul_comm, endoGraph_mul_endoGraph, endoGraph_mul_vertClass]
  module

/-- **`T_m · T_n = (m + n)·r₂(m)·r₂(n)`.** -/
theorem isogenyCycle_mul_isogenyCycle (m n : ℕ) :
    isogenyCycle m * isogenyCycle n = (((m : ℝ) + n) * r₂ m * r₂ n) • omegaC := by
  simp only [isogenyCycle_eq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, endoGraph_mul_endoGraph,
    endoGraph_mul_vertClass, vertClass_mul_endoGraph, vertClass_mul_self, smul_zero]
  module

/-! ### Small values of `r₂` -/

theorem r₂_values : r₂ 0 = 1 ∧ r₂ 1 = 4 ∧ r₂ 2 = 4 ∧ r₂ 3 = 0 ∧ r₂ 4 = 4 ∧ r₂ 5 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end TauTrack.CyclesOnTori
