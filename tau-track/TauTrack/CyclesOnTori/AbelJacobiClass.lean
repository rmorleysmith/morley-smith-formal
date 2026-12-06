module

public import TauTrack.CyclesOnTori.MinimalClassHomology
public import TauTrack.Siegel.Hodge
import Mathlib.Tactic

/-!
# The class of the Abel–Jacobi curve is Hodge on every principally polarised torus

For `Z` in the Siegel upper half-space `ℍ_n`, the torus `ℂⁿ/(ℤⁿ + Zℤⁿ)` has `H₁ = ℤ^{2n}` with basis `a_k`, `b_k`
(the columns of `1` and of `Z`), and complex structure `J_Z` (multiplication by `i` under `(x, y) ↦ x + Zy`;
`Siegel.complexStructure (Re Z) (Im Z)`). The class

`γ = ∑_k a_k ∧ b_k ∈ Λ²H₁`

is the homology class of the Abel–Jacobi curve when `Z` is the period matrix of a curve (the fundamental class of a
surface of genus `n` maps to `∑ a_k ∧ b_k`; Poincaré, a named input here). S47 proved that `γ` is a Hodge class at
the one point `Z = i·1` (the product `E_i^n`, where `γ` is the sum of the axis curves). Here: **for every `Z`**.

* `bivec S = ∑_i e_i ∧ S e_i`: the bivector of a matrix `S`, and `map_bivec : Λ(A) (bivec S) = bivec (A S Aᵀ)`.
* `bivec_J : bivec J = 2γ`, for the standard symplectic matrix `J`.
* `circle_mul_J_mul_transpose`: if `M² = −1` and `Mᵀ J M = J`, then `A = cos θ + sin θ·M` satisfies `A J Aᵀ = J`.
* `curveClass_mem_hodge`: **`γ` is fixed by the Deligne circle of `M`**, for every such `M`.
* `curveClass_mem_siegel`: **`γ` is a Hodge class of `ℂⁿ/(ℤⁿ + Zℤⁿ)` for every `Z ∈ ℍ_n`.**
* `esymmClass_mem_siegel`: so are all the divided powers `γ^d/d!` (S47's `e_d(ν)`): the classes of the theta
  divisor, of the minimal curve, and of every `W_{g−d}`.
* `PoincareFormula`, `poincare_span_le`: Poincaré's formula as a named input on the Jacobian locus `Jac`, and its
  consequence: at a point of `Jac` the integral classes `ℤ·γ^d/d!` are algebraic Hodge classes.

Batch S48 (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open ExteriorAlgebra Matrix TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.Siegel

namespace TauTrack.CyclesOnTori

/-! ### The bivector of a matrix -/

section Bivector

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The bivector `∑_i e_i ∧ S e_i` of a matrix `S`, in the standard basis. -/
noncomputable def bivec (S : Matrix m m ℝ) : ExteriorAlgebra ℝ (m → ℝ) :=
  ∑ i, ι ℝ (Pi.single i 1) * ι ℝ (S *ᵥ Pi.single i 1)

/-- A matrix applied to a basis vector is the sum of its column. -/
theorem mulVec_single_one_eq_sum (B : Matrix m m ℝ) (i : m) :
    B *ᵥ Pi.single i 1 = ∑ a, B a i • (Pi.single a 1 : m → ℝ) := by
  ext b
  simp [Finset.sum_apply, Pi.single_apply]

/-- **`Λ(A)` sends the bivector of `S` to the bivector of `A S Aᵀ`.** -/
theorem map_bivec (A S : Matrix m m ℝ) :
    ExteriorAlgebra.map A.mulVecLin (bivec S) = bivec (A * S * Aᵀ) := by
  have key : ∀ a : m, (A * S * Aᵀ) *ᵥ (Pi.single a 1 : m → ℝ) =
      ∑ i, A a i • ((A * S) *ᵥ (Pi.single i 1 : m → ℝ)) := by
    intro a
    rw [← Matrix.mulVec_mulVec, mulVec_single_one_eq_sum Aᵀ a, Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul]
  simp only [bivec, map_sum, map_mul, ExteriorAlgebra.map_apply_ι, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec]
  calc ∑ i, ι ℝ (A *ᵥ Pi.single i 1) * ι ℝ ((A * S) *ᵥ Pi.single i 1)
      = ∑ i, ∑ a, A a i • (ι ℝ (Pi.single a 1) * ι ℝ ((A * S) *ᵥ Pi.single i 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_single_one_eq_sum A i, map_sum, Finset.sum_mul]
        simp
    _ = ∑ a, ∑ i, A a i • (ι ℝ (Pi.single a 1) * ι ℝ ((A * S) *ᵥ Pi.single i 1)) := Finset.sum_comm
    _ = ∑ a, ι ℝ (Pi.single a 1) * ι ℝ ((A * S * Aᵀ) *ᵥ Pi.single a 1) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [key a, map_sum, Finset.mul_sum]
        simp

end Bivector

/-! ### The curve class and the symplectic matrix -/

section Symplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The curve class** `γ = ∑_k a_k ∧ b_k`. -/
noncomputable def curveClass (n : Type*) [Fintype n] [DecidableEq n] : ExteriorAlgebra ℝ (n ⊕ n → ℝ) :=
  ∑ k : n, ι ℝ (Pi.single (Sum.inl k) 1) * ι ℝ (Pi.single (Sum.inr k) 1)

theorem J_mulVec_inl (k : n) :
    J n ℝ *ᵥ (Pi.single (Sum.inl k) 1 : n ⊕ n → ℝ) = Pi.single (Sum.inr k) 1 := by
  ext i
  rcases i with i | i <;> simp [Matrix.J, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Pi.single_apply,
    Matrix.one_apply]

theorem J_mulVec_inr (k : n) :
    J n ℝ *ᵥ (Pi.single (Sum.inr k) 1 : n ⊕ n → ℝ) = -Pi.single (Sum.inl k) 1 := by
  ext i
  rcases i with i | i <;> simp [Matrix.J, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Pi.single_apply,
    Matrix.one_apply]

/-- The bivector of the standard symplectic matrix is twice the curve class. -/
theorem bivec_J : bivec (J n ℝ) = (2 : ℝ) • curveClass n := by
  simp only [bivec, curveClass, Fintype.sum_sum_type, J_mulVec_inl, J_mulVec_inr, map_neg, mul_neg]
  have h : ∀ k : n, -(ι ℝ (Pi.single (Sum.inr k) 1 : n ⊕ n → ℝ) * ι ℝ (Pi.single (Sum.inl k) 1)) =
      ι ℝ (Pi.single (Sum.inl k) 1) * ι ℝ (Pi.single (Sum.inr k) 1) := fun k =>
    neg_eq_of_add_eq_zero_left (ι_add_mul_swap _ _)
  simp only [h, two_smul]

/-- If `M² = −1` and `M` preserves the symplectic form, the circle `cos θ + sin θ·M` is symplectic, in the form
`A J Aᵀ = J`. -/
theorem circle_mul_J_mul_transpose (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hM : M * M = -1)
    (hinv : Mᵀ * J n ℝ * M = J n ℝ) (θ : ℝ) :
    (Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + Real.sin θ • M) * J n ℝ *
      (Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + Real.sin θ • M)ᵀ = J n ℝ := by
  have h1 : M * J n ℝ * Mᵀ = J n ℝ := SymplecticGroup.mem_iff.1 (SymplecticGroup.mem_iff'.2 hinv)
  have h2 : J n ℝ * Mᵀ = -(M * J n ℝ) := by
    have := congrArg (fun X => M * X) h1
    simp only [← Matrix.mul_assoc, hM] at this
    simpa [Matrix.mul_assoc, neg_eq_iff_eq_neg] using this
  have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    transpose_add, transpose_smul, transpose_one, Matrix.mul_assoc]
  rw [h2]
  have h3 : M * -(M * J n ℝ) = J n ℝ := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hM]
    simp
  rw [h3]
  calc Real.cos θ • (Real.cos θ • J n ℝ + Real.sin θ • (M * J n ℝ)) +
        Real.sin θ • (Real.cos θ • -(M * J n ℝ) + Real.sin θ • J n ℝ)
      = (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • J n ℝ := by module
    _ = J n ℝ := by rw [hcs, one_smul]

/-- The Deligne circle of a matrix is the matrix `cos θ + sin θ·M`. -/
theorem deligneCircle_mulVecLin (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (θ : ℝ) :
    deligneCircle M.mulVecLin θ =
      (Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + Real.sin θ • M).mulVecLin := by
  refine LinearMap.ext fun v => ?_
  simp [deligneCircle_apply]

/-- **The curve class is a Hodge class** for every complex structure that preserves the symplectic form. -/
theorem curveClass_mem_hodge (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hM : M * M = -1)
    (hinv : Mᵀ * J n ℝ * M = J n ℝ) : curveClass n ∈ hodgeSubalgebra M.mulVecLin := by
  have h2 : (2 : ℝ) • curveClass n ∈ hodgeSubalgebra M.mulVecLin := by
    rw [← bivec_J]
    intro θ
    rw [deligneCircle_mulVecLin, map_bivec, circle_mul_J_mul_transpose M hM hinv θ]
  have := Subalgebra.smul_mem _ h2 (1 / 2 : ℝ)
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this

/-- The complex structure of the torus `ℂⁿ/(ℤⁿ + Zℤⁿ)`, as a matrix. -/
noncomputable def siegelJ (Z : SiegelUpperHalfSpace n) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im)

/-- **`γ` is a Hodge class of `ℂⁿ/(ℤⁿ + Zℤⁿ)`, for every `Z ∈ ℍ_n`.** -/
theorem curveClass_mem_siegel (Z : SiegelUpperHalfSpace n) :
    curveClass n ∈ hodgeSubalgebra (siegelJ Z).mulVecLin := by
  have hYs : (Z.1.map Complex.im).IsSymm := by
    have h := Z.2.2.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  exact curveClass_mem_hodge _ (complexStructure_mul_self Z.2.2.det_pos.ne'.isUnit)
    (transpose_mul_J_mul_complexStructure (isSymm_map_re Z.2.1) hYs Z.2.2.det_pos.ne'.isUnit)

end Symplectic

/-! ### Divided powers, and Poincaré's formula as a named input -/

section Divided

variable {g : ℕ}

/-- In S47's coordinates the curve class is the sum of the axis classes. -/
theorem curveClass_eq_sum_axisClass : curveClass (Fin g) = ∑ k : Fin g, axisClass k := rfl

/-- **Every divided power `γ^d/d!` is a Hodge class of `ℂ^g/(ℤ^g + Zℤ^g)`, for every `Z ∈ ℍ_g`.** -/
theorem esymmClass_mem_siegel (Z : SiegelUpperHalfSpace (Fin g)) (d : ℕ) :
    esymmClass g d ∈ hodgeSubalgebra (siegelJ Z).mulVecLin := by
  have hγ := curveClass_mem_siegel Z
  rw [curveClass_eq_sum_axisClass] at hγ
  have hpow := Subalgebra.pow_mem _ hγ d
  rw [sum_axisClass_pow] at hpow
  have hne : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have := Subalgebra.smul_mem _ hpow ((d.factorial : ℝ)⁻¹)
  have hcast : (d.factorial : ExteriorAlgebra ℝ (Eg g)) * esymmClass g d =
      (d.factorial : ℝ) • esymmClass g d := by
    rw [Algebra.smul_def]; simp
  rwa [hcast, smul_smul, inv_mul_cancel₀ hne, one_smul] at this

/-- **Poincaré's formula, as a named input, on the Jacobian locus.** `Jac ⊆ ℍ_g` stands for the period matrices of
Jacobians of curves of genus `g`, and `Alg Z` for the classes of algebraic cycles on `ℂ^g/(ℤ^g + Zℤ^g)`. For `Z ∈ Jac`,
the image `W_{g−d}` of the `(g − d)`-th symmetric power of the curve has class `γ^d/d!` (in homology degree `2d`), so
each divided power lies in `Alg Z`. Off the Jacobian locus this is not Poincaré's theorem: for a very general
principally polarised abelian variety of dimension `≥ 4` the class `γ^{g−1}/(g−1)!` is claimed not to be algebraic over
`ℤ` (Engel–de Gaay Fortman–Schreieder, preprint, unrefereed as of November 2026). Witnesses: `TauTrack.CyclesOnTori.poincareFormula_top`,
`TauTrack.CyclesOnTori.not_poincareFormula_bot`. (S51 stage 15 tied the input to `Jac`, finding F1 of `docs/batches/S51-inputs.md`.) -/
def PoincareFormula (g : ℕ) (Jac : Set (SiegelUpperHalfSpace (Fin g)))
    (Alg : SiegelUpperHalfSpace (Fin g) → AddSubgroup (ExteriorAlgebra ℝ (Eg g))) : Prop :=
  ∀ Z ∈ Jac, ∀ d, esymmClass g d ∈ Alg Z

/-- Under Poincaré's formula, at a point `Z` of the Jacobian locus the integral span of the classes `γ^d/d!` consists
of classes that are algebraic and Hodge. The algebraic half is the input `PoincareFormula` itself; the Hodge half is
the unconditional `esymmClass_mem_siegel`. -/
theorem poincare_span_le {Jac : Set (SiegelUpperHalfSpace (Fin g))}
    {Alg : SiegelUpperHalfSpace (Fin g) → AddSubgroup (ExteriorAlgebra ℝ (Eg g))} (h : PoincareFormula g Jac Alg)
    {Z : SiegelUpperHalfSpace (Fin g)} (hZ : Z ∈ Jac) :
    AddSubgroup.closure (Set.range (esymmClass g)) ≤
      Alg Z ⊓ (hodgeSubalgebra (siegelJ Z).mulVecLin).toSubring.toAddSubgroup := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨d, rfl⟩
  exact ⟨h Z hZ d, esymmClass_mem_siegel Z d⟩

end Divided

end TauTrack.CyclesOnTori
