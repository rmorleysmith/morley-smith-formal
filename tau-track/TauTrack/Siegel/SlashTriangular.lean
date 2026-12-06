module

public import TauTrack.Siegel.Form
import Mathlib.Tactic

/-!
# The slash action of a block triangular symplectic matrix

Let `M = (A B; 0 D)` be a real symplectic matrix with vanishing lower left block. Then
`A Dᵀ = 1` and `B Aᵀ` is symmetric (`triangular_relations`), so

  `M · Z = (A Z + B) Aᵀ`,  `det (C Z + D) = det D`

(`act_of_toBlocks₂₁`, `j_of_toBlocks₂₁`): the action is affine in `Z`, and the automorphy factor
is constant. Consequently the slash `F ∣[k] M` of a holomorphic function is holomorphic
(`isHolomorphic_slash_of_toBlocks₂₁`), and the slash of a function bounded at infinity is bounded
at infinity (`isBoundedAtInfinity_slash_of_toBlocks₂₁`).

For the second statement: `Im (M · Z) = A Y Aᵀ` with `Y = Im Z`. Choose `t` with `DᵀD ≤ t · 1`
(`exists_posSemidef_smul_one_sub`, by the Cauchy–Schwarz inequality). If `Y ≥ c t · 1` with
`c ≥ 0`, then `A Y Aᵀ − c · 1 = A (Y − c t) Aᵀ + c · A (t − DᵀD) Aᵀ ≥ 0`, using `A DᵀD Aᵀ = 1`.

Neither statement holds for a general symplectic `M` in place of a triangular one: boundedness
on a region `Im Z ≥ c` is not preserved.

Batch S18(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every real square matrix `P` there is `t` with `PᵀP ≤ t · 1`. -/
theorem exists_posSemidef_smul_one_sub (P : Matrix n n ℝ) :
    ∃ t : ℝ, (t • (1 : Matrix n n ℝ) - Pᵀ * P).PosSemidef := by
  refine ⟨∑ i, ∑ j, P i j ^ 2, PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
      transpose_one, transpose_mul, transpose_transpose]
  · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ (∑ i, ∑ j, P i j ^ 2) * (x ⬝ᵥ x) := by
      simp only [dotProduct, mulVec]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (∑ j, P i j * x j) * (∑ j, P i j * x j) = (∑ j, P i j * x j) ^ 2 := by ring
        _ ≤ (∑ j, P i j ^ 2) * ∑ j, x j ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => P i j) x
        _ = (∑ j, P i j ^ 2) * ∑ j, x j * x j := by simp only [pow_two]
    linarith

/-- The block relations of a symplectic matrix `(A B; 0 D)`: `A Dᵀ = 1` and `A Bᵀ = B Aᵀ`. -/
theorem triangular_relations {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    (hC : M.toBlocks₂₁ = 0) :
    M.toBlocks₁₁ * M.toBlocks₂₂ᵀ = 1 ∧
      M.toBlocks₁₁ * M.toBlocks₁₂ᵀ = M.toBlocks₁₂ * M.toBlocks₁₁ᵀ := by
  have h : fromBlocks M.toBlocks₁₁ᵀ M.toBlocks₂₁ᵀ M.toBlocks₁₂ᵀ M.toBlocks₂₂ᵀ ∈
      symplecticGroup n ℝ := by
    rw [← fromBlocks_transpose, fromBlocks_toBlocks]
    exact SymplecticGroup.transpose_mem hM
  obtain ⟨r1, -, r3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  simp only [transpose_transpose] at r1 r3
  rw [hC, transpose_zero, Matrix.mul_zero, sub_zero] at r3
  exact ⟨r3, r1⟩

theorem j_of_toBlocks₂₁ {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hC : M.toBlocks₂₁ = 0)
    (Z : Matrix n n ℂ) : j M Z = (cx M.toBlocks₂₂).det := by
  rw [j, den, hC, cx_zero, Matrix.zero_mul, zero_add]

/-- `(A B; 0 D) · Z = (A Z + B) Aᵀ`. -/
theorem act_of_toBlocks₂₁ {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    (hC : M.toBlocks₂₁ = 0) (Z : Matrix n n ℂ) :
    act M Z = (cx M.toBlocks₁₁ * Z + cx M.toBlocks₁₂) * (cx M.toBlocks₁₁)ᵀ := by
  obtain ⟨hAD, -⟩ := triangular_relations hM hC
  have hDA : M.toBlocks₂₂ * M.toBlocks₁₁ᵀ = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose hAD
  have hinv : (cx M.toBlocks₂₂)⁻¹ = (cx M.toBlocks₁₁)ᵀ :=
    inv_eq_right_inv (by rw [← cx_transpose, ← cx_mul, hDA, cx_one])
  rw [act, num, den, hC, cx_zero, Matrix.zero_mul, zero_add, hinv]

/-- `Im ((A B; 0 D) · Z) = A (Im Z) Aᵀ`. -/
theorem map_im_act_of_toBlocks₂₁ {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    (hC : M.toBlocks₂₁ = 0) (Z : Matrix n n ℂ) :
    (act M Z).map Complex.im = M.toBlocks₁₁ * Z.map Complex.im * M.toBlocks₁₁ᵀ := by
  rw [act_of_toBlocks₂₁ hM hC]
  ext i j
  simp [Matrix.mul_apply, Matrix.add_apply, cx, Finset.sum_mul]

/-! ## Holomorphy -/

/-- `X ↦ (A X + B) Aᵀ` on arrays of complex numbers. -/
noncomputable def triFun (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (X : n → n → ℂ) : n → n → ℂ :=
  fun i j => ((cx M.toBlocks₁₁ * Matrix.of X + cx M.toBlocks₁₂) * (cx M.toBlocks₁₁)ᵀ) i j

theorem symPart_triFun {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    (hC : M.toBlocks₂₁ = 0) (X : n → n → ℂ) :
    symPart (Matrix.of (triFun M X)) = act M (symPart (Matrix.of X)) := by
  obtain ⟨-, hAB⟩ := triangular_relations hM hC
  have hsym : cx M.toBlocks₁₁ * (cx M.toBlocks₁₂)ᵀ = cx M.toBlocks₁₂ * (cx M.toBlocks₁₁)ᵀ := by
    rw [← cx_transpose, ← cx_mul, hAB, cx_mul, cx_transpose]
  have h0 : Matrix.of (triFun M X) =
      (cx M.toBlocks₁₁ * Matrix.of X + cx M.toBlocks₁₂) * (cx M.toBlocks₁₁)ᵀ := rfl
  have hNt : ((cx M.toBlocks₁₁ * Matrix.of X + cx M.toBlocks₁₂) * (cx M.toBlocks₁₁)ᵀ)ᵀ =
      (cx M.toBlocks₁₁ * (Matrix.of X)ᵀ + cx M.toBlocks₁₂) * (cx M.toBlocks₁₁)ᵀ := by
    rw [transpose_mul, transpose_transpose, transpose_add, transpose_mul, Matrix.mul_add, hsym,
      Matrix.add_mul, Matrix.mul_assoc]
  rw [act_of_toBlocks₂₁ hM hC, h0, symPart, symPart, hNt, ← Matrix.add_mul, ← Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_add]
  congr 1
  module

theorem triFun_mem_domain {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    (hC : M.toBlocks₂₁ = 0) {X : n → n → ℂ} (hX : X ∈ domain n) : triFun M X ∈ domain n := by
  change IsSiegel (symPart (Matrix.of (triFun M X)))
  rw [symPart_triFun hM hC]
  exact isSiegel_act hM hX

theorem differentiable_triFun (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    Differentiable ℂ (triFun M : (n → n → ℂ) → n → n → ℂ) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => ?_
  simp only [triFun, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, transpose_apply]
  fun_prop

/-- **The slash of a holomorphic function by a block triangular symplectic matrix is
holomorphic.** -/
theorem isHolomorphic_slash_of_toBlocks₂₁ (k : ℤ) (M : symplecticGroup n ℝ)
    (hC : M.1.toBlocks₂₁ = 0) {F : SiegelUpperHalfSpace n → ℂ} (hF : IsHolomorphic F) :
    IsHolomorphic (slash k M F) := by
  have hcomp : DifferentiableOn ℂ
      (fun X => (cx M.1.toBlocks₂₂).det ^ (-k) * (extend F ∘ triFun M.1) X) (domain n) :=
    (hF.comp (differentiable_triFun M.1).differentiableOn
      fun X hX => triFun_mem_domain M.2 hC hX).const_mul _
  refine hcomp.congr fun X hX => ?_
  rw [extend_apply hX, Function.comp_apply, extend_apply (triFun_mem_domain M.2 hC hX)]
  have key : ∀ Z : SiegelUpperHalfSpace n,
      slash k M F Z = (cx M.1.toBlocks₂₂).det ^ (-k) * F (M • Z) := fun Z => by
    rw [slash_apply, j_of_toBlocks₂₁ hC]
  refine (key ⟨_, hX⟩).trans ?_
  congr 2
  exact Subtype.ext (symPart_triFun M.2 hC X).symm

/-! ## Boundedness -/

/-- **The slash of a function bounded at infinity by a block triangular symplectic matrix is
bounded at infinity.** -/
theorem isBoundedAtInfinity_slash_of_toBlocks₂₁ (k : ℤ) (M : symplecticGroup n ℝ)
    (hC : M.1.toBlocks₂₁ = 0) {F : SiegelUpperHalfSpace n → ℂ} (hF : IsBoundedAtInfinity F) :
    IsBoundedAtInfinity (slash k M F) := by
  obtain ⟨c₀, B₀, hB⟩ := hF
  obtain ⟨hAD, -⟩ := triangular_relations M.2 hC
  obtain ⟨t, ht⟩ := exists_posSemidef_smul_one_sub M.1.toBlocks₂₂
  have hDA : M.1.toBlocks₂₂ * M.1.toBlocks₁₁ᵀ = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose hAD
  have h3 : M.1.toBlocks₁₁ * (M.1.toBlocks₂₂ᵀ * M.1.toBlocks₂₂) * M.1.toBlocks₁₁ᵀ = 1 := by
    rw [← Matrix.mul_assoc, hAD, Matrix.one_mul, hDA]
  refine ⟨max c₀ 0 * t, ‖(cx M.1.toBlocks₂₂).det ^ (-k)‖ * B₀, fun Z hZ => ?_⟩
  rw [slash_apply, norm_mul, j_of_toBlocks₂₁ hC]
  refine mul_le_mul_of_nonneg_left (hB _ ?_) (norm_nonneg _)
  refine posSemidef_sub_of_le (le_max_left c₀ 0) ?_
  change ((act M.1 Z.1).map Complex.im - max c₀ 0 • (1 : Matrix n n ℝ)).PosSemidef
  rw [map_im_act_of_toBlocks₂₁ M.2 hC]
  have e : M.1.toBlocks₁₁ * Z.1.map Complex.im * M.1.toBlocks₁₁ᵀ - max c₀ 0 • (1 : Matrix n n ℝ) =
      M.1.toBlocks₁₁ * (Z.1.map Complex.im - (max c₀ 0 * t) • (1 : Matrix n n ℝ)) *
          M.1.toBlocks₁₁ᵀ +
        M.1.toBlocks₁₁ * (max c₀ 0 • (t • (1 : Matrix n n ℝ) -
          M.1.toBlocks₂₂ᵀ * M.1.toBlocks₂₂)) * M.1.toBlocks₁₁ᵀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.sub_mul, h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    module
  rw [e]
  have hA := fun (P : Matrix n n ℝ) (hP : P.PosSemidef) =>
    hP.mul_mul_conjTranspose_same M.1.toBlocks₁₁
  simp only [conjTranspose_eq_transpose_of_trivial] at hA
  exact (hA _ hZ).add (hA _ (ht.smul (le_max_right c₀ 0)))

end TauTrack.Siegel
