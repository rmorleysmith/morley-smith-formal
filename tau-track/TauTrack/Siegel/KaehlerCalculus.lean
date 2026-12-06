module

public import TauTrack.Siegel.Kaehler
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# The Kähler structure of the Siegel upper half-space: the derivatives

`Kaehler.lean` defines, by formulas, the tangent action of `Sp(2n, ℝ)`, the derivative of the
Kähler form and the Hessian of the potential, and proves the algebraic identities between them.
This file proves that those formulas are the derivatives they are named after. All derivatives
are taken along lines `t ↦ Z + tW`, which is enough because every function involved is a
rational function of the entries.

* `hasDerivAt_matrix_inv`: `d/dt (f t)⁻¹ = −(f t)⁻¹ f'(t) (f t)⁻¹`.
* `hasDerivAt_act`: the derivative of `Z ↦ (AZ + B)(CZ + D)⁻¹` in the direction `U` is
  `(CZ + D)⁻ᵀ U (CZ + D)⁻¹`, and the derivative is complex: the action is holomorphic.
* `hasDerivAt_kaehlerForm`: the derivative of `ω(U, V)` in the direction `W` is `dKaehlerForm`.
  With `dKaehlerForm_cyclic` this is `dω = 0`.
* `hasDerivAt_potential`, `hasDerivAt_dPotential`: the first and second derivatives of
  `−log det Im Z`. With `metricForm_eq_hessForm` this is `g = 4 Re ∂∂̄(−log det Im Z)`.

Together with `hermForm_self_pos` and `hermForm_act` this is the statement that
`tr(Y⁻¹ dZ Y⁻¹ dZ̄)` is a Kähler metric on `ℍ_n`, invariant under `Sp(2n, ℝ)`, with potential
`−log det Y`.

Batch S11(e) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Derivatives of matrix-valued functions of one variable -/

section MatrixDeriv

open scoped Matrix.Norms.Operator

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The derivative of the inverse of a matrix-valued function. -/
theorem hasDerivAt_matrix_inv {f : 𝕜 → Matrix n n 𝕜} {f' : Matrix n n 𝕜} {x : 𝕜}
    (hf : HasDerivAt f f' x) (hx : IsUnit (f x).det) :
    HasDerivAt (fun t => (f t)⁻¹) (-((f x)⁻¹ * f' * (f x)⁻¹)) x := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hx
  have h2 : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜) ↑u⁻¹ ↑u⁻¹) (f x) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have h3 := h2.comp_hasDerivAt x hf
  have e : (fun t : 𝕜 => (f t)⁻¹) = Ring.inverse ∘ f := by
    funext t; simp [Matrix.nonsing_inv_eq_ringInverse]
  have e' : (f x)⁻¹ = ((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have h4 : (-((ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜)) ↑u⁻¹) ↑u⁻¹) f' =
      -(((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) * f' *
        ((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)) := by
    simp [ContinuousLinearMap.mulLeftRight_apply]
  rw [e, e', ← h4]
  exact h3

/-- The derivative of the trace of a matrix-valued function. -/
theorem hasDerivAt_matrix_trace {f : 𝕜 → Matrix n n 𝕜} {f' : Matrix n n 𝕜} {x : 𝕜}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => (f t).trace) f'.trace x :=
  ((Matrix.traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.hasFDerivAt (x := f x)).comp_hasDerivAt
    x hf

/-- The derivative of an entry of a matrix-valued function. -/
theorem hasDerivAt_matrix_entry {f : 𝕜 → Matrix n n 𝕜} {f' : Matrix n n 𝕜} {x : 𝕜}
    (hf : HasDerivAt f f' x) (i j : n) : HasDerivAt (fun t => f t i j) (f' i j) x :=
  ((Matrix.entryLinearMap 𝕜 𝕜 i j).toContinuousLinearMap.hasFDerivAt (x := f x)).comp_hasDerivAt
    x hf

/-- The line `t ↦ Y + tW` has derivative `W`. -/
theorem hasDerivAt_line (Y W : Matrix n n 𝕜) (x : 𝕜) :
    HasDerivAt (fun t : 𝕜 => Y + t • W) W x := by
  have h := ((hasDerivAt_id x).smul_const W).const_add Y
  rw [one_smul] at h
  exact h

/-- The derivative of `tr(P A P B)` for `P = (Y + tW)⁻¹`. -/
theorem hasDerivAt_trace_four {Y : Matrix n n 𝕜} (hY : IsUnit Y.det) (W A B : Matrix n n 𝕜) :
    HasDerivAt (fun t : 𝕜 => ((Y + t • W)⁻¹ * A * (Y + t • W)⁻¹ * B).trace)
      (-(Y⁻¹ * W * Y⁻¹ * A * Y⁻¹ * B).trace - (Y⁻¹ * A * Y⁻¹ * W * Y⁻¹ * B).trace) 0 := by
  have h0 : Y + (0 : 𝕜) • W = Y := by simp
  have hP : HasDerivAt (fun t : 𝕜 => (Y + t • W)⁻¹) (-(Y⁻¹ * W * Y⁻¹)) 0 := by
    have h := hasDerivAt_matrix_inv (hasDerivAt_line Y W 0) (by rwa [h0])
    rwa [h0] at h
  have h := hasDerivAt_matrix_trace (((hP.mul_const A).mul hP).mul_const B)
  simp only [h0] at h
  convert h using 1
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, trace_add, trace_neg,
    Matrix.mul_assoc]
  ring

/-- The derivative of `tr(P B)` for `P = (Y + tW)⁻¹`. -/
theorem hasDerivAt_trace_two {Y : Matrix n n 𝕜} (hY : IsUnit Y.det) (W B : Matrix n n 𝕜) :
    HasDerivAt (fun t : 𝕜 => ((Y + t • W)⁻¹ * B).trace) (-(Y⁻¹ * W * Y⁻¹ * B).trace) 0 := by
  have h0 : Y + (0 : 𝕜) • W = Y := by simp
  have hP : HasDerivAt (fun t : 𝕜 => (Y + t • W)⁻¹) (-(Y⁻¹ * W * Y⁻¹)) 0 := by
    have h := hasDerivAt_matrix_inv (hasDerivAt_line Y W 0) (by rwa [h0])
    rwa [h0] at h
  have h := hasDerivAt_matrix_trace (hP.mul_const B)
  convert h using 1
  simp only [Matrix.neg_mul, trace_neg]

end MatrixDeriv

/-- **Jacobi's formula on a line**: `d/dt det(Y + tW) = det Y · tr(Y⁻¹ W)` at `t = 0`. -/
theorem hasDerivAt_det_line {Y : Matrix n n ℝ} (hY : IsUnit Y.det) (W : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => (Y + t • W).det) (Y.det * (Y⁻¹ * W).trace) 0 := by
  set p : Polynomial ℝ :=
    (det (1 + (Polynomial.X : Polynomial ℝ) • (Y⁻¹ * W).map Polynomial.C)).divX.divX with hp
  have e : (fun t : ℝ => (Y + t • W).det) =
      fun t : ℝ => Y.det * (1 + (Y⁻¹ * W).trace * t + p.eval t * t ^ 2) := by
    funext t
    have h : Y + t • W = Y * (1 + t • (Y⁻¹ * W)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hY, Matrix.one_mul]
    rw [h, det_mul, det_one_add_smul]
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => 1 + (Y⁻¹ * W).trace * t + p.eval t * t ^ 2)
      ((Y⁻¹ * W).trace) 0 := by
    have ha := ((hasDerivAt_id (0 : ℝ)).const_mul (Y⁻¹ * W).trace).const_add 1
    have hb := (p.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))
    have h := ha.add hb
    convert h using 1
    · funext t; simp
    · simp
  exact h1.const_mul _

/-! ## The action of the symplectic group is holomorphic, with derivative `tangentAct` -/

/-- `A − (γZ) C = (CZ + D)⁻ᵀ` for `γ = (A B; C D)` symplectic and `Z` symmetric. -/
theorem sub_act_mul_eq {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    cx M.toBlocks₁₁ - act M Z * cx M.toBlocks₂₁ = ((den M Z)⁻¹)ᵀ := by
  obtain ⟨r1, r2, r3⟩ := block_relations hM
  have hdet : IsUnit (den M Z).det := (isUnit_iff_isUnit_det _).mp (isUnit_den hM hZ)
  have r3' : (cx M.toBlocks₂₂)ᵀ * cx M.toBlocks₁₁ - (cx M.toBlocks₁₂)ᵀ * cx M.toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose r3
  have hs : act M Z = ((den M Z)⁻¹)ᵀ * (num M Z)ᵀ := by
    have h := (isSiegel_act hM hZ).1.eq
    rw [act, transpose_mul] at h
    exact h.symm
  have hk : (den M Z)ᵀ * cx M.toBlocks₁₁ - (num M Z)ᵀ * cx M.toBlocks₂₁ = 1 := by
    calc (den M Z)ᵀ * cx M.toBlocks₁₁ - (num M Z)ᵀ * cx M.toBlocks₂₁
        = Zᵀ * ((cx M.toBlocks₂₁)ᵀ * cx M.toBlocks₁₁ - (cx M.toBlocks₁₁)ᵀ * cx M.toBlocks₂₁)
            + ((cx M.toBlocks₂₂)ᵀ * cx M.toBlocks₁₁ - (cx M.toBlocks₁₂)ᵀ * cx M.toBlocks₂₁) := by
          simp only [num, den, transpose_add, transpose_mul]; noncomm_ring
      _ = 1 := by rw [r3', r1]; simp
  have e1 : ((den M Z)⁻¹)ᵀ * (den M Z)ᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ hdet, transpose_one]
  calc cx M.toBlocks₁₁ - act M Z * cx M.toBlocks₂₁
      = (((den M Z)⁻¹)ᵀ * (den M Z)ᵀ) * cx M.toBlocks₁₁
          - ((den M Z)⁻¹)ᵀ * (num M Z)ᵀ * cx M.toBlocks₂₁ := by rw [e1, Matrix.one_mul, hs]
    _ = ((den M Z)⁻¹)ᵀ * ((den M Z)ᵀ * cx M.toBlocks₁₁ - (num M Z)ᵀ * cx M.toBlocks₂₁) := by
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = ((den M Z)⁻¹)ᵀ := by rw [hk, Matrix.mul_one]

open scoped Matrix.Norms.Operator in
/-- **The action of `Sp(2n, ℝ)` on `ℍ_n` is holomorphic, with derivative `tangentAct`**: every
entry of `t ↦ γ(Z + tU)`, `t ∈ ℂ`, is complex differentiable at `0`, with derivative the entry
of `(CZ + D)⁻ᵀ U (CZ + D)⁻¹`. -/
theorem hasDerivAt_act {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) (U : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun t : ℂ => act M (Z + t • U) i j) (tangentAct M Z U i j) 0 := by
  have hdet : IsUnit (den M Z).det := (isUnit_iff_isUnit_det _).mp (isUnit_den hM hZ)
  have h0 : Z + (0 : ℂ) • U = Z := by simp
  have hl := hasDerivAt_line Z U (0 : ℂ)
  have hnum : HasDerivAt (fun t : ℂ => num M (Z + t • U)) (cx M.toBlocks₁₁ * U) 0 :=
    (hl.const_mul (cx M.toBlocks₁₁)).add_const (cx M.toBlocks₁₂)
  have hden : HasDerivAt (fun t : ℂ => den M (Z + t • U)) (cx M.toBlocks₂₁ * U) 0 :=
    (hl.const_mul (cx M.toBlocks₂₁)).add_const (cx M.toBlocks₂₂)
  have hinv := hasDerivAt_matrix_inv hden (by rwa [h0])
  have h := hasDerivAt_matrix_entry (hnum.mul hinv) i j
  simp only [h0] at h
  have key : cx M.toBlocks₁₁ * U * (den M Z)⁻¹ +
      num M Z * -((den M Z)⁻¹ * (cx M.toBlocks₂₁ * U) * (den M Z)⁻¹) = tangentAct M Z U := by
    unfold tangentAct
    rw [← sub_act_mul_eq hM hZ, act]
    simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  rw [← key]
  exact h

/-! ## The Kähler form is closed -/

theorem map_im_add_smul (Z W : Matrix n n ℂ) (t : ℝ) :
    (Z + t • W).map Complex.im = Z.map Complex.im + t • W.map Complex.im := by
  ext i j; simp

/-- **The derivative of the Kähler form** `ω(U, V)` in the direction `W` is `dKaehlerForm`.
By `dKaehlerForm_cyclic` its cyclic sum vanishes, which is `dω = 0`. -/
theorem hasDerivAt_kaehlerForm {Z : Matrix n n ℂ} (hZ : IsUnit (Z.map Complex.im).det)
    (W U V : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => kaehlerForm ((Z + t • W).map Complex.im) U V)
      (dKaehlerForm (Z.map Complex.im) W U V) 0 := by
  have h1 := hasDerivAt_trace_four hZ (W.map Complex.im) (U.map Complex.re) (V.map Complex.im)
  have h2 := hasDerivAt_trace_four hZ (W.map Complex.im) (U.map Complex.im) (V.map Complex.re)
  have h := h1.sub h2
  simp only [kaehlerForm, map_im_add_smul]
  convert h using 1
  simp only [dKaehlerForm]
  ring

/-- **The Kähler form of the Siegel upper half-space is closed**, stated without auxiliary
definitions. At every point `Z` with `Im Z` invertible and for all directions `W, U, V`, the
three derivatives `D_W ω(U, V)`, `D_U ω(V, W)`, `D_V ω(W, U)` exist and add up to zero. For a
2-form on an open subset of a vector space this sum is `dω(W, U, V)`. -/
theorem kaehlerForm_closed {Z : Matrix n n ℂ} (hZ : IsUnit (Z.map Complex.im).det)
    (W U V : Matrix n n ℂ) :
    ∃ a b c : ℝ,
      HasDerivAt (fun t : ℝ => kaehlerForm ((Z + t • W).map Complex.im) U V) a 0 ∧
      HasDerivAt (fun t : ℝ => kaehlerForm ((Z + t • U).map Complex.im) V W) b 0 ∧
      HasDerivAt (fun t : ℝ => kaehlerForm ((Z + t • V).map Complex.im) W U) c 0 ∧
      a + b + c = 0 :=
  ⟨_, _, _, hasDerivAt_kaehlerForm hZ W U V, hasDerivAt_kaehlerForm hZ U V W,
    hasDerivAt_kaehlerForm hZ V W U, dKaehlerForm_cyclic _ W U V⟩

/-- The derivative of the Riemannian metric `g(U, V)` in the direction `W`. -/
theorem hasDerivAt_metricForm {Z : Matrix n n ℂ} (hZ : IsUnit (Z.map Complex.im).det)
    (W U V : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => metricForm ((Z + t • W).map Complex.im) U V)
      (-((Z.map Complex.im)⁻¹ * W.map Complex.im * (Z.map Complex.im)⁻¹ * U.map Complex.re *
            (Z.map Complex.im)⁻¹ * V.map Complex.re).trace
        - ((Z.map Complex.im)⁻¹ * U.map Complex.re * (Z.map Complex.im)⁻¹ * W.map Complex.im *
            (Z.map Complex.im)⁻¹ * V.map Complex.re).trace
        + (-((Z.map Complex.im)⁻¹ * W.map Complex.im * (Z.map Complex.im)⁻¹ * U.map Complex.im *
            (Z.map Complex.im)⁻¹ * V.map Complex.im).trace
        - ((Z.map Complex.im)⁻¹ * U.map Complex.im * (Z.map Complex.im)⁻¹ * W.map Complex.im *
            (Z.map Complex.im)⁻¹ * V.map Complex.im).trace)) 0 := by
  have h1 := hasDerivAt_trace_four hZ (W.map Complex.im) (U.map Complex.re) (V.map Complex.re)
  have h2 := hasDerivAt_trace_four hZ (W.map Complex.im) (U.map Complex.im) (V.map Complex.im)
  have h := h1.add h2
  simp only [metricForm, map_im_add_smul]
  exact h

/-! ## The potential -/

/-- The derivative of the potential `−log det Im Z` in the direction `V`:
`−tr((Im Z)⁻¹ Im V)`. -/
noncomputable def dPotential (Z V : Matrix n n ℂ) : ℝ :=
  -((Z.map Complex.im)⁻¹ * V.map Complex.im).trace

/-- **The first derivative of the potential.** -/
theorem hasDerivAt_potential {Z : Matrix n n ℂ} (hZ : 0 < detIm Z) (V : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => potential (Z + t • V)) (dPotential Z V) 0 := by
  have hu : IsUnit (Z.map Complex.im).det := hZ.ne'.isUnit
  have hd := hasDerivAt_det_line hu (V.map Complex.im)
  have hne : (Z.map Complex.im).det ≠ 0 := hZ.ne'
  have h0 : (Z.map Complex.im + (0 : ℝ) • V.map Complex.im).det ≠ 0 := by
    simpa using hne
  have h := (hd.log h0).neg
  simp only [potential, detIm, map_im_add_smul]
  convert h using 1
  simp only [dPotential, zero_smul, add_zero]
  field_simp

/-- **The second derivative of the potential** is `hessForm`. -/
theorem hasDerivAt_dPotential {Z : Matrix n n ℂ} (hZ : IsUnit (Z.map Complex.im).det)
    (U V : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => dPotential (Z + s • U) V) (hessForm (Z.map Complex.im) U V) 0 := by
  have h := (hasDerivAt_trace_two hZ (U.map Complex.im) (V.map Complex.im)).neg
  simp only [dPotential, map_im_add_smul]
  convert h using 1
  simp only [hessForm, neg_neg]

end TauTrack.Siegel
