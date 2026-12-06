module

public import TauTrack.Siegel.Petersson
public import TauTrack.Siegel.Equivariance
public import TauTrack.Siegel.ThetaInversionGeneral
import Mathlib.Tactic

/-!
# The Kähler structure of the Siegel upper half-space: the algebra

The Siegel upper half-space `ℍ_n` is an open subset of the complex vector space of symmetric
matrices, so its tangent space at every point is that vector space, and its complex structure is
multiplication by `i`. At a point `Z = X + iY` put

  `h_Z(U, V) = tr(Y⁻¹ U Y⁻¹ Vᴴ)`.

This file proves the pointwise (algebraic) part of the statement that `h` is a Kähler metric
invariant under `Sp(2n, ℝ)`:

* `hermForm_conj`, `hermForm_self_pos`: `h` is Hermitian and positive definite.
* `hermForm_act`: `h` is invariant under `Sp(2n, ℝ)`, acting on tangent vectors by
  `U ↦ (CZ + D)⁻ᵀ U (CZ + D)⁻¹` (`tangentAct`).
* `hermForm_eq`: on symmetric matrices `h = g − iω`, with `g` (`metricForm`) the Riemannian
  metric and `ω` (`kaehlerForm`) the Kähler form; `ω(U, V) = g(iU, V)`
  (`kaehlerForm_eq_metricForm`).
* `dKaehlerForm_cyclic`: the cyclic sum of the derivative of `ω` vanishes. This is `dω = 0`.
* `metricForm_eq_hessForm`, `kaehlerForm_eq_hessForm`: `g` and `ω` in terms of the Hessian
  `hessForm` of the potential `−log det Y`.
* `potential_act`: `−log det Im(γZ) = −log det Im Z + log |det(CZ + D)|²`.

That `tangentAct`, `dKaehlerForm` and `hessForm` are the derivatives they are named after is
proved in `KaehlerCalculus.lean`.

Batch S11(e) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder ComplexConjugate

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Real matrices inside complex matrices, continued -/

theorem cx_inv {Y : Matrix n n ℝ} (hY : IsUnit Y.det) : cx Y⁻¹ = (cx Y)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← cx_mul, mul_nonsing_inv _ hY, cx_one]

theorem trace_cx (A : Matrix n n ℝ) : (cx A).trace = (A.trace : ℂ) := by
  simp [Matrix.trace, cx]

theorem conjTranspose_eq_of_isSymm {V : Matrix n n ℂ} (hV : V.IsSymm) :
    Vᴴ = cx (V.map Complex.re) - Complex.I • cx (V.map Complex.im) := by
  ext i j
  have hji : V j i = V i j := by simpa using congrFun (congrFun hV i) j
  change star (V j i) = ((V i j).re : ℂ) - Complex.I * ((V i j).im : ℂ)
  rw [hji]
  apply Complex.ext <;> simp

theorem map_re_I_smul (U : Matrix n n ℂ) :
    (Complex.I • U).map Complex.re = -U.map Complex.im := by
  ext i j; simp

theorem map_im_I_smul (U : Matrix n n ℂ) :
    (Complex.I • U).map Complex.im = U.map Complex.re := by
  ext i j; simp

theorem transpose_conjTranspose_comm (A : Matrix n n ℂ) : (Aᵀ)ᴴ = (Aᴴ)ᵀ := rfl

/-! ## The Hermitian form -/

/-- The Hermitian form `h(U, V) = tr(Y⁻¹ U Y⁻¹ Vᴴ)` on the tangent space of `ℍ_n` at a point
with imaginary part `Y`. -/
noncomputable def hermForm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) : ℂ :=
  (cx Y⁻¹ * U * cx Y⁻¹ * Vᴴ).trace

theorem hermForm_add_left (Y : Matrix n n ℝ) (U U' V : Matrix n n ℂ) :
    hermForm Y (U + U') V = hermForm Y U V + hermForm Y U' V := by
  simp only [hermForm, Matrix.mul_add, Matrix.add_mul, trace_add]

theorem hermForm_smul_left (Y : Matrix n n ℝ) (c : ℂ) (U V : Matrix n n ℂ) :
    hermForm Y (c • U) V = c * hermForm Y U V := by
  simp only [hermForm, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem hermForm_add_right (Y : Matrix n n ℝ) (U V V' : Matrix n n ℂ) :
    hermForm Y U (V + V') = hermForm Y U V + hermForm Y U V' := by
  simp only [hermForm, conjTranspose_add, Matrix.mul_add, trace_add]

theorem hermForm_smul_right (Y : Matrix n n ℝ) (c : ℂ) (U V : Matrix n n ℂ) :
    hermForm Y U (c • V) = conj c * hermForm Y U V := by
  simp only [hermForm, conjTranspose_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rfl

theorem cx_inv_conjTranspose {Y : Matrix n n ℝ} (hY : Y.IsSymm) : (cx Y⁻¹)ᴴ = cx Y⁻¹ := by
  rw [cx_conjTranspose, ← cx_transpose, transpose_nonsing_inv, hY.eq]

/-- `h` is Hermitian. -/
theorem hermForm_conj {Y : Matrix n n ℝ} (hY : Y.IsSymm) (U V : Matrix n n ℂ) :
    conj (hermForm Y U V) = hermForm Y V U := by
  have h : (cx Y⁻¹ * U * cx Y⁻¹ * Vᴴ)ᴴ = (V * cx Y⁻¹ * Uᴴ) * cx Y⁻¹ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, cx_inv_conjTranspose hY,
      Matrix.mul_assoc]
  change star (cx Y⁻¹ * U * cx Y⁻¹ * Vᴴ).trace = _
  rw [← trace_conjTranspose, h, trace_mul_comm, hermForm]
  simp only [Matrix.mul_assoc]

/-- **`h` is positive definite**: `h(U, U) > 0` for `U ≠ 0`, when `Y` is positive definite. In
the order of `ℂ` this says that `h(U, U)` is real and positive. -/
theorem hermForm_self_pos {Y : Matrix n n ℝ} (hY : Y.PosDef) {U : Matrix n n ℂ} (hU : U ≠ 0) :
    0 < hermForm Y U U := by
  obtain ⟨S, R, hRS, hSR, hSS⟩ := exists_mul_transpose_of_posDef hY.inv
  have hP : cx Y⁻¹ = cx S * (cx S)ᴴ := by
    rw [cx_conjTranspose, ← cx_transpose, ← cx_mul, hSS]
  have e : hermForm Y U U = (((cx S)ᴴ * U * cx S) * ((cx S)ᴴ * U * cx S)ᴴ).trace := by
    rw [hermForm, hP]
    have h1 : cx S * (cx S)ᴴ * U * (cx S * (cx S)ᴴ) * Uᴴ =
        cx S * ((cx S)ᴴ * U * cx S * ((cx S)ᴴ * Uᴴ)) := by simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_comm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  refine lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg (Ne.symm ?_)
  rw [Ne, trace_mul_conjTranspose_self_eq_zero_iff]
  intro h0
  apply hU
  have e1 : (cx R)ᴴ * (cx S)ᴴ = 1 := by
    rw [← conjTranspose_mul, ← cx_mul, hSR, cx_one, conjTranspose_one]
  have e2 : cx S * cx R = 1 := by rw [← cx_mul, hSR, cx_one]
  calc U = ((cx R)ᴴ * (cx S)ᴴ) * U * (cx S * cx R) := by rw [e1, e2]; simp
    _ = (cx R)ᴴ * ((cx S)ᴴ * U * cx S) * cx R := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0]; simp

/-! ## Invariance under the real symplectic group -/

/-- The action of a real symplectic matrix on tangent vectors: `U ↦ (CZ + D)⁻ᵀ U (CZ + D)⁻¹`.
It is the derivative of `Z ↦ (AZ + B)(CZ + D)⁻¹` (`hasDerivAt_act` in `KaehlerCalculus.lean`). -/
noncomputable def tangentAct (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (Z U : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ((den M Z)⁻¹)ᵀ * U * (den M Z)⁻¹

/-- The tangent action maps symmetric matrices to symmetric matrices. -/
theorem tangentAct_isSymm (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (Z : Matrix n n ℂ) {U : Matrix n n ℂ}
    (hU : U.IsSymm) : (tangentAct M Z U).IsSymm := by
  rw [IsSymm, tangentAct, transpose_mul, transpose_mul, transpose_transpose, hU.eq,
    Matrix.mul_assoc]

theorem tangentAct_smul (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (Z : Matrix n n ℂ) (c : ℂ)
    (U : Matrix n n ℂ) : tangentAct M Z (c • U) = c • tangentAct M Z U := by
  simp only [tangentAct, Matrix.mul_smul, Matrix.smul_mul]

theorem isSymm_im_of_isSiegel {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    (Z.map Complex.im).IsSymm := by
  have h := hZ.2.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- `(Im γZ)⁻¹ = (CZ + D) (Im Z)⁻¹ (CZ + D)ᴴ`. -/
theorem cx_inv_im_act {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    cx ((act M Z).map Complex.im)⁻¹ = den M Z * cx (Z.map Complex.im)⁻¹ * (den M Z)ᴴ := by
  have h := imH_act hM hZ
  rw [imH_of_isSymm (isSiegel_act hM hZ).1, imH_of_isSymm hZ.1] at h
  have hdet : IsUnit (den M Z).det := (isUnit_iff_isUnit_det _).mp (isUnit_den hM hZ)
  have e1 : (den M Z)⁻¹ * den M Z = 1 := nonsing_inv_mul _ hdet
  have e2 : (den M Z)⁻¹ᴴ * (den M Z)ᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]
  have e3 : cx (Z.map Complex.im) * cx (Z.map Complex.im)⁻¹ = 1 := by
    rw [← cx_mul, mul_nonsing_inv _ hZ.2.det_pos.ne'.isUnit, cx_one]
  rw [cx_inv (isSiegel_act hM hZ).2.det_pos.ne'.isUnit, h]
  apply Matrix.inv_eq_right_inv
  calc (den M Z)⁻¹ᴴ * cx (Z.map Complex.im) * (den M Z)⁻¹ *
        (den M Z * cx (Z.map Complex.im)⁻¹ * (den M Z)ᴴ)
      = (den M Z)⁻¹ᴴ * (cx (Z.map Complex.im) * ((den M Z)⁻¹ * den M Z) *
          cx (Z.map Complex.im)⁻¹) * (den M Z)ᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [e1, Matrix.mul_one, e3, Matrix.mul_one, e2]

/-- The transposed form: `(Im γZ)⁻¹ = conj(CZ + D) (Im Z)⁻¹ (CZ + D)ᵀ`. -/
theorem cx_inv_im_act' {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    cx ((act M Z).map Complex.im)⁻¹ =
      ((den M Z)ᴴ)ᵀ * cx (Z.map Complex.im)⁻¹ * (den M Z)ᵀ := by
  have hs : ∀ {W : Matrix n n ℂ}, IsSiegel W →
      (cx (W.map Complex.im)⁻¹)ᵀ = cx (W.map Complex.im)⁻¹ := fun {W} hW => by
    rw [← cx_transpose, transpose_nonsing_inv, (isSymm_im_of_isSiegel hW).eq]
  have h := congrArg transpose (cx_inv_im_act hM hZ)
  rw [hs (isSiegel_act hM hZ), transpose_mul, transpose_mul, hs hZ] at h
  rw [h, Matrix.mul_assoc]

/-- The cancellation behind the invariance of the metric. -/
theorem trace_conj_aux (P U Vh Q R : Matrix n n ℂ) (hRQ : R * Q = 1) :
    (((Qᴴ)ᵀ * P * Qᵀ) * (Rᵀ * U * R) * (Q * P * Qᴴ) * (Rᴴ * Vh * (Rᴴ)ᵀ)).trace =
      (P * U * P * Vh).trace := by
  have e1 : Qᵀ * Rᵀ = 1 := by rw [← transpose_mul, hRQ, transpose_one]
  have e3 : Qᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, hRQ, conjTranspose_one]
  have e4 : (Rᴴ)ᵀ * (Qᴴ)ᵀ = 1 := by rw [← transpose_mul, e3, transpose_one]
  have h : ((Qᴴ)ᵀ * P * Qᵀ) * (Rᵀ * U * R) * (Q * P * Qᴴ) * (Rᴴ * Vh * (Rᴴ)ᵀ) =
      (Qᴴ)ᵀ * (P * U * P * Vh) * (Rᴴ)ᵀ := by
    calc _ = (Qᴴ)ᵀ * (P * (Qᵀ * Rᵀ) * U * (R * Q) * P * (Qᴴ * Rᴴ) * Vh) * (Rᴴ)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, hRQ, e3]; simp only [Matrix.mul_one]
  rw [h, trace_mul_comm, ← Matrix.mul_assoc, e4, Matrix.one_mul]

/-- **The metric is invariant under `Sp(2n, ℝ)`**:
`h_{γZ}(dγ U, dγ V) = h_Z(U, V)`. -/
theorem hermForm_act {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) (U V : Matrix n n ℂ) :
    hermForm ((act M Z).map Complex.im) (tangentAct M Z U) (tangentAct M Z V) =
      hermForm (Z.map Complex.im) U V := by
  have hdet : IsUnit (den M Z).det := (isUnit_iff_isUnit_det _).mp (isUnit_den hM hZ)
  have h1 := cx_inv_im_act' hM hZ
  have h2 := cx_inv_im_act hM hZ
  have hV : (tangentAct M Z V)ᴴ = (den M Z)⁻¹ᴴ * Vᴴ * ((den M Z)⁻¹ᴴ)ᵀ := by
    rw [tangentAct, conjTranspose_mul, conjTranspose_mul, transpose_conjTranspose_comm,
      Matrix.mul_assoc]
  have e : cx ((act M Z).map Complex.im)⁻¹ * tangentAct M Z U *
        cx ((act M Z).map Complex.im)⁻¹ * (tangentAct M Z V)ᴴ =
      (((den M Z)ᴴ)ᵀ * cx (Z.map Complex.im)⁻¹ * (den M Z)ᵀ) *
        (((den M Z)⁻¹)ᵀ * U * (den M Z)⁻¹) *
        (den M Z * cx (Z.map Complex.im)⁻¹ * (den M Z)ᴴ) *
        ((den M Z)⁻¹ᴴ * Vᴴ * ((den M Z)⁻¹ᴴ)ᵀ) := by
    rw [← h1, ← h2, hV, tangentAct]
  rw [hermForm, e, hermForm]
  exact trace_conj_aux _ _ _ _ _ (nonsing_inv_mul _ hdet)

/-! ## The Riemannian metric and the Kähler form -/

/-- The Riemannian metric `g = Re h`, written with real matrices. -/
noncomputable def metricForm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) : ℝ :=
  (Y⁻¹ * U.map Complex.re * Y⁻¹ * V.map Complex.re).trace +
    (Y⁻¹ * U.map Complex.im * Y⁻¹ * V.map Complex.im).trace

/-- The Kähler form `ω = −Im h`, written with real matrices. -/
noncomputable def kaehlerForm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) : ℝ :=
  (Y⁻¹ * U.map Complex.re * Y⁻¹ * V.map Complex.im).trace -
    (Y⁻¹ * U.map Complex.im * Y⁻¹ * V.map Complex.re).trace

theorem trace_four_comm (P A B : Matrix n n ℝ) :
    (P * A * P * B).trace = (P * B * P * A).trace := by
  have h : P * A * P * B = (P * A) * (P * B) := by simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **`h = g − iω`** on symmetric matrices. -/
theorem hermForm_eq (Y : Matrix n n ℝ) (U : Matrix n n ℂ) {V : Matrix n n ℂ} (hV : V.IsSymm) :
    hermForm Y U V = (metricForm Y U V : ℂ) - Complex.I * (kaehlerForm Y U V : ℂ) := by
  have hU := cx_re_add_im U
  rw [hermForm, conjTranspose_eq_of_isSymm hV]
  nth_rewrite 1 [← hU]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, trace_add, trace_sub, trace_smul, ← cx_mul, trace_cx, smul_eq_mul,
    metricForm, kaehlerForm]
  push_cast
  linear_combination (-(Y⁻¹ * U.map Complex.im * Y⁻¹ * V.map Complex.im).trace : ℂ) * I_mul_I

/-- The metric is symmetric. -/
theorem metricForm_comm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) :
    metricForm Y U V = metricForm Y V U := by
  rw [metricForm, metricForm, trace_four_comm Y⁻¹ (U.map Complex.re),
    trace_four_comm Y⁻¹ (U.map Complex.im)]

/-- The Kähler form is alternating. -/
theorem kaehlerForm_swap (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) :
    kaehlerForm Y V U = -kaehlerForm Y U V := by
  rw [kaehlerForm, kaehlerForm, trace_four_comm Y⁻¹ (V.map Complex.re),
    trace_four_comm Y⁻¹ (V.map Complex.im)]
  ring

/-- **`ω(U, V) = g(iU, V)`**: the Kähler form is the metric twisted by the complex structure. -/
theorem kaehlerForm_eq_metricForm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) :
    kaehlerForm Y U V = metricForm Y (Complex.I • U) V := by
  rw [kaehlerForm, metricForm, map_re_I_smul, map_im_I_smul]
  simp only [Matrix.mul_neg, Matrix.neg_mul, trace_neg]
  ring

/-- The metric is invariant under the complex structure: `g(iU, iV) = g(U, V)`. -/
theorem metricForm_I_smul (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) :
    metricForm Y (Complex.I • U) (Complex.I • V) = metricForm Y U V := by
  rw [metricForm, metricForm, map_re_I_smul, map_im_I_smul, map_re_I_smul, map_im_I_smul]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  ring

/-- **The Riemannian metric is positive definite** on symmetric matrices. -/
theorem metricForm_self_pos {Y : Matrix n n ℝ} (hY : Y.PosDef) {U : Matrix n n ℂ}
    (hU : U.IsSymm) (hU0 : U ≠ 0) : 0 < metricForm Y U U := by
  have h := hermForm_self_pos hY hU0
  have hk : kaehlerForm Y U U = 0 := by
    have := kaehlerForm_swap Y U U
    linarith
  rw [hermForm_eq Y U hU, hk, Complex.ofReal_zero, mul_zero, sub_zero] at h
  exact Complex.zero_lt_real.mp h

/-! ## The Kähler form is closed -/

/-- The derivative of the Kähler form at a point with imaginary part `Y`, in the direction `W`
(`hasDerivAt_kaehlerForm` in `KaehlerCalculus.lean`). -/
noncomputable def dKaehlerForm (Y : Matrix n n ℝ) (W U V : Matrix n n ℂ) : ℝ :=
  -(Y⁻¹ * W.map Complex.im * Y⁻¹ * U.map Complex.re * Y⁻¹ * V.map Complex.im).trace
    - (Y⁻¹ * U.map Complex.re * Y⁻¹ * W.map Complex.im * Y⁻¹ * V.map Complex.im).trace
    + (Y⁻¹ * W.map Complex.im * Y⁻¹ * U.map Complex.im * Y⁻¹ * V.map Complex.re).trace
    + (Y⁻¹ * U.map Complex.im * Y⁻¹ * W.map Complex.im * Y⁻¹ * V.map Complex.re).trace

theorem trace_six_cyclic (P A B C : Matrix n n ℝ) :
    (P * A * P * B * P * C).trace = (P * B * P * C * P * A).trace := by
  have h : P * A * P * B * P * C = (P * A) * (P * B * P * C) := by simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **The Kähler form is closed**: for a 2-form on an open subset of a vector space,
`dω(W, U, V)` is the cyclic sum of the derivative of `ω(U, V)` in the direction `W`. Here that
sum is zero, by the cyclic invariance of the trace alone. -/
theorem dKaehlerForm_cyclic (Y : Matrix n n ℝ) (W U V : Matrix n n ℂ) :
    dKaehlerForm Y W U V + dKaehlerForm Y U V W + dKaehlerForm Y V W U = 0 := by
  have k := trace_six_cyclic Y⁻¹
  have h1 := k (V.map Complex.im) (W.map Complex.im) (U.map Complex.re)
  have h2 := k (W.map Complex.im) (V.map Complex.im) (U.map Complex.re)
  have h3 := k (V.map Complex.im) (U.map Complex.re) (W.map Complex.im)
  have h4 := k (W.map Complex.im) (U.map Complex.im) (V.map Complex.re)
  have h5 := k (V.map Complex.re) (U.map Complex.im) (W.map Complex.im)
  have h6 := k (U.map Complex.im) (V.map Complex.im) (W.map Complex.re)
  have h7 := k (W.map Complex.re) (V.map Complex.im) (U.map Complex.im)
  simp only [dKaehlerForm]
  linarith

/-! ## The potential -/

/-- The Kähler potential `−log det Im Z`. -/
noncomputable def potential (Z : Matrix n n ℂ) : ℝ := -Real.log (detIm Z)

/-- The Hessian of the potential at a point with imaginary part `Y`
(`hasDerivAt_potential`, `hasDerivAt_dPotential` in `KaehlerCalculus.lean`). -/
noncomputable def hessForm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) : ℝ :=
  (Y⁻¹ * U.map Complex.im * Y⁻¹ * V.map Complex.im).trace

/-- **The metric is the part of the Hessian of the potential that is invariant under the complex
structure**: `g(U, V) = D²φ(U, V) + D²φ(iU, iV)`. This is `g = 4 Re ∂∂̄φ`. -/
theorem metricForm_eq_hessForm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) :
    metricForm Y U V = hessForm Y U V + hessForm Y (Complex.I • U) (Complex.I • V) := by
  rw [metricForm, hessForm, hessForm, map_im_I_smul, map_im_I_smul]
  ring

/-- **The Kähler form is exact**, with primitive the 1-form `θ(U) = −Dφ(iU)`:
`ω(U, V) = D²φ(V, iU) − D²φ(U, iV)`. -/
theorem kaehlerForm_eq_hessForm (Y : Matrix n n ℝ) (U V : Matrix n n ℂ) :
    kaehlerForm Y U V = hessForm Y V (Complex.I • U) - hessForm Y U (Complex.I • V) := by
  rw [kaehlerForm, hessForm, hessForm, map_im_I_smul, map_im_I_smul,
    trace_four_comm Y⁻¹ (V.map Complex.im)]

/-- The potential changes under `Sp(2n, ℝ)` by `log |det(CZ + D)|²`, the real part of a
holomorphic function; this is another way to see that the metric is invariant. -/
theorem potential_act {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    potential (act M Z) = potential Z + Real.log (‖j M Z‖ ^ 2) := by
  have hj : ‖j M Z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (j_ne_zero hM hZ))
  rw [potential, potential, detIm_act hM hZ, Real.log_div (detIm_pos hZ).ne' hj]
  ring

end TauTrack.Siegel
