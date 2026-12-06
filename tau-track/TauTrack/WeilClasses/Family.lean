module

public import TauTrack.HodgeStructures.DeligneCircle
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The Weil classes are Hodge on their whole family

An abelian variety of Weil type carries an action of an imaginary quadratic field `K`, and `H₁(A, ℚ)` is a
`K`-vector space of dimension `n`. Over `ℝ`, `K ⊗ ℝ = ℂ`. So `V = H₁(A, ℝ)` is a complex vector space `ℂ^n` through
the `K`-action `M`, and the complex structures of the family are `ℂ`-linear: they commute with `M`. The **Weil classes**
are the real and imaginary parts of the `K`-determinant `ω = det_K`, real alternating `n`-forms on `V` (S43 stage 6;
S47 stage 5(a), `lefschetz_hodge.py`).

* `hasDerivAt_det_one_add_smul_mul`, `hasDerivAt_det_of_trace_eq_zero`: **a `K`-linear map of `K`-trace zero kills
  the `K`-determinant.** For vectors `v` with coordinate matrix `A`, `ω(v) = det A`, and
  `d/dt ω((1 + tR)v)|_{t=0} = tr R · ω(v)`. So `su(H)` (`K`-trace zero) kills `ω`, while the centre (`R = i`, trace
  `ni`) moves it.
* `J0`, `Jfam`, `trace_Jfam`, `trace_Jfam_eq_zero_iff`: in a `K`-basis the base complex structure of signature `(p, q)`
  is `J₀ = diag(i, …, i, −i, …, −i)`, and the family consists of its conjugates `P J₀ P⁻¹`. **Every member has `K`-trace
  `i(p − q)`, so `J` lies in `su(H)` iff `p = q`.** The real trace `tr(MJ) = −2(p − q)` of S43 and stage 5(a) is minus
  twice its imaginary part.
* `det_circleMat_Jfam`, `det_circleMat_Jfam_eq_exp`, `det_circle_eq_one_iff`: on every member,
  `det_K(cos θ + sin θ·J) = e^{iθ(p−q)}`, which is `1` for all `θ` iff `p = q`.
* `weilForm_mulVec`: a `K`-linear `g` pulls `ω` back to `det_K(g)·ω`.
* `weilForm_circle_iff`, `weilClasses_circle_iff`: **the Weil classes are fixed by the Deligne circle of stage 2, on
  every member of the family, iff the signature is `(p, p)`.** Fixed by the circle is our definition of Hodge (stage 2,
  `hodgeSubalgebra`; for forms, as for the Riemann forms of stage 4). So for signature `(n/2, n/2)` the Weil classes are
  Hodge for every complex structure of the family. This is the Hodge side of the variational picture, as a theorem.

The family here is the conjugacy class of `J₀` under `GL_K(V)`, which contains the Weil family proper (those `J` that also
preserve the polarisation and are positive). The statements hold on the larger class.

The Weil classes are Weil's (1977, `[source, S]`; `docs/batches/S43-progress.md`, stage 6). The derivative of the determinant
is Mathlib's `Matrix.derivative_det_one_add_X_smul`.

S47 stage 5(b) (`docs/batches/S47-progress.md`).
-/

@[expose] public section

namespace TauTrack.WeilClasses

open TauTrack.HodgeStructures

open Matrix Polynomial Complex

/-! ## A `K`-linear map of `K`-trace zero kills the `K`-determinant -/

section Infinitesimal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det(1 + t·R)` is the polynomial `det(1 + X·R)` evaluated at `t`. -/
theorem det_one_add_smul_eq_eval (R : Matrix ι ι ℂ) (t : ℂ) :
    (1 + t • R).det = (det (1 + (X : ℂ[X]) • R.map C)).eval t := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> ring

/-- **The derivation of `R` on the `K`-determinant is `tr R` times it**: `d/dt det((1 + tR)A)|_{t=0} = tr R · det A`. -/
theorem hasDerivAt_det_one_add_smul_mul (R A : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ => ((1 + t • R) * A).det) (R.trace * A.det) 0 := by
  have h := ((det (1 + (X : ℂ[X]) • R.map C)).hasDerivAt 0).mul_const A.det
  rw [derivative_det_one_add_X_smul] at h
  convert h using 1
  funext t
  rw [det_mul, det_one_add_smul_eq_eval]

/-- **A `K`-linear map of `K`-trace zero kills the `K`-determinant.** -/
theorem hasDerivAt_det_of_trace_eq_zero (R A : Matrix ι ι ℂ) (hR : R.trace = 0) :
    HasDerivAt (fun t : ℂ => ((1 + t • R) * A).det) 0 0 := by
  simpa [hR] using hasDerivAt_det_one_add_smul_mul R A

end Infinitesimal

/-! ## The family and its trace -/

section Signature

variable (p q : ℕ)

/-- The eigenvalues of the base complex structure on the `K`-basis: `i` on `p` vectors, `−i` on `q`. -/
noncomputable def sigEigen : Fin p ⊕ Fin q → ℂ :=
  Sum.elim (fun _ => I) (fun _ => -I)

/-- The base complex structure of signature `(p, q)`: `J₀ = diag(i, …, i, −i, …, −i)` in a `K`-basis. -/
noncomputable def J0 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  diagonal (sigEigen p q)

theorem J0_mul_J0 : J0 p q * J0 p q = -1 := by
  rw [J0, diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
  congr 1
  funext k
  rcases k with k | k <;> simp [sigEigen]

theorem trace_J0 : (J0 p q).trace = I * ((p : ℂ) - q) := by
  simp [J0, trace_diagonal, Fintype.sum_sum_type, sigEigen]
  ring

/-- A member of the family: the conjugate `P J₀ P⁻¹` by an invertible `K`-linear `P`. -/
noncomputable def Jfam (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  P * J0 p q * P⁻¹

variable {p q}

/-- Every member is a complex structure. -/
theorem Jfam_mul_Jfam {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    Jfam p q P * Jfam p q P = -1 := by
  simp only [Jfam]
  calc P * J0 p q * P⁻¹ * (P * J0 p q * P⁻¹) = P * (J0 p q * (P⁻¹ * P) * J0 p q) * P⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = -1 := by
        rw [nonsing_inv_mul _ hP, Matrix.mul_one, J0_mul_J0, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
          mul_nonsing_inv _ hP]

/-- **Every member has `K`-trace `i(p − q)`.** -/
theorem trace_Jfam {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    (Jfam p q P).trace = I * ((p : ℂ) - q) := by
  rw [Jfam, trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.one_mul, trace_J0]

/-- **`J` lies in `su(H)` iff the signature is `(n, n)`**: a member has `K`-trace zero iff `p = q`. -/
theorem trace_Jfam_eq_zero_iff {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    (Jfam p q P).trace = 0 ↔ p = q := by
  rw [trace_Jfam hP, mul_eq_zero, sub_eq_zero, Nat.cast_inj]
  simp [I_ne_zero]

end Signature

/-! ## The determinant of the Deligne circle -/

section Circle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Deligne circle of `J`, as a matrix: `h(θ) = cos θ + sin θ·J`. -/
noncomputable def circleMat (J : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • J

theorem exp_mul_I_ofReal (θ : ℝ) : exp (θ * I) = Real.cos θ + Real.sin θ * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

theorem exp_neg_mul_I_ofReal (θ : ℝ) : exp (-(θ * I)) = Real.cos θ - Real.sin θ * I := by
  rw [← neg_mul, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin]
  ring

variable (p q : ℕ)

theorem det_circleMat_J0 (θ : ℝ) :
    (circleMat (J0 p q) θ).det = exp (θ * I) ^ p * exp (-(θ * I)) ^ q := by
  have hd : circleMat (J0 p q) θ =
      diagonal (fun k => (Real.cos θ : ℂ) + Real.sin θ * sigEigen p q k) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [circleMat, J0]
    · simp [circleMat, J0, h]
  rw [hd, det_diagonal, Fintype.prod_sum_type, exp_mul_I_ofReal, exp_neg_mul_I_ofReal]
  simp only [sigEigen, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

variable {p q}

/-- **On every member, `det_K(cos θ + sin θ·J) = (e^{iθ})^p (e^{−iθ})^q`.** -/
theorem det_circleMat_Jfam {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) (θ : ℝ) :
    (circleMat (Jfam p q P) θ).det = exp (θ * I) ^ p * exp (-(θ * I)) ^ q := by
  have h : circleMat (Jfam p q P) θ = P * circleMat (J0 p q) θ * P⁻¹ := by
    simp only [circleMat, Jfam, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, mul_nonsing_inv _ hP]
  rw [h, det_conj ((isUnit_iff_isUnit_det P).2 hP), det_circleMat_J0]

theorem det_circleMat_Jfam_eq_exp {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det)
    (θ : ℝ) : (circleMat (Jfam p q P) θ).det = exp (((p : ℂ) - q) * (θ * I)) := by
  rw [det_circleMat_Jfam hP, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
  congr 1
  ring

/-- **The circle has `K`-determinant one for every `θ` iff the signature is `(p, p)`.** -/
theorem det_circle_eq_one_iff {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    (∀ θ : ℝ, (circleMat (Jfam p q P) θ).det = 1) ↔ p = q := by
  constructor
  · intro h
    by_contra hpq
    have hne : ((p : ℂ) - q) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpq)
    have hneR : ((p : ℝ) - q) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpq)
    have h1 := h (Real.pi / ((p : ℝ) - q))
    rw [det_circleMat_Jfam_eq_exp hP] at h1
    have harg : ((p : ℂ) - q) * ((((Real.pi / ((p : ℝ) - q) : ℝ)) : ℂ) * I) = (Real.pi : ℂ) * I := by
      push_cast
      field_simp
    rw [harg, exp_pi_mul_I] at h1
    norm_num at h1
  · rintro rfl θ
    rw [det_circleMat_Jfam_eq_exp hP, sub_self, zero_mul, exp_zero]

end Circle

/-! ## The Weil classes -/

section Weil

variable (p q : ℕ)

/-- **The Weil form**: the `K`-determinant `ω = det` on `K^{p+q}`, complex-valued. Its real and imaginary parts are the
two Weil classes, real alternating forms on the underlying real space. -/
noncomputable abbrev weilForm :
    (Fin p ⊕ Fin q → ℂ) [⋀^(Fin p ⊕ Fin q)]→ₗ[ℂ] ℂ :=
  (Pi.basisFun ℂ (Fin p ⊕ Fin q)).det

/-- A `K`-linear `g` pulls the Weil form back to `det_K(g)·ω`. -/
theorem weilForm_mulVec (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (v : Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)) :
    weilForm p q (fun k => A *ᵥ v k) = A.det * weilForm p q v := by
  have h := (Pi.basisFun ℂ (Fin p ⊕ Fin q)).det_comp (Matrix.toLin' A) v
  rw [LinearMap.det_toLin'] at h
  simpa [Function.comp_def, Matrix.toLin'_apply] using h

variable {p q}

/-- The real-linear map underlying a member of the family, the input of stage 2's Deligne circle. -/
noncomputable abbrev Jreal (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    (Fin p ⊕ Fin q → ℂ) →ₗ[ℝ] (Fin p ⊕ Fin q → ℂ) :=
  (Matrix.toLin' (Jfam p q P)).restrictScalars ℝ

/-- Every member is a real complex structure, `J² = −1`, as stage 2 requires. -/
theorem Jreal_Jreal {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det)
    (v : Fin p ⊕ Fin q → ℂ) : Jreal P (Jreal P v) = -v := by
  simp only [Jreal, LinearMap.restrictScalars_apply, Matrix.toLin'_apply, mulVec_mulVec, Jfam_mul_Jfam hP,
    neg_mulVec, one_mulVec]

/-- Stage 2's Deligne circle of a member is the matrix `cos θ + sin θ·J`. -/
theorem deligneCircle_Jreal (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (θ : ℝ)
    (v : Fin p ⊕ Fin q → ℂ) : deligneCircle (Jreal P) θ v = circleMat (Jfam p q P) θ *ᵥ v := by
  funext k
  simp [deligneCircle_apply, circleMat, add_mulVec, smul_mulVec, Complex.real_smul]

/-- **The Weil form is fixed by the Deligne circle on a member of the family iff the signature is `(p, p)`.** -/
theorem weilForm_circle_iff {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    (∀ (θ : ℝ) (v : Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)),
      weilForm p q (fun k => deligneCircle (Jreal P) θ (v k)) = weilForm p q v) ↔ p = q := by
  simp_rw [deligneCircle_Jreal, weilForm_mulVec]
  constructor
  · intro h
    refine (det_circle_eq_one_iff hP).1 fun θ => ?_
    have h1 := h θ (Pi.basisFun ℂ (Fin p ⊕ Fin q))
    rwa [Module.Basis.det_self, mul_one] at h1
  · intro h θ v
    rw [(det_circle_eq_one_iff hP).2 h θ, one_mul]

/-- **The Weil classes are Hodge on the whole family iff the signature is `(p, p)`**: the real and imaginary parts of
the `K`-determinant are fixed by the Deligne circle of every member. -/
theorem weilClasses_circle_iff {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    (∀ (θ : ℝ) (v : Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)),
      (weilForm p q (fun k => deligneCircle (Jreal P) θ (v k))).re = (weilForm p q v).re ∧
      (weilForm p q (fun k => deligneCircle (Jreal P) θ (v k))).im = (weilForm p q v).im) ↔ p = q := by
  rw [← weilForm_circle_iff hP]
  simp only [← Complex.ext_iff]

end Weil

end TauTrack.WeilClasses
