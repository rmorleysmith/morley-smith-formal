module

public import TauTrack.SiegelDiagonal.WeightTwelve
public import TauTrack.Siegel.PhiTenForm
public import TauTrack.Siegel.JacobiHolomorphic
public import TauTrack.Siegel.SiegelPhi
public import TauTrack.RamanujanTau.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Igusa's `χ₁₀` vanishes to order exactly two on the diagonal

S73 round 3, target 1 (the unpublished plan of S73). The June genus-2 model ran on the diagonal
`Z = diag(τ, τ′)` of the Siegel upper half-space, which is the zero divisor of `χ₁₀`
(`TauTrack.SiegelDiagonal.apply_diag_eq_zero`). Here the transverse behaviour, in the coordinate
`z = Z₁₂`, through the Fourier–Jacobi coefficients `φ_c(τ, z)` (`fjCoeff`):

* `hasSum_deriv2_fjCoeff`: `∂_z²φ_c(τ, z) = Σ a(M)(πi(M₀₁ + M₁₀))² e^{πi(M₀₀τ + (M₀₁ + M₁₀)z)}`
  (termwise differentiation, twice).
* `psi_modular`: if `φ_c(·, 0) = 0`, then `ψ_c(τ) = ∂_z²φ_c(τ, 0)` has weight `k + 2`: differentiate
  the Jacobi law twice at `z = 0`; the factor `e^{πic·rz²/(rτ + s)}` drops out.
* `deriv_fjCoeff_zero`: for even `k`, `∂_zφ_c(τ, 0) = 0` (the element `−1` of `SL₂(ℤ)`).
* `psiCusp`: for a cusp form `F` of weight `k < 12`, `ψ_c` is a cusp form of weight `k + 2`.
* `chiTen_isCusp`, `psi_chiTen_two`: **`∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ)`**, so
  `φ_{10,1}(τ, z) = −4π²Δ(τ)z² + O(z⁴)`: the index-one Fourier–Jacobi coefficient of `χ₁₀` vanishes on
  the diagonal to order exactly two (`orderTwo_chiTen`).

Classical: the order-two vanishing of `χ₁₀` along the Humbert surface `H₁` with leading term
`Δ(τ)Δ(τ′)z²` (Igusa 1962; see also Gritsenko–Nikulin 1997); here the index-one slice of it.
-/

@[expose] public section

open Matrix Complex ModularForm Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.SiegelDiagonal.DiagonalOrderTwo

open TauTrack.Siegel TauTrack.SiegelDiagonal

variable {k : ℤ}

/-- The real number `M₀₁ + M₁₀`. -/
def bR (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ := (M 0 1 : ℝ) + (M 1 0 : ℝ)

/-- The `z`-frequency `πi(M₀₁ + M₁₀)` of `fjTerm M`. -/
noncomputable def bC (M : Matrix (Fin 2) (Fin 2) ℤ) : ℂ := π * I * ((M 0 1 : ℂ) + (M 1 0 : ℂ))

theorem norm_bC (M : Matrix (Fin 2) (Fin 2) ℤ) : ‖bC M‖ = π * |bR M| := by
  have h : ((M 0 1 : ℂ) + (M 1 0 : ℂ)) = ((bR M : ℝ) : ℂ) := by simp [bR]
  rw [bC, h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]

theorem norm_fjTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (τ w : ℂ) :
    ‖fjTerm M τ w‖ = Real.exp (-(π * M 0 0 * τ.im)) * Real.exp (-(π * bR M * w.im)) := by
  rw [fjTerm, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [bR]
  ring

theorem hasDerivAt_fjTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (τ w : ℂ) :
    HasDerivAt (fun w => fjTerm M τ w) (fjTerm M τ w * bC M) w := by
  have h : HasDerivAt (fun w : ℂ => π * I * ((M 0 0 : ℂ) * τ + ((M 0 1 : ℂ) + (M 1 0 : ℂ)) * w))
      (bC M) w := by
    have := (((hasDerivAt_id w).const_mul ((M 0 1 : ℂ) + (M 1 0 : ℂ))).const_add
      ((M 0 0 : ℂ) * τ)).const_mul (π * I)
    convert this using 1
    · rfl
    · unfold bC; ring
  exact h.cexp

/-- `x^j e^{xR} ≤ e^{x(R+2)}` for `x ≥ 0` and `j ≤ 2`. -/
theorem pow_mul_exp_le {x : ℝ} (hx : 0 ≤ x) (R : ℝ) {j : ℕ} (hj : j ≤ 2) :
    x ^ j * Real.exp (x * R) ≤ Real.exp (x * (R + 2)) := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : x ^ j ≤ Real.exp (2 * x) := by
    have e : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
    rw [e]
    interval_cases j
    · simp only [pow_zero]; exact one_le_pow₀ (Real.one_le_exp hx)
    · simp only [pow_one]; nlinarith [Real.one_le_exp hx]
    · exact pow_le_pow_left₀ hx h1 2
  calc x ^ j * Real.exp (x * R) ≤ Real.exp (2 * x) * Real.exp (x * R) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (x * (R + 2)) := by rw [← Real.exp_add]; ring_nf

/-- The term bound on the strip `|Im w| ≤ R`. -/
theorem norm_term_le (F : SiegelModularForm (Fin 2) k) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (τ : ℂ) {R : ℝ} {w : ℂ} (hw : |w.im| ≤ R) (j : ℕ) :
    ‖F.coeff M * (bC M ^ j * fjTerm M τ w)‖ ≤
      ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) *
        Real.exp (π * |bR M| * R) := by
  rw [norm_mul, norm_mul, norm_pow, norm_bC, norm_fjTerm]
  have hb : -(π * bR M * w.im) ≤ π * |bR M| * R := by
    have h1 : |bR M * w.im| ≤ |bR M| * R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    have h2 := neg_abs_le (bR M * w.im)
    nlinarith [Real.pi_pos]
  have := Real.exp_le_exp.mpr hb
  have h0 : 0 ≤ ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) := by positivity
  calc ‖F.coeff M‖ * ((π * |bR M|) ^ j * (Real.exp (-(π * M 0 0 * τ.im)) *
        Real.exp (-(π * bR M * w.im))))
      = ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) *
          Real.exp (-(π * bR M * w.im)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this h0

/-- The term bounds are summable, for `j ≤ 2`. -/
theorem summable_bound (F : SiegelModularForm (Fin 2) k) (c : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (R : ℝ) {j : ℕ} (hj : j ≤ 2) :
    Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      ‖F.coeff M.1‖ * (π * |bR M.1|) ^ j * Real.exp (-(π * M.1 0 0 * τ.im)) *
        Real.exp (π * |bR M.1| * R) := by
  set S : ℝ := R + 2
  have hp := summable_norm_iff.mpr (summable_fjCoeff F c hτ ((S : ℂ) * I))
  have hm := summable_norm_iff.mpr (summable_fjCoeff F c hτ (-((S : ℂ) * I)))
  refine Summable.of_nonneg_of_le (fun M => by positivity) (fun M => ?_) (hp.add hm)
  have him1 : ((S : ℂ) * I).im = S := by simp
  have him2 : (-((S : ℂ) * I)).im = -S := by simp
  rw [norm_mul, norm_mul, norm_fjTerm, norm_fjTerm, him1, him2]
  set A := ‖F.coeff M.1‖
  set E := Real.exp (-(π * M.1 0 0 * τ.im))
  set x := π * |bR M.1|
  have hx : 0 ≤ x := by positivity
  have key := pow_mul_exp_le hx R hj
  have hsplit : Real.exp (x * S) ≤
      Real.exp (-(π * bR M.1 * S)) + Real.exp (-(π * bR M.1 * -S)) := by
    rcases le_total 0 (bR M.1) with hb | hb
    · have : x * S = -(π * bR M.1 * -S) := by simp only [x, abs_of_nonneg hb]; ring
      rw [this]; linarith [Real.exp_pos (-(π * bR M.1 * S))]
    · have : x * S = -(π * bR M.1 * S) := by simp only [x, abs_of_nonpos hb]; ring
      rw [this]; linarith [Real.exp_pos (-(π * bR M.1 * -S))]
  have hA : 0 ≤ A := norm_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc A * x ^ j * E * Real.exp (x * R) = A * E * (x ^ j * Real.exp (x * R)) := by ring
    _ ≤ A * E * Real.exp (x * S) := mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ A * E * (Real.exp (-(π * bR M.1 * S)) + Real.exp (-(π * bR M.1 * -S))) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = _ := by ring

/-! ## Termwise derivatives in `z` -/

section Deriv

variable (F : SiegelModularForm (Fin 2) k) (c : ℤ)

/-- The open strip `|Im w| < R`. -/
def strip (R : ℝ) : Set ℂ := {w | |w.im| < R}

theorem isOpen_strip (R : ℝ) : IsOpen (strip R) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem mem_strip (z : ℂ) : z ∈ strip (|z.im| + 1) := by
  change |z.im| < |z.im| + 1; linarith

/-- The `j`-th termwise derivative series, as a function of `w`. -/
noncomputable def dSeries (j : ℕ) (τ : ℂ) (w : ℂ) : ℂ :=
  ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}, F.coeff M.1 * (bC M.1 ^ j * fjTerm M.1 τ w)

theorem hasDerivAt_dTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (j : ℕ) (τ w : ℂ) :
    HasDerivAt (fun w => F.coeff M * (bC M ^ j * fjTerm M τ w))
      (F.coeff M * (bC M ^ (j + 1) * fjTerm M τ w)) w := by
  have h := ((hasDerivAt_fjTerm M τ w).const_mul (bC M ^ j)).const_mul (F.coeff M)
  convert h using 1
  ring

theorem differentiableOn_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) (R : ℝ) :
    DifferentiableOn ℂ (dSeries F c j τ) (strip R) := by
  refine differentiableOn_tsum_of_summable_norm (summable_bound F c hτ R (j := j) (by omega))
    (fun M w _ => (hasDerivAt_dTerm F M.1 j τ w).differentiableAt.differentiableWithinAt)
    (isOpen_strip R) (fun M w hw => norm_term_le F M.1 τ (le_of_lt hw) j)

theorem differentiable_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (dSeries F c j τ) := fun z =>
  (differentiableOn_dSeries F c hj hτ (|z.im| + 1)).differentiableAt
    ((isOpen_strip _).mem_nhds (mem_strip z))

theorem hasSum_deriv_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      F.coeff M.1 * (bC M.1 ^ (j + 1) * fjTerm M.1 τ z)) (deriv (dSeries F c j τ) z) := by
  have key := hasSum_deriv_of_summable_norm
    (F := fun (M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}) (w : ℂ) =>
      F.coeff M.1 * (bC M.1 ^ j * fjTerm M.1 τ w))
    (summable_bound F c hτ (|z.im| + 1) (j := j) (by omega))
    (fun M w _ => (hasDerivAt_dTerm F M.1 j τ w).differentiableAt.differentiableWithinAt)
    (isOpen_strip _) (fun M w hw => norm_term_le F M.1 τ (le_of_lt hw) j) (mem_strip z)
  convert key using 1
  · funext M
    exact (hasDerivAt_dTerm F M.1 j τ z).deriv.symm
  · rfl

theorem deriv_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (dSeries F c j τ) = dSeries F c (j + 1) τ :=
  funext fun z => (hasSum_deriv_dSeries F c hj hτ z).tsum_eq.symm

theorem dSeries_zero (τ : ℂ) : dSeries F c 0 τ = fun w => fjCoeff F c τ w := by
  funext w
  simp [dSeries, fjCoeff]

/-- `z ↦ φ_c(τ, z)` is entire. -/
theorem differentiable_fjCoeff {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun w => fjCoeff F c τ w) := by
  rw [← dSeries_zero]; exact differentiable_dSeries F c (le_refl _ |>.trans zero_le_one) hτ

/-- `z ↦ ∂_zφ_c(τ, z)` is entire. -/
theorem differentiable_deriv_fjCoeff {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (deriv fun w => fjCoeff F c τ w) := by
  rw [← dSeries_zero, deriv_dSeries F c zero_le_one hτ]
  exact differentiable_dSeries F c le_rfl hτ

/-- **`∂_z²φ_c(τ, z) = Σ a(M)(πi(M₀₁ + M₁₀))² e^{πi(M₀₀τ + (M₀₁ + M₁₀)z)}`.** -/
theorem hasSum_deriv2_fjCoeff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      F.coeff M.1 * (bC M.1 ^ 2 * fjTerm M.1 τ z))
      (deriv (deriv fun w => fjCoeff F c τ w) z) := by
  rw [← dSeries_zero, deriv_dSeries F c zero_le_one hτ]
  exact hasSum_deriv_dSeries F c le_rfl hτ z

end Deriv

/-! ## The weight-`(k + 2)` law of `ψ_c = ∂_z²φ_c(·, 0)` -/

/-- `ψ_c(τ) = ∂_z²φ_c(τ, 0)`. -/
noncomputable def psi (F : SiegelModularForm (Fin 2) k) (c : ℤ) (τ : ℂ) : ℂ :=
  deriv (deriv fun w => fjCoeff F c τ w) 0

/-- Chain rule, twice, for `w ↦ f(w D⁻¹)`. -/
theorem deriv2_comp_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf' : Differentiable ℂ (deriv f)) (D : ℂ) :
    deriv (deriv fun w => f (w * D⁻¹)) 0 = deriv (deriv f) 0 * D⁻¹ * D⁻¹ := by
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w * D⁻¹) D⁻¹ w := fun w => by
    simpa using (hasDerivAt_id w).mul_const D⁻¹
  have h1 : ∀ w, HasDerivAt (fun w => f (w * D⁻¹)) (deriv f (w * D⁻¹) * D⁻¹) w := fun w =>
    HasDerivAt.comp (h₂ := f) w (hf (w * D⁻¹)).hasDerivAt (hl w)
  have e1 : deriv (fun w => f (w * D⁻¹)) = fun w => deriv f (w * D⁻¹) * D⁻¹ :=
    funext fun w => (h1 w).deriv
  rw [e1]
  have h2 : HasDerivAt (fun w => deriv f (w * D⁻¹) * D⁻¹)
      (deriv (deriv f) (0 * D⁻¹) * D⁻¹ * D⁻¹) 0 :=
    (HasDerivAt.comp (h₂ := deriv f) (0 : ℂ) (hf' (0 * D⁻¹)).hasDerivAt (hl 0)).mul_const D⁻¹
  rw [h2.deriv, zero_mul]

/-- Twice at `0`, a Gaussian factor `e^{aw²}` is invisible against a function vanishing at `0`. -/
theorem deriv2_exp_sq_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf' : Differentiable ℂ (deriv f)) (C a : ℂ) (h0 : f 0 = 0) :
    deriv (deriv fun w => C * cexp (a * w ^ 2) * f w) 0 = C * deriv (deriv f) 0 := by
  have hq : ∀ w : ℂ, HasDerivAt (fun w => a * w ^ 2) (a * (2 * w)) w := fun w => by
    have := (hasDerivAt_pow 2 w).const_mul a
    convert this using 1; simp
  have hE : ∀ w : ℂ, HasDerivAt (fun w => cexp (a * w ^ 2)) (cexp (a * w ^ 2) * (a * (2 * w))) w :=
    fun w => (hq w).cexp
  have h1 : ∀ w, HasDerivAt (fun w => C * cexp (a * w ^ 2) * f w)
      (C * (cexp (a * w ^ 2) * (a * (2 * w))) * f w + C * cexp (a * w ^ 2) * deriv f w) w :=
    fun w => ((hE w).const_mul C).mul (hf w).hasDerivAt
  have e1 : deriv (fun w => C * cexp (a * w ^ 2) * f w) = fun w =>
      C * (cexp (a * w ^ 2) * (a * (2 * w))) * f w + C * cexp (a * w ^ 2) * deriv f w :=
    funext fun w => (h1 w).deriv
  rw [e1]
  have hlin : HasDerivAt (fun w : ℂ => a * (2 * w)) (a * 2) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_mul a
    convert this using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun w => C * (cexp (a * w ^ 2) * (a * (2 * w))) * f w +
      C * cexp (a * w ^ 2) * deriv f w) (C * deriv (deriv f) 0) 0 := by
    have := ((((hE 0).mul hlin).const_mul C).mul (hf 0).hasDerivAt).add
      (((hE 0).const_mul C).mul (hf' 0).hasDerivAt)
    convert this using 1
    · simp [h0]
  exact h2.deriv

variable (F : SiegelModularForm (Fin 2) k) (c : ℤ)

/-- **`ψ_c` has weight `k + 2`** when `φ_c(·, 0) = 0`: `ψ_c(γτ) = (cτ + d)^{k+2} ψ_c(τ)`. -/
theorem psi_modular (h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff F c τ 0 = 0) (γ : SL(2, ℤ)) (z : ℍ) :
    psi F c ((γ • z : ℍ) : ℂ) = UpperHalfPlane.denom γ z ^ (k + 2) * psi F c z := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [det_fin_two] at this
    linarith
  have hden : UpperHalfPlane.denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) :=
    ModularGroup.denom_apply γ z
  have hpt : ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  set D : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) with hDdef
  have hD : D ≠ 0 := by rw [← hden]; exact UpperHalfPlane.denom_ne_zero γ z
  set τ' : ℂ := ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / D with hτ'def
  have hτ' : 0 < τ'.im := by rw [← hpt]; exact UpperHalfPlane.im_pos _
  have hz : 0 < (z : ℂ).im := z.im_pos
  have law : (fun w => fjCoeff F c τ' (w * D⁻¹)) =
      fun w => D ^ k * cexp ((π * I * c * (γ 1 0 : ℂ) / D) * w ^ 2) * fjCoeff F c z w := by
    funext w
    have h := F.fjCoeff_modular c (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet hz w
    rw [← hDdef, ← hτ'def] at h
    rw [← div_eq_mul_inv]
    convert h using 3
    congr 1
    field_simp
  have L := deriv2_comp_mul (differentiable_fjCoeff F c hτ')
    (differentiable_deriv_fjCoeff F c hτ') D
  have R := deriv2_exp_sq_mul (differentiable_fjCoeff F c hz)
    (differentiable_deriv_fjCoeff F c hz) (D ^ k) (π * I * c * (γ 1 0 : ℂ) / D) (h0 _ hz)
  rw [law] at L
  rw [L] at R
  rw [hpt, hden]
  rw [zpow_add₀ hD, zpow_two]
  unfold psi
  field_simp at R ⊢
  linear_combination R

/-- For even `k`, `φ_c(τ, ·)` is even (the element `−1` of `SL₂(ℤ)`). -/
theorem fjCoeff_neg (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    fjCoeff F c τ (-w) = fjCoeff F c τ w := by
  have h := F.fjCoeff_modular c (-1) 0 0 (-1) (by norm_num) hτ w
  have e1 : ((((-1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ)) / (((0 : ℤ) : ℂ) * τ + ((-1 : ℤ) : ℂ))) = τ := by
    push_cast; ring
  have e2 : w / (((0 : ℤ) : ℂ) * τ + ((-1 : ℤ) : ℂ)) = -w := by push_cast; ring
  rw [e1, e2] at h
  rw [h]
  push_cast
  simp [hk.neg_one_zpow]

/-- **For even `k`, `∂_zφ_c(τ, 0) = 0`.** -/
theorem deriv_fjCoeff_zero (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w => fjCoeff F c τ w) 0 = 0 := by
  have e : (fun w => fjCoeff F c τ (-w)) = fun w => fjCoeff F c τ w :=
    funext fun w => fjCoeff_neg F c hk hτ w
  have h := deriv_comp_neg (f := fun w => fjCoeff F c τ w) (x := (0 : ℂ))
  rw [e, neg_zero] at h
  linear_combination h / 2

/-! ## `ψ_c` is a cusp form of weight `k + 2` -/

/-- The series of `ψ_c`. -/
noncomputable def psiSeries (τ : ℂ) : ℂ :=
  ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}, F.coeff M.1 * (bC M.1 ^ 2 * fjTerm M.1 τ 0)

theorem psi_eq_psiSeries {τ : ℂ} (hτ : 0 < τ.im) : psi F c τ = psiSeries F c τ :=
  (hasSum_deriv2_fjCoeff F c hτ 0).tsum_eq.symm

theorem coeff_zero_le (M : Matrix (Fin 2) (Fin 2) ℤ) (h : F.coeff M ≠ 0) : (0 : ℝ) ≤ M 0 0 := by
  have := (F.posSemidef_of_coeff_ne_zero h).diag_nonneg (i := 0)
  simpa [Matrix.map_apply] using this

theorem norm_psiTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℂ) :
    ‖F.coeff M * (bC M ^ 2 * fjTerm M τ 0)‖ =
      ‖F.coeff M‖ * (π * |bR M|) ^ 2 * Real.exp (-(π * M 0 0 * τ.im)) := by
  rw [norm_mul, norm_mul, norm_pow, norm_bC, norm_fjTerm_zero]; ring

theorem differentiableOn_psiSeries {T : ℝ} (hT : 0 < T) :
    DifferentiableOn ℂ (psiSeries F c) {τ | T < τ.im} := by
  have hTI : 0 < ((T : ℂ) * I).im := by simpa using hT
  have hs := summable_bound F c hTI 0 (j := 2) le_rfl
  refine differentiableOn_tsum_of_summable_norm hs (fun M τ _ => ?_)
    (isOpen_lt continuous_const Complex.continuous_im) (fun M τ hτ => ?_)
  · unfold fjTerm
    fun_prop
  · rw [norm_psiTerm]
    have hTi : ((T : ℂ) * I).im = T := by simp
    rw [hTi, mul_zero, Real.exp_zero, mul_one]
    by_cases ha : F.coeff M.1 = 0
    · rw [ha, norm_zero, zero_mul, zero_mul, zero_mul]
    · have h0 := coeff_zero_le F M.1 ha
      have hτ' : T < τ.im := hτ
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [Real.pi_pos, mul_nonneg h0 (sub_nonneg.mpr hτ'.le)]

/-- `ψ_c` is holomorphic on `ℍ`. -/
theorem differentiableAt_psi {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ (psi F c) w := by
  have hT : 0 < w.im / 2 := half_pos hw
  have hU : {τ : ℂ | w.im / 2 < τ.im} ∈ 𝓝 w :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by change w.im / 2 < w.im; linarith)
  have hd := (differentiableOn_psiSeries F c hT).differentiableAt hU
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hU] with τ hτ
  exact psi_eq_psiSeries F c (lt_trans hT hτ)

/-- **Decay of `ψ_c` for a cusp form.** -/
theorem norm_psi_le (hF : F.IsCusp) {τ : ℂ} (hτ : 1 ≤ τ.im) :
    ‖psi F c τ‖ ≤ Real.exp (-(π * (τ.im - 1))) *
      ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c},
        ‖F.coeff M.1 * (bC M.1 ^ 2 * fjTerm M.1 I 0)‖ := by
  have hτ0 : 0 < τ.im := by linarith
  have h1 := (summable_norm_iff.mpr (hasSum_deriv2_fjCoeff F c hτ0 0).summable)
  have h2 := (summable_norm_iff.mpr (hasSum_deriv2_fjCoeff F c (by simp : (0 : ℝ) < I.im) 0).summable)
  rw [psi_eq_psiSeries F c hτ0, psiSeries, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun M => ?_) (h2.mul_left _))
  rw [norm_psiTerm, norm_psiTerm]
  by_cases ha : F.coeff M.1 = 0
  · rw [ha, norm_zero]; simp
  · have hpos : (M.1.map (Int.cast : ℤ → ℝ)).PosDef := by
      by_contra hn
      exact ha (hF M.1 hn)
    have h00 : (1 : ℝ) ≤ (M.1 0 0 : ℝ) := by
      have h := hpos.diag_pos (i := 0)
      simp only [Matrix.map_apply] at h
      have hi : (0 : ℤ) < M.1 0 0 := by exact_mod_cast h
      exact_mod_cast hi
    have hI : (I : ℂ).im = 1 := Complex.I_im
    rw [hI]
    have key : Real.exp (-(π * M.1 0 0 * τ.im)) ≤
        Real.exp (-(π * (τ.im - 1))) * Real.exp (-(π * M.1 0 0 * 1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr h00) (sub_nonneg.mpr hτ)]
    calc ‖F.coeff M.1‖ * (π * |bR M.1|) ^ 2 * Real.exp (-(π * M.1 0 0 * τ.im))
        ≤ ‖F.coeff M.1‖ * (π * |bR M.1|) ^ 2 *
            (Real.exp (-(π * (τ.im - 1))) * Real.exp (-(π * M.1 0 0 * 1))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring

theorem isZeroAtImInfty_psi (hF : F.IsCusp) :
    UpperHalfPlane.IsZeroAtImInfty (fun z : ℍ => psi F c z) := by
  set S := ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c},
    ‖F.coeff M.1 * (bC M.1 ^ 2 * fjTerm M.1 I 0)‖
  have hlim : Tendsto (fun z : ℍ ↦ Real.exp (-(π * (z.im - 1))) * S)
      UpperHalfPlane.atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(π * (t - 1))) * S) atTop (𝓝 (0 * S)) := by
      refine Tendsto.mul_const S (Real.tendsto_exp_atBot.comp ?_)
      have h2 : Tendsto (fun t : ℝ ↦ π * (t - 1)) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop Real.pi_pos
      exact tendsto_neg_atTop_atBot.comp h2
    rw [zero_mul] at h1
    exact h1.comp tendsto_comap
  have hev : ∀ᶠ z : ℍ in UpperHalfPlane.atImInfty,
      ‖psi F c z‖ ≤ Real.exp (-(π * (z.im - 1))) * S :=
    (tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))).mono fun z hz ↦
      norm_psi_le F c hF hz
  exact squeeze_zero_norm' hev hlim

theorem psi_slash (h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff F c τ 0 = 0) (γ : SL(2, ℤ)) :
    (fun z : ℍ => psi F c z) ∣[k + 2] γ = fun z : ℍ => psi F c z := by
  funext z
  rw [SL_slash_apply, psi_modular F c h0 γ z, mul_right_comm,
    ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ z)]
  simp

/-- **`ψ_c = ∂_z²φ_c(·, 0)` is a cusp form of weight `k + 2` and level one**, for a cusp form `F`
whose Fourier–Jacobi coefficients vanish on `z = 0`. -/
noncomputable def psiCusp (hF : F.IsCusp) (h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff F c τ 0 = 0) :
    CuspForm 𝒮ℒ (k + 2) where
  toFun := fun z : ℍ => psi F c z
  slash_action_eq' := by
    rintro g ⟨γ, rfl⟩
    exact psi_slash F c h0 γ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro w hw
    refine (differentiableAt_psi F c hw).differentiableWithinAt.congr (fun v hv => ?_) ?_
    · simp only [Function.comp_apply]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv]
      rfl
    · simp only [Function.comp_apply]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      rfl
  zero_at_cusps' := by
    intro cc hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [psi_slash F c h0 γ]
    exact isZeroAtImInfty_psi F c hF

/-- `psiCusp` at a weight `w` equal to `k + 2`. -/
noncomputable def psiCuspW (w : ℤ) (hw : k + 2 = w) (hF : F.IsCusp)
    (h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff F c τ 0 = 0) : CuspForm 𝒮ℒ w :=
  hw ▸ psiCusp F c hF h0

theorem psiCuspW_apply (w : ℤ) (hw : k + 2 = w) (hF : F.IsCusp)
    (h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff F c τ 0 = 0) (z : ℍ) :
    psiCuspW F c w hw hF h0 z = psi F c z := by
  subst hw; rfl

theorem psiCusp_apply (hF : F.IsCusp) (h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff F c τ 0 = 0) (z : ℍ) :
    psiCusp F c hF h0 z = psi F c z := rfl

/-! ## `χ₁₀`: the index-one coefficient vanishes to order exactly two -/

theorem discPart_phiC0_nonpos : ∀ N ≤ 0, discPart phiC0 N = 0 := by
  intro N hN
  unfold discPart
  split_ifs
  · exact phiC0_nonpos N hN
  · rfl

/-- **`χ₁₀` is a cusp form**: its coefficients vanish unless `n > 0` and `4nm − r² > 0`. -/
theorem chiTen_isCusp : chiTen.IsCusp := by
  intro M hM
  by_contra hne
  obtain ⟨t, rfl⟩ := mem_range_triMatrix (chiTen.isSymm_of_coeff_ne_zero hne)
    (chiTen.even_of_coeff_ne_zero hne 0) (chiTen.even_of_coeff_ne_zero hne 1)
  have hc : chiTen.coeff₂ t ≠ 0 := hne
  rw [coeff₂_chiTen, maassG] at hc
  split_ifs at hc with ht
  · have hd : 0 < disc3 t := by
      by_contra hd
      exact hc (maassA_eq_zero_of_disc_nonpos 10 discPart_phiC0_nonpos (not_lt.mp hd))
    apply hM
    have e : (triMatrix t).map (Int.cast : ℤ → ℝ) =
        !![((2 * t.1 : ℤ) : ℝ), (t.2.1 : ℝ); (t.2.1 : ℝ), ((2 * t.2.2 : ℤ) : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [triMatrix]
    rw [e]
    have h2t : (0 : ℤ) < 2 * t.1 := by omega
    refine posDef_two (by exact_mod_cast h2t) ?_
    have : ((t.2.1 ^ 2 : ℤ) : ℝ) < ((2 * t.1 * (2 * t.2.2) : ℤ) : ℝ) := by
      unfold disc3 at hd; exact_mod_cast (by nlinarith : t.2.1 ^ 2 < 2 * t.1 * (2 * t.2.2))
    push_cast at this ⊢
    linarith
  · exact hc rfl

theorem chiTen_fj_zero (c : ℤ) {τ : ℂ} (hτ : 0 < τ.im) : fjCoeff chiTen c τ 0 = 0 :=
  fjCoeff_zero_right_eq_zero chiTen chiTen_isCusp (by norm_num) c hτ

/-- The index-one coefficients `A(1, r, 1)`: `1` at `r = ±1`, `0` for `|r| ≥ 2`. -/
theorem coeff₂_chiTen_one_neg : chiTen.coeff₂ (1, -1, 1) = 1 := by
  rw [coeff₂_chiTen]
  simp [maassG, maassA, cont3, disc3, discPart, phiC0_three]

theorem coeff₂_chiTen_one_of_two_le {r : ℤ} (hr : 2 ≤ |r|) : chiTen.coeff₂ (1, r, 1) = 0 := by
  rw [coeff₂_chiTen, maassG]
  simp only [zero_lt_one, ↓reduceIte]
  refine maassA_eq_zero_of_disc_nonpos 10 discPart_phiC0_nonpos ?_
  unfold disc3
  have : 4 ≤ r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  simp only
  linarith

/-- The `q`-coefficients of `ψ₂` for `χ₁₀`. -/
noncomputable def alpha (n : ℕ) : ℂ :=
  ∑' r : ℤ, chiTen.coeff₂ ((n : ℤ), r, 1) * bC (triMatrix ((n : ℤ), r, 1)) ^ 2

theorem bC_triMatrix (t : ℤ × ℤ × ℤ) : bC (triMatrix t) = π * I * (2 * t.2.1) := by
  simp [bC, triMatrix]; ring

theorem alpha_one : alpha 1 = -8 * π ^ 2 := by
  have hs : ∀ r ∉ ({-1, 1} : Finset ℤ),
      chiTen.coeff₂ (((1 : ℕ) : ℤ), r, 1) * bC (triMatrix (((1 : ℕ) : ℤ), r, 1)) ^ 2 = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rcases eq_or_ne r 0 with h0 | h0
    · rw [bC_triMatrix, h0]; simp
    · have h2 : 2 ≤ |r| := by
        rcases le_or_gt 0 r with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      rw [Nat.cast_one, coeff₂_chiTen_one_of_two_le h2, zero_mul]
  rw [alpha, tsum_eq_sum hs, Finset.sum_pair (by norm_num), Nat.cast_one, coeff₂_chiTen_one_neg,
    coeff₂_chiTen_one, bC_triMatrix, bC_triMatrix]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The index map `(n, r) ↦ (2n r; r 2)`. -/
def idxTwo (p : ℕ × ℤ) : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 2} :=
  ⟨triMatrix ((p.1 : ℤ), p.2, 1), by simp [triMatrix]⟩

theorem idxTwo_injective : Function.Injective idxTwo := by
  rintro ⟨n, r⟩ ⟨n', r'⟩ h
  have h1 := triMatrix_injective (congrArg Subtype.val h)
  simp only [Prod.mk.injEq, Nat.cast_inj] at h1
  obtain ⟨rfl, rfl, -⟩ := h1
  rfl

theorem fjTerm_triMatrix (n : ℕ) (r : ℤ) (τ : ℍ) :
    fjTerm (triMatrix ((n : ℤ), r, 1)) τ 0 = Function.Periodic.qParam 1 τ ^ n := by
  rw [fjTerm, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  simp [triMatrix]
  ring

/-- **The `q`-expansion of `ψ₂` for `χ₁₀`**: `ψ₂(τ) = Σ_n α(n) qⁿ`. -/
theorem hasSum_psi_chiTen_two (τ : ℍ) :
    HasSum (fun n : ℕ => alpha n • Function.Periodic.qParam 1 τ ^ n) (psi chiTen 2 τ) := by
  have h := hasSum_deriv2_fjCoeff chiTen 2 τ.im_pos 0
  have hz : ∀ M ∉ Set.range idxTwo,
      chiTen.coeff M.1 * (bC M.1 ^ 2 * fjTerm M.1 τ 0) = 0 := by
    intro M hM
    by_contra hne
    have hc : chiTen.coeff M.1 ≠ 0 := left_ne_zero_of_mul hne
    obtain ⟨t, ht⟩ := mem_range_triMatrix (chiTen.isSymm_of_coeff_ne_zero hc)
      (chiTen.even_of_coeff_ne_zero hc 0) (chiTen.even_of_coeff_ne_zero hc 1)
    have h11 : t.2.2 = 1 := by
      have := M.2; rw [← ht] at this; simp [triMatrix] at this; omega
    have h00 : 0 ≤ t.1 := by
      have := coeff_zero_le chiTen M.1 hc; rw [← ht] at this; simp [triMatrix] at this
      exact_mod_cast this
    apply hM
    refine ⟨(t.1.toNat, t.2.1), Subtype.ext ?_⟩
    rw [← ht, idxTwo]
    simp only [Int.toNat_of_nonneg h00, ← h11]
  have hg := (idxTwo_injective.hasSum_iff hz).mpr h
  have hsn : Summable fun p : ℕ × ℤ => ‖(fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 2} =>
      chiTen.coeff M.1 * (bC M.1 ^ 2 * fjTerm M.1 τ 0)) (idxTwo p)‖ :=
    summable_norm_iff.mpr hg.summable
  have hfib := hg.prod_fiberwise fun n => (hg.summable.prod_factor n).hasSum
  convert hfib using 1
  · funext n
    simp only [Function.comp_apply, idxTwo, smul_eq_mul, fjTerm_triMatrix]
    rw [alpha, ← tsum_mul_right]
    refine tsum_congr fun r => ?_
    rw [SiegelModularForm.coeff₂]
    ring
  · rfl

/-- **`∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ)`.** -/
theorem psi_chiTen_two (τ : ℍ) : psi chiTen 2 τ = -8 * π ^ 2 * CuspForm.discriminant τ := by
  have h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff chiTen 2 τ 0 = 0 := fun τ hτ => chiTen_fj_zero 2 hτ
  let P : CuspForm 𝒮ℒ 12 := psiCuspW chiTen 2 12 rfl chiTen_isCusp h0
  obtain ⟨l, hl⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve P
  have hP : ∀ τ : ℍ, P τ = l * CuspForm.discriminant τ := fun τ => by
    rw [← hl]; rfl
  -- the two `q`-expansions of `P`
  have e1 : ∀ m, alpha m = (UpperHalfPlane.qExpansion 1 P).coeff m :=
    ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (fun τ => hasSum_psi_chiTen_two τ)
  have e2 : ∀ m, l * (ramanujanTau m : ℂ) = (UpperHalfPlane.qExpansion 1 P).coeff m := by
    refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (fun τ => ?_)
    have h := (ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL τ).mul_left l
    rw [hP τ]
    convert h using 1
    funext m
    rw [smul_eq_mul, CuspForm.coe_discriminant, TauTrack.ramanujanTau_spec]
    ring
  have hl1 : l = -8 * π ^ 2 := by
    have := (e1 1).trans (e2 1).symm
    rw [alpha_one, ramanujanTau_one] at this
    simpa using this.symm
  have := hP τ
  rw [hl1, psiCuspW_apply] at this
  exact this

/-- **The index-one Fourier–Jacobi coefficient of `χ₁₀` vanishes to order exactly two on the
diagonal**: `φ_{10,1}(τ, 0) = 0`, `∂_zφ_{10,1}(τ, 0) = 0`, `∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ) ≠ 0`. -/
theorem orderTwo_chiTen (τ : ℍ) :
    fjCoeff chiTen 2 τ 0 = 0 ∧ deriv (fun w => fjCoeff chiTen 2 τ w) 0 = 0 ∧
      deriv (deriv fun w => fjCoeff chiTen 2 τ w) 0 = -8 * π ^ 2 * CuspForm.discriminant τ ∧
      -8 * π ^ 2 * CuspForm.discriminant τ ≠ 0 := by
  refine ⟨chiTen_fj_zero 2 τ.im_pos, deriv_fjCoeff_zero chiTen 2 (by decide) τ.im_pos,
    psi_chiTen_two τ, ?_⟩
  have hΔ : CuspForm.discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)) hΔ

end TauTrack.SiegelDiagonal.DiagonalOrderTwo
