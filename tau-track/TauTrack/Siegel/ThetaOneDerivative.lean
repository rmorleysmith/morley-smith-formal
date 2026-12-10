module

public import TauTrack.SiegelDiagonal.OrderTwo
public import TauTrack.LevelEleven.QExpansion

/-!
# Jacobi's derivative formula from a dimension count

S73 (`SiegelDiagonal/OrderTwo.lean`, `psi_chiTen_two`) proved `∂_z²φ_c(τ, 0) = −8π²Δ(τ)` for the
index-one Fourier–Jacobi coefficient of `χ₁₀`, from `S₁₂ = ℂΔ` and `A(1, ±1, 1) = 1` only. Here that
coefficient is identified with `φ_{10,1} = −η¹⁸ϑ²` (`fjCoeff_chiTen_two_eq_phiTen`), and since
`ϑ(τ, 0) = 0`,

`∂_z²(−η¹⁸ϑ²)(τ, 0) = −2η¹⁸ϑ′(τ, 0)²`,

so **`ϑ′(τ, 0)² = 4π²η(τ)⁶`** (`deriv_thetaOne_zero_sq`) and `ϑ′(τ, 0) = ±2πη(τ)³`
(`deriv_thetaOne_zero_eq_or`). The sign is fixed at the cusp (`deriv_thetaOne_zero`):
`ϑ′(τ, 0)` and `2πη(τ)³` are continuous on the connected `ℍ` with equal squares, so they agree up to one
global sign, and `e^{−πiτ/4}ϑ′(τ, 0) → −2π` (`tendsto_jacobiTheta₂'_half`, dominated convergence) while
`e^{−πiτ/4}η(τ)³ → 1`. Hence **`ϑ′(τ, 0) = −2πη(τ)³`**. With the corpus's `ϑ = iϑ₁` (Eichler–Zagier's
`ϑ₁`) this is Jacobi's derivative formula `ϑ₁′(0) = 2πi η³`.

Classical: Jacobi, *Fundamenta Nova* (1829). Our link to it: the dimension of `S₁₂` and the two
coefficients `A(1, ±1, 1)` of the Maass lift of `φ_{10,1}` give the square; the sign uses only the
leading terms of `ϑ` and `η` at `i∞`. No product formula (Jacobi triple product) is used.
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace TauTrack.Siegel

open TauTrack.SiegelDiagonal.DiagonalOrderTwo

/-- The index-one Fourier–Jacobi coefficients of `χ₁₀` are those of `φ_{10,1}`. -/
theorem coeff_chiTen_fjMatrix_one (n r : ℤ) : chiTen.coeff (fjMatrix 1 n r) = jc phiC0 n r := by
  have e : chiTen.coeff (fjMatrix 1 n r) = chiTen.coeff₂ (n, r, 1) := rfl
  rw [e, coeff₂_chiTen, maassG, ← jc_discPart]
  split_ifs with hn
  · have h1 : cont3 (n, r, 1) = 1 := by
      unfold cont3; simp
    rw [maassA, h1, Nat.divisors_one, Finset.sum_singleton]
    simp [jc, disc3]
  · rw [jc, discPart_neg phiC0_nonpos]
    push Not at hn
    nlinarith [sq_nonneg r]

/-- **The index-one Fourier–Jacobi coefficient of `χ₁₀` is `φ_{10,1}`.** -/
theorem fjCoeff_chiTen_two_eq_phiTen {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    fjCoeff chiTen 2 τ z = phiTen τ z := by
  have h := hasSum_fjCoeff chiTen 1 hτ z
  simp only [coeff_chiTen_fjMatrix_one, mul_one] at h
  exact h.unique (hasSum_jc_phiC0 τ hτ z)

theorem differentiable_thetaOne {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (thetaOne τ) := by
  intro w
  exact (differentiableAt_thetaOne (τ, w) hτ).comp w (differentiableAt_const _ |>.prodMk
    differentiableAt_id)

/-- `ϑ(τ, 0) = 0`, from `φ_{10,1}(τ, 0) = 0` (S73) and `η ≠ 0`. -/
theorem thetaOne_zero_right {τ : ℂ} (hτ : 0 < τ.im) : thetaOne τ 0 = 0 := by
  have h := chiTen_fj_zero 2 hτ
  rw [fjCoeff_chiTen_two_eq_phiTen hτ, phiTen, neg_eq_zero] at h
  have hη : η τ ^ 18 ≠ 0 := pow_ne_zero _ (eta_ne_zero hτ)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_left hη)

/-- `∂_z²φ_{10,1}(τ, 0) = −2η¹⁸ϑ′(τ, 0)²`. -/
theorem deriv2_phiTen_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (deriv fun w => phiTen τ w) 0 = -(2 * η τ ^ 18 * deriv (thetaOne τ) 0 ^ 2) := by
  have hg := differentiable_thetaOne hτ
  have hφ : (fun w => phiTen τ w) = fun x => -(η τ ^ 18 * thetaOne τ x ^ 2) := rfl
  have h1 : (deriv fun w => phiTen τ w) =
      fun w => -(η τ ^ 18 * (2 * thetaOne τ w * deriv (thetaOne τ) w)) := by
    funext w
    rw [hφ]
    refine ((((hg w).hasDerivAt.pow 2).const_mul (η τ ^ 18)).neg).deriv.trans ?_
    norm_num
  rw [h1]
  have hd : DifferentiableAt ℂ (deriv (thetaOne τ)) 0 :=
    ((hg.analyticAt 0).deriv).differentiableAt
  have h2 := (((((hg 0).hasDerivAt.const_mul 2).mul hd.hasDerivAt).const_mul (η τ ^ 18)).neg)
  refine h2.deriv.trans ?_
  rw [thetaOne_zero_right hτ]
  ring

/-- **`ϑ′(τ, 0)² = 4π²η(τ)⁶`**: Jacobi's derivative formula, squared, from `S₁₂ = ℂΔ`. -/
theorem deriv_thetaOne_zero_sq {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (thetaOne τ) 0 ^ 2 = 4 * π ^ 2 * η τ ^ 6 := by
  have h := psi_chiTen_two ⟨τ, hτ⟩
  have e : (fun w => fjCoeff chiTen 2 τ w) = fun w => phiTen τ w :=
    funext (fjCoeff_chiTen_two_eq_phiTen hτ)
  unfold psi at h
  rw [e, deriv2_phiTen_zero hτ, CuspForm.coe_discriminant] at h
  have hΔ : ModularForm.discriminant ⟨τ, hτ⟩ = η τ ^ 24 := rfl
  rw [hΔ] at h
  have hη : η τ ^ 18 ≠ 0 := pow_ne_zero _ (eta_ne_zero hτ)
  apply mul_left_cancel₀ hη
  linear_combination (-1 / 2 : ℂ) * h

/-- **Jacobi's derivative formula up to sign**: `ϑ′(τ, 0) = ±2πη(τ)³`. -/
theorem deriv_thetaOne_zero_eq_or {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (thetaOne τ) 0 = 2 * π * η τ ^ 3 ∨ deriv (thetaOne τ) 0 = -(2 * π * η τ ^ 3) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [deriv_thetaOne_zero_sq hτ]
  ring

/-! ## The sign, from the cusp -/

section Sign

open Filter Topology Set

/-- `ϑ′(τ, 0) = e^{πiτ/4}·i·θ₂′(½ + τ/2, τ)`, through Mathlib's `jacobiTheta₂'`. -/
theorem hasDerivAt_thetaOne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (thetaOne τ) (cexp (π * I * τ / 4) * I * jacobiTheta₂' (1 / 2 + τ / 2) τ) 0 := by
  have hf : thetaOne τ = fun z => cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) *
      jacobiTheta₂ (z + (1 / 2 + τ / 2)) τ := by
    funext z
    rw [thetaOne_eq, add_assoc]
  have hE : HasDerivAt (fun z : ℂ => cexp (π * I * τ / 4 + π * I * (z + 1 / 2)))
      (cexp (π * I * τ / 4 + π * I * (0 + 1 / 2)) * (π * I * 1)) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).add_const (1 / 2)).const_mul (π * I)).const_add _).cexp
  have hJ : HasDerivAt (fun z : ℂ => jacobiTheta₂ (z + (1 / 2 + τ / 2)) τ)
      (jacobiTheta₂' (0 + (1 / 2 + τ / 2)) τ) 0 :=
    (hasDerivAt_jacobiTheta₂_fst _ hτ).comp_add_const 0 _
  have h0 := thetaOne_zero_right hτ
  rw [thetaOne_eq] at h0
  have e1 : cexp (π * I * τ / 4 + π * I * (0 + 1 / 2)) = cexp (π * I * τ / 4) * I := by
    rw [Complex.exp_add, zero_add, show (π : ℂ) * I * (1 / 2) = π / 2 * I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [hf]
  convert hE.mul hJ using 1
  simp only [zero_add] at h0 e1 ⊢
  rw [e1]
  rw [e1] at h0
  linear_combination (-(π * I)) * h0

theorem deriv_thetaOne_zero_eq {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (thetaOne τ) 0 = cexp (π * I * τ / 4) * I * jacobiTheta₂' (1 / 2 + τ / 2) τ :=
  (hasDerivAt_thetaOne_zero hτ).deriv

/-- The terms of `θ₂′(½ + τ/2, τ)` have norm `2π|n| e^{−πn(n+1) Im τ}`. -/
theorem norm_jacobiTheta₂'_term_half (n : ℤ) (τ : ℂ) :
    ‖jacobiTheta₂'_term n (1 / 2 + τ / 2) τ‖ =
      2 * π * |(n : ℝ)| * Real.exp (-π * (n * (n + 1)) * τ.im) := by
  rw [jacobiTheta₂'_term, norm_mul, norm_jacobiTheta₂_term]
  simp [abs_of_pos Real.pi_pos]
  left
  ring

/-- A bound on those terms for `Im τ ≥ 1`, in Mathlib's summable shape. -/
theorem norm_jacobiTheta₂'_term_half_le (n : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) :
    ‖jacobiTheta₂'_term n (1 / 2 + τ / 2) τ‖ ≤
      2 * π * (|(n : ℝ)| ^ 1 * Real.exp (-π * (1 * n ^ 2 - 2 * (1 / 2) * |(n : ℝ)|))) := by
  rw [norm_jacobiTheta₂'_term_half, pow_one, mul_assoc (2 * π : ℝ)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (abs_nonneg _)) (by positivity)
  have hnn : (0 : ℝ) ≤ n * (n + 1) := by
    have : (0 : ℤ) ≤ n * (n + 1) := by
      rcases le_or_gt 0 n with h | h
      · positivity
      · nlinarith
    exact_mod_cast this
  have h1 : (n : ℝ) ^ 2 - |(n : ℝ)| ≤ n * (n + 1) * τ.im := by
    nlinarith [neg_abs_le (n : ℝ)]
  nlinarith [Real.pi_pos]

/-- Termwise limits at the cusp: only `n = −1` survives, with value `2πi`. -/
theorem tendsto_jacobiTheta₂'_term_half (n : ℤ) :
    Tendsto (fun z : UpperHalfPlane => jacobiTheta₂'_term n (1 / 2 + (z : ℂ) / 2) z)
      UpperHalfPlane.atImInfty (𝓝 (if n = -1 then 2 * π * I else 0)) := by
  by_cases h1 : n = -1
  · subst h1
    simp only [↓reduceIte]
    refine tendsto_const_nhds.congr fun z => ?_
    rw [jacobiTheta₂'_term, jacobiTheta₂_term]
    have e : 2 * π * I * ((-1 : ℤ) : ℂ) * (1 / 2 + (z : ℂ) / 2) +
        π * I * ((-1 : ℤ) : ℂ) ^ 2 * z = -(π * I) := by
      push_cast
      ring
    rw [e, Complex.exp_neg, Complex.exp_pi_mul_I]
    push_cast
    ring
  simp only [h1, ↓reduceIte]
  by_cases h0 : n = 0
  · subst h0
    simp [jacobiTheta₂'_term]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_jacobiTheta₂'_term_half]
  have hpos : (0 : ℝ) < n * (n + 1) := by
    have : (0 : ℤ) < n * (n + 1) := by
      rcases lt_trichotomy n 0 with h | h | h
      · have : n ≤ -2 := by omega
        nlinarith
      · exact absurd h h0
      · nlinarith
    exact_mod_cast this
  have him : Tendsto (fun z : UpperHalfPlane => (z : ℂ).im) UpperHalfPlane.atImInfty atTop :=
    tendsto_comap
  have hlin : Tendsto (fun z : UpperHalfPlane => -π * (n * (n + 1)) * (z : ℂ).im)
      UpperHalfPlane.atImInfty atBot := by
    refine (tendsto_neg_atTop_atBot.comp (him.const_mul_atTop
      (show 0 < π * (n * (n + 1)) by positivity))).congr fun z => ?_
    simp only [Function.comp]
    ring
  simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (2 * π * |(n : ℝ)|)

/-- **`θ₂′(½ + τ/2, τ) → 2πi` at the cusp**, by dominated convergence. -/
theorem tendsto_jacobiTheta₂'_half :
    Tendsto (fun z : UpperHalfPlane => jacobiTheta₂' (1 / 2 + (z : ℂ) / 2) z)
      UpperHalfPlane.atImInfty (𝓝 (2 * π * I)) := by
  have hb : ∀ᶠ z : UpperHalfPlane in UpperHalfPlane.atImInfty, ∀ n : ℤ,
      ‖jacobiTheta₂'_term n (1 / 2 + (z : ℂ) / 2) z‖ ≤
        2 * π * (|(n : ℝ)| ^ 1 * Real.exp (-π * (1 * n ^ 2 - 2 * (1 / 2) * |(n : ℝ)|))) := by
    rw [Filter.eventually_iff, UpperHalfPlane.atImInfty_mem]
    exact ⟨1, fun z hz n => norm_jacobiTheta₂'_term_half_le n hz⟩
  have hsum : Summable fun n : ℤ =>
      2 * π * (|(n : ℝ)| ^ 1 * Real.exp (-π * (1 * n ^ 2 - 2 * (1 / 2) * |(n : ℝ)|))) := by
    have := (summable_pow_mul_jacobiTheta₂_term_bound (1 / 2) one_pos 1).mul_left (2 * π)
    simpa only [Int.cast_abs] using this
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (z : UpperHalfPlane) (n : ℤ) => jacobiTheta₂'_term n (1 / 2 + (z : ℂ) / 2) z)
    (g := fun n : ℤ => if n = -1 then 2 * π * I else 0) hsum
    (fun n => tendsto_jacobiTheta₂'_term_half n) hb
  rw [tsum_ite_eq] at h
  refine h.congr fun z => ?_
  rw [jacobiTheta₂']

theorem continuousOn_deriv_thetaOne_zero :
    ContinuousOn (fun τ : ℂ => deriv (thetaOne τ) 0) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hJ : ContinuousAt (fun τ : ℂ => jacobiTheta₂' (1 / 2 + τ / 2) τ) τ :=
    ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂' p.1 p.2)
      (f := fun τ : ℂ => ((1 : ℂ) / 2 + τ / 2, τ)) (continuousAt_jacobiTheta₂' _ hτ) (by fun_prop)
  have hc : ContinuousAt
      (fun τ : ℂ => cexp (π * I * τ / 4) * I * jacobiTheta₂' (1 / 2 + τ / 2) τ) τ :=
    ((by fun_prop : Continuous fun τ : ℂ => cexp (π * I * τ / 4) * I).continuousAt).mul hJ
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ] with w hw
  exact (deriv_thetaOne_zero_eq hw).symm

theorem continuousOn_two_pi_eta_cube :
    ContinuousOn (fun τ : ℂ => 2 * π * η τ ^ 3) {τ : ℂ | 0 < τ.im} := fun _ hτ =>
  ((((differentiableAt_eta_of_mem_upperHalfPlaneSet hτ).continuousAt).pow 3).const_mul
    _).continuousWithinAt

/-- **Jacobi's derivative formula**: `ϑ′(τ, 0) = −2πη(τ)³` (so `ϑ₁′(0) = 2πη³` for `ϑ = iϑ₁`). The
square comes from `S₁₂ = ℂΔ`; the sign is constant on the connected `ℍ` and read off at the cusp,
where `e^{−πiτ/4}ϑ′(τ, 0) → −2π` and `e^{−πiτ/4}η(τ)³ → 1`. -/
theorem deriv_thetaOne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (thetaOne τ) 0 = -(2 * π * η τ ^ 3) := by
  have hS : IsPreconnected {τ : ℂ | 0 < τ.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases hS.eq_or_eq_neg_of_sq_eq continuousOn_deriv_thetaOne_zero continuousOn_two_pi_eta_cube
      (fun w hw => by
        simp only [Pi.pow_apply]
        rw [deriv_thetaOne_zero_sq hw]
        ring)
      (fun hw => mul_ne_zero (mul_ne_zero two_ne_zero hπ) (pow_ne_zero _ (eta_ne_zero hw)))
      with h | h
  · exfalso
    have key : ∀ z : UpperHalfPlane, I * jacobiTheta₂' (1 / 2 + (z : ℂ) / 2) z =
        2 * π * (∏' n : ℕ, (1 - eta_q n (z : ℂ))) ^ 3 := by
      intro z
      have hz := h z.coe_im_pos
      simp only at hz
      rw [deriv_thetaOne_zero_eq z.coe_im_pos, ModularForm.eta, mul_pow] at hz
      have hq : Function.Periodic.qParam 24 (z : ℂ) ^ 3 = cexp (π * I * z / 4) := by
        simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hq] at hz
      apply mul_left_cancel₀ (Complex.exp_ne_zero (π * I * z / 4))
      linear_combination hz
    have hq0 : Tendsto (fun z : UpperHalfPlane => Function.Periodic.qParam 1 (z : ℂ))
        UpperHalfPlane.atImInfty (𝓝 0) := UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
    have hR : Tendsto (fun z : UpperHalfPlane => 2 * π * (∏' n : ℕ, (1 - eta_q n (z : ℂ))) ^ 3)
        UpperHalfPlane.atImInfty (𝓝 ((2 * π : ℂ) * 1 ^ 3)) :=
      (((tendsto_tprod_one_sub_pow.comp hq0).pow 3).const_mul (2 * π : ℂ)).congr fun _ => rfl
    have hL := (tendsto_jacobiTheta₂'_half.const_mul I).congr key
    have e := tendsto_nhds_unique hL hR
    apply hπ
    linear_combination (-1 / 4 : ℂ) * e + (π / 2 : ℂ) * Complex.I_sq
  · simpa using h hτ

end Sign

end TauTrack.Siegel
