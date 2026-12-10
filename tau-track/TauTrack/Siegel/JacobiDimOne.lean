module

public import TauTrack.Siegel.LevelOneSeries
public import TauTrack.Siegel.PhiTenForm

/-!
# `J^cusp_{10,1}` is a line: every cusp form of weight 10 and index 1 is a multiple of `φ_{10,1}`

Let `f(τ, z) = Σ_{n, r} d(4n − r²) qⁿ ζʳ` satisfy the `S`-law of weight `10` and index `1`, with
`d(N) = 0` for `N ≤ 0`. Two level-one forms come out of the Taylor development in `z`:

* `χ₀(τ) = f(τ, 0) = Σ_n A(n) qⁿ`, `A(n) = Σ_r d(4n − r²)`, a cusp form of weight `10`, hence
  zero (Mathlib: `S₁₀ = 0`).
* `χ₂(τ) = ∂²_z f(τ, 0) = Σ_n B(n) qⁿ`, `B(n) = Σ_r (2πir)² d(4n − r²)`. Differentiating the `S`-law
  twice at `z = 0` and using `χ₀ = 0` gives `χ₂(−1/τ) = τ¹² χ₂(τ)` (`chi2_S`), so `χ₂ ∈ S₁₂ = ℂΔ`.
  Its `q`-coefficient is `B(1) = 2(2πi)² d(3)`.

**The triangle.** In `A(n)` and `B(n)` the new values are `d(4n)` (at `r = 0`) and `d(4n − 1)` (at
`r = ±1`); every other term sits at `4n − r² ≤ 4n − 4`. So `A = B = 0` determines `d` by induction:
`B(n) = 2(2πi)² d(4n − 1) + …` and `A(n) = d(4n) + 2 d(4n − 1) + …` (`d_eq_zero_of_AB`).

* `jacobi_ten_one_eq_zero`: if moreover `d(3) = 0`, then `d = 0` on every discriminant.
* **`jacobi_ten_one_eq`**: for any `ψ : JacobiForm 10 1` with coefficients `c₀(4n − r²)`,
  `c₀(N) = 0` for `N ≤ 0`, one has **`c₀ = c₀(3) · c₀^{φ_{10,1}}`** on discriminants.

The termwise derivative of `Σ aᵢ e^{wᵢ z}` is `hasDerivAt_tsum_exp` (Mathlib
`hasDerivAt_tsum_of_isPreconnected`).

Credits: Eichler–Zagier (1985), Theorem 3.4 (`J_{k,1} ↪ M_k ⊕ S_{k+2}`) and Theorem 3.6.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

/-! ### Termwise derivatives of exponential sums -/

/-- `Σ ‖aᵢ‖ e^{R‖wᵢ‖} < ∞` for every `R`. -/
def ExpSummable {ι : Type*} (a w : ι → ℂ) : Prop :=
  ∀ R : ℝ, Summable fun i ↦ ‖a i‖ * Real.exp (R * ‖w i‖)

theorem ExpSummable.mul_w {ι : Type*} {a w : ι → ℂ} (h : ExpSummable a w) :
    ExpSummable (fun i ↦ a i * w i) w := by
  intro R
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (h (R + 1))
  rw [norm_mul, mul_assoc, add_mul, one_mul, Real.exp_add]
  gcongr ‖a i‖ * ?_
  rw [mul_comm]
  gcongr
  linarith [Real.add_one_le_exp ‖w i‖]

theorem summable_of_expSummable {ι : Type*} {a w : ι → ℂ} (h : ExpSummable a w) (z : ℂ) :
    Summable fun i ↦ a i * cexp (w i * z) := by
  refine Summable.of_norm_bounded (h ‖z‖) fun i ↦ ?_
  rw [norm_mul]
  gcongr
  refine (norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, mul_comm]

/-- **Termwise derivative of `Σ aᵢ e^{wᵢ z}`.** -/
theorem hasDerivAt_tsum_exp {ι : Type*} {a w : ι → ℂ} (h : ExpSummable a w) (z : ℂ) :
    HasDerivAt (fun z ↦ ∑' i, a i * cexp (w i * z)) (∑' i, a i * w i * cexp (w i * z)) z := by
  have hu := h (‖z‖ + 2)
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball z 1) (y₀ := z)
    (g := fun i y ↦ a i * cexp (w i * y)) (g' := fun i y ↦ a i * w i * cexp (w i * y))
    (u := fun i ↦ ‖a i‖ * Real.exp ((‖z‖ + 2) * ‖w i‖)) hu Metric.isOpen_ball
    (convex_ball z 1).isPreconnected (fun i y _ ↦ ?_) (fun i y hy ↦ ?_) (Metric.mem_ball_self one_pos)
    (summable_of_expSummable h z) (Metric.mem_ball_self one_pos)
  · have := (((hasDerivAt_id' y).const_mul (w i)).cexp).const_mul (a i)
    convert this using 1
    ring
  · have hy' : ‖y‖ ≤ ‖z‖ + 1 := by
      have := norm_le_norm_add_norm_sub' y z
      rw [Metric.mem_ball, dist_eq_norm] at hy
      linarith
    rw [norm_mul, norm_mul]
    have he : ‖cexp (w i * y)‖ ≤ Real.exp ((‖z‖ + 1) * ‖w i‖) := by
      refine (norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, mul_comm]
      gcongr
    have hw : ‖w i‖ ≤ Real.exp ‖w i‖ := by linarith [Real.add_one_le_exp ‖w i‖]
    calc ‖a i‖ * ‖w i‖ * ‖cexp (w i * y)‖ ≤
        ‖a i‖ * Real.exp ‖w i‖ * Real.exp ((‖z‖ + 1) * ‖w i‖) := by gcongr
      _ = ‖a i‖ * Real.exp ((‖z‖ + 2) * ‖w i‖) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### The expansion in `z` at fixed `τ` -/

section Expansion

variable {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}

/-- The coefficient of `e^{2πirz}` at fixed `τ`. -/
noncomputable def jA (d : ℤ → ℂ) (τ : ℂ) (nr : ℤ × ℤ) : ℂ :=
  jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ))

/-- The frequency `2πir`. -/
noncomputable def jW (nr : ℤ × ℤ) : ℂ := 2 * π * I * nr.2

theorem jterm_eq (τ z : ℂ) (nr : ℤ × ℤ) :
    jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) = jA d τ nr * cexp (jW nr * z) := by
  unfold jA jW
  rw [mul_assoc (jc d nr.1 nr.2), ← Complex.exp_add]
  congr 2
  ring

theorem norm_jW (nr : ℤ × ℤ) : ‖jW nr‖ = 2 * π * |(nr.2 : ℝ)| := by
  unfold jW
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  ring

theorem expSummable_jA
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    {τ : ℂ} (hτ : 0 < τ.im) : ExpSummable (jA d τ) jW := by
  intro R
  have h1 := summable_norm_jc hexp hτ (-(R : ℂ) * I)
  have h2 := summable_norm_jc hexp hτ ((R : ℂ) * I)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nr ↦ ?_) (h1.add h2)
  have hA : ‖jA d τ nr‖ = ‖jc d nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * τ.im))) := by
    unfold jA
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  rw [hA, norm_jW]
  have hi1 : (-(R : ℂ) * I).im = -R := by simp
  have hi2 : ((R : ℂ) * I).im = R := by simp
  rw [hi1, hi2]
  set a := 2 * π * (nr.1 * τ.im)
  set b := 2 * π * nr.2 * R
  have e1 : -(2 * π * (nr.1 * τ.im + nr.2 * -R)) = -a + b := by simp only [a, b]; ring
  have e2 : -(2 * π * (nr.1 * τ.im + nr.2 * R)) = -a + -b := by simp only [a, b]; ring
  rw [e1, e2, Real.exp_add, Real.exp_add]
  have hb : Real.exp (R * (2 * π * |(nr.2 : ℝ)|)) ≤ Real.exp b + Real.exp (-b) := by
    rcases le_total 0 (nr.2 : ℝ) with h' | h'
    · rw [abs_of_nonneg h']
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
      congr 1; simp only [b]; ring
    · rw [abs_of_nonpos h']
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
      congr 1; simp only [b]; ring
  calc ‖jc d nr.1 nr.2‖ * Real.exp (-a) * Real.exp (R * (2 * π * |(nr.2 : ℝ)|)) ≤
      ‖jc d nr.1 nr.2‖ * Real.exp (-a) * (Real.exp b + Real.exp (-b)) := by gcongr
    _ = _ := by ring

theorem f_eq_tsum
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    {τ : ℂ} (hτ : 0 < τ.im) : f τ = fun z ↦ ∑' nr, jA d τ nr * cexp (jW nr * z) := by
  funext z
  rw [← (hexp τ hτ z).tsum_eq]
  exact tsum_congr fun nr ↦ jterm_eq τ z nr

/-- `∂_z f`. -/
noncomputable def jG (d : ℤ → ℂ) (τ z : ℂ) : ℂ := ∑' nr, jA d τ nr * jW nr * cexp (jW nr * z)

/-- `∂²_z f`. -/
noncomputable def jH (d : ℤ → ℂ) (τ z : ℂ) : ℂ :=
  ∑' nr, jA d τ nr * jW nr * jW nr * cexp (jW nr * z)

theorem hasDerivAt_f
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : HasDerivAt (f τ) (jG d τ z) z := by
  rw [f_eq_tsum hexp hτ]
  exact hasDerivAt_tsum_exp (expSummable_jA hexp hτ) z

theorem hasDerivAt_jG
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : HasDerivAt (jG d τ) (jH d τ z) z :=
  hasDerivAt_tsum_exp (expSummable_jA hexp hτ).mul_w z

/-- **The `S`-law of `χ₂ = ∂²_z f(·, 0)`** when `f(·, 0) = 0`. -/
theorem chi2_S {k : ℤ}
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)
    (h0 : ∀ τ : ℂ, 0 < τ.im → f τ 0 = 0) {τ : ℂ} (hτ : 0 < τ.im) :
    jH d (-1 / τ) 0 = τ ^ (k + 2) * jH d τ 0 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
    have : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτ0
    rw [neg_div, neg_neg]; positivity
  set E : ℂ → ℂ := fun z ↦ cexp (2 * π * I * (z ^ 2 / τ)) with hE
  set c : ℂ → ℂ := fun z ↦ 2 * π * I * (2 * z / τ) with hc
  have hEd : ∀ z, HasDerivAt E (E z * c z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 * π * I * (z ^ 2 / τ)) (2 * π * I * (2 * z / τ)) z := by
      have := ((hasDerivAt_pow 2 z).div_const τ).const_mul (2 * π * I)
      convert this using 1
      push_cast; ring
    exact h1.cexp
  have hcd : ∀ z, HasDerivAt c (2 * π * I * (2 / τ)) z := by
    intro z
    have := (((hasDerivAt_id z).const_mul 2).div_const τ).const_mul (2 * π * I)
    simp only [id, mul_one] at this
    exact this
  -- first derivative of the `S`-law
  have hdiv : ∀ z, HasDerivAt (fun z : ℂ ↦ z / τ) (1 / τ) z := fun z ↦ by
    simpa using (hasDerivAt_id z).div_const τ
  have hfirst : ∀ z, jG d (-1 / τ) (z / τ) * (1 / τ) =
      τ ^ k * (E z * c z * f τ z + E z * jG d τ z) := by
    intro z
    have hL := (hasDerivAt_f hexp hτ' (z / τ)).comp z (hdiv z)
    have hR := (((hEd z).mul (hasDerivAt_f hexp hτ z))).const_mul (τ ^ k)
    have heq : (f (-1 / τ) ∘ fun z : ℂ ↦ z / τ) = fun z ↦ τ ^ k * (E z * f τ z) := by
      funext z
      simp only [Function.comp_apply, hS τ hτ z, hE]
      ring
    rw [heq] at hL
    exact hL.unique hR
  -- second derivative at `0`
  have hE0 : E 0 = 1 := by simp [hE]
  have hc0 : c 0 = 0 := by simp [hc]
  have hL0 : HasDerivAt (fun z ↦ jG d (-1 / τ) (z / τ) * (1 / τ))
      (jH d (-1 / τ) 0 * (1 / τ) * (1 / τ)) 0 := by
    have h1 := (hasDerivAt_jG hexp hτ' (0 / τ)).comp (0 : ℂ) (hdiv 0)
    rw [zero_div] at h1
    exact h1.mul_const (1 / τ)
  have hR0 : HasDerivAt (fun z ↦ τ ^ k * (E z * c z * f τ z + E z * jG d τ z))
      (τ ^ k * jH d τ 0) 0 := by
    have h := ((((hEd 0).mul (hcd 0)).mul (hasDerivAt_f hexp hτ 0)).add
      ((hEd 0).mul (hasDerivAt_jG hexp hτ 0))).const_mul (τ ^ k)
    convert h using 1
    simp only [Pi.mul_apply]
    rw [hE0, hc0, h0 τ hτ]
    ring
  have heq : (fun z ↦ jG d (-1 / τ) (z / τ) * (1 / τ)) =
      fun z ↦ τ ^ k * (E z * c z * f τ z + E z * jG d τ z) := funext hfirst
  rw [heq] at hL0
  have key := hL0.unique hR0
  rw [zpow_add₀ hτ0, zpow_two]
  calc jH d (-1 / τ) 0 = (jH d (-1 / τ) 0 * (1 / τ) * (1 / τ)) * (τ * τ) := by
        field_simp
    _ = τ ^ k * (τ * τ) * jH d τ 0 := by rw [key]; ring

end Expansion

/-! ### Grouping by `n` -/

theorem summable_fiber_norm {β : ℤ × ℤ → ℂ} (h : Summable fun nr ↦ ‖β nr‖) :
    Summable fun n : ℤ ↦ ∑' r : ℤ, ‖β (n, r)‖ :=
  (h.hasSum.prod_fiberwise fun n ↦ (h.prod_factor n).hasSum).summable

/-- `Σ_{n, r} β(n, r) e^{2πinτ} = Σ_n (Σ_r β(n, r)) e^{2πinτ}`, and the grouped coefficients are
`q`-summable. -/
theorem qser_fiber {β : ℤ × ℤ → ℂ}
    (hβ : ∀ y : ℝ, 0 < y → Summable fun nr : ℤ × ℤ ↦ ‖β nr‖ * Real.exp (-(2 * π * nr.1 * y))) :
    QSummable (fun n ↦ ∑' r : ℤ, β (n, r)) ∧
      ∀ τ : ℂ, 0 < τ.im → HasSum (fun nr : ℤ × ℤ ↦ β nr * cexp (2 * π * I * (nr.1 * τ)))
        (qser (fun n ↦ ∑' r : ℤ, β (n, r)) τ) := by
  have hnorm : ∀ y : ℝ, 0 < y → ∀ n : ℤ, Summable fun r : ℤ ↦ ‖β (n, r)‖ := by
    intro y hy n
    have := (hβ y hy).prod_factor n
    refine (this.mul_right (Real.exp (2 * π * n * y))).congr fun r ↦ ?_
    simp only
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨fun y hy ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hs := summable_fiber_norm (β := fun nr ↦ β nr * (Real.exp (-(2 * π * nr.1 * y)) : ℂ))
      ((hβ y hy).congr fun nr ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
    have h1 : ∑' r : ℤ, ‖β (n, r) * (Real.exp (-(2 * π * n * y)) : ℂ)‖ =
        (∑' r : ℤ, ‖β (n, r)‖) * Real.exp (-(2 * π * n * y)) := by
      rw [← tsum_mul_right]
      refine tsum_congr fun r ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [h1]
    gcongr
    exact norm_tsum_le_tsum_norm (hnorm y hy n)
  · have hsum : Summable fun nr : ℤ × ℤ ↦ β nr * cexp (2 * π * I * (nr.1 * τ)) := by
      refine Summable.of_norm ((hβ τ.im hτ).congr fun nr ↦ ?_)
      rw [norm_mul, norm_cexp_qn]
    have hg := hsum.hasSum.prod_fiberwise
      (g := fun n : ℤ ↦ (∑' r : ℤ, β (n, r)) * cexp (2 * π * I * (n * τ)))
      fun n ↦ (Summable.of_norm (f := fun r : ℤ ↦ β (n, r)) (hnorm τ.im hτ n)).hasSum.mul_right
        (cexp (2 * π * I * (n * τ)))
    unfold qser
    rw [hg.tsum_eq]
    exact hsum.hasSum

/-! ### `χ₀` and `χ₂` as `q`-series -/

section Chi

variable {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}

/-- `A(n) = Σ_r d(4n − r²)`, the coefficients of `χ₀ = f(·, 0)`. -/
noncomputable def jAcoef (d : ℤ → ℂ) (n : ℤ) : ℂ := ∑' r : ℤ, jc d n r

/-- `B(n) = Σ_r (2πir)² d(4n − r²)`, the coefficients of `χ₂ = ∂²_z f(·, 0)`. -/
noncomputable def jBcoef (d : ℤ → ℂ) (n : ℤ) : ℂ := ∑' r : ℤ, jc d n r * jW (n, r) * jW (n, r)

theorem jc_eq_zero_of_nonpos (hneg : ∀ N ≤ 0, d N = 0) {n : ℤ} (hn : n ≤ 0) (r : ℤ) :
    jc d n r = 0 := by
  unfold jc
  exact hneg _ (by nlinarith [sq_nonneg r])

theorem jAcoef_nonpos (hneg : ∀ N ≤ 0, d N = 0) : ∀ n ≤ 0, jAcoef d n = 0 := by
  intro n hn
  unfold jAcoef
  simp [jc_eq_zero_of_nonpos hneg hn]

theorem jBcoef_nonpos (hneg : ∀ N ≤ 0, d N = 0) : ∀ n ≤ 0, jBcoef d n = 0 := by
  intro n hn
  unfold jBcoef
  simp [jc_eq_zero_of_nonpos hneg hn]

variable (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
  HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
include hexp

omit hexp in
theorem norm_jA_I {y : ℝ} (nr : ℤ × ℤ) :
    ‖jA d ((y : ℂ) * I) nr‖ = ‖jc d nr.1 nr.2‖ * Real.exp (-(2 * π * nr.1 * y)) := by
  unfold jA
  rw [norm_mul, norm_cexp_qn]
  simp

theorem chi_fiber0 : QSummable (jAcoef d) ∧ ∀ τ : ℂ, 0 < τ.im →
    HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ))) (qser (jAcoef d) τ) := by
  refine qser_fiber (β := fun nr ↦ jc d nr.1 nr.2) fun y hy ↦ ?_
  have h := expSummable_jA hexp (τ := (y : ℂ) * I) (by simpa using hy) 0
  refine h.congr fun nr ↦ ?_
  rw [norm_jA_I, zero_mul, Real.exp_zero, mul_one]

theorem chi_fiber2 : QSummable (jBcoef d) ∧ ∀ τ : ℂ, 0 < τ.im →
    HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * jW nr * jW nr * cexp (2 * π * I * (nr.1 * τ)))
      (qser (jBcoef d) τ) := by
  refine qser_fiber (β := fun nr ↦ jc d nr.1 nr.2 * jW nr * jW nr) fun y hy ↦ ?_
  have h := (expSummable_jA hexp (τ := (y : ℂ) * I) (by simpa using hy)).mul_w.mul_w 0
  refine h.congr fun nr ↦ ?_
  rw [zero_mul, Real.exp_zero, mul_one, norm_mul, norm_mul, norm_mul, norm_mul, norm_jA_I]
  ring

theorem f_zero_eq_qser {τ : ℂ} (hτ : 0 < τ.im) : f τ 0 = qser (jAcoef d) τ := by
  refine (hexp τ hτ 0).unique ?_
  convert (chi_fiber0 hexp).2 τ hτ using 1
  funext nr
  simp

theorem jH_zero_eq_qser {τ : ℂ} (hτ : 0 < τ.im) : jH d τ 0 = qser (jBcoef d) τ := by
  rw [← ((chi_fiber2 hexp).2 τ hτ).tsum_eq]
  unfold jH jA
  refine tsum_congr fun nr ↦ ?_
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring

end Chi

/-! ### The triangle -/

theorem sq_mod_four (r : ℤ) : r ^ 2 % 4 = 0 ∨ r ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd' r with ⟨l, rfl | rfl⟩
  · have : (2 * l) ^ 2 = 4 * (l * l) := by ring
    rw [this]; omega
  · have : (2 * l + 1) ^ 2 = 4 * (l * l + l) + 1 := by ring
    rw [this]; omega

theorem jW_sq_one (n : ℤ) : jW (n, 1) * jW (n, 1) = -(4 * π ^ 2) := by
  unfold jW
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem jW_sq_neg_one (n : ℤ) : jW (n, -1) * jW (n, -1) = -(4 * π ^ 2) := by
  unfold jW
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`A = B = 0` forces `d = 0`**, by induction up the triangle `4n − r²`. -/
theorem d_eq_zero_of_AB {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0)
    (hA : ∀ n, jAcoef d n = 0) (hB : ∀ n, jBcoef d n = 0) :
    ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = 0 := by
  have claim : ∀ m : ℕ, ∀ N : ℤ, N ≤ 4 * m → N % 4 = 0 ∨ N % 4 = 3 → d N = 0 := by
    intro m
    induction m with
    | zero => intro N hN _; exact hneg N (by simpa using hN)
    | succ m ih =>
      intro N hN hres
      by_cases hle : N ≤ 4 * (m : ℤ)
      · exact ih N hle hres
      set n : ℤ := (m : ℤ) + 1 with hn
      have hrest : ∀ r ∉ ({-1, 0, 1} : Finset ℤ), jc d n r = 0 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hr2 : 4 ≤ r ^ 2 := by
          rcases le_or_gt r (-2) with h | h
          · nlinarith
          · have : 2 ≤ r := by omega
            nlinarith
        unfold jc
        refine ih _ (by omega) ?_
        rcases sq_mod_four r with h | h <;> omega
      have hsA : jAcoef d n = d (4 * n - 1) + d (4 * n) + d (4 * n - 1) := by
        unfold jAcoef
        rw [tsum_eq_sum (s := {-1, 0, 1}) hrest]
        simp [jc]
        ring_nf
      have hsB : jBcoef d n = -(8 * π ^ 2) * d (4 * n - 1) := by
        unfold jBcoef
        rw [tsum_eq_sum (s := {-1, 0, 1}) fun r hr ↦ by rw [hrest r hr, zero_mul, zero_mul]]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          mul_assoc, mul_assoc, mul_assoc, jW_sq_one, jW_sq_neg_one]
        simp only [jc, jW]
        push_cast
        ring_nf
      have h3 : d (4 * n - 1) = 0 := by
        have := hB n
        rw [hsB] at this
        have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rcases mul_eq_zero.mp this with h | h
        · exfalso; apply hpi; have := neg_eq_zero.mp h; simp at this
        · exact h
      have h4 : d (4 * n) = 0 := by
        have := hA n
        rw [hsA, h3] at this
        simpa using this
      have : N = 4 * n - 1 ∨ N = 4 * n := by push_cast at hN; omega
      rcases this with rfl | rfl
      · exact h3
      · exact h4
  intro N hN
  obtain ⟨m, hm⟩ : ∃ m : ℕ, N ≤ 4 * m := ⟨N.toNat, by omega⟩
  exact claim m N hm hN

/-! ### Dimension one -/

/-- **A cusp form of weight 10 and index 1 with `d(3) = 0` vanishes.** -/
theorem jacobi_ten_one_eq_zero {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ (10 : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)
    (hneg : ∀ N ≤ 0, d N = 0) (h3 : d 3 = 0) : ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = 0 := by
  have hτ' : ∀ τ : ℂ, 0 < τ.im → 0 < (-1 / τ).im := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
    have : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτ0
    rw [neg_div, neg_neg]; positivity
  -- `χ₀ ∈ S₁₀ = 0`
  have hA : ∀ n, jAcoef d n = 0 := by
    refine qser_coeff_eq_zero_of_ten (chi_fiber0 hexp).1 (jAcoef_nonpos hneg) (fun τ hτ ↦ ?_)
    rw [← f_zero_eq_qser hexp hτ, ← f_zero_eq_qser hexp (hτ' τ hτ)]
    have := hS τ hτ 0
    simpa using this
  have h0 : ∀ τ : ℂ, 0 < τ.im → f τ 0 = 0 := by
    intro τ hτ
    rw [f_zero_eq_qser hexp hτ]
    unfold qser
    simp [hA]
  -- `χ₂ ∈ S₁₂ = ℂΔ` with no `q`-term
  have hB1 : jBcoef d 1 = 0 := by
    unfold jBcoef
    refine (tsum_congr fun r ↦ ?_).trans tsum_zero
    unfold jc
    rcases lt_trichotomy r 0 with h | rfl | h
    · rcases eq_or_lt_of_le (show r ≤ -1 by omega) with rfl | h'
      · norm_num [h3]
      · rw [hneg _ (by nlinarith), zero_mul, zero_mul]
    · simp [jW]
    · rcases eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | h'
      · norm_num [h3]
      · rw [hneg _ (by nlinarith), zero_mul, zero_mul]
  have hB : ∀ n, jBcoef d n = 0 := by
    refine qser_coeff_eq_zero_of_twelve (chi_fiber2 hexp).1 (jBcoef_nonpos hneg)
      (fun τ hτ ↦ ?_) hB1
    rw [← jH_zero_eq_qser hexp hτ, ← jH_zero_eq_qser hexp (hτ' τ hτ),
      chi2_S hexp hS h0 hτ]
    norm_num
  exact d_eq_zero_of_AB hneg hA hB

/-- The `S`-law of a Jacobi form of index one. -/
theorem JacobiForm.S_law {k : ℤ} (ψ : JacobiForm k 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ψ.toFun (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * (z ^ 2 / τ)) * ψ.toFun τ z := by
  have h := ψ.modular 0 (-1) 1 0 (by norm_num) τ hτ z
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add, one_mul, add_zero,
    mul_one] at h
  exact h

/-- **`J^cusp_{10,1} = ℂ φ_{10,1}`** on coefficients: `c₀ = c₀(3) · c₀^{φ_{10,1}}`. -/
theorem jacobi_ten_one_eq (ψ : JacobiForm 10 1) {c₀ : ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (ψ.toFun τ z))
    (hneg : ∀ N ≤ 0, c₀ N = 0) :
    ∀ N, N % 4 = 0 ∨ N % 4 = 3 → c₀ N = c₀ 3 * phiC0 N := by
  intro N hN
  have h := jacobi_ten_one_eq_zero (f := fun τ z ↦ ψ.toFun τ z - c₀ 3 * phiTenForm.toFun τ z)
    (d := fun N ↦ c₀ N - c₀ 3 * phiC0 N) (fun τ hτ z ↦ ?_) (fun τ hτ z ↦ ?_)
    (fun N hN ↦ by simp [hneg N hN, phiC0_nonpos N hN]) (by simp [phiC0_three]) N hN
  · exact sub_eq_zero.mp h
  · convert (hc τ hτ z).sub ((hasSum_jc_phiC0 τ hτ z).mul_left (c₀ 3)) using 1
    funext nr
    simp only [jc]
    ring
  · show ψ.toFun (-1 / τ) (z / τ) - c₀ 3 * phiTenForm.toFun (-1 / τ) (z / τ) = τ ^ (10 : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) * (ψ.toFun τ z - c₀ 3 * phiTenForm.toFun τ z)
    rw [JacobiForm.S_law ψ hτ, JacobiForm.S_law phiTenForm hτ]
    ring

end TauTrack.Siegel
