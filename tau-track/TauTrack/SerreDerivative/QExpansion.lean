module

public import TauTrack.SerreDerivative.Hessian
public import TauTrack.CauchyDirichlet.SigmaSeven
public import TauTrack.RamanujanTau.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import Mathlib.Tactic

/-!
# `D` on `q`-expansions, and van der Pol's formula for `τ(n)`

`D = (2πi)⁻¹ d/dz = q d/dq`.

* `IsQNice f`: `f` is `1`-periodic, holomorphic on `ℍ` and bounded at `i∞`; this is what makes
  the `q`-expansion of `f` converge to `f`. The class is closed under sums, products, scalar
  multiples and `D`.
* `hasSum_D`: for such `f`, `D f (τ) = ∑ n aₙ qⁿ` (term-by-term differentiation).
* `qExpansion_coeff_D`: **the `n`-th coefficient of `D f` is `n` times that of `f`**. So the
  analytic operator `D` and the formal derivation `θ = q d/dq` of the Cauchy algebra of `q`-series
  are the same operator (`qExpansion_D`).
* `discriminantSeries_eq`: in `ℂ⟦q⟧`, with `S = ∑ σ₃(n) qⁿ`,
  **`∑ τ(n) qⁿ = θ²S + 240 · S · θ²S − 300 · (θS)²`**. This is the `q`-expansion of the Hessian
  identity `4 E₄ D²E₄ − 5 (DE₄)² = 960 Δ` of `Hessian.lean`, with `E₄ = 1 + 240 S`.
* `ramanujanTau_vanDerPol`: **`τ(n) = n² σ₃(n) + 60 ∑_{i+j=n} (4j² − 5ij) σ₃(i) σ₃(j)`**,
  an identity of integers. This is van der Pol's identity (1951); symmetrising the summand gives
  the usual form `60 ∑ (2n − 3m)(n − 3m) σ₃(m) σ₃(n − m)`.

The identity is classical; the references (B. van der Pol 1951; D. Lanphier 2004;
B. Ramakrishnan and B. Sahu, arXiv:0711.3512, equation (1)) are cited from memory, not checked against the sources.
From the libraries: Mathlib's `hasSum_deriv_of_summable_norm` (term-by-term differentiation) and
TauCeti's `TauCeti.UpperHalfPlane.qExpansion_coeff_unique` (uniqueness of `q`-expansions).

Batch S23(a′) (`docs/ROADMAP.md`, S23; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries Derivative Function Complex PowerSeries
open TauTrack.CauchyDirichlet
open scoped Real Manifold MatrixGroups ArithmeticFunction.sigma

namespace TauTrack

local notation "𝕢" => Function.Periodic.qParam

/-- `f` is `1`-periodic, holomorphic on the upper half-plane and bounded at `i∞`. -/
structure IsQNice (f : ℍ → ℂ) : Prop where
  per : Periodic (f ∘ ofComplex) 1
  hol : MDiff f
  bdd : IsBoundedAtImInfty f

namespace IsQNice

variable {f g : ℍ → ℂ}

theorem analyticAt (hf : IsQNice f) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  analyticAt_cuspFunction_zero one_pos hf.per hf.hol hf.bdd

theorem mul (hf : IsQNice f) (hg : IsQNice g) : IsQNice (f * g) where
  per w := by
    have h1 := hf.per w
    have h2 := hg.per w
    simp only [Function.comp_apply, Pi.mul_apply] at h1 h2 ⊢
    rw [h1, h2]
  hol := hf.hol.mul hg.hol
  bdd := hf.bdd.mul hg.bdd

theorem add (hf : IsQNice f) (hg : IsQNice g) : IsQNice (f + g) where
  per w := by
    have h1 := hf.per w
    have h2 := hg.per w
    simp only [Function.comp_apply, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
  hol := hf.hol.add hg.hol
  bdd := hf.bdd.add hg.bdd

theorem smul (hf : IsQNice f) (c : ℂ) : IsQNice (c • f) where
  per w := by
    have h1 := hf.per w
    simp only [Function.comp_apply, Pi.smul_apply] at h1 ⊢
    rw [h1]
  hol := hf.hol.const_smul c
  bdd := hf.bdd.const_smul_left c

theorem of_modularForm {k : ℤ} (f : ModularForm 𝒮ℒ k) : IsQNice (⇑f) where
  per := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  hol := f.holo'
  bdd := ModularFormClass.bdd_at_infty f

/-- `D` preserves the class. -/
theorem deriv (hf : IsQNice f) : IsQNice (D f) where
  per w := by
    simp only [Function.comp_apply]
    by_cases hw : 0 < w.im
    · have hw1 : 0 < (w + 1).im := by simpa using hw
      rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw1]
      change (2 * π * Complex.I)⁻¹ * _root_.deriv (f ∘ ofComplex) (w + 1) =
        (2 * π * Complex.I)⁻¹ * _root_.deriv (f ∘ ofComplex) w
      congr 1
      have e : (fun x : ℂ => (f ∘ ofComplex) (x + 1)) = f ∘ ofComplex := funext hf.per
      rw [← deriv_comp_add_const, e]
    · have hw' : w.im ≤ 0 := not_lt.mp hw
      have hw1 : (w + 1).im ≤ 0 := by simpa using hw'
      rw [ofComplex_apply_of_im_nonpos hw', ofComplex_apply_of_im_nonpos hw1]
  hol := normalizedDerivOfComplex_mdifferentiable hf.hol
  bdd := isBoundedAtImInfty_normalizedDerivOfComplex hf.hol hf.bdd

end IsQNice

theorem qParam_one_pow (w : ℂ) (m : ℕ) :
    𝕢 1 w ^ m = cexp (2 * π * Complex.I * m * w) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Term-by-term differentiation of a `q`-expansion**: `D f (τ) = ∑ n aₙ qⁿ`. -/
theorem hasSum_D {f : ℍ → ℂ} (hf : IsQNice f) (τ : ℍ) :
    HasSum (fun m : ℕ => ((m : ℂ) * (qExpansion 1 f).coeff m) • 𝕢 1 (τ : ℂ) ^ m) (D f τ) := by
  set a : ℕ → ℂ := fun m => (qExpansion 1 f).coeff m with ha
  have hy : (0 : ℝ) < τ.im := τ.im_pos
  set U : Set ℂ := {w | τ.im / 2 < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : (τ : ℂ) ∈ U := by
    change τ.im / 2 < (τ : ℂ).im
    rw [UpperHalfPlane.coe_im]
    linarith
  set F : ℕ → ℂ → ℂ := fun m w => a m * cexp (2 * π * Complex.I * m * w) with hF
  set r : ℝ := Real.exp (-(π * τ.im)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hy
    linarith
  -- absolute convergence at `q = r`
  have hsum : Summable fun m : ℕ => ‖a m‖ * r ^ m := by
    have h := hasSum_qExpansion_of_norm_lt (h := 1) one_pos hf.per hf.hol hf.bdd (q := (r : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)
    have h2 := summable_norm_iff.mpr h.summable
    refine h2.congr fun m => ?_
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hF_le : ∀ (m : ℕ) (w : ℂ), w ∈ U → ‖F m w‖ ≤ ‖a m‖ * r ^ m := by
    intro m w hw
    have hw' : τ.im / 2 < w.im := hw
    rw [hF]
    simp only [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have e : (2 * π * Complex.I * m * w).re = -(2 * π * m * w.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [Real.pi_pos, mul_nonneg hm Real.pi_pos.le]
  have hderivAt : ∀ (m : ℕ) (w : ℂ), HasDerivAt (F m)
      (a m * (cexp (2 * π * Complex.I * m * w) * (2 * π * Complex.I * m))) w := by
    intro m w
    have h1 : HasDerivAt (fun w : ℂ => 2 * π * Complex.I * m * w) (2 * π * Complex.I * m) w := by
      simpa using (hasDerivAt_id w).const_mul (2 * π * Complex.I * m)
    exact h1.cexp.const_mul (a m)
  have hFd : ∀ m : ℕ, DifferentiableOn ℂ (F m) U := fun m w _ =>
    (hderivAt m w).differentiableAt.differentiableWithinAt
  have key := hasSum_deriv_of_summable_norm hsum hFd hUo hF_le hτU
  -- the sum is `f ∘ ofComplex` on `U`
  have heq : ∀ w ∈ U, (∑' m : ℕ, F m w) = (f ∘ ofComplex) w := by
    intro w hw
    have hw0 : 0 < w.im := lt_trans (half_pos hy) hw
    have h := hasSum_qExpansion one_pos hf.per hf.hol hf.bdd ⟨w, hw0⟩
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw0, ← h.tsum_eq]
    refine tsum_congr fun m => ?_
    rw [hF, smul_eq_mul]
    change a m * cexp (2 * π * Complex.I * m * w) = a m * 𝕢 1 w ^ m
    rw [qParam_one_pow]
  have hd : deriv (fun w : ℂ => ∑' m : ℕ, F m w) (τ : ℂ) = deriv (f ∘ ofComplex) (τ : ℂ) :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hUo.mem_nhds hτU) heq)
  rw [hd] at key
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have key2 := key.mul_left (2 * π * Complex.I)⁻¹
  convert key2 using 1
  · funext m
    rw [(hderivAt m τ).deriv, smul_eq_mul, qParam_one_pow]
    change (m : ℂ) * a m * cexp (2 * π * Complex.I * m * (τ : ℂ)) = _
    field_simp
  · rfl

/-- **`D` multiplies the `n`-th `q`-coefficient by `n`.** -/
theorem qExpansion_coeff_D {f : ℍ → ℂ} (hf : IsQNice f) (m : ℕ) :
    (qExpansion 1 (D f)).coeff m = (m : ℂ) * (qExpansion 1 f).coeff m :=
  (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hf.deriv.analyticAt (hasSum_D hf) m).symm

/-- The derivation `θ = q d/dq` of `ℂ⟦q⟧`: it multiplies the `n`-th coefficient by `n`. -/
noncomputable def theta (A : ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.mk fun n => (n : ℂ) * coeff n A

@[simp] theorem coeff_theta (A : ℂ⟦X⟧) (n : ℕ) : coeff n (theta A) = (n : ℂ) * coeff n A :=
  coeff_mk _ _

/-- **`D` on functions is `θ` on `q`-expansions.** -/
theorem qExpansion_D {f : ℍ → ℂ} (hf : IsQNice f) :
    qExpansion 1 (D f) = theta (qExpansion 1 f) := by
  ext m
  rw [coeff_theta, qExpansion_coeff_D hf]

theorem theta_one : theta (1 : ℂ⟦X⟧) = 0 := by
  ext n
  rw [coeff_theta, coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

theorem theta_add (A B : ℂ⟦X⟧) : theta (A + B) = theta A + theta B := by
  ext n
  simp [mul_add]

theorem theta_smul (c : ℂ) (A : ℂ⟦X⟧) : theta (c • A) = c • theta A := by
  ext n
  simp
  ring

/-- The `q`-expansion of `Δ`. -/
noncomputable def discriminantSeries : ℂ⟦X⟧ := qExpansion 1 discriminant

theorem coeff_discriminantSeries (n : ℕ) :
    coeff n discriminantSeries = (ramanujanTau n : ℂ) := ramanujanTau_spec n

/-- **The Hessian identity on `q`-expansions**: with `S = ∑ σ₃(n) qⁿ`,
`∑ τ(n) qⁿ = θ²S + 240 · S · θ²S − 300 · (θS)²`. -/
theorem discriminantSeries_eq :
    discriminantSeries = theta (theta (sigmaSeries 3)) +
      (240 : ℂ) • (sigmaSeries 3 * theta (theta (sigmaSeries 3))) -
      (300 : ℂ) • (theta (sigmaSeries 3) * theta (sigmaSeries 3)) := by
  have h4 : IsQNice (⇑E₄ : ℍ → ℂ) := IsQNice.of_modularForm E₄
  have hΔ : IsQNice (discriminant : ℍ → ℂ) := by
    rw [← coe_Δ₁₂]
    exact IsQNice.of_modularForm Δ₁₂
  have h1 := h4.deriv
  have h2 := h1.deriv
  -- the identity of functions, without subtraction
  have hfun : (4 : ℂ) • ((⇑E₄ : ℍ → ℂ) * D (D (⇑E₄ : ℍ → ℂ))) =
      (5 : ℂ) • (D (⇑E₄ : ℍ → ℂ) * D (⇑E₄ : ℍ → ℂ)) + (960 : ℂ) • (discriminant : ℍ → ℂ) := by
    funext z
    have := hessian_E₄ z
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination this
  have hq := congrArg (qExpansion 1) hfun
  rw [UpperHalfPlane.qExpansion_smul (h4.mul h2).analyticAt,
    UpperHalfPlane.qExpansion_mul h4.analyticAt h2.analyticAt,
    UpperHalfPlane.qExpansion_add ((h1.mul h1).smul 5).analyticAt (hΔ.smul 960).analyticAt,
    UpperHalfPlane.qExpansion_smul (h1.mul h1).analyticAt,
    UpperHalfPlane.qExpansion_mul h1.analyticAt h1.analyticAt,
    UpperHalfPlane.qExpansion_smul hΔ.analyticAt,
    qExpansion_D h1, qExpansion_D h4, qExpansion_E₄] at hq
  have e1 : theta (1 + (240 : ℂ) • sigmaSeries 3) = (240 : ℂ) • theta (sigmaSeries 3) := by
    rw [theta_add, theta_one, theta_smul, zero_add]
  rw [e1, theta_smul] at hq
  change _ = _ + (960 : ℂ) • discriminantSeries at hq
  have h960 : (960 : ℂ) • discriminantSeries = (960 : ℂ) • (theta (theta (sigmaSeries 3)) +
      (240 : ℂ) • (sigmaSeries 3 * theta (theta (sigmaSeries 3))) -
      (300 : ℂ) • (theta (sigmaSeries 3) * theta (sigmaSeries 3))) := by
    simp only [smul_eq_C_mul] at hq ⊢
    have c1 : (C (4 : ℂ) : ℂ⟦X⟧) = 4 := map_ofNat C 4
    have c2 : (C (240 : ℂ) : ℂ⟦X⟧) = 240 := map_ofNat C 240
    have c3 : (C (5 : ℂ) : ℂ⟦X⟧) = 5 := map_ofNat C 5
    have c4 : (C (960 : ℂ) : ℂ⟦X⟧) = 960 := map_ofNat C 960
    have c5 : (C (300 : ℂ) : ℂ⟦X⟧) = 300 := map_ofNat C 300
    rw [c1, c2, c3, c4] at hq
    rw [c2, c4, c5]
    linear_combination (-1 : ℂ⟦X⟧) * hq
  exact smul_right_injective _ (by norm_num : (960 : ℂ) ≠ 0) h960

/-- **van der Pol's identity**:
`τ(n) = n² σ₃(n) + 60 ∑_{i + j = n} (4j² − 5ij) σ₃(i) σ₃(j)`. -/
theorem ramanujanTau_vanDerPol (n : ℕ) :
    ramanujanTau n = (n : ℤ) ^ 2 * (σ 3 n : ℤ) +
      60 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (4 * (p.2 : ℤ) ^ 2 - 5 * (p.1 : ℤ) * (p.2 : ℤ)) * (σ 3 p.1 : ℤ) * (σ 3 p.2 : ℤ) := by
  have h := congrArg (coeff n) discriminantSeries_eq
  rw [coeff_discriminantSeries, map_sub, map_add, coeff_smul, coeff_smul, coeff_mul, coeff_mul,
    coeff_theta, coeff_theta, coeff_sigmaSeries] at h
  simp only [coeff_theta, coeff_sigmaSeries, smul_eq_mul] at h
  have h' : (ramanujanTau n : ℂ) = (((n : ℤ) ^ 2 * (σ 3 n : ℤ) +
      60 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (4 * (p.2 : ℤ) ^ 2 - 5 * (p.1 : ℤ) * (p.2 : ℤ)) * (σ 3 p.1 : ℤ) * (σ 3 p.2 : ℤ) : ℤ) : ℂ) := by
    rw [h]
    push_cast
    simp only [Finset.mul_sum]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  exact_mod_cast h'

end TauTrack
