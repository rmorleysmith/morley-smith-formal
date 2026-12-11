module

public import TauTrack.ExplicitFormula.WeilLaplacian
public import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Riesz.ExplicitFormula
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Growth
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing
public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.ContinuedL
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
import Mathlib.Tactic

/-!
# Weil's explicit formula from the first Riesz formula, for `ξ` and `ξ_K` (S75, route B′)

TauCeti proves, unconditionally, the first Riesz explicit formula for `ζ` and for the Dedekind
zeta function `ζ_K` of every number field: for `y ≥ 1`,
`Σ_ρ m_ρ y^ρ / (ρ(1 − ρ)) = Σ_{n ≤ y} Λ(n) (y/n − 1) + E(y)`,
the sum over the zeros of the entire function `ξ` (resp. `ξ_K(s) = s(s − 1) Λ_K(s)`), with `E`
explicit: a main term from the pole, a gamma correction from the trivial zeros, a constant.
This file integrates it twice against a test function and obtains Weil's explicit formula for
both, with no further input.

In `x = log y`, put `W(x) = e^{−x/2} Σ_ρ m_ρ e^{ρx} / (ρ(1 − ρ))` (`rieszWeight`). Three facts:

* `W` is even, because the zeros are symmetric under `ρ ↦ 1 − ρ` (`rieszWeight_neg`).
* `L = D² − 1/4` has `L e^{(ρ−1/2)x} = −ρ(1 − ρ) e^{(ρ−1/2)x}`, so against a test function `u`,
  `∫ W · L u = −Σ_ρ m_ρ û(ρ)` termwise (`integral_rieszWeight_mul_weilLap`). The factor
  `ρ(1 − ρ) = 1/4 + γ²` cancels: it is the Laplace eigenvalue `s(1 − s)` of `y^s`.
* For `x ≥ 0` the Riesz ramp `e^{−x/2}(e^x/n − 1)₊` is `n^{−1/2} k(x − log n)`, `k` the Green's
  function of `L` (`cexp_mul_max_eq_greenKernel`), so its pairing with `L u` is `n^{−1/2} u(log n)`.

With `|x|` for the even extension, every test function `u ∈ C²_c(ℝ, ℂ)` satisfies
`Σ_ρ m_ρ û(ρ) = −Σ_n Λ(n) n^{−1/2} (u(log n) + u(−log n)) − ∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`
(`zeroSide_eq_of_riesz`). The last integral is the archimedean term: it carries the poles at
`0` and `1` and the gamma factor together. The Riemann hypothesis, and the extended Riemann
hypothesis for `K`, enter only as hypotheses, in the positivity statements.

## Main results

* `zeroSide_eq_of_riesz`: the generic step, for an entire `f` of order `< 2` whose zeros lie in
  `0 < Re s < 1` symmetrically and satisfy a first Riesz formula.
* `zeta_rieszWeil`: **Weil's explicit formula for `ζ`**, proved from TauCeti's Riesz formula.
* `dedekind_rieszWeil`: **Weil's explicit formula for `ζ_K`**, with prime side the ideal von
  Mangoldt function `Λ_K(n) = Σ_{N𝔞 = n} Λ_K(𝔞)`.
* `zeta_weil_positivity`, `dedekind_weil_positivity`: under RH (resp. ERH for `K`), the prime
  and archimedean side of `u ⋆ ũ` is `≥ 0`.

Classical: Riemann (1859), von Mangoldt (1895), Landau (1908) for the Riesz formula; Dedekind
(1871, 1877) for `ζ_K`, Hecke (1917) for its continuation and functional equation;
Weil (1952) for the explicit formula as a distribution identity; Guinand (1948).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set TauCeti TauCeti.LFunctions
open scoped ComplexConjugate ComplexOrder

/-! ### The zero weight and the zero side -/

section Generic

variable {f : ℂ → ℂ}

/-- For an entire function the divisor counts zeros with their analytic order. -/
theorem toNat_divisor_eq_analyticOrderNatAt (hf : Differentiable ℂ f) (ρ : ℂ) :
    (MeromorphicOn.divisor f univ ρ).toNat = analyticOrderNatAt f ρ := by
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt (fun z _ ↦ (hf.analyticAt z).meromorphicAt)
    (hf.analyticAt ρ) (mem_univ ρ), Int.toNat_natCast]

/-- The zero weight `W(x) = e^{−x/2} Σ_ρ m_ρ e^{ρx} / (ρ(1 − ρ))`, from TauCeti's first Riesz
zero series at `y = e^x`. -/
noncomputable def rieszWeight (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  cexp (-(x : ℂ) / 2) * rieszZeroSeries f (Real.exp x)

theorem rieszWeight_eq_tsum (f : ℂ → ℂ) (x : ℝ) :
    rieszWeight f x = ∑' ρ : (MeromorphicOn.divisor f univ).support,
      ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) *
        cexp (((ρ : ℂ) - 1 / 2) * x) := by
  rw [rieszWeight, rieszZeroSeries_def, ← tsum_mul_left]
  refine tsum_congr fun ρ ↦ ?_
  rw [TauCeti.ofReal_exp_cpow, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- **The zero weight is even**: the zeros are symmetric under `ρ ↦ 1 − ρ`, and both
`ρ(1 − ρ)` and the multiplicity are invariant. This is Poincaré duality, `u(x) ↔ u(−x)`. -/
theorem rieszWeight_neg (hf : Differentiable ℂ f)
    (hsym : ∀ ρ, analyticOrderNatAt f (1 - ρ) = analyticOrderNatAt f ρ) (x : ℝ) :
    rieszWeight f (-x) = rieszWeight f x := by
  have hm : MeromorphicOn f univ := fun z _ ↦ (hf.analyticAt z).meromorphicAt
  have hd (ρ : ℂ) : MeromorphicOn.divisor f univ (1 - ρ) = MeromorphicOn.divisor f univ ρ := by
    rw [hm.divisor_eq_analyticOrderNatAt (hf.analyticAt _) (mem_univ _),
      hm.divisor_eq_analyticOrderNatAt (hf.analyticAt _) (mem_univ _), hsym]
  let S := (MeromorphicOn.divisor f univ).support
  have hmem (ρ : S) : 1 - (ρ : ℂ) ∈ S := by
    simpa only [S, Function.mem_support, hd] using ρ.2
  let e : S ≃ S :=
    { toFun := fun ρ ↦ ⟨1 - ρ, hmem ρ⟩
      invFun := fun ρ ↦ ⟨1 - ρ, hmem ρ⟩
      left_inv := fun ρ ↦ by ext; simp
      right_inv := fun ρ ↦ by ext; simp }
  rw [rieszWeight_eq_tsum, rieszWeight_eq_tsum]
  refine Eq.trans ?_ (e.tsum_eq _)
  refine tsum_congr fun ρ ↦ ?_
  have h1 : (1 - (ρ : ℂ)) * (1 - (1 - ρ)) = ρ * (1 - ρ) := by ring
  have h2 : (1 - (ρ : ℂ) - 1 / 2) * (x : ℂ) = ((ρ : ℂ) - 1 / 2) * ((-x : ℝ) : ℂ) := by
    push_cast; ring
  simp only [e, Equiv.coe_fn_mk, hd, h1, h2]

/-- TauCeti's divisor-indexed zero sums agree with `zeroSide`, indexed by the zero set. -/
theorem tsum_divisor_eq_zeroSide (hf : Differentiable ℂ f) (u : ℝ → ℂ) :
    ∑' ρ : (MeromorphicOn.divisor f univ).support,
      ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) * bilatFourier u ρ = zeroSide f u := by
  have hm : MeromorphicOn f univ := fun z _ ↦ (hf.analyticAt z).meromorphicAt
  let g : ℂ → ℂ := fun ρ ↦ (analyticOrderNatAt f ρ : ℂ) * bilatFourier u ρ
  have hsupp : Function.support g ⊆ {ρ | f ρ = 0} := fun ρ hρ ↦ by
    by_contra hne
    apply hρ
    have : analyticOrderAt f ρ = 0 := (hf.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne
    simp [g, analyticOrderNatAt, this]
  have hsupp' : Function.support g ⊆ (MeromorphicOn.divisor f univ).support := fun ρ hρ ↦ by
    have hn : analyticOrderNatAt f ρ ≠ 0 := fun h0 ↦ hρ (by simp [g, h0])
    rw [Function.mem_support, hm.divisor_eq_analyticOrderNatAt (hf.analyticAt ρ) (mem_univ ρ)]
    exact_mod_cast hn
  rw [zeroSide]
  calc _ = ∑' ρ : (MeromorphicOn.divisor f univ).support, g ρ :=
        tsum_congr fun ρ ↦ by rw [toNat_divisor_eq_analyticOrderNatAt hf]
    _ = ∑' ρ, g ρ := tsum_subtype_eq_of_support_subset hsupp'
    _ = ∑' ρ : {ρ | f ρ = 0}, g ρ := (tsum_subtype_eq_of_support_subset hsupp).symm

/-- **The zero side as an integral.** Against `L u = u'' − u/4`, the zero weight gives
`∫ W · L u = −Σ_ρ m_ρ û(ρ)`, termwise, since `L e^{(ρ−1/2)x} = −ρ(1 − ρ) e^{(ρ−1/2)x}` and the
coefficients `m_ρ / (ρ(1 − ρ))` are absolutely summable for order `< 2`. The zeros may lie on
the edges `Re s = 0, 1`, as long as `f(0) f(1) ≠ 0`. -/
theorem integral_rieszWeight_mul_weilLap_of_Icc {A : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hstrip : ∀ ρ, f ρ = 0 → ρ.re ∈ Icc 0 1)
    (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    ∫ x : ℝ, rieszWeight f x * weilLap u x = -zeroSide f u := by
  let S := (MeromorphicOn.divisor f univ).support
  have hd : IsDiscrete S := by simpa [S] using (MeromorphicOn.divisor f univ).discreteSupport
  have : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp hd
  have : Countable S := countable_of_Lindelof_of_discrete
  let c (ρ : S) : ℂ := ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))
  let F (ρ : S) (x : ℝ) : ℂ := c ρ * (cexp (((ρ : ℂ) - 1 / 2) * x) * weilLap u x)
  have hzero (ρ : S) : f ρ = 0 := (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop
  have hre (ρ : S) : (ρ : ℂ).re ∈ Icc 0 1 := hstrip ρ (hzero ρ)
  have hL := continuous_weilLap hu
  have hLs := hasCompactSupport_weilLap hus
  have hexp (ρ : S) : Continuous fun x : ℝ ↦ cexp (((ρ : ℂ) - 1 / 2) * x) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)
  have hFi (ρ : S) : Integrable (F ρ) :=
    (continuous_const.mul ((hexp ρ).mul hL)).integrable_of_hasCompactSupport
      hLs.mul_left.mul_left
  let B : ℝ → ℝ := fun x ↦ Real.exp (|x| / 2) * ‖weilLap u x‖
  have hBi : Integrable B :=
    ((Real.continuous_exp.comp (continuous_abs.div_const 2)).mul
      hL.norm).integrable_of_hasCompactSupport hLs.norm.mul_left
  have hnorm (ρ : S) : ∫ x, ‖F ρ x‖ ≤ ‖c ρ‖ * ∫ x, B x := by
    rw [← integral_const_mul]
    refine integral_mono (hFi ρ).norm (hBi.const_mul _) fun x ↦ ?_
    simp only [F, B, norm_mul, Complex.norm_exp]
    gcongr
    obtain ⟨h0, h1⟩ := hre ρ
    simp only [mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    norm_num
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> nlinarith
  have hsum : Summable fun ρ : S ↦ ∫ x, ‖F ρ x‖ :=
    ((h.summable_norm_divisor_div_mul_one_sub hf hA).mul_right (∫ x, B x)).of_nonneg_of_le
      (fun ρ ↦ integral_nonneg fun x ↦ norm_nonneg _) hnorm
  have hHS := hasSum_integral_of_summable_integral_norm hFi hsum
  have hpt (x : ℝ) : rieszWeight f x * weilLap u x = ∑' ρ : S, F ρ x := by
    rw [rieszWeight_eq_tsum, ← tsum_mul_right]
    exact tsum_congr fun ρ ↦ by simp only [F, c]; ring
  have hval (ρ : S) : ∫ x, F ρ x =
      -(((MeromorphicOn.divisor f univ ρ).toNat : ℂ) * bilatFourier u ρ) := by
    have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ hf0 (h ▸ hzero ρ)
    have hρ1 : 1 - (ρ : ℂ) ≠ 0 := fun h ↦ hf1 (sub_eq_zero.mp h ▸ hzero ρ)
    simp only [F]
    rw [integral_const_mul, integral_cexp_mul_weilLap hu hus]
    simp only [c]
    field_simp
  simp_rw [hpt]
  rw [← hHS.tsum_eq, tsum_congr hval, tsum_neg, tsum_divisor_eq_zeroSide hf]

/-- `integral_rieszWeight_mul_weilLap_of_Icc` with the zeros in the open strip. -/
theorem integral_rieszWeight_mul_weilLap {A : ℝ} (h : OrderLE f A) (hf : Differentiable ℂ f)
    (hA : A < 2) (hstrip : ∀ ρ, f ρ = 0 → ρ.re ∈ Ioo 0 1) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    ∫ x : ℝ, rieszWeight f x * weilLap u x = -zeroSide f u :=
  integral_rieszWeight_mul_weilLap_of_Icc h hf hA (fun ρ hρ ↦ Ioo_subset_Icc_self (hstrip ρ hρ))
    (fun h0 ↦ by simpa using hstrip 0 h0) (fun h1 ↦ by simpa using hstrip 1 h1) hu hus

/-- Under the critical-line hypothesis for `f`, the zero side of `u ⋆ ũ` is
`Σ_ρ m_ρ |û(ρ)|² ≥ 0`. -/
theorem zeroSide_weilConv_nonneg (hcrit : ∀ ρ, f ρ = 0 → ρ.re = 1 / 2) {u : ℝ → ℂ}
    (hu : Continuous u) (hus : HasCompactSupport u) :
    0 ≤ zeroSide f (weilConv u (weilAdjoint u)) := by
  have hterm : ∀ ρ : {ρ : ℂ // f ρ = 0},
      (analyticOrderNatAt f ρ.1 : ℂ) * bilatFourier (weilConv u (weilAdjoint u)) ρ.1 =
        (((analyticOrderNatAt f ρ.1 : ℝ) * ‖bilatFourier u ρ.1‖ ^ 2 : ℝ) : ℂ) := fun ρ ↦ by
    rw [bilatFourier_weilConv_weilAdjoint hu hus (hcrit ρ.1 ρ.2)]
    push_cast
    ring
  rw [zeroSide, tsum_congr hterm, ← Complex.ofReal_tsum]
  exact Complex.zero_le_real.mpr (tsum_nonneg fun ρ ↦ by positivity)

end Generic

/-! ### The Riesz ramps are Green kernels -/

/-- Since `k(0) = 0`, the two reflected kernels add up to the kernel at `|x|`. -/
theorem greenKernel_abs_sub {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    greenKernel (|x| - a) = greenKernel (x - a) + greenKernel (-x - a) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, greenKernel_of_nonpos (by linarith : -x - a ≤ 0), add_zero]
  · rw [abs_of_neg hx, greenKernel_of_nonpos (by linarith : x - a ≤ 0), zero_add]

theorem exp_neg_half_mul_max_eq {n : ℝ} (hn : 0 < n) (t : ℝ) :
    Real.exp (-t / 2) * max (Real.exp t / n - 1) 0 =
      (if 0 ≤ t - Real.log n then 2 * Real.sinh ((t - Real.log n) / 2) else 0) /
        Real.exp (Real.log n / 2) := by
  have het : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hnQ : n = Real.exp (Real.log n / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * (Real.log n / 2) = Real.log n by push_cast; ring, Real.exp_log hn]
  have hneg : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  split_ifs with h
  · have hle : n ≤ Real.exp t := by rwa [sub_nonneg, Real.log_le_iff_le_exp hn] at h
    rw [max_eq_left (by rw [sub_nonneg, le_div_iff₀ hn]; linarith), Real.sinh_eq]
    have h1 : Real.exp ((t - Real.log n) / 2) = Real.exp (t / 2) / Real.exp (Real.log n / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    have h2 : Real.exp (-((t - Real.log n) / 2)) =
        Real.exp (Real.log n / 2) / Real.exp (t / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1, h2, hneg, het]
    have hE := Real.exp_pos (t / 2)
    have hQ := Real.exp_pos (Real.log n / 2)
    generalize Real.exp (t / 2) = E at *
    generalize Real.exp (Real.log n / 2) = Q at *
    subst hnQ
    field_simp
  · push Not at h
    have hlt : Real.exp t < n := by rwa [sub_neg, Real.lt_log_iff_exp_lt hn] at h
    rw [max_eq_right (by rw [sub_nonpos, div_le_one hn]; exact hlt.le), mul_zero, zero_div]

/-- **The Riesz ramp is the Green kernel**: for `n ≥ 1`,
`e^{−t/2} (e^t/n − 1)₊ = n^{−1/2} k(t − log n)`. -/
theorem cexp_mul_max_eq_greenKernel {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    cexp (-(t : ℂ) / 2) * ((max (Real.exp t / n - 1) 0 : ℝ) : ℂ) =
      greenKernel (t - Real.log n) / (n : ℂ) ^ (1 / 2 : ℂ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (n : ℂ) ^ (1 / 2 : ℂ) = ((Real.exp (Real.log n / 2) : ℝ) : ℂ) := by
    have := Complex.ofReal_cpow hn0.le (1 / 2)
    push_cast at this
    rw [← this, Real.rpow_def_of_pos hn0]
    congr 2
    ring
  have hexp : cexp (-(t : ℂ) / 2) = ((Real.exp (-t / 2) : ℝ) : ℂ) := by
    rw [ofReal_exp, ofReal_div, ofReal_neg, ofReal_ofNat]
  have hk : greenKernel (t - Real.log n) =
      (((if 0 ≤ t - Real.log n then 2 * Real.sinh ((t - Real.log n) / 2) else 0 : ℝ)) : ℂ) := by
    unfold greenKernel
    split_ifs <;> simp
  rw [hsq, hexp, hk, ← ofReal_mul, ← ofReal_div, exp_neg_half_mul_max_eq hn0]

/-! ### From the Riesz formula to Weil's explicit formula -/

/-- The archimedean side of route B′: `∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`, for the
non-arithmetic part `E` of a first Riesz formula. -/
noncomputable def rieszArch (E : ℝ → ℂ) (u : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, cexp (-((|x| : ℝ) : ℂ) / 2) * E (Real.exp |x|) * weilLap u x

/-- **Route B′, the generic step.** If an entire `f` of order `< 2`, with `f(0) f(1) ≠ 0` and
zeros in `0 ≤ Re s ≤ 1` symmetric under `ρ ↦ 1 − ρ`, satisfies the first Riesz formula
`Σ_ρ m_ρ y^ρ/(ρ(1 − ρ)) = Σ_{n ≤ y} a(n) (y/n − 1) + E(y)` for `y ≥ 1`, then Weil's explicit
formula holds for every test function:
`Σ_ρ m_ρ û(ρ) = −Σ_n a(n) n^{−1/2} (u(log n) + u(−log n)) − ∫ e^{−|x|/2} E(e^{|x|}) (L u)`. -/
theorem zeroSide_eq_of_riesz_of_Icc {f : ℂ → ℂ} {A : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hstrip : ∀ ρ, f ρ = 0 → ρ.re ∈ Icc 0 1)
    (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0)
    (hsym : ∀ ρ, analyticOrderNatAt f (1 - ρ) = analyticOrderNatAt f ρ)
    (a : ℕ → ℂ) {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1))
    (hriesz : ∀ y : ℝ, 1 ≤ y → rieszZeroSeries f y = rieszSum a y + E y)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide f u = -primeSide a a u - rieszArch E u := by
  obtain ⟨R₁, hR₁⟩ := exists_eq_zero_of_lt_abs hus
  obtain ⟨R₂, hR₂⟩ := exists_eq_zero_of_lt_abs (hasCompactSupport_weilLap hus)
  set N := ⌊Real.exp (max R₁ R₂)⌋₊
  have hL := continuous_weilLap hu
  have hLs := hasCompactSupport_weilLap hus
  let k (n : ℕ) (x : ℝ) : ℂ := a n / (n : ℂ) ^ (1 / 2 : ℂ) *
    ((greenKernel (x - Real.log n) + greenKernel (-x - Real.log n)) * weilLap u x)
  let w (x : ℝ) : ℂ := cexp (-((|x| : ℝ) : ℂ) / 2) * E (Real.exp |x|) * weilLap u x
  have hW (x : ℝ) : rieszWeight f x * weilLap u x = ∑ n ∈ Finset.Icc 1 N, k n x + w x := by
    by_cases hx : R₂ < |x|
    · simp [k, w, hR₂ x hx]
    push Not at hx
    have habs : rieszWeight f x = rieszWeight f |x| := by
      rcases abs_cases x with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h']
      · rw [h', rieszWeight_neg hf hsym]
    have hfl : ⌊Real.exp |x|⌋₊ ≤ N :=
      Nat.floor_le_floor (Real.exp_le_exp.mpr (hx.trans (le_max_right _ _)))
    rw [habs, rieszWeight, hriesz _ (Real.one_le_exp (abs_nonneg x)),
      rieszSum_eq_sum_max_of_floor_le a hfl, mul_add, Finset.mul_sum, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 := (Finset.mem_Icc.mp hn).1
    rw [mul_left_comm, cexp_mul_max_eq_greenKernel hn1,
      greenKernel_abs_sub (Real.log_natCast_nonneg n)]
    simp only [k]
    ring
  have hk2 (n : ℕ) (σ : ℝ) :
      Integrable fun x : ℝ ↦ greenKernel (σ * x - Real.log n) * weilLap u x :=
    ((continuous_greenKernel.comp ((continuous_const.mul continuous_id).sub
      continuous_const)).mul hL).integrable_of_hasCompactSupport hLs.mul_left
  have hki (n : ℕ) : Integrable (k n) := by
    simp only [k, add_mul]
    refine Integrable.const_mul ?_ _
    convert (hk2 n 1).add (hk2 n (-1)) using 2
    simp
  have hwi : Integrable w := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hLs.mul_left
    refine ((Complex.continuous_exp.comp
      ((continuous_ofReal.comp continuous_abs).neg.div_const 2)).mul ?_).mul hL
    exact hE.comp_continuous (Real.continuous_exp.comp continuous_abs)
      fun x ↦ Real.one_le_exp (abs_nonneg x)
  have hint : ∫ x, rieszWeight f x * weilLap u x =
      (∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 / 2 : ℂ) * (u (Real.log n) + u (-Real.log n)))
        + rieszArch E u := by
    simp_rw [hW]
    rw [integral_add (integrable_finsetSum _ fun n _ ↦ hki n) hwi,
      integral_finsetSum _ fun n _ ↦ hki n]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [k]
    rw [integral_const_mul]
    congr 1
    simp_rw [add_mul]
    have h1 := hk2 n 1
    have h2 := hk2 n (-1)
    simp only [one_mul, neg_one_mul] at h1 h2
    rw [integral_add h1 h2, integral_greenKernel_mul_weilLap hu hus,
      integral_greenKernel_neg_mul_weilLap hu hus]
  have hprime : primeSide a a u =
      ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 / 2 : ℂ) * (u (Real.log n) + u (-Real.log n)) := by
    rw [primeSide, tsum_eq_sum (s := Finset.Icc 1 N)]
    · exact Finset.sum_congr rfl fun n _ ↦ by ring
    · intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · have hmN : N < m := by
          by_contra hle
          push Not at hle
          exact hm (Finset.mem_Icc.mpr ⟨hm0, hle⟩)
        have hlog : R₁ < Real.log m := by
          have hlt : Real.exp (max R₁ R₂) < m :=
            (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hmN)
          rw [Real.lt_log_iff_exp_lt (by positivity)]
          exact (Real.exp_le_exp.mpr (le_max_left _ _)).trans_lt hlt
        have h1 : u (Real.log m) = 0 := hR₁ _ (hlog.trans_le (le_abs_self _))
        have h2 : u (-Real.log m) = 0 :=
          hR₁ _ (by rw [abs_neg]; exact hlog.trans_le (le_abs_self _))
        simp [h1, h2]
  have hZ := integral_rieszWeight_mul_weilLap_of_Icc h hf hA hstrip hf0 hf1 hu hus
  rw [hint, ← hprime] at hZ
  linear_combination hZ

/-- **Route B′, the generic step**, with the zeros in the open strip. -/
theorem zeroSide_eq_of_riesz {f : ℂ → ℂ} {A : ℝ} (h : OrderLE f A) (hf : Differentiable ℂ f)
    (hA : A < 2) (hstrip : ∀ ρ, f ρ = 0 → ρ.re ∈ Ioo 0 1)
    (hsym : ∀ ρ, analyticOrderNatAt f (1 - ρ) = analyticOrderNatAt f ρ)
    (a : ℕ → ℂ) {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1))
    (hriesz : ∀ y : ℝ, 1 ≤ y → rieszZeroSeries f y = rieszSum a y + E y)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide f u = -primeSide a a u - rieszArch E u :=
  zeroSide_eq_of_riesz_of_Icc h hf hA (fun ρ hρ ↦ Ioo_subset_Icc_self (hstrip ρ hρ))
    (fun h0 ↦ by simpa using hstrip 0 h0) (fun h1 ↦ by simpa using hstrip 1 h1) hsym a hE hriesz
    hu hus

/-! ### `ζ` -/

/-- The non-arithmetic part of the first Riesz formula for `ζ`:
`E(y) = y(1 + γ) − y log y − G(y) − log 2π`, with `G` the trivial-zero gamma correction. -/
noncomputable def zetaRieszMain (y : ℝ) : ℂ :=
  (y : ℂ) * (1 + (Real.eulerMascheroniConstant : ℂ)) - (y : ℂ) * Real.log y -
    rieszGammaCorrection 2 2 y - (Real.log (2 * Real.pi) : ℂ)

/-- TauCeti's first Riesz explicit formula for `ζ`, solved for the zero series. -/
theorem rieszZeroSeries_zetaEntireCompletion {y : ℝ} (hy : 1 ≤ y) :
    rieszZeroSeries zetaEntireCompletion y =
      rieszSum (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) y + zetaRieszMain y := by
  have h := PrimitiveDirichletCharacter.rieszRemainder_one_eq_riemannZetaRieszZeroSide hy
  rw [PrimitiveDirichletCharacter.rieszRemainder_one, riemannZetaRieszZeroSide_def] at h
  rw [zetaRieszMain]
  linear_combination -h

theorem continuousOn_zetaRieszMain : ContinuousOn zetaRieszMain (Ici 1) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  exact (((continuous_ofReal.continuousOn.mul continuousOn_const).sub
    (continuous_ofReal.continuousOn.mul hlog)).sub
      (continuousOn_rieszGammaCorrection zero_lt_two zero_lt_two)).sub continuousOn_const

/-- **Weil's explicit formula for `ζ`, proved** (discharging E1 in the B′ form): for every
`u ∈ C²_c(ℝ, ℂ)`, `Σ_ρ m_ρ û(ρ) = −Σ_n Λ(n) n^{−1/2} (u(log n) + u(−log n)) −
∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`. -/
theorem zeta_rieszWeil {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide zetaEntireCompletion u =
      -primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
        (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) u - rieszArch zetaRieszMain u :=
  zeroSide_eq_of_riesz orderLE_zetaEntireCompletion differentiable_zetaEntireCompletion
    (by norm_num) (fun _ hρ ↦ re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
    (fun ρ ↦ by rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
      zetaZeroMult_one_sub])
    _ continuousOn_zetaRieszMain (fun _ hy ↦ rieszZeroSeries_zetaEntireCompletion hy) hu hus

/-- **E2 for `ζ` without E1 as an input**: under RH (a hypothesis), the prime and archimedean
side of `u ⋆ ũ` is `≥ 0`. -/
theorem zeta_weil_positivity (hRH : RiemannHypothesis) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    0 ≤ -primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
        (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (weilConv u (weilAdjoint u)) -
      rieszArch zetaRieszMain (weilConv u (weilAdjoint u)) := by
  rw [← zeta_rieszWeil (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)]
  exact zeroSide_weilConv_nonneg (fun _ hρ ↦ re_eq_half_of_zetaEntireCompletion_eq_zero hRH hρ)
    hu.continuous hus

/-! ### `ζ_K` -/

section Dedekind

variable (K : Type*) [Field K] [NumberField K]

/-- Dedekind's `ξ_K(s) = s(s − 1) Λ_K(s)`, `Λ_K = |d_K|^{s/2} Γ_ℝ^{r₁} Γ_ℂ^{r₂} ζ_K`, as an entire
function (the poles at `0` and `1` removed). -/
noncomputable def dedekindXi : ℂ → ℂ :=
  toMeromorphicNFOn (fun s : ℂ ↦ s * (s - 1) * completedDedekindZeta K s) univ

theorem differentiable_dedekindXi : Differentiable ℂ (dedekindXi K) :=
  differentiable_toMeromorphicNFOn_mul_completedDedekindZeta K

/-- `ξ_K(0) = ξ_K(1) = 2hR/w · 2^{r₁+r₂−1}`, in TauCeti's normalisation. -/
theorem dedekindXi_zero : dedekindXi K 0 = dedekindXi K 1 := by
  rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_zero,
    toMeromorphicNFOn_mul_completedDedekindZeta_one]

/-- **The functional equation `ξ_K(1 − s) = ξ_K(s)`** (Hecke). -/
theorem dedekindXi_one_sub (s : ℂ) : dedekindXi K (1 - s) = dedekindXi K s := by
  by_cases h0 : s = 0
  · subst h0
    rw [sub_zero, dedekindXi_zero]
  by_cases h1 : s = 1
  · subst h1
    rw [sub_self, dedekindXi_zero]
  have h0' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1' : 1 - s ≠ 1 := fun h ↦ h0 (by linear_combination -h)
  rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0' h1',
    toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0 h1, completedDedekindZeta_one_sub]
  ring

/-- TauCeti's general entire completion of the Dedekind card is `ξ_K`. -/
theorem dedekindZetaData_entireCompletion :
    (dedekindZetaData K).entireCompletion = dedekindXi K := by
  simp [AnalyticLFunctionData.entireCompletion_def, AnalyticLFunctionData.polarPolynomial_def,
    Finsupp.prod_add_index', pow_add, dedekindXi]

theorem analyticOrderNatAt_dedekindXi_one_sub (ρ : ℂ) :
    analyticOrderNatAt (dedekindXi K) (1 - ρ) = analyticOrderNatAt (dedekindXi K) ρ := by
  have h := (dedekindZetaData_hasFunctionalEquation K).analyticOrderNatAt_entireCompletion_one_sub
    (dedekindZetaData_hasMeromorphicContinuation K) ρ
  rwa [dedekindZetaData_dual, dedekindZetaData_entireCompletion] at h

/-- The zeros of `ξ_K` lie in the open critical strip. -/
theorem re_mem_Ioo_of_dedekindXi_eq_zero {ρ : ℂ} (hρ : dedekindXi K ρ = 0) :
    ρ.re ∈ Ioo 0 1 := by
  refine ⟨?_, re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K hρ⟩
  have h1 := re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K
    (ρ := 1 - ρ) (by rw [← dedekindXi, dedekindXi_one_sub]; exact hρ)
  simp only [sub_re, one_re] at h1
  linarith

/-- The non-arithmetic part of the first Riesz formula for `ζ_K`:
`E_K(y) = y(1 + γ_K) − y log y − G_K(y) − (c_K + (r₁ + r₂ − 1)(1 + log y))`, with `γ_K` the
Euler–Kronecker constant, `G_K = r₁ G(2,2) + r₂ G(1,1)` the trivial-zero correction and `c_K`
the finite part of `ζ_K'/ζ_K` at `0`. -/
noncomputable def dedekindRieszMain (y : ℝ) : ℂ :=
  ((y * (1 + NumberField.eulerKroneckerConstant K) - y * Real.log y : ℝ) : ℂ) -
    dedekindZetaRieszGammaCorrection K y -
    (logDerivFinitePart (dedekindZetaC K) 0 +
      ((NumberField.InfinitePlace.nrRealPlaces K : ℂ) +
        NumberField.InfinitePlace.nrComplexPlaces K - 1) * (1 + (Real.log y : ℂ)))

/-- TauCeti's first Riesz explicit formula for `ζ_K`, solved for the zero series. -/
theorem rieszZeroSeries_dedekindXi {y : ℝ} (hy : 1 ≤ y) :
    rieszZeroSeries (dedekindXi K) y =
      rieszSum (normCoeff K IdealArithmeticFunction.vonMangoldt) y + dedekindRieszMain K y := by
  have h := PrimitiveRayClassCharacter.rieszRemainder_one_eq_dedekindZetaRieszZeroSide K hy
  rw [PrimitiveRayClassCharacter.rieszRemainder_one, dedekindZetaRieszZeroSide_def] at h
  rw [dedekindRieszMain, dedekindXi]
  linear_combination -h

theorem continuousOn_dedekindRieszMain : ContinuousOn (dedekindRieszMain K) (Ici 1) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have hmain : ContinuousOn (fun y : ℝ ↦
      ((y * (1 + NumberField.eulerKroneckerConstant K) - y * Real.log y : ℝ) : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn ((continuousOn_id.mul continuousOn_const).sub
      (continuousOn_id.mul (Real.continuousOn_log.mono fun y hy ↦
        (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')))
  exact (hmain.sub (continuousOn_dedekindZetaRieszGammaCorrection K)).sub
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))

/-- **Weil's explicit formula for `ζ_K`, proved**: for every `u ∈ C²_c(ℝ, ℂ)`,
`Σ_ρ m_ρ û(ρ) = −Σ_n Λ_K(n) n^{−1/2} (u(log n) + u(−log n)) − ∫ e^{−|x|/2} E_K(e^{|x|}) (L u)`,
the zeros those of `ξ_K` and `Λ_K(n) = Σ_{N𝔞 = n} Λ(𝔞)`. -/
theorem dedekind_rieszWeil {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide (dedekindXi K) u =
      -primeSide (normCoeff K IdealArithmeticFunction.vonMangoldt)
        (normCoeff K IdealArithmeticFunction.vonMangoldt) u -
        rieszArch (dedekindRieszMain K) u :=
  zeroSide_eq_of_riesz (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K)
    (differentiable_dedekindXi K) (by norm_num) (fun _ hρ ↦ re_mem_Ioo_of_dedekindXi_eq_zero K hρ)
    (analyticOrderNatAt_dedekindXi_one_sub K) _ (continuousOn_dedekindRieszMain K)
    (fun _ hy ↦ rieszZeroSeries_dedekindXi K hy) hu hus

/-- ERH for `K` (TauCeti's `DedekindERH`, about `ζ_K`) puts every zero of `ξ_K` on the line. -/
theorem re_eq_half_of_dedekindXi_eq_zero (hERH : DedekindERH K) {ρ : ℂ}
    (hρ : dedekindXi K ρ = 0) : ρ.re = 1 / 2 := by
  have hstrip := re_mem_Ioo_of_dedekindXi_eq_zero K hρ
  have hord := (dedekindZetaData_hasMeromorphicContinuation K)
    |>.meromorphicOrderAt_continuedL_pos_of_entireCompletion_eq_zero
      (s := ρ) (by rw [dedekindZetaData_entireCompletion]; exact hρ)
  rw [dedekindZetaData_continuedL] at hord
  refine (dedekindERH_def K).mp hERH ρ ⟨hstrip, mem_univ _⟩ ?_
  rw [MeromorphicOn.divisor_apply (meromorphic_dedekindZetaC K).meromorphicOn (mem_univ ρ)]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (meromorphicOrderAt_dedekindZetaC_ne_top K ρ)
  rw [← hm] at hord ⊢
  simpa using hord

/-- **E2 for `ζ_K`**: under ERH for `K` (a hypothesis), the prime and archimedean side of
`u ⋆ ũ` is `≥ 0`. -/
theorem dedekind_weil_positivity (hERH : DedekindERH K) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    0 ≤ -primeSide (normCoeff K IdealArithmeticFunction.vonMangoldt)
        (normCoeff K IdealArithmeticFunction.vonMangoldt) (weilConv u (weilAdjoint u)) -
      rieszArch (dedekindRieszMain K) (weilConv u (weilAdjoint u)) := by
  rw [← dedekind_rieszWeil K (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)]
  exact zeroSide_weilConv_nonneg (fun _ hρ ↦ re_eq_half_of_dedekindXi_eq_zero K hERH hρ)
    hu.continuous hus

end Dedekind

end TauTrack.ExplicitFormula
