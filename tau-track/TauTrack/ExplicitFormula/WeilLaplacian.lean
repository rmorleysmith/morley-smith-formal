module

public import TauTrack.ExplicitFormula.ExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# The operator `L = D² − 1/4` on test functions (S75, route B′)

In the variable `x = log y`, conjugating the half-plane Laplacian `y² d²/dy²` by `y^{1/2}` gives
`L = D² − 1/4`: `y² (y^{1/2} f(log y))'' = y^{1/2} (f'' − f/4)(log y)`. The power `y^s` becomes
`e^{(s−1/2)x}`, and `L e^{(s−1/2)x} = ((s − 1/2)² − 1/4) e^{(s−1/2)x} = −s(1−s) e^{(s−1/2)x}`,
the eigenvalue `s(s − 1)` of `y^s`. Since `L` is formally self-adjoint, pairing with `L u` for a
test function `u ∈ C²_c(ℝ, ℂ)` moves `L` onto the exponential: two integrations by parts give
`∫ e^{(s−1/2)x} (L u)(x) dx = −s(1−s) û(s)`, with `û` the bilateral transform `bilatFourier`.

The ramp `k(t) = 2 sinh(t/2)` solves `k'' = k/4` with `k(0) = 0`, `k'(0) = 1`. So
`greenKernel (x − a) = k(x − a)·1_{x ≥ a}` is the forward Green's function of `L` on the
half-line `[a, ∞)`: `L_x greenKernel (x − a) = δ_a` in distributions. In terms of test
functions, `∫ greenKernel (x − a) (L u)(x) dx = u(a)`: on `[a, ∞)` the integrand is the
derivative of `g(x) = k(x − a) u'(x) − k'(x − a) u(x)`, with `g(a) = −u(a)` and `g = 0` beyond
the support of `u`.

## Main results

* `integral_cexp_mul_weilLap`: `∫ e^{(s−1/2)x} (L u)(x) dx = −s(1−s) û(s)`.
* `integral_greenKernel_mul_weilLap`: `∫ greenKernel (x − a) (L u)(x) dx = u(a)`.
* `integral_greenKernel_neg_mul_weilLap`: `∫ greenKernel (−x − a) (L u)(x) dx = u(−a)`.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory

/-- `L u = u'' − u/4`, in the variable `x = log y`. -/
noncomputable def weilLap (u : ℝ → ℂ) (x : ℝ) : ℂ := deriv (deriv u) x - u x / 4

/-- The ramp kernel `k(t) = 2 sinh(t/2)` for `t ≥ 0`, and `0` for `t < 0`. -/
noncomputable def greenKernel (t : ℝ) : ℂ :=
  if 0 ≤ t then ((2 * Real.sinh (t / 2) : ℝ) : ℂ) else 0

/-! ### Support and regularity -/

/-- A function on `ℝ` vanishing beyond some radius has compact support. -/
theorem hasCompactSupport_of_eq_zero_of_lt_abs {f : ℝ → ℂ} {R : ℝ}
    (h : ∀ x : ℝ, R < |x| → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx ↦ h x (by
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx)

/-- A compactly supported function and its first two derivatives vanish beyond some radius. -/
theorem exists_deriv_eq_zero_of_lt_abs {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∃ R : ℝ, 0 < R ∧
      ∀ x : ℝ, R < |x| → u x = 0 ∧ deriv u x = 0 ∧ deriv (deriv u) x = 0 := by
  obtain ⟨R₀, h₀⟩ := exists_eq_zero_of_lt_abs hus
  obtain ⟨R₁, h₁⟩ := exists_eq_zero_of_lt_abs hus.deriv
  obtain ⟨R₂, h₂⟩ := exists_eq_zero_of_lt_abs hus.deriv.deriv
  refine ⟨|R₀| + |R₁| + |R₂| + 1, by positivity, fun x hx ↦ ⟨h₀ x ?_, h₁ x ?_, h₂ x ?_⟩⟩ <;>
    linarith [le_abs_self R₀, le_abs_self R₁, le_abs_self R₂, abs_nonneg R₀, abs_nonneg R₁,
      abs_nonneg R₂]

/-- The derivative of a `C²` function is `C¹`. -/
theorem contDiff_one_deriv {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hu
  exact hu.deriv'

theorem continuous_deriv_deriv {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) :
    Continuous (deriv (deriv u)) :=
  (contDiff_one_deriv hu).continuous_deriv le_rfl

theorem continuous_weilLap {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) : Continuous (weilLap u) := by
  unfold weilLap
  exact (continuous_deriv_deriv hu).sub (hu.continuous.div_const 4)

theorem hasCompactSupport_weilLap {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    HasCompactSupport (weilLap u) := by
  obtain ⟨R, -, hR⟩ := exists_deriv_eq_zero_of_lt_abs hus
  refine hasCompactSupport_of_eq_zero_of_lt_abs (R := R) fun x hx ↦ ?_
  obtain ⟨h₀, -, h₂⟩ := hR x hx
  rw [weilLap, h₀, h₂]
  simp

theorem greenKernel_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    greenKernel t = ((2 * Real.sinh (t / 2) : ℝ) : ℂ) := by
  simp only [greenKernel, ht, ↓reduceIte]

theorem greenKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) : greenKernel t = 0 := by
  unfold greenKernel
  split_ifs with h
  · simp [le_antisymm ht h]
  · rfl

theorem continuous_greenKernel : Continuous greenKernel := by
  unfold greenKernel
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id fun t ht ↦ ?_
  · fun_prop
  · subst ht
    simp

/-- Reflection commutes with `L`. -/
theorem weilLap_comp_neg (u : ℝ → ℂ) (x : ℝ) :
    weilLap (fun y ↦ u (-y)) x = weilLap u (-x) := by
  have h : deriv (fun y ↦ u (-y)) = fun y ↦ -deriv u (-y) :=
    funext fun y ↦ deriv_comp_neg u y
  rw [weilLap, weilLap, h, deriv.fun_neg, deriv_comp_neg, neg_neg]

/-! ### The exponential eigenfunctions -/

/-- `d/dx e^{cx} = c e^{cx}`. -/
theorem hasDerivAt_cexp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ cexp (c * y)) (c * cexp (c * x)) x := by
  have h := (((hasDerivAt_id' (x := (x : ℂ))).const_mul c).cexp).comp_ofReal
  convert h using 1
  ring

/-- `∫ e^{cx} (L u)(x) dx = (c² − 1/4) ∫ u(x) e^{cx} dx`: integrate by parts twice. -/
theorem integral_cexp_mul_weilLap_eq {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (c : ℂ) :
    ∫ x : ℝ, cexp (c * x) * weilLap u x = (c ^ 2 - 1 / 4) * ∫ x : ℝ, u x * cexp (c * x) := by
  obtain ⟨R, -, hR⟩ := exists_deriv_eq_zero_of_lt_abs hus
  have hd₁ : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have hd₂ := continuous_deriv_deriv hu
  -- `G = e^{cx} u' − c e^{cx} u` has `G' = e^{cx} u'' − c² e^{cx} u`
  have hG : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ cexp (c * y) * deriv u y - c * cexp (c * y) * u y)
      (cexp (c * x) * deriv (deriv u) x - c ^ 2 * (u x * cexp (c * x))) x := by
    intro x
    have hEx := hasDerivAt_cexp_mul_ofReal c x
    convert (hEx.mul (hu.differentiable_deriv_two x).hasDerivAt).sub
      ((hEx.const_mul c).mul (hu.differentiable (by norm_num) x).hasDerivAt) using 1
    ring
  have hGc : Continuous fun y : ℝ ↦ cexp (c * y) * deriv u y - c * cexp (c * y) * u y := by
    fun_prop
  have hG'c : Continuous fun x : ℝ ↦
      cexp (c * x) * deriv (deriv u) x - c ^ 2 * (u x * cexp (c * x)) := by
    fun_prop
  have hGi := hGc.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_of_eq_zero_of_lt_abs (R := R) fun x hx ↦ by
      simp [(hR x hx).1, (hR x hx).2.1])
  have hG'i := hG'c.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_of_eq_zero_of_lt_abs (R := R) fun x hx ↦ by
      simp [(hR x hx).1, (hR x hx).2.2])
  have hUi : Integrable fun x : ℝ ↦ u x * cexp (c * x) :=
    (by fun_prop : Continuous fun x : ℝ ↦ u x * cexp (c * x)).integrable_of_hasCompactSupport
      hus.mul_right
  have hpt : ∀ x : ℝ, cexp (c * x) * weilLap u x =
      (cexp (c * x) * deriv (deriv u) x - c ^ 2 * (u x * cexp (c * x))) +
        (c ^ 2 - 1 / 4) * (u x * cexp (c * x)) := fun x ↦ by
    rw [weilLap]
    ring
  simp_rw [hpt]
  rw [integral_add hG'i (hUi.const_mul _),
    integral_eq_zero_of_hasDerivAt_of_integrable hG hG'i hGi, zero_add, integral_const_mul]

/-- `e^{(s−1/2)x}` is an eigenfunction of `L` with eigenvalue `(s−1/2)² − 1/4 = −s(1−s)`;
integrate by parts twice. -/
theorem integral_cexp_mul_weilLap {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (s : ℂ) :
    ∫ x : ℝ, cexp ((s - 1 / 2) * x) * weilLap u x = -(s * (1 - s)) * bilatFourier u s := by
  rw [integral_cexp_mul_weilLap_eq hu hus, bilatFourier]
  congr 1
  ring

/-! ### The Green's function -/

/-- The primitive `k(x − a) u'(x) − k'(x − a) u(x)` has derivative `k(x − a) (L u)(x)`, where
`k(t) = 2 sinh(t/2)`, because `k'' = k/4`. -/
theorem hasDerivAt_greenPrimitive {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (a x : ℝ) :
    HasDerivAt (fun y ↦ ((2 * Real.sinh ((y - a) / 2) : ℝ) : ℂ) * deriv u y -
      (Real.cosh ((y - a) / 2) : ℂ) * u y)
      (((2 * Real.sinh ((x - a) / 2) : ℝ) : ℂ) * weilLap u x) x := by
  have ht : HasDerivAt (fun y : ℝ ↦ (y - a) / 2) (1 / 2) x :=
    ((hasDerivAt_id' (x := x)).sub_const a).div_const 2
  have hs := (ht.sinh.const_mul 2).ofReal_comp
  have hc := ht.cosh.ofReal_comp
  convert (hs.mul (hu.differentiable_deriv_two x).hasDerivAt).sub
    (hc.mul (hu.differentiable (by norm_num) x).hasDerivAt) using 1
  rw [weilLap]
  push_cast
  ring

/-- `greenKernel (· − a)` is the Green's function of `L`. -/
theorem integral_greenKernel_mul_weilLap {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (a : ℝ) :
    ∫ x : ℝ, greenKernel (x - a) * weilLap u x = u a := by
  obtain ⟨R, hR0, hR⟩ := exists_deriv_eq_zero_of_lt_abs hus
  obtain ⟨S, rfl⟩ : ∃ S, S = R + |a| + 1 := ⟨_, rfl⟩
  have hRS : R < |R + |a| + 1| := by
    rw [abs_of_pos (by positivity)]
    linarith [abs_nonneg a]
  have haS : a < R + |a| + 1 := by linarith [le_abs_self a]
  have hsupp : Function.support (fun x ↦ greenKernel (x - a) * weilLap u x) ⊆
      Set.Ioc a (R + |a| + 1) := by
    intro x hx
    rw [Function.mem_support] at hx
    constructor
    · by_contra h
      exact hx (by rw [greenKernel_of_nonpos (by linarith [not_lt.mp h]), zero_mul])
    · by_contra h
      have hRx : R < |x| := by linarith [not_le.mp h, le_abs_self x, abs_nonneg a]
      obtain ⟨h₀, -, h₂⟩ := hR x hRx
      exact hx (by rw [weilLap, h₀, h₂]; simp)
  have hEq : Set.EqOn (fun x ↦ greenKernel (x - a) * weilLap u x)
      (fun x ↦ ((2 * Real.sinh ((x - a) / 2) : ℝ) : ℂ) * weilLap u x)
      (Set.uIcc a (R + |a| + 1)) := by
    intro x hx
    rw [Set.uIcc_of_le haS.le] at hx
    simp only [greenKernel_of_nonneg (sub_nonneg.mpr hx.1)]
  have hint : IntervalIntegrable
      (fun x ↦ ((2 * Real.sinh ((x - a) / 2) : ℝ) : ℂ) * weilLap u x) volume a
      (R + |a| + 1) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ ((2 * Real.sinh ((x - a) / 2) : ℝ) : ℂ)).mul
      (continuous_weilLap hu)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    intervalIntegral.integral_congr hEq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_greenPrimitive hu a x) hint]
  obtain ⟨h₀, h₁, -⟩ := hR _ hRS
  simp [h₀, h₁]

theorem integral_greenKernel_neg_mul_weilLap {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (a : ℝ) :
    ∫ x : ℝ, greenKernel (-x - a) * weilLap u x = u (-a) := by
  have hv : ContDiff ℝ 2 (fun y ↦ u (-y)) := hu.comp contDiff_neg
  obtain ⟨R, hR⟩ := exists_eq_zero_of_lt_abs hus
  have hvs : HasCompactSupport (fun y ↦ u (-y)) :=
    hasCompactSupport_of_eq_zero_of_lt_abs fun x hx ↦ hR _ (by rwa [abs_neg])
  have h := integral_greenKernel_mul_weilLap hv hvs a
  simp only [weilLap_comp_neg] at h
  rw [← h, ← integral_neg_eq_self]
  simp only [neg_neg]

end TauTrack.ExplicitFormula
