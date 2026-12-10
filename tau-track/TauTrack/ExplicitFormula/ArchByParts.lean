module

public import TauTrack.ExplicitFormula.RieszWeil
import Mathlib.Tactic

/-!
# The archimedean term of `ζ`, by parts (S75, route B′)

Weil's explicit formula for `ζ` from the Riesz formula (`zeta_rieszWeil`) carries its archimedean
term as `rieszArch zetaRieszMain u = ∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`, with `L = D² − 1/4` and
`E(y) = y(1 + γ) − y log y − G(y) − log 2π`, `G` the gamma correction of the trivial zeros. This
file evaluates that integral in closed form by integrating by parts on the half-line.

Folding `x ↦ −x` onto `t > 0` (`integral_abs_mul_eq_integral_Ioi`) pairs `A(t) = e^{−t/2} E(e^t)`
with `L v`, for the even part `v(t) = u(t) + u(−t)`. Since `L` is formally self-adjoint and
`v'(0) = 0`, every smooth `h` satisfies `∫_0^∞ h · L v = 2 h'(0) u(0) + ∫_0^∞ (L h) v`
(`integral_Ioi_mul_weilLap_even`): the boundary term at `0` is `h'(0) v(0) − h(0) v'(0)`. For
`t > 0`,
`A(t) = (1 + γ) e^{t/2} − t e^{t/2} − log 2π · e^{−t/2} + Σ_{k ≥ 1} e^{−(2k+1/2)t} / (2k(2k + 1))`.

* **The polar part.** `L` kills `e^{±t/2}` and sends `t e^{t/2}` to `e^{t/2}`, so this part gives
  `(γ − 1 + log 2π) u(0) − ∫_0^∞ e^{t/2} v`.
* **The trivial zeros.** The zero `s = −2k` of `ζ` contributes `e^{−(2k+1/2)t} / (2k(2k + 1))`, and
  `e^{−(2k+1/2)t} = e^{(s−1/2)t}` is an eigenfunction of `L` with eigenvalue
  `(2k + 1/2)² − 1/4 = 2k(2k + 1) = s(s − 1)`. The eigenvalue cancels the weight, exactly as
  `ρ(1 − ρ)` cancels for the nontrivial zeros, and the term contributes
  `∫_0^∞ e^{−(2k+1/2)t} v − (1/(2k) + 1/(2k + 1)) u(0)`.

The two halves of the last term are not summable separately (`∫_0^∞ e^{−bt} v ≈ 2u(0)/b`), so
the series is kept grouped; `hasSum_neg_log_two` is the constant that regroups the `u(0)` terms
against a harmonic series.

## Main results

* `integral_Ioi_mul_weilLap_even`: integration by parts against `L` on the half-line.
* `hasSum_rieszArch_zetaRieszMain`: `rieszArch zetaRieszMain u = (γ − 1 + log 2π) u(0) −
  ∫_0^∞ e^{t/2} v + Σ_{n ≥ 0} [∫_0^∞ e^{−(2n+5/2)t} v − (1/(2n + 2) + 1/(2n + 3)) u(0)]`.
* `zetaPoleSide_eq_integral`: the polar term `û(0) + û(1) = ∫_0^∞ (e^{t/2} + e^{−t/2}) v`.
* `hasSum_neg_log_two`: `Σ_n (1/(n + 2) − 1/(2n + 2) − 1/(2n + 3)) = −log 2`.

Classical: Weil (1952) for the archimedean term of the explicit formula as a distribution;
Riemann (1859), von Mangoldt (1895) and Landau (1908) for the Riesz formula it comes from.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology TauCeti

/-! ### Folding an integral over `ℝ` onto the half-line -/

/-- A function `g(|x|) w(x)` integrable on `ℝ` folds to an integrable function on `t > 0`. -/
theorem integrableOn_Ioi_abs_mul {g w : ℝ → ℂ} (h : Integrable fun x ↦ g |x| * w x) :
    IntegrableOn (fun t ↦ g t * (w t + w (-t))) (Ioi 0) := by
  have h1 : IntegrableOn (fun t ↦ g t * w t) (Ioi 0) :=
    h.integrableOn.congr_fun (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t ↦ g t * w (-t)) (Ioi 0) :=
    h.comp_neg.integrableOn.congr_fun (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)])
      measurableSet_Ioi
  exact (h1.add h2).congr_fun (fun t _ ↦ by simp [mul_add]) measurableSet_Ioi

/-- **Folding onto the half-line**: `∫_ℝ g(|x|) w(x) dx = ∫_0^∞ g(t) (w(t) + w(−t)) dt`. -/
theorem integral_abs_mul_eq_integral_Ioi {g w : ℝ → ℂ} (h : Integrable fun x ↦ g |x| * w x) :
    ∫ x, g |x| * w x = ∫ t in Ioi 0, g t * (w t + w (-t)) := by
  have h1 : IntegrableOn (fun t ↦ g t * w t) (Ioi 0) :=
    h.integrableOn.congr_fun (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t ↦ g t * w (-t)) (Ioi 0) :=
    h.comp_neg.integrableOn.congr_fun (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)])
      measurableSet_Ioi
  have hneg := integral_comp_neg_Ioi 0 (fun x ↦ g |x| * w x)
  rw [neg_zero] at hneg
  have e1 : ∫ t in Ioi 0, g |t| * w t = ∫ t in Ioi 0, g t * w t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]
  have e2 : ∫ t in Ioi 0, g |(-t)| * w (-t) = ∫ t in Ioi 0, g t * w (-t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]
  rw [← integral_add_compl measurableSet_Ioi h, compl_Ioi, ← hneg, e1, e2, ← integral_add h1 h2]
  simp only [mul_add]

/-- The even part `u(t) + u(−t)` of a compactly supported function has compact support. -/
theorem hasCompactSupport_add_comp_neg {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    HasCompactSupport fun t ↦ u t + u (-t) := by
  obtain ⟨R, hR⟩ := exists_eq_zero_of_lt_abs hus
  exact hasCompactSupport_of_eq_zero_of_lt_abs fun x hx ↦ by
    rw [hR x hx, hR (-x) (by rwa [abs_neg]), add_zero]

/-! ### Integration by parts on the half-line -/

/-- **Integration by parts against `L` on the half-line.** For `h ∈ C²(ℝ)` and the even part
`v(t) = u(t) + u(−t)` of a test function, `∫_0^∞ h · L v = 2 h'(0) u(0) + ∫_0^∞ (h'' − h/4) v`:
the primitive `h v' − h' v` of `h · L v − (L h) v` is `−2 h'(0) u(0)` at `0`, since `v'(0) = 0`,
and vanishes beyond the support. -/
theorem integral_Ioi_mul_weilLap_even {h h' h'' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (hd' : ∀ t, HasDerivAt h' (h'' t) t) (hc : Continuous h'') {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∫ t in Ioi (0 : ℝ), (h t : ℂ) * (weilLap u t + weilLap u (-t)) =
      2 * (h' 0 : ℂ) * u 0 +
        ∫ t in Ioi (0 : ℝ), ((h'' t - h t / 4 : ℝ) : ℂ) * (u t + u (-t)) := by
  obtain ⟨R, hR0, hR⟩ := exists_deriv_eq_zero_of_lt_abs hus
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  have hL := continuous_weilLap hu
  have hGd : ∀ t, HasDerivAt
      (fun y ↦ (h y : ℂ) * (deriv u y - deriv u (-y)) - (h' y : ℂ) * (u y + u (-y)))
      ((h t : ℂ) * (weilLap u t + weilLap u (-t)) -
        ((h'' t - h t / 4 : ℝ) : ℂ) * (u t + u (-t))) t := by
    intro t
    have hu1 : HasDerivAt u (deriv u t) t := (hu.differentiable (by norm_num) t).hasDerivAt
    have hu1' : HasDerivAt (fun y ↦ u (-y)) (-deriv u (-t)) t :=
      ((hu.differentiable (by norm_num) (-t)).hasDerivAt.scomp t
        (hasDerivAt_neg t)).congr_deriv (by simp)
    have hu2 : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      (hu.differentiable_deriv_two t).hasDerivAt
    have hu2' : HasDerivAt (fun y ↦ deriv u (-y)) (-deriv (deriv u) (-t)) t :=
      ((hu.differentiable_deriv_two (-t)).hasDerivAt.scomp t
        (hasDerivAt_neg t)).congr_deriv (by simp)
    convert ((hd t).ofReal_comp.mul (hu2.sub hu2')).sub ((hd' t).ofReal_comp.mul (hu1.add hu1'))
      using 1
    rw [weilLap, weilLap]
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast
    ring
  have hvs := hasCompactSupport_add_comp_neg hus
  have hLvs := hasCompactSupport_add_comp_neg (hasCompactSupport_weilLap hus)
  have hv : Continuous fun t ↦ u t + u (-t) :=
    hu.continuous.add (hu.continuous.comp continuous_neg)
  have hLv : Continuous fun t ↦ weilLap u t + weilLap u (-t) := hL.add (hL.comp continuous_neg)
  have hi1 : IntegrableOn (fun t ↦ (h t : ℂ) * (weilLap u t + weilLap u (-t))) (Ioi 0) :=
    (((continuous_ofReal.comp hhc).mul hLv).integrable_of_hasCompactSupport
      hLvs.mul_left).integrableOn
  have hi2 : IntegrableOn (fun t ↦ ((h'' t - h t / 4 : ℝ) : ℂ) * (u t + u (-t))) (Ioi 0) :=
    (((continuous_ofReal.comp (hc.sub (hhc.div_const 4))).mul hv).integrable_of_hasCompactSupport
      hvs.mul_left).integrableOn
  have hlim : Tendsto
      (fun y ↦ (h y : ℂ) * (deriv u y - deriv u (-y)) - (h' y : ℂ) * (u y + u (-y))) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with t ht
    have ht0 : 0 < t := hR0.trans ht
    obtain ⟨h0, h1, -⟩ := hR t (by rwa [abs_of_pos ht0])
    obtain ⟨h0', h1', -⟩ := hR (-t) (by rwa [abs_neg, abs_of_pos ht0])
    simp [h0, h1, h0', h1']
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hGd t) (hi1.sub hi2) hlim
  rw [integral_sub hi1 hi2] at hFTC
  simp only [neg_zero, sub_self, mul_zero, zero_sub, sub_neg_eq_add] at hFTC
  linear_combination hFTC

/-- `e^{ct}` is an eigenfunction of `L` with eigenvalue `c² − 1/4`:
`∫_0^∞ e^{ct} L v = 2c u(0) + (c² − 1/4) ∫_0^∞ e^{ct} v`. -/
theorem integral_Ioi_exp_mul_weilLap_even (c : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (c * t) : ℂ) * (weilLap u t + weilLap u (-t)) =
      2 * (c : ℂ) * u 0 +
        ((c : ℂ) ^ 2 - 1 / 4) * ∫ t in Ioi (0 : ℝ), (Real.exp (c * t) : ℂ) * (u t + u (-t)) := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * t)) t :=
    (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)
  have hd' (t : ℝ) : HasDerivAt (fun t ↦ c * Real.exp (c * t)) (c ^ 2 * Real.exp (c * t)) t :=
    ((hd t).const_mul c).congr_deriv (by ring)
  rw [integral_Ioi_mul_weilLap_even hd hd' (by fun_prop) hu hus, ← integral_const_mul]
  congr 1
  · simp
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    push_cast
    ring

/-- The polar part `P(t) = (1 + γ) e^{t/2} − t e^{t/2} − log 2π · e^{−t/2}` of `e^{−t/2} E(e^t)`
has `L P = −e^{t/2}` and `2P'(0) = γ − 1 + log 2π`. -/
theorem integral_Ioi_zetaPolar_mul_weilLap_even {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    ∫ t in Ioi (0 : ℝ), (((1 + Real.eulerMascheroniConstant) * Real.exp (t / 2) -
        t * Real.exp (t / 2) - Real.log (2 * Real.pi) * Real.exp (-(t / 2)) : ℝ) : ℂ) *
        (weilLap u t + weilLap u (-t)) =
      ((Real.eulerMascheroniConstant : ℂ) - 1 + Real.log (2 * Real.pi)) * u 0 -
        ∫ t in Ioi (0 : ℝ), (Real.exp (t / 2) : ℂ) * (u t + u (-t)) := by
  set γ := Real.eulerMascheroniConstant
  set ℓ := Real.log (2 * Real.pi)
  have hp (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (t / 2)) (Real.exp (t / 2) / 2) t :=
    (((hasDerivAt_id' t).div_const 2).exp).congr_deriv (by ring)
  have hm (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-(t / 2))) (-(Real.exp (-(t / 2)) / 2)) t := by
    convert ((hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))).exp using 1
    · funext x
      ring_nf
    · ring_nf
  have hd (t : ℝ) : HasDerivAt
      (fun t ↦ (1 + γ) * Real.exp (t / 2) - t * Real.exp (t / 2) - ℓ * Real.exp (-(t / 2)))
      ((1 + γ) / 2 * Real.exp (t / 2) - (1 + t / 2) * Real.exp (t / 2) +
        ℓ / 2 * Real.exp (-(t / 2))) t :=
    ((((hp t).const_mul (1 + γ)).sub ((hasDerivAt_id' t).mul (hp t))).sub
      ((hm t).const_mul ℓ)).congr_deriv (by ring)
  have hd' (t : ℝ) : HasDerivAt
      (fun t ↦ (1 + γ) / 2 * Real.exp (t / 2) - (1 + t / 2) * Real.exp (t / 2) +
        ℓ / 2 * Real.exp (-(t / 2)))
      ((1 + γ) / 4 * Real.exp (t / 2) - (1 + t / 4) * Real.exp (t / 2) -
        ℓ / 4 * Real.exp (-(t / 2))) t :=
    ((((hp t).const_mul ((1 + γ) / 2)).sub
      ((((hasDerivAt_id' t).div_const 2).const_add 1).mul (hp t))).add
      ((hm t).const_mul (ℓ / 2))).congr_deriv (by ring)
  rw [integral_Ioi_mul_weilLap_even hd hd' (by fun_prop) hu hus,
    sub_eq_add_neg (a := ((γ : ℂ) - 1 + ℓ) * u 0), ← integral_neg]
  congr 1
  · simp only [Real.exp_zero, neg_zero, zero_div]
    push_cast
    ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show (1 + γ) / 4 * Real.exp (t / 2) - (1 + t / 4) * Real.exp (t / 2) -
        ℓ / 4 * Real.exp (-(t / 2)) - ((1 + γ) * Real.exp (t / 2) - t * Real.exp (t / 2) -
          ℓ * Real.exp (-(t / 2))) / 4 = -Real.exp (t / 2) by ring]
    push_cast
    ring

/-! ### The gamma correction as a sum of eigenfunctions -/

/-- At `y = e^t`, `−e^{−t/2} G(e^t) = Σ_n e^{−(2n + 5/2)t} / ((2n + 2)(2n + 3))`: the trivial
zero `−2k`, `k = n + 1`, gives the eigenfunction `e^{−(2k+1/2)t}` of `L`, with eigenvalue
`2k(2k + 1)`. -/
theorem neg_cexp_mul_rieszGammaCorrection (t : ℝ) :
    -(cexp (-(t : ℂ) / 2) * rieszGammaCorrection 2 2 (Real.exp t)) =
      ∑' n : ℕ, ((Real.exp (-((2 * n + 5 / 2) * t)) / ((2 * n + 2) * (2 * n + 3)) : ℝ) : ℂ) := by
  rw [rieszGammaCorrection_def, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have he : cexp (((-((2 * n + 5 / 2) * t) : ℝ) : ℂ)) =
      cexp (-(t : ℂ) / 2) * cexp (t * -((2 + 2 * n : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ofReal_exp_cpow, ofReal_div, ofReal_exp, he]
  push_cast
  ring

/-- The weights `1/(2k(2k + 1))` of the trivial zeros are summable. -/
theorem summable_one_div_two_mul_add_two_mul :
    Summable fun n : ℕ ↦ 1 / ((2 * (n : ℝ) + 2) * (2 * n + 3)) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).of_nonneg_of_le (fun n ↦ by positivity)
    fun n ↦ ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-! ### The archimedean term -/

/-- **The archimedean term of `ζ` in closed form.** With `v(t) = u(t) + u(−t)`,
`rieszArch zetaRieszMain u = (γ − 1 + log 2π) u(0) − ∫_0^∞ e^{t/2} v +
Σ_{n ≥ 0} [∫_0^∞ e^{−(2n+5/2)t} v − (1/(2n + 2) + 1/(2n + 3)) u(0)]`: the polar part of `E` by
parts, and the trivial zeros termwise as eigenfunctions of `L`. -/
theorem hasSum_rieszArch_zetaRieszMain {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦ (∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-((2 * n + 5 / 2) * t)) : ℂ) * (u t + u (-t))) -
        (1 / (2 * (n : ℂ) + 2) + 1 / (2 * (n : ℂ) + 3)) * u 0)
      (rieszArch zetaRieszMain u -
        ((Real.eulerMascheroniConstant : ℂ) - 1 + Real.log (2 * Real.pi)) * u 0 +
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (t / 2) : ℂ) * (u t + u (-t))) := by
  have hL := continuous_weilLap hu
  have hLs := hasCompactSupport_weilLap hus
  have hLv : Continuous fun t ↦ weilLap u t + weilLap u (-t) := hL.add (hL.comp continuous_neg)
  have hLvs := hasCompactSupport_add_comp_neg hLs
  have hLvi : Integrable fun t ↦ weilLap u t + weilLap u (-t) :=
    hLv.integrable_of_hasCompactSupport hLvs
  -- fold `rieszArch` onto the half-line
  have hwi : Integrable fun x : ℝ ↦
      (fun t : ℝ ↦ cexp (-(t : ℂ) / 2) * zetaRieszMain (Real.exp t)) |x| * weilLap u x := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hLs.mul_left
    refine ((Complex.continuous_exp.comp
      ((continuous_ofReal.comp continuous_abs).neg.div_const 2)).mul ?_).mul hL
    exact continuousOn_zetaRieszMain.comp_continuous (Real.continuous_exp.comp continuous_abs)
      fun x ↦ Real.one_le_exp (abs_nonneg x)
  have hR : rieszArch zetaRieszMain u = ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) / 2) * zetaRieszMain (Real.exp t) * (weilLap u t + weilLap u (-t)) := by
    rw [rieszArch]
    exact integral_abs_mul_eq_integral_Ioi (w := weilLap u)
      (g := fun t : ℝ ↦ cexp (-(t : ℂ) / 2) * zetaRieszMain (Real.exp t)) hwi
  have hgi : IntegrableOn (fun t : ℝ ↦
      cexp (-(t : ℂ) / 2) * zetaRieszMain (Real.exp t) * (weilLap u t + weilLap u (-t)))
      (Ioi 0) :=
    integrableOn_Ioi_abs_mul (w := weilLap u)
      (g := fun t : ℝ ↦ cexp (-(t : ℂ) / 2) * zetaRieszMain (Real.exp t)) hwi
  -- the series of eigenfunctions
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((Real.exp (-((2 * n + 5 / 2) * t)) / ((2 * n + 2) * (2 * n + 3)) : ℝ) : ℂ) *
      (weilLap u t + weilLap u (-t))
  have hpt (t : ℝ) :
      cexp (-(t : ℂ) / 2) * zetaRieszMain (Real.exp t) * (weilLap u t + weilLap u (-t)) =
        (((1 + Real.eulerMascheroniConstant) * Real.exp (t / 2) -
          t * Real.exp (t / 2) - Real.log (2 * Real.pi) * Real.exp (-(t / 2)) : ℝ) : ℂ) *
          (weilLap u t + weilLap u (-t)) + ∑' n, F n t := by
    have hsplit : cexp (-(t : ℂ) / 2) * zetaRieszMain (Real.exp t) =
        (((1 + Real.eulerMascheroniConstant) * Real.exp (t / 2) -
          t * Real.exp (t / 2) - Real.log (2 * Real.pi) * Real.exp (-(t / 2)) : ℝ) : ℂ) +
          -(cexp (-(t : ℂ) / 2) * rieszGammaCorrection 2 2 (Real.exp t)) := by
      rw [zetaRieszMain, Real.log_exp]
      have e2 : ((Real.exp t : ℝ) : ℂ) = (Real.exp (t / 2) : ℂ) * (Real.exp (t / 2) : ℂ) := by
        rw [← ofReal_mul, ← Real.exp_add, add_halves]
      have e3 : cexp (-(t : ℂ) / 2) = (Real.exp (-(t / 2)) : ℂ) := by
        rw [ofReal_exp]
        congr 1
        push_cast
        ring
      have e4 : (Real.exp (-(t / 2)) : ℂ) * (Real.exp (t / 2) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
      rw [e3, e2]
      simp only [ofReal_sub, ofReal_mul, ofReal_add, ofReal_one]
      linear_combination ((1 + (Real.eulerMascheroniConstant : ℂ)) * (Real.exp (t / 2) : ℂ) -
        (t : ℂ) * (Real.exp (t / 2) : ℂ)) * e4
    rw [hsplit, neg_cexp_mul_rieszGammaCorrection, add_mul, ← tsum_mul_right]
  have hPi : IntegrableOn (fun t ↦ (((1 + Real.eulerMascheroniConstant) * Real.exp (t / 2) -
        t * Real.exp (t / 2) - Real.log (2 * Real.pi) * Real.exp (-(t / 2)) : ℝ) : ℂ) *
        (weilLap u t + weilLap u (-t))) (Ioi 0) :=
    (((continuous_ofReal.comp (by fun_prop)).mul hLv).integrable_of_hasCompactSupport
      hLvs.mul_left).integrableOn
  have hFi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (((continuous_ofReal.comp (by fun_prop)).mul hLv).integrable_of_hasCompactSupport
      hLvs.mul_left).integrableOn
  have hbound (n : ℕ) : ∫ t in Ioi 0, ‖F n t‖ ≤
      1 / ((2 * (n : ℝ) + 2) * (2 * n + 3)) * ∫ t in Ioi 0, ‖weilLap u t + weilLap u (-t)‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hFi n).norm (hLvi.integrableOn.norm.const_mul _)
      measurableSet_Ioi fun t ht ↦ ?_
    simp only [F, norm_mul, norm_real, Real.norm_eq_abs]
    gcongr
    rw [abs_of_nonneg (by positivity)]
    gcongr
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (le_of_lt ht)))
  have hsum : Summable fun n ↦ ∫ t in Ioi 0, ‖F n t‖ :=
    (summable_one_div_two_mul_add_two_mul.mul_right _).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) hbound
  have hHS := hasSum_integral_of_summable_integral_norm hFi hsum
  have hFn (n : ℕ) : ∫ t in Ioi 0, F n t =
      (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-((2 * n + 5 / 2) * t)) : ℂ) * (u t + u (-t))) -
        (1 / (2 * (n : ℂ) + 2) + 1 / (2 * (n : ℂ) + 3)) * u 0 := by
    have hF : ∀ t, F n t = ((1 / ((2 * n + 2) * (2 * n + 3)) : ℝ) : ℂ) *
        ((Real.exp (-((2 * n + 5 / 2) * t)) : ℂ) * (weilLap u t + weilLap u (-t))) := fun t ↦ by
      simp only [F]
      rw [ofReal_div, ofReal_div, ofReal_one]
      ring
    have hE := integral_Ioi_exp_mul_weilLap_even (-(2 * n + 5 / 2)) hu hus
    simp only [neg_mul] at hE
    simp_rw [hF]
    rw [integral_const_mul, hE]
    have h2 : (2 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (2 * n + 2 : ℕ) ≠ 0)
    have h3 : (2 * (n : ℂ) + 3) ≠ 0 := by exact_mod_cast (by positivity : (2 * n + 3 : ℕ) ≠ 0)
    push_cast
    field_simp
    ring
  have htot : ∫ t in Ioi 0, ∑' n, F n t = rieszArch zetaRieszMain u -
      ∫ t in Ioi (0 : ℝ), (((1 + Real.eulerMascheroniConstant) * Real.exp (t / 2) -
        t * Real.exp (t / 2) - Real.log (2 * Real.pi) * Real.exp (-(t / 2)) : ℝ) : ℂ) *
        (weilLap u t + weilLap u (-t)) := by
    rw [hR, ← integral_sub hgi hPi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hpt t]
    ring
  rw [htot, integral_Ioi_zetaPolar_mul_weilLap_even hu hus] at hHS
  convert hHS using 1
  · exact funext fun n ↦ (hFn n).symm
  · ring

/-! ### The pole side and the constant -/

/-- The polar term of `ζ` folded onto the half-line:
`û(0) + û(1) = ∫_0^∞ (e^{t/2} + e^{−t/2}) (u(t) + u(−t)) dt`. -/
theorem zetaPoleSide_eq_integral {u : ℝ → ℂ} (hu : Continuous u) (hus : HasCompactSupport u) :
    zetaPoleSide u = ∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (t / 2) : ℂ) + Real.exp (-(t / 2))) * (u t + u (-t)) := by
  have hi (c : ℂ) : Integrable fun x : ℝ ↦ u x * cexp ((c - 1 / 2) * x) :=
    (by fun_prop : Continuous fun x : ℝ ↦ u x * cexp ((c - 1 / 2) * x))
      |>.integrable_of_hasCompactSupport hus.mul_right
  have hg : Integrable fun x : ℝ ↦
      ((Real.exp (|x| / 2) : ℂ) + Real.exp (-(|x| / 2))) * u x :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport hus.mul_left
  rw [← integral_abs_mul_eq_integral_Ioi (w := u)
      (g := fun t : ℝ ↦ (Real.exp (t / 2) : ℂ) + Real.exp (-(t / 2))) hg,
    zetaPoleSide, bilatFourier, bilatFourier, ← integral_add (hi _) (hi _)]
  congr 1
  funext x
  have e1 : cexp ((0 - 1 / 2) * (x : ℂ)) = (Real.exp (-(x / 2)) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    ring
  have e2 : cexp ((1 - 1 / 2) * (x : ℂ)) = (Real.exp (x / 2) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    ring
  rw [e1, e2]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · ring
  · rw [neg_div, neg_neg]
    ring

/-- `Σ_{n ≥ 0} (1/(n + 2) − 1/(2n + 2) − 1/(2n + 3)) = −log 2`: the partial sums are
`H_{K+1} − H_{2K+1}`, and `H_N − log N → γ`. -/
theorem hasSum_neg_log_two :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) - 1 / (2 * n + 2) - 1 / (2 * n + 3)) (-Real.log 2) := by
  have hpart (K : ℕ) : ∑ n ∈ Finset.range K,
      (1 / ((n : ℝ) + 2) - 1 / (2 * n + 2) - 1 / (2 * n + 3)) =
        (harmonic (K + 1) : ℝ) - harmonic (2 * K + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring,
        harmonic_succ (K + 1), harmonic_succ (2 * K + 1 + 1), harmonic_succ (2 * K + 1)]
      push_cast
      ring
  have hval (K : ℕ) : (harmonic (K + 1) : ℝ) - harmonic (2 * K + 1) =
      Real.eulerMascheroniSeq K - Real.eulerMascheroniSeq (2 * K + 1) - Real.log 2 +
        1 / ((K : ℝ) + 1) := by
    rw [harmonic_succ K]
    simp only [Real.eulerMascheroniSeq]
    push_cast
    rw [show (2 * (K : ℝ) + 1 + 1) = 2 * (K + 1) by ring,
      Real.log_mul two_ne_zero (by positivity)]
    ring
  have hlim : Tendsto (fun K : ℕ ↦ Real.eulerMascheroniSeq K -
      Real.eulerMascheroniSeq (2 * K + 1) - Real.log 2 + 1 / ((K : ℝ) + 1)) atTop
      (𝓝 (Real.eulerMascheroniConstant - Real.eulerMascheroniConstant - Real.log 2 + 0)) :=
    ((Real.tendsto_eulerMascheroniSeq.sub (Real.tendsto_eulerMascheroniSeq.comp
      (tendsto_atTop_mono (fun K ↦ by dsimp only [id]; omega) tendsto_id))).sub_const _).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_self, zero_sub, add_zero] at hlim
  have hnn (n : ℕ) : 0 ≤ -(1 / ((n : ℝ) + 2) - 1 / (2 * n + 2) - 1 / (2 * n + 3)) := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [neg_nonneg, sub_sub, sub_nonpos, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := (hasSum_iff_tendsto_nat_of_nonneg hnn (Real.log 2)).mpr ?_
  · simpa only [neg_neg] using this.neg
  · simp_rw [Finset.sum_neg_distrib, hpart, hval]
    simpa only [neg_neg] using hlim.neg

end TauTrack.ExplicitFormula
