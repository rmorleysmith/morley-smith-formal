module

public import TauTrack.ExplicitFormula.RieszConj
public import TauTrack.ExplicitFormula.ArchByPartsDedekind
import Mathlib.Tactic

/-!
# The archimedean term of a Dirichlet character, by parts (S75, route B′)

For a primitive Dirichlet character `χ ≠ 1` the Riesz remainder has the shape
`E(y) = κ y − G(δ, 2)(y) − (c + m(1 + log y))` (`archRieszMain`), with `κ = L'/L(1, χ)`, `c` the
finite part of `L'/L(·, χ)` at `0`, `m` the order of the zero at `0` and `−(δ + 2n)`, `n ≥ 0`, the
trivial zeros away from `0`. The zeros of `ξ_χ` are symmetric under `ρ ↦ 1 − ρ̄`, so route B′'s
archimedean term pairs `L u`, `L = D² − 1/4`, with the conj-even weight `B_E(x)`: `e^{−x/2} E(e^x)`
for `x ≥ 0` and its conjugate at `−x` for `x < 0` (`rieszArchConj`). This file evaluates it in
closed form by integrating by parts on the half-line, as `ArchByParts` and `ArchByPartsDedekind`
do for `ζ` and `ζ_K`.

Folding `x ↦ −x` onto `t > 0` (`rieszArchConj_eq_integral_Ioi`) pairs `A(t) = e^{−t/2} E(e^t)`
with `(L u)(t)` and `conj A(t)` with `(L u)(−t)`. For a pair `h, g` of `C²` functions,
`∫_0^∞ h · (L u)(t) + g · (L u)(−t) = (h'(0) + g'(0)) u(0) − (h(0) − g(0)) u'(0) +
∫_0^∞ (L h) u(t) + (L g) u(−t)` (`integral_Ioi_mul_weilLap_pair`): the primitive is
`h u' − h' u − g u'(−·) − g' u(−·)`. For an even weight, `g = h`, the term in `u'(0)` drops
out. Here `g = conj h`, and `(h(0) − conj h(0)) u'(0) = 2i Im h(0) u'(0)` survives: this is the
one new feature of a complex character, whose weight is conj-even, not even.

On `t > 0`, `A(t) = κ e^{t/2} − (c + m) e^{−t/2} − m t e^{−t/2} − e^{−t/2} G(δ, 2)(e^t)`:

* `κ e^{t/2}` and `e^{−t/2}` are killed by `L` and give boundary terms only;
* `t e^{−t/2}` is a Jordan block of `L` at the eigenvalue `0`, `L(t e^{−t/2}) = −e^{−t/2}`; it
  carries the zero of `L(s, χ)` at `s = 0`, of order `m`;
* `G(δ, 2)` is real on `y ≥ 1` (`conj_rieszGammaCorrection`), so for it the conj-even weight is
  the even one (`rieszArchConj_eq_rieszArch_of_one_le`), and `ArchByPartsDedekind` evaluates it
  termwise: the trivial zero `s = −(δ + 2n)` gives the eigenfunction `e^{(s−1/2)t}` of `L`,
  whose eigenvalue `s(s − 1)` cancels its weight.

## Main results

* `rieszArchConj_eq_integral_Ioi`: the conj-even pairing folded onto the half-line.
* `integral_Ioi_mul_weilLap_pair`: integration by parts against `L`, for a pair of weights.
* `rieszArchConj_mul_sub_log`: `E(y) = κ y − (c + m(1 + log y))` in closed form.
* `hasSum_rieszArchConj_archRieszMain`: with `v(t) = u(t) + u(−t)`,
  `rieszArchConj E u = (Re κ + Re c − m) u(0) + 2i (Im c − Im κ) u'(0) + m ∫_0^∞ e^{−t/2} v +
  Σ_n [∫_0^∞ e^{−(δ+2n+1/2)t} v − (1/(δ + 2n) + 1/(δ + 2n + 1)) u(0)]`.

For real `κ` and `c` the term in `u'(0)` vanishes and the statement has the shape of
`hasSum_rieszArch_dedekindRieszMain`.

Classical: Weil (1952) for the archimedean term of the explicit formula as a distribution;
Davenport, *Multiplicative Number Theory*, ch. 12, for `ξ(s, χ)` and its zeros, symmetric under
`ρ ↦ 1 − ρ̄` by the functional equation, and for the trivial zeros of `L(s, χ)`.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology TauCeti
open scoped ComplexConjugate

/-! ### Folding the conj-even pairing onto the half-line -/

/-- The integrand of `rieszArchConj E u` is integrable when `E` is continuous on `[1, ∞)`: it is
continuous on each half-line and has compact support. -/
theorem integrable_rieszArchConj {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1)) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    Integrable fun x : ℝ ↦ conjArchWeight E x * weilLap u x := by
  have hA : Continuous fun x : ℝ ↦ cexp (-((|x| : ℝ) : ℂ) / 2) * E (Real.exp |x|) :=
    (Complex.continuous_exp.comp ((continuous_ofReal.comp continuous_abs).neg.div_const 2)).mul
      (hE.comp_continuous (Real.continuous_exp.comp continuous_abs)
        fun x ↦ Real.one_le_exp (abs_nonneg x))
  have h₁ := integrable_rieszArch hE hu hus
  have h₂ : Integrable fun x : ℝ ↦
      conj (cexp (-((|x| : ℝ) : ℂ) / 2) * E (Real.exp |x|)) * weilLap u x :=
    ((continuous_conj.comp hA).mul (continuous_weilLap hu)).integrable_of_hasCompactSupport
      (hasCompactSupport_weilLap hus).mul_left
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  refine IntegrableOn.union (h₂.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Iio)
    (h₁.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ici)
  · have hx' : x < 0 := hx
    simp [conjArchWeight, not_le.mpr hx', abs_of_neg hx']
  · have hx' : 0 ≤ x := hx
    simp [conjArchWeight, hx', abs_of_nonneg hx']

/-- **Folding the conj-even pairing**: `rieszArchConj E u = ∫_0^∞ A(t) (L u)(t) +
conj A(t) (L u)(−t) dt`, with `A(t) = e^{−t/2} E(e^t)`. -/
theorem rieszArchConj_eq_integral_Ioi {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1)) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    rieszArchConj E u = ∫ t in Ioi (0 : ℝ),
      (cexp (-(t : ℂ) / 2) * E (Real.exp t) * weilLap u t +
        conj (cexp (-(t : ℂ) / 2) * E (Real.exp t)) * weilLap u (-t)) := by
  have h := integrable_rieszArchConj hE hu hus
  have hneg := integral_comp_neg_Ioi 0 (fun x ↦ conjArchWeight E x * weilLap u x)
  rw [neg_zero] at hneg
  rw [rieszArchConj, ← integral_add_compl measurableSet_Ioi h, compl_Ioi, ← hneg,
    ← integral_add h.integrableOn h.comp_neg.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : 0 < t := ht
  simp [conjArchWeight, ht'.le, not_le.mpr (neg_neg_of_pos ht')]

/-- `rieszArchConj` is additive in `E`; for a complex scalar it is linear only on `x ≥ 0`. -/
theorem rieszArchConj_add {E₁ E₂ : ℝ → ℂ} (h₁ : ContinuousOn E₁ (Ici 1))
    (h₂ : ContinuousOn E₂ (Ici 1)) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    rieszArchConj (E₁ + E₂) u = rieszArchConj E₁ u + rieszArchConj E₂ u := by
  rw [rieszArchConj, rieszArchConj, rieszArchConj, ← integral_add
    (integrable_rieszArchConj h₁ hu hus) (integrable_rieszArchConj h₂ hu hus)]
  congr 1
  funext x
  unfold conjArchWeight
  split_ifs <;> simp only [Pi.add_apply, map_add, mul_add, add_mul]

/-- `rieszArchConj` is subtractive in `E`. -/
theorem rieszArchConj_sub {E₁ E₂ : ℝ → ℂ} (h₁ : ContinuousOn E₁ (Ici 1))
    (h₂ : ContinuousOn E₂ (Ici 1)) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    rieszArchConj (E₁ - E₂) u = rieszArchConj E₁ u - rieszArchConj E₂ u := by
  rw [rieszArchConj, rieszArchConj, rieszArchConj, ← integral_sub
    (integrable_rieszArchConj h₁ hu hus) (integrable_rieszArchConj h₂ hu hus)]
  congr 1
  funext x
  unfold conjArchWeight
  split_ifs <;> simp only [Pi.sub_apply, map_sub, mul_sub, sub_mul]

/-! ### Real remainders -/

/-- If `E` is real on `[1, ∞)`, the conj-even weight is the even one. -/
theorem conjArchWeight_of_one_le {E : ℝ → ℂ} (hE : ∀ y, 1 ≤ y → conj (E y) = E y) (x : ℝ) :
    conjArchWeight E x = cexp (-((|x| : ℝ) : ℂ) / 2) * E (Real.exp |x|) := by
  unfold conjArchWeight
  split_ifs with hx
  · rw [abs_of_nonneg hx]
  · have hx' := not_le.mp hx
    rw [abs_of_neg hx', map_mul, hE _ (Real.one_le_exp (neg_nonneg.mpr hx'.le)),
      ← Complex.exp_conj, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]

/-- If `E` is real on `[1, ∞)`, `rieszArchConj E u = rieszArch E u`. -/
theorem rieszArchConj_eq_rieszArch_of_one_le {E : ℝ → ℂ} (hE : ∀ y, 1 ≤ y → conj (E y) = E y)
    (u : ℝ → ℂ) : rieszArchConj E u = rieszArch E u := by
  unfold rieszArchConj rieszArch
  simp_rw [conjArchWeight_of_one_le hE]

/-- The gamma correction is real for `y ≥ 0`. -/
theorem conj_rieszGammaCorrection (a d : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    conj (rieszGammaCorrection a d y) = rieszGammaCorrection a d y := by
  rw [rieszGammaCorrection_def, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [show -((a + d * n : ℝ) : ℂ) = ((-(a + d * n) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hy]
  simp only [map_div₀, map_neg, map_mul, map_add, map_one, Complex.conj_ofReal]

/-! ### Integration by parts for a pair of weights -/

/-- **Integration by parts against `L` on the half-line, for a pair of weights.** For `h, g ∈ C²`,
`∫_0^∞ h · (L u)(t) + g · (L u)(−t) = (h'(0) + g'(0)) u(0) − (h(0) − g(0)) u'(0) +
∫_0^∞ (h'' − h/4) u(t) + (g'' − g/4) u(−t)`: the primitive `h u' − h' u − g u'(−·) − g' u(−·)`
of the difference of the two sides vanishes beyond the support. For `g = h` the term in `u'(0)`
drops out (`integral_Ioi_mul_weilLap_even`). -/
theorem integral_Ioi_mul_weilLap_pair {h h' h'' g g' g'' : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt h (h' t) t) (hd' : ∀ t, HasDerivAt h' (h'' t) t) (hc : Continuous h'')
    (gd : ∀ t, HasDerivAt g (g' t) t) (gd' : ∀ t, HasDerivAt g' (g'' t) t) (gc : Continuous g'')
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∫ t in Ioi (0 : ℝ), (h t * weilLap u t + g t * weilLap u (-t)) =
      (h' 0 + g' 0) * u 0 - (h 0 - g 0) * deriv u 0 +
        ∫ t in Ioi (0 : ℝ), ((h'' t - h t / 4) * u t + (g'' t - g t / 4) * u (-t)) := by
  obtain ⟨R, hR0, hR⟩ := exists_deriv_eq_zero_of_lt_abs hus
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (gd t).continuousAt
  have hL := continuous_weilLap hu
  have hGd : ∀ t, HasDerivAt
      (fun y ↦ h y * deriv u y - h' y * u y - g y * deriv u (-y) - g' y * u (-y))
      ((h t * weilLap u t + g t * weilLap u (-t)) -
        ((h'' t - h t / 4) * u t + (g'' t - g t / 4) * u (-t))) t := by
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
    convert ((((hd t).mul hu2).sub ((hd' t).mul hu1)).sub ((gd t).mul hu2')).sub
      ((gd' t).mul hu1') using 1
    rw [weilLap, weilLap]
    ring
  have hus' : HasCompactSupport fun t ↦ u (-t) := by
    obtain ⟨R', hR'⟩ := exists_eq_zero_of_lt_abs hus
    exact hasCompactSupport_of_eq_zero_of_lt_abs fun x hx ↦ hR' _ (by rwa [abs_neg])
  have hLs := hasCompactSupport_weilLap hus
  have hLs' : HasCompactSupport fun t ↦ weilLap u (-t) := by
    obtain ⟨R', hR'⟩ := exists_eq_zero_of_lt_abs hLs
    exact hasCompactSupport_of_eq_zero_of_lt_abs fun x hx ↦ hR' _ (by rwa [abs_neg])
  have hi1 : IntegrableOn (fun t ↦ h t * weilLap u t + g t * weilLap u (-t)) (Ioi 0) :=
    ((((hhc.mul hL).integrable_of_hasCompactSupport hLs.mul_left)).add
      ((hgc.mul (hL.comp continuous_neg)).integrable_of_hasCompactSupport
        hLs'.mul_left)).integrableOn
  have hi2 : IntegrableOn
      (fun t ↦ (h'' t - h t / 4) * u t + (g'' t - g t / 4) * u (-t)) (Ioi 0) :=
    ((((hc.sub (hhc.div_const 4)).mul hu.continuous).integrable_of_hasCompactSupport
      hus.mul_left).add (((gc.sub (hgc.div_const 4)).mul
        (hu.continuous.comp continuous_neg)).integrable_of_hasCompactSupport
        hus'.mul_left)).integrableOn
  have hlim : Tendsto
      (fun y ↦ h y * deriv u y - h' y * u y - g y * deriv u (-y) - g' y * u (-y)) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with t ht
    have ht0 : 0 < t := hR0.trans ht
    obtain ⟨h0, h1, -⟩ := hR t (by rwa [abs_of_pos ht0])
    obtain ⟨h0', h1', -⟩ := hR (-t) (by rwa [abs_neg, abs_of_pos ht0])
    simp [h0, h1, h0', h1']
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hGd t) (hi1.sub hi2) hlim
  rw [integral_sub hi1 hi2] at hFTC
  simp only [neg_zero] at hFTC
  linear_combination hFTC

/-! ### The polar part and the zero at `0` -/

/-- **The non-gamma part of the remainder.** For `E(y) = κ y − (c + m(1 + log y))` and
`v(t) = u(t) + u(−t)`, `rieszArchConj E u = ((κ + κ̄)/2 + (c + c̄)/2 − m) u(0) +
(c − c̄ − κ + κ̄) u'(0) + m ∫_0^∞ e^{−t/2} v`. On `t > 0` the weight is
`h(t) = κ e^{t/2} − (c + m) e^{−t/2} − m t e^{−t/2}`, paired with `conj h`; `L h = m e^{−t/2}`. -/
theorem rieszArchConj_mul_sub_log (κ c : ℂ) (m : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    rieszArchConj (fun y ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) u =
      ((κ + conj κ) / 2 + (c + conj c) / 2 - m) * u 0 + (c - conj c - κ + conj κ) * deriv u 0 +
        (m : ℂ) * ∫ t in Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have hE : ContinuousOn (fun y : ℝ ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) (Ici 1) :=
    (continuousOn_const.mul continuous_ofReal.continuousOn).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))
  -- the weight on the half-line, its derivatives, and `L` of it
  let H : ℂ → ℂ → ℝ → ℂ := fun k b t ↦ k * (Real.exp (t / 2) : ℂ) -
    (b + m) * (Real.exp (-(t / 2)) : ℂ) - (m : ℂ) * ((t * Real.exp (-(t / 2)) : ℝ) : ℂ)
  let H' : ℂ → ℂ → ℝ → ℂ := fun k b t ↦ k * ((Real.exp (t / 2) / 2 : ℝ) : ℂ) -
    (b + m) * ((-(Real.exp (-(t / 2)) / 2) : ℝ) : ℂ) -
      (m : ℂ) * (((1 - t / 2) * Real.exp (-(t / 2)) : ℝ) : ℂ)
  let H'' : ℂ → ℂ → ℝ → ℂ := fun k b t ↦ k * ((Real.exp (t / 2) / 4 : ℝ) : ℂ) -
    (b + m) * ((Real.exp (-(t / 2)) / 4 : ℝ) : ℂ) -
      (m : ℂ) * (((-1 + t / 4) * Real.exp (-(t / 2)) : ℝ) : ℂ)
  have hp (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (t / 2)) (Real.exp (t / 2) / 2) t :=
    (((hasDerivAt_id' t).div_const 2).exp).congr_deriv (by ring)
  have hm (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-(t / 2))) (-(Real.exp (-(t / 2)) / 2)) t := by
    convert ((hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))).exp using 1
    · funext x
      ring_nf
    · ring_nf
  have hq (t : ℝ) : HasDerivAt (fun t ↦ t * Real.exp (-(t / 2)))
      ((1 - t / 2) * Real.exp (-(t / 2))) t :=
    ((hasDerivAt_id' t).mul (hm t)).congr_deriv (by ring)
  have hq' (t : ℝ) : HasDerivAt (fun t ↦ (1 - t / 2) * Real.exp (-(t / 2)))
      ((-1 + t / 4) * Real.exp (-(t / 2))) t :=
    ((((hasDerivAt_id' t).div_const 2).const_sub 1).mul (hm t)).congr_deriv (by ring)
  have hHd (k b : ℂ) (t : ℝ) : HasDerivAt (H k b) (H' k b t) t :=
    (((hp t).ofReal_comp.const_mul k).sub ((hm t).ofReal_comp.const_mul (b + m))).sub
      ((hq t).ofReal_comp.const_mul (m : ℂ))
  have hHd' (k b : ℂ) (t : ℝ) : HasDerivAt (H' k b) (H'' k b t) t :=
    ((((hp t).div_const 2).congr_deriv (by ring)).ofReal_comp.const_mul k).sub
      ((((hm t).div_const 2).neg.congr_deriv (by ring)).ofReal_comp.const_mul (b + m)) |>.sub
      ((hq' t).ofReal_comp.const_mul (m : ℂ))
  have hHc (k b : ℂ) : Continuous (H'' k b) := by
    simp only [H'']
    fun_prop
  have hLH (k b : ℂ) (t : ℝ) : H'' k b t - H k b t / 4 = (m : ℂ) * (Real.exp (-(t / 2)) : ℂ) := by
    simp only [H, H'']
    push_cast
    ring
  -- the folded integrand is `H κ c` against `(L u)(t)` and `H κ̄ c̄` against `(L u)(−t)`
  have hA (t : ℝ) : cexp (-(t : ℂ) / 2) *
      (κ * ((Real.exp t : ℝ) : ℂ) - (c + (m : ℂ) * (1 + (Real.log (Real.exp t) : ℂ)))) =
        H κ c t := by
    rw [Real.log_exp, cexp_neg_ofReal_div_two]
    have e2 : ((Real.exp t : ℝ) : ℂ) = (Real.exp (t / 2) : ℂ) * (Real.exp (t / 2) : ℂ) := by
      rw [← ofReal_mul, ← Real.exp_add, add_halves]
    have e4 : (Real.exp (-(t / 2)) : ℂ) * (Real.exp (t / 2) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
    rw [e2]
    simp only [H, ofReal_mul]
    linear_combination (κ * (Real.exp (t / 2) : ℂ)) * e4
  have hconj (t : ℝ) : conj (H κ c t) = H (conj κ) (conj c) t := by
    simp only [H, map_sub, map_mul, map_add, Complex.conj_ofReal]
  have hfold : rieszArchConj (fun y ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) u =
      ∫ t in Ioi (0 : ℝ), (H κ c t * weilLap u t + H (conj κ) (conj c) t * weilLap u (-t)) := by
    rw [rieszArchConj_eq_integral_Ioi hE hu hus]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hA, hconj]
  have hint : ∫ t in Ioi (0 : ℝ), ((H'' κ c t - H κ c t / 4) * u t +
      (H'' (conj κ) (conj c) t - H (conj κ) (conj c) t / 4) * u (-t)) =
        (m : ℂ) * ∫ t in Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hLH, hLH]
    ring
  rw [hfold, integral_Ioi_mul_weilLap_pair (hHd κ c) (hHd' κ c) (hHc κ c) (hHd _ _) (hHd' _ _)
    (hHc _ _) hu hus, hint]
  simp only [H, H', zero_div, neg_zero, Real.exp_zero, mul_one, sub_zero]
  push_cast
  ring

/-! ### The archimedean term of a Dirichlet character -/

/-- **The archimedean term of a primitive Dirichlet character, in closed form.** With
`v(t) = u(t) + u(−t)` and `E = archRieszMain κ c m δ`,
`rieszArchConj E u = ((κ + κ̄)/2 + (c + c̄)/2 − m) u(0) + (c − c̄ − κ + κ̄) u'(0) +
m ∫_0^∞ e^{−t/2} v + Σ_n [∫_0^∞ e^{−(δ+2n+1/2)t} v − (1/(δ + 2n) + 1/(δ + 2n + 1)) u(0)]`.
The term in `u'(0)` comes from the conj-even weight; the trivial zeros `−(δ + 2n)` are
eigenfunctions of `L`, as for `ζ_K`. -/
theorem hasSum_rieszArchConj_archRieszMain (κ c : ℂ) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦ (∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-((δ + 2 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
        (1 / ((δ : ℂ) + 2 * n) + 1 / ((δ : ℂ) + 2 * n + 1)) * u 0)
      (rieszArchConj (archRieszMain κ c m δ) u -
        (((κ + conj κ) / 2 + (c + conj c) / 2 - m) * u 0 +
          (c - conj c - κ + conj κ) * deriv u 0 +
          (m : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)))) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have hE : ContinuousOn (fun y : ℝ ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) (Ici 1) :=
    (continuousOn_const.mul continuous_ofReal.continuousOn).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))
  have hG := continuousOn_rieszGammaCorrection hδ (zero_lt_two (α := ℝ))
  have hsplit : archRieszMain κ c m δ =
      (fun y : ℝ ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) -
        rieszGammaCorrection δ 2 := by
    funext y
    simp only [archRieszMain, Pi.sub_apply]
    ring
  rw [hsplit, rieszArchConj_sub hE hG hu hus, rieszArchConj_mul_sub_log κ c m hu hus,
    rieszArchConj_eq_rieszArch_of_one_le
      (fun y hy ↦ conj_rieszGammaCorrection δ 2 (zero_le_one.trans hy))]
  convert hasSum_neg_rieszArch_rieszGammaCorrection hδ (zero_lt_two (α := ℝ)) hu hus using 1
  · funext n
    push_cast
    ring
  · ring

end TauTrack.ExplicitFormula
