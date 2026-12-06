module

public import TauTrack.Systole.Saddle
public import TauTrack.Zeros.EisensteinLaplace
import Mathlib.Tactic

/-!
# The Epstein zeta function as the smooth systole

For a flat torus `ℂ/(ℤ + ℤτ)` scaled to area 1, the squared lengths of its closed geodesics are the values of the
length functions `ℓ_p(τ) = |m + nτ|²/Im τ`, `p = (m, n) ≠ 0` (`lengthSq`, `Systole/Basic.lean`). The systole takes their
minimum; the **Epstein zeta function** (the real-analytic Eisenstein series `E*`) takes the power sum

  `Z(τ, s) = ∑_{p ≠ 0} ℓ_p(τ)^{−s} = ∑_{(c, d) ≠ 0} y^s / |cτ + d|^{2s} = E*(τ, s)`.

This library (S27, `Zeros/`) already has `E*` with its convergence for `s > 1`, its invariance under `SL(2, ℤ)`, the
eigenvalue equation `y² Δ E* = s (s − 1) E*`, its continuation, functional equation and Fourier expansion. This
file connects it to the systole of S45:

* `realEisenstein_eq_tsum_lengthSq`: **`E*(τ, s) = ∑_p ℓ_p(τ)^{−s}`**, the sum over `ℤ²` of the S45 length
  functions (the zero vector contributes `0` for `s ≠ 0`).
* `sys_rpow_neg_le_realEisenstein`, `realEisenstein_le`: `sys^{−s} ≤ E*(s) ≤ sys^{2−s} E*(2)` for `s ≥ 2`.
* `tendsto_realEisenstein_rpow_neg_inv`: **`E*(τ, s)^{−1/s} → sys(τ)` as `s → ∞`**. A power sum is a smooth
  ("soft") minimum: the Epstein zeta function, read through `Z^{−1/s}`, is a smoothing of the systole, and the
  systole is its limit.
* `tendsto_sys_rpow_mul_realEisenstein`: **`sys(τ)^s E*(τ, s) → #{shortest vectors}`** as `s → ∞` (dominated
  convergence); `tendsto_sys_rpow_mul_realEisenstein_rho`, `..._I`: the limit is **6 at `ρ`** and **4 at `i`**,
  the tie counts of S45 stage 3 (`lengthSq_rho_eq_iff`, `lengthSq_I_eq_one_iff`).
* `fderiv_eq_zero_of_comp_eq`: a function invariant under a holomorphic map that fixes `z₀` with derivative
  `a ≠ 1` there has a critical point at `z₀` (`L(v) = L(a v)` for all `v` forces `L = 0`).
* `fderiv_realEisenstein_I`, `fderiv_realEisenstein_rho`: **`E*(·, s)` has a critical point at `i` and at `ρ`**
  for every `s > 1`. The stabilisers act on the tangent plane by `−1` at `i` (`S`, derivative `1/τ² = −1`) and by
  a rotation of order 3 at `ρ` (`ST`, derivative `1/(τ + 1)² = ρ²`). The orbifold points are forced critical
  points of every smooth `SL(2, ℤ)`-invariant function.

Not here (script `scripts/numerics/systole_epstein.py` and `docs/batches/S45-progress.md` stage 8): the Hessian at `ρ`,
which the order-3 rotation forces to be scalar, so that the eigenvalue equation fixes it as
`Hess E* = ½ s (s − 1) E*(ρ, s) · g`, positive definite (a strict local minimum for every `s > 1`); the saddle at
`i`; Kronecker's limit formula (proved later, `KroneckerLimit/Formula.lean`).

S45 stage 8(b) (`docs/batches/S45-progress.md`).
-/

@[expose] public section

namespace TauTrack.Systole

open UpperHalfPlane ModularGroup Complex Filter Topology EisensteinSeries
open scoped MatrixGroups Modular

/-! ## The length functions in the Eisenstein series -/

/-- The pair `(m, n) = (d, c)`: the term `y^s/|cτ + d|^{2s}` of `E*` belongs to the vector `d + cτ`. -/
def vecPair (x : Fin 2 → ℤ) : ℤ × ℤ := (x 1, x 0)

/-- `vecPair` as a bijection `ℤ² ≃ ℤ × ℤ`. -/
def vecPairEquiv : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun := vecPair
  invFun p := ![p.2, p.1]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem vecPair_symm (p : ℤ × ℤ) : vecPair ![p.2, p.1] = p := rfl

/-- **The term of `E*` is a power of a length function**: `y^s/|cτ + d|^{2s} = ℓ_{(d, c)}(τ)^{−s}`. -/
theorem epsteinTerm_eq_lengthSq_rpow (s : ℝ) (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinTerm s z x = lengthSq z (vecPair x) ^ (-s) := by
  rw [epsteinTerm, lengthSq, vecPair, norm_rpow_neg_two_mul,
    Real.div_rpow (normSq_nonneg _) z.im_pos.le, Real.rpow_neg z.im_pos.le, div_inv_eq_mul]
  rw [show ((x 0 : ℂ) * (z : ℂ) + (x 1 : ℂ)) = (x 1 : ℂ) + (x 0 : ℂ) * (z : ℂ) by ring]
  ring

/-- **`E*(τ, s) = ∑_p ℓ_p(τ)^{−s}`**: the Epstein zeta function of the torus, in the length functions of S45. -/
theorem realEisenstein_eq_tsum_lengthSq (s : ℝ) (z : ℍ) :
    realEisenstein s z = ∑' p : ℤ × ℤ, lengthSq z p ^ (-s) := by
  rw [realEisenstein, ← vecPairEquiv.tsum_eq]
  exact tsum_congr fun x => epsteinTerm_eq_lengthSq_rpow s z x

theorem lengthSq_zero (z : ℍ) : lengthSq z 0 = 0 := by
  simp [lengthSq]

/-! ## The soft minimum -/

/-- The term of a shortest vector: **`sys^{−s} ≤ E*(s)`** for `s > 1`. -/
theorem sys_rpow_neg_le_realEisenstein {s : ℝ} (hs : 1 < s) (z : ℍ) :
    sys z ^ (-s) ≤ realEisenstein s z := by
  obtain ⟨p, -, hpz⟩ := exists_lengthSq_eq_sys z
  calc sys z ^ (-s) = epsteinTerm s z ![p.2, p.1] := by
        rw [epsteinTerm_eq_lengthSq_rpow, vecPair_symm, hpz]
    _ ≤ ∑' x, epsteinTerm s z x :=
        (summable_epsteinTerm hs z).le_tsum _ fun x _ => epsteinTerm_nonneg s z x
    _ = realEisenstein s z := rfl

theorem realEisenstein_pos {s : ℝ} (hs : 1 < s) (z : ℍ) : 0 < realEisenstein s z :=
  (Real.rpow_pos_of_pos (sys_pos z) _).trans_le (sys_rpow_neg_le_realEisenstein hs z)

/-- Every length is at least the systole: **`E*(s) ≤ sys^{2−s} E*(2)`** for `s ≥ 2`. -/
theorem realEisenstein_le {s : ℝ} (hs : 2 ≤ s) (z : ℍ) :
    realEisenstein s z ≤ sys z ^ (2 - s) * realEisenstein 2 z := by
  have hs1 : 1 < s := by linarith
  have hσ := sys_pos z
  rw [realEisenstein, realEisenstein, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x => ?_) (summable_epsteinTerm hs1 z)
    ((summable_epsteinTerm one_lt_two z).mul_left _)
  rw [epsteinTerm_eq_lengthSq_rpow, epsteinTerm_eq_lengthSq_rpow]
  by_cases hx : vecPair x = 0
  · rw [hx, lengthSq_zero, Real.zero_rpow (by linarith : -s ≠ 0),
      Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), mul_zero]
  · have hℓσ : sys z ≤ lengthSq z (vecPair x) := sys_le z hx
    have hℓ : 0 < lengthSq z (vecPair x) := hσ.trans_le hℓσ
    calc lengthSq z (vecPair x) ^ (-s)
        = lengthSq z (vecPair x) ^ (2 - s) * lengthSq z (vecPair x) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hℓ]
          ring_nf
      _ ≤ sys z ^ (2 - s) * lengthSq z (vecPair x) ^ (-2 : ℝ) := by
          gcongr ?_ * _
          exact Real.rpow_le_rpow_of_nonpos hσ hℓσ (by linarith)

/-- **The Epstein zeta function is a smooth systole: `E*(τ, s)^{−1/s} → sys(τ)` as `s → ∞`.** -/
theorem tendsto_realEisenstein_rpow_neg_inv (z : ℍ) :
    Tendsto (fun s => realEisenstein s z ^ (-1 / s)) atTop (𝓝 (sys z)) := by
  have hσ := sys_pos z
  have hE2 := realEisenstein_pos one_lt_two z
  have hlow : Tendsto (fun s : ℝ => sys z ^ (1 - 2 / s) * realEisenstein 2 z ^ (-1 / s)) atTop
      (𝓝 (sys z)) := by
    have h1 : Tendsto (fun s : ℝ => 2 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun s : ℝ => -1 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun s : ℝ => sys z ^ (1 - 2 / s)) atTop (𝓝 (sys z ^ ((1 : ℝ) - 0))) :=
      (Real.continuousAt_const_rpow hσ.ne').tendsto.comp (tendsto_const_nhds.sub h1)
    have h4 : Tendsto (fun s : ℝ => realEisenstein 2 z ^ (-1 / s)) atTop
        (𝓝 (realEisenstein 2 z ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hE2.ne').tendsto.comp h2
    simpa using h3.mul h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with s hs
    have hs0 : 0 < s := by linarith
    have hexp : (2 - s) * (-1 / s) = 1 - 2 / s := by
      field_simp
      ring
    calc sys z ^ (1 - 2 / s) * realEisenstein 2 z ^ (-1 / s)
        = (sys z ^ (2 - s) * realEisenstein 2 z) ^ (-1 / s) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hσ.le _) hE2.le, ← Real.rpow_mul hσ.le, hexp]
      _ ≤ realEisenstein s z ^ (-1 / s) :=
          Real.rpow_le_rpow_of_nonpos (realEisenstein_pos (by linarith) z)
            (realEisenstein_le hs z) (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  · filter_upwards [eventually_ge_atTop 2] with s hs
    have hs0 : 0 < s := by linarith
    calc realEisenstein s z ^ (-1 / s) ≤ (sys z ^ (-s)) ^ (-1 / s) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hσ _)
            (sys_rpow_neg_le_realEisenstein (by linarith) z)
            (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
      _ = sys z := by
          rw [← Real.rpow_mul hσ.le, show -s * (-1 / s) = 1 by field_simp, Real.rpow_one]

/-! ## The tie count -/

/-- **`sys(τ)^s E*(τ, s)` tends to the number of shortest vectors** as `s → ∞`: the terms of the shortest
vectors are `1`, the others `(sys/ℓ)^s → 0`, dominated by `(sys/ℓ)²`. -/
theorem tendsto_sys_rpow_mul_realEisenstein (z : ℍ) :
    Tendsto (fun s => sys z ^ s * realEisenstein s z) atTop
      (𝓝 (∑' p : ℤ × ℤ, if lengthSq z p = sys z then (1 : ℝ) else 0)) := by
  have hσ := sys_pos z
  simp_rw [realEisenstein_eq_tsum_lengthSq]
  have hrew : ∀ s : ℝ, sys z ^ s * ∑' p : ℤ × ℤ, lengthSq z p ^ (-s) =
      ∑' p : ℤ × ℤ, sys z ^ s * lengthSq z p ^ (-s) := fun s => (tsum_mul_left).symm
  simp_rw [hrew]
  -- each term `(sys/ℓ)^s`, for `p ≠ 0`
  have hterm : ∀ (s : ℝ) (p : ℤ × ℤ), p ≠ 0 →
      sys z ^ s * lengthSq z p ^ (-s) = (sys z / lengthSq z p) ^ s := fun s p hp => by
    have hℓ : 0 < lengthSq z p := hσ.trans_le (sys_le z hp)
    rw [Real.div_rpow hσ.le hℓ.le, Real.rpow_neg hℓ.le, div_eq_mul_inv]
  have hsum2 : Summable fun p : ℤ × ℤ => sys z ^ (2 : ℝ) * lengthSq z p ^ (-(2 : ℝ)) := by
    have h := (summable_epsteinTerm one_lt_two z).mul_left (sys z ^ (2 : ℝ))
    refine vecPairEquiv.summable_iff.1 (h.congr fun x => ?_)
    simp only [Function.comp_apply, epsteinTerm_eq_lengthSq_rpow]
    rfl
  refine tendsto_tsum_of_dominated_convergence hsum2 (fun p => ?_) ?_
  · by_cases hp : p = 0
    · -- the zero vector: the term is `0` for `s > 0`, and `0 ≠ sys`
      subst hp
      simp only [lengthSq_zero, hσ.ne, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      rw [Real.zero_rpow (by linarith : -s ≠ 0), mul_zero]
    · have hℓσ : sys z ≤ lengthSq z p := sys_le z hp
      have hℓ : 0 < lengthSq z p := hσ.trans_le hℓσ
      simp_rw [hterm _ p hp]
      split_ifs with h
      · rw [h, div_self hσ.ne']
        simp
      · have hlt : sys z / lengthSq z p < 1 := (div_lt_one hℓ).2 (lt_of_le_of_ne hℓσ (Ne.symm h))
        exact tendsto_rpow_atTop_of_base_lt_one _
          (by linarith [div_pos hσ hℓ]) hlt
  · filter_upwards [eventually_ge_atTop 2] with s hs p
    by_cases hp : p = 0
    · subst hp
      rw [lengthSq_zero, Real.zero_rpow (by linarith : -s ≠ 0), Real.zero_rpow (by norm_num),
        mul_zero, mul_zero, norm_zero]
    · have hℓσ : sys z ≤ lengthSq z p := sys_le z hp
      have hℓ : 0 < lengthSq z p := hσ.trans_le hℓσ
      have hr0 : 0 < sys z / lengthSq z p := div_pos hσ hℓ
      rw [hterm s p hp, hterm 2 p hp, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 ((div_le_one hℓ).2 hℓσ) hs

/-- A sum of `1`s over an explicit finite set of vectors. -/
theorem tsum_ite_eq_card {P : ℤ × ℤ → Prop} [DecidablePred P] (T : Finset (ℤ × ℤ))
    (hT : ∀ p, P p ↔ p ∈ T) : ∑' p : ℤ × ℤ, (if P p then (1 : ℝ) else 0) = T.card := by
  rw [tsum_eq_sum (s := T) fun p hp => by rw [ite_eq_right (by rwa [hT])]]
  rw [Finset.sum_congr rfl fun p hp => ite_eq_left ((hT p).2 hp)]
  simp

/-- **At the hexagonal torus the limit is 6**: the six shortest vectors `±1, ±ρ, ±(1 + ρ)`. -/
theorem tendsto_sys_rpow_mul_realEisenstein_rho :
    Tendsto (fun s => sys ρ ^ s * realEisenstein s ρ) atTop (𝓝 6) := by
  have h := tendsto_sys_rpow_mul_realEisenstein ρ
  rwa [tsum_ite_eq_card {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} fun p => by
    obtain ⟨m, n⟩ := p
    rw [sys_rho, lengthSq_rho_eq_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]] at h

/-- **At the square torus the limit is 4**: the four shortest vectors `±1, ±i`. -/
theorem tendsto_sys_rpow_mul_realEisenstein_I :
    Tendsto (fun s => sys UpperHalfPlane.I ^ s * realEisenstein s UpperHalfPlane.I) atTop (𝓝 4) := by
  have h := tendsto_sys_rpow_mul_realEisenstein UpperHalfPlane.I
  have hsys : sys UpperHalfPlane.I = 1 := by
    have := sys_mkI (le_refl (1 : ℝ))
    rw [show mkI 1 (by linarith) = UpperHalfPlane.I by
      (ext; simp [mkI])] at this
    simpa using this
  rwa [tsum_ite_eq_card {(1, 0), (-1, 0), (0, 1), (0, -1)} fun p => by
    obtain ⟨m, n⟩ := p
    rw [hsys, lengthSq_I_eq_one_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]] at h

/-! ## The forced critical points -/

/-- **A function invariant under a holomorphic map that fixes `z₀`, with derivative `a ≠ 1` there, has a critical
point at `z₀`**: the chain rule gives `L(a v) = L(v)` for every `v`, so `L((a − 1) w) = 0` for every `w`. -/
theorem fderiv_eq_zero_of_comp_eq {F : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} {m : ℂ → ℂ} {a z₀ : ℂ}
    (hF : HasFDerivAt F L z₀) (hm : HasDerivAt m a z₀) (hmz : m z₀ = z₀)
    (hinv : F ∘ m =ᶠ[𝓝 z₀] F) (ha : a ≠ 1) : L = 0 := by
  have hF' : HasFDerivAt F L (m z₀) := by rw [hmz]; exact hF
  have h1 := hF'.comp z₀ (hm.hasFDerivAt.restrictScalars ℝ)
  have heq := h1.unique (hF.congr_of_eventuallyEq hinv)
  have key : ∀ w : ℂ, L (w * a) = L w := fun w => by
    have := congrArg (fun T : ℂ →L[ℝ] ℝ => T w) heq
    simpa using this
  ext v
  have ha' : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have hv : v = v / (a - 1) * a - v / (a - 1) := by
    field_simp
  rw [hv, map_sub, key, sub_self, zero_apply]

/-- **`E*(·, s)` is differentiable on the upper half-plane** (as a function on `ℂ` through `ofComplex`), for
`s > 1`: Mathlib's derivative of a series, with the bounds `‖D T‖ ≤ (s/y) T` of `EisensteinLaplace.lean`. -/
theorem exists_hasFDerivAt_realEisenstein {s : ℝ} (hs : 1 < s) (z : ℍ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w : ℂ => realEisenstein s (ofComplex w)) L z := by
  choose D1 P R hD using fun x : Fin 2 → ℤ => exists_epsteinFun_deriv hs x
  set δ : ℝ := z.im / 2 with hδ
  have hδpos : 0 < δ := by have := z.im_pos; positivity
  set U : Set ℂ := Metric.ball (z : ℂ) δ with hU
  have him : ∀ w ∈ U, δ ≤ w.im ∧ w.im ≤ 2 * z.im ∧ |w.re| ≤ |z.re| + δ := fun w hw => by
    have h1 : ‖w - z‖ < δ := by simpa [hU, dist_eq_norm] using hw
    have h2 := Complex.abs_im_le_norm (w - z)
    have h3 := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_im] at h2
    rw [Complex.sub_re] at h3
    have h4 := abs_le.mp (h2.trans h1.le)
    refine ⟨by simp only [coe_im] at h4; linarith, by simp only [coe_im] at h4; linarith, ?_⟩
    have : |w.re| ≤ |w.re - z.re| + |z.re| := by
      have := abs_add_le (w.re - z.re) z.re
      simpa using this
    simp only [coe_re] at h3
    linarith [h3.trans h1.le]
  have hpos : ∀ w ∈ U, 0 < w.im := fun w hw => lt_of_lt_of_le hδpos (him w hw).1
  set K : ℝ := (2 * z.im) ^ s * r ⟨⟨|z.re| + δ, δ⟩, hδpos⟩ ^ (-(2 * s)) with hK
  have hT : ∀ x : Fin 2 → ℤ, ∀ w ∈ U, epsteinFun s x w ≤ K * ‖x‖ ^ (-(2 * s)) := fun x w hw => by
    obtain ⟨h1, h2, h3⟩ := him w hw
    have hmem : (⟨w, hpos w hw⟩ : ℍ) ∈ verticalStrip (|z.re| + δ) δ := ⟨h3, h1⟩
    have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 2 * s) (by linarith) x
      hδpos hmem
    have hy : w.im ^ s ≤ (2 * z.im) ^ s := Real.rpow_le_rpow (hpos w hw).le h2 (by linarith)
    calc epsteinFun s x w
        ≤ (2 * z.im) ^ s * (r ⟨⟨|z.re| + δ, δ⟩, hδpos⟩ ^ (-(2 * s)) * ‖x‖ ^ (-(2 * s))) :=
          mul_le_mul hy hb (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = K * ‖x‖ ^ (-(2 * s)) := by rw [hK, mul_assoc]
  have hsum : Summable fun x : Fin 2 → ℤ => ‖x‖ ^ (-(2 * s)) :=
    EisensteinSeries.summable_one_div_norm_rpow (by linarith : 2 < 2 * s)
  have hb1 : ∀ x : Fin 2 → ℤ, ∀ w ∈ U, ‖D1 x w‖ ≤ s / δ * (K * ‖x‖ ^ (-(2 * s))) :=
    fun x w hw => by
      have hw0 := hpos w hw
      refine (hD x w hw0).2.2.2.1.trans ?_
      have h1 : s / w.im ≤ s / δ := div_le_div_of_nonneg_left (by linarith) hδpos (him w hw).1
      exact mul_le_mul h1 (hT x w hw) (epsteinFun_nonneg s x hw0) (by positivity)
  have hzU : (z : ℂ) ∈ U := Metric.mem_ball_self hδpos
  have hS := hasFDerivAt_tsum_of_isPreconnected ((hsum.mul_left K).mul_left (s / δ))
    Metric.isOpen_ball (convex_ball (z : ℂ) δ).isPreconnected
    (fun x w hw => (hD x w (hpos w hw)).1) hb1 hzU (summable_epsteinTerm hs z) hzU
  refine ⟨_, hS.congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
  rw [ofComplex_apply_of_im_pos hw]
  rfl

/-- `{w | 0 < Im w}` is a neighbourhood of every point of `ℍ`. -/
theorem eventually_im_pos (z : ℍ) : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), 0 < w.im :=
  (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos

/-- **The square torus is a critical point of `E*(·, s)`**, for every `s > 1`: `S` fixes `i` and acts on the
tangent plane by `1/τ² = −1`. -/
theorem fderiv_realEisenstein_I {s : ℝ} (hs : 1 < s) :
    fderiv ℝ (fun w : ℂ => realEisenstein s (ofComplex w)) ((UpperHalfPlane.I : ℍ) : ℂ) = 0 := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_realEisenstein hs UpperHalfPlane.I
  rw [hL.fderiv]
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) ≠ 0 := by simp
  refine fderiv_eq_zero_of_comp_eq hL (m := fun w => -w⁻¹) ((hasDerivAt_inv hI).neg) ?_ ?_ ?_
  · simp
  · filter_upwards [eventually_im_pos UpperHalfPlane.I] with w hw
    set τ : ℍ := ⟨w, hw⟩
    have hc : -w⁻¹ = ((ModularGroup.S • τ : ℍ) : ℂ) := by
      rw [modular_S_smul]
      exact neg_inv
    simp only [Function.comp_apply]
    rw [hc, ofComplex_apply, ofComplex_apply_of_im_pos hw]
    exact realEisenstein_smul s ModularGroup.S τ
  · simp only [UpperHalfPlane.coe_I, Complex.I_sq]
    norm_num

/-- **The hexagonal torus is a critical point of `E*(·, s)`**, for every `s > 1`: `ST : τ ↦ −1/(τ + 1)` fixes `ρ`
and acts on the tangent plane by `1/(ρ + 1)² = ρ²`, a rotation of order 3. -/
theorem fderiv_realEisenstein_rho {s : ℝ} (hs : 1 < s) :
    fderiv ℝ (fun w : ℂ => realEisenstein s (ofComplex w)) ((ρ : ℍ) : ℂ) = 0 := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_realEisenstein hs ρ
  rw [hL.fderiv]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : ((ρ : ℍ) : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, coe_re, rho_re, Complex.one_re, Complex.zero_re] at this
    norm_num at this
  have hd : HasDerivAt (fun w : ℂ => w + 1) 1 ((ρ : ℍ) : ℂ) := (hasDerivAt_id _).add_const 1
  refine fderiv_eq_zero_of_comp_eq hL (m := fun w => -(w + 1)⁻¹) ((hd.inv hne).neg) ?_ ?_ ?_
  · -- `−1/(ρ + 1) = ρ`, from `(ρ + 1) ρ = −1`
    show -(((ρ : ℍ) : ℂ) + 1)⁻¹ = ((ρ : ℍ) : ℂ)
    have hprod : (((ρ : ℍ) : ℂ) + 1) * ((ρ : ℍ) : ℂ) = -1 := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, rho_re, rho_im] <;> nlinarith [h3]
    have h1 : (((ρ : ℍ) : ℂ) + 1) * -((ρ : ℍ) : ℂ) = 1 := by linear_combination -hprod
    rw [inv_eq_of_mul_eq_one_right h1, neg_neg]
  · filter_upwards [eventually_im_pos ρ] with w hw
    set τ : ℍ := ⟨w, hw⟩
    have hc : -(w + 1)⁻¹ = (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) := by
      rw [mul_smul, modular_T_smul, modular_S_smul]
      show -(w + 1)⁻¹ = (-(((1 : ℝ) +ᵥ τ : ℍ) : ℂ))⁻¹
      have hτ : (τ : ℂ) = w := rfl
      rw [coe_vadd, hτ, neg_inv, add_comm (w : ℂ)]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hc, ofComplex_apply, ofComplex_apply_of_im_pos hw]
    exact realEisenstein_smul s _ τ
  · -- `1/(ρ + 1)² ≠ 1`: the real part of `(ρ + 1)²` is `−1/2`
    have hsq : (((ρ : ℍ) : ℂ) + 1) ^ 2 ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, coe_re, coe_im, rho_re, rho_im,
        Complex.one_re, Complex.one_im] at this
      nlinarith [h3]
    intro h
    apply hsq
    have h' : ((((ρ : ℍ) : ℂ) + 1) ^ 2)⁻¹ = 1 := by simpa [neg_div] using h
    exact inv_eq_one.1 h'

end TauTrack.Systole
