module

public import TauTrack.Siegel.JacobiBound

/-!
# Hecke's bound for Jacobi cusp forms of index `N`

`JacobiBound.lean` proves Hecke's bound at index one, for coefficients that depend only on the
discriminant. Here the index is any `N ≥ 1` and the coefficients `c(n, r)` are arbitrary, with the cusp
condition `c(n, r) = 0` when `4Nn − r² ≤ 0`.

* `jphiIndex_elliptic`, `jphiIndex_modular`: **`Φ_N(τ, z) = v^{k/2} e^{−2πNy²/v} |φ(τ, z)|`**
  (`v = Im τ`, `y = Im z`) is invariant under the Jacobi group. The exponents are those of index one
  times `N`.
* `exists_jphiIndex_le_region`: on `Im τ ≥ ½`, `0 ≤ y ≤ v`, `Φ_N` is bounded. With `α = y/v`,
  `Q = n + rα + Nα²` satisfies `4NQ = (2Nα + r)² + (4Nn − r²) ≥ 1`, so
  `2πvQ ≥ πQ + π(v − ½)/(2N)`.
* `exists_jphiIndex_le`: `Φ_N` is bounded everywhere (reduction by `SL₂(ℤ)` and `z ↦ z + lτ`).
* **`norm_coef_le_index`**: `|c(n, r)| ≤ B e^{π/(2N)} (4Nn − r²)^{k/2}`, at `v = 1/D` and
  `y = −r/(2ND)`, where `Ny²/v + nv + ry = 1/(4N)`.

Credits: Hecke (1927); for Jacobi forms of any index, Eichler–Zagier (1985), §1–2 `[memory]`.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

variable {k : ℤ} (N : ℕ)

/-! ## The invariant function `Φ_N` -/

/-- `Φ_N(τ, z) = (Im τ)^{k/2} e^{−2πN (Im z)²/Im τ} |φ(τ, z)|`. -/
noncomputable def jphiIndex (φ : JacobiForm k N) (τ z : ℂ) : ℝ :=
  τ.im ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * N * z.im ^ 2 / τ.im)) * ‖φ.toFun τ z‖

theorem jphiIndex_elliptic (φ : JacobiForm k N) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (l n : ℤ) :
    jphiIndex N φ τ (z + l * τ + n) = jphiIndex N φ τ z := by
  unfold jphiIndex
  rw [φ.elliptic l n τ z, norm_mul, Complex.norm_exp]
  have hre : (-(2 * π * I * (((N : ℤ)) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))).re =
      2 * π * N * (l ^ 2 * τ.im + 2 * l * z.im) := by
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  have him : (z + l * τ + n).im = z.im + l * τ.im := by simp
  rw [hre, him]
  have hv : τ.im ≠ 0 := hτ.ne'
  have e : Real.exp (-(2 * π * N * (z.im + l * τ.im) ^ 2 / τ.im)) *
      Real.exp (2 * π * N * (l ^ 2 * τ.im + 2 * l * z.im)) =
        Real.exp (-(2 * π * N * z.im ^ 2 / τ.im)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc τ.im ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * N * (z.im + l * τ.im) ^ 2 / τ.im)) *
        (Real.exp (2 * π * N * (l ^ 2 * τ.im + 2 * l * z.im)) * ‖φ.toFun τ z‖)
      = τ.im ^ ((k : ℝ) / 2) * (Real.exp (-(2 * π * N * (z.im + l * τ.im) ^ 2 / τ.im)) *
        Real.exp (2 * π * N * (l ^ 2 * τ.im + 2 * l * z.im))) * ‖φ.toFun τ z‖ := by ring
    _ = _ := by rw [e]

theorem jphiIndex_modular (φ : JacobiForm k N) {p q r s : ℤ} (h : p * s - q * r = 1) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    jphiIndex N φ ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) = jphiIndex N φ τ z := by
  set w : ℂ := (r : ℂ) * τ + s with hw
  have hw0 : w ≠ 0 := den_ne_zero' h hτ
  have hN : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  set u := τ.re
  set v := τ.im
  set x := z.re
  set y := z.im
  have hv0 : v ≠ 0 := hτ.ne'
  have hwre : w.re = r * u + s := by simp [hw, u]
  have hwim : w.im = r * v := by simp [hw, v]
  have hNe : Complex.normSq w = (r * u + s) ^ 2 + (r * v) ^ 2 := by
    rw [Complex.normSq_apply, hwre, hwim]; ring
  have hhp : ((r : ℝ) * u + s) ^ 2 + (r * v) ^ 2 ≠ 0 := by rw [← hNe]; exact hN.ne'
  have hpq : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  have him1 : ((p * τ + q) / w).im = v / Complex.normSq w := by
    rw [Complex.div_im, ← sub_div]
    congr 1
    rw [hwre, hwim]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, add_zero]
    linear_combination v * hpq
  have him2 : (z / w).im = (y * (r * u + s) - x * (r * v)) / Complex.normSq w := by
    rw [Complex.div_im, hwre, hwim]; ring
  have hre3 : (2 * π * I * (((N : ℤ)) : ℂ) * ((r : ℂ) * z ^ 2 / w)).re =
      -(2 * π * N * ((r * (2 * x * y) * (r * u + s) - r * (x ^ 2 - y ^ 2) * (r * v)) /
        Complex.normSq w)) := by
    have : ((r : ℂ) * z ^ 2 / w).im =
        (r * (2 * x * y) * (r * u + s) - r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w := by
      rw [Complex.div_im, hwre, hwim]
      simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, pow_two,
        zero_mul, sub_zero, add_zero]
      ring
    have e : (2 * π * I * (((N : ℤ)) : ℂ) * ((r : ℂ) * z ^ 2 / w)) =
        (2 * π * N : ℝ) * I * ((r : ℂ) * z ^ 2 / w) := by push_cast; ring
    rw [e, Complex.mul_re, Complex.mul_im]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      this]
    ring
  unfold jphiIndex
  rw [φ.modular p q r s h τ hτ z, norm_mul, norm_mul, norm_zpow, Complex.norm_exp, hre3, him1, him2]
  have hP : (v / Complex.normSq w) ^ ((k : ℝ) / 2) * ‖w‖ ^ k = v ^ ((k : ℝ) / 2) := by
    have hn : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [Real.div_rpow hτ.le hN.le, hn, ← Real.rpow_natCast ‖w‖ 2,
      ← Real.rpow_mul hw'.le, ← Real.rpow_intCast]
    have : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = k := by push_cast; ring
    rw [this, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hw' _).ne']
  have hE : Real.exp (-(2 * π * N * ((y * (r * u + s) - x * (r * v)) / Complex.normSq w) ^ 2 /
      (v / Complex.normSq w))) * Real.exp (-(2 * π * N * ((r * (2 * x * y) * (r * u + s) -
        r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w))) =
      Real.exp (-(2 * π * N * y ^ 2 / v)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    rw [hNe]
    ring
  calc (v / Complex.normSq w) ^ ((k : ℝ) / 2) *
        Real.exp (-(2 * π * N * ((y * (r * u + s) - x * (r * v)) / Complex.normSq w) ^ 2 /
          (v / Complex.normSq w))) *
        (‖w‖ ^ k * Real.exp (-(2 * π * N * ((r * (2 * x * y) * (r * u + s) -
          r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w))) * ‖φ.toFun τ z‖)
      = ((v / Complex.normSq w) ^ ((k : ℝ) / 2) * ‖w‖ ^ k) *
        (Real.exp (-(2 * π * N * ((y * (r * u + s) - x * (r * v)) / Complex.normSq w) ^ 2 /
          (v / Complex.normSq w))) * Real.exp (-(2 * π * N * ((r * (2 * x * y) * (r * u + s) -
            r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w)))) * ‖φ.toFun τ z‖ := by ring
    _ = _ := by rw [hP, hE]

/-! ## Reduction to `Im τ ≥ ½`, `0 ≤ Im z ≤ Im τ` -/

theorem exists_reduced_index (φ : JacobiForm k N) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ∃ τ' z' : ℂ, 1 / 2 ≤ τ'.im ∧ 0 ≤ z'.im ∧ z'.im ≤ τ'.im ∧
      jphiIndex N φ τ' z' = jphiIndex N φ τ z := by
  let τh : UpperHalfPlane := ⟨τ, hτ⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τh
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  set τ1 : ℂ := ((g 0 0 : ℤ) * τ + (g 0 1 : ℤ)) / ((g 1 0 : ℤ) * τ + (g 1 1 : ℤ))
  have hτ1 : (↑(g • τh) : ℂ) = τ1 := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [τ1, τh]
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  have hpos := (g • τh).im_pos
  have hi : (g • τh).im = τ1.im := by rw [UpperHalfPlane.im, hτ1]
  rw [hi] at h3 hpos
  have hhalf : 1 / 2 ≤ τ1.im := by nlinarith
  set z1 := z / ((g 1 0 : ℤ) * τ + (g 1 1 : ℤ))
  have hj1 : jphiIndex N φ τ1 z1 = jphiIndex N φ τ z := jphiIndex_modular N φ hdet hτ z
  set l : ℤ := -⌊z1.im / τ1.im⌋
  refine ⟨τ1, z1 + l * τ1 + (0 : ℤ), hhalf, ?_, ?_, ?_⟩
  · have hfl := Int.floor_le (z1.im / τ1.im)
    have : (z1 + l * τ1 + ((0 : ℤ) : ℂ)).im = z1.im + l * τ1.im := by simp
    rw [this]
    have h' : (⌊z1.im / τ1.im⌋ : ℝ) * τ1.im ≤ z1.im := by
      rwa [le_div_iff₀ hpos] at hfl
    simp only [l, Int.cast_neg]
    linarith
  · have hfl := Int.lt_floor_add_one (z1.im / τ1.im)
    have : (z1 + l * τ1 + ((0 : ℤ) : ℂ)).im = z1.im + l * τ1.im := by simp
    rw [this]
    have h' : z1.im < ((⌊z1.im / τ1.im⌋ : ℝ) + 1) * τ1.im := by
      rwa [div_lt_iff₀ hpos] at hfl
    simp only [l, Int.cast_neg]
    nlinarith
  · rw [jphiIndex_elliptic N φ (by linarith) z1 l 0, hj1]

/-! ## The bound on the reduced region -/

theorem summable_norm_coef {c : ℤ → ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun nr : ℤ × ℤ ↦ ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * τ.im + nr.2 * z.im))) := by
  have := summable_norm_iff.mpr (h τ hτ z).summable
  refine this.congr fun nr ↦ ?_
  rw [norm_mul, norm_cexp_two_pi]

/-- `v^K e^{−πv/(2N)} ≤ N^K K! (2/π)^K`. -/
theorem pow_mul_exp_index_le [NeZero N] (K : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v ^ K * Real.exp (-(π * (v / N) / 2)) ≤ (N : ℝ) ^ K * (K.factorial * (2 / π) ^ K) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := pow_mul_exp_le K (v := v / N) (by positivity)
  have e : v ^ K = (N : ℝ) ^ K * (v / N) ^ K := by
    rw [← mul_pow, mul_div_cancel₀ _ hN.ne']
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **`Φ_N` is bounded on `Im τ ≥ ½`, `0 ≤ Im z ≤ Im τ`**, for a cusp form. -/
theorem exists_jphiIndex_le_region [NeZero N] (hk : 0 ≤ k) (φ : JacobiForm k N)
    {c : ℤ → ℤ → ℂ}
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) :
    ∃ B : ℝ, ∀ τ z : ℂ, 1 / 2 ≤ τ.im → 0 ≤ z.im → z.im ≤ τ.im → jphiIndex N φ τ z ≤ B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hI : (0 : ℝ) < ((I / 2 : ℂ)).im := by simp
  have hs1 := summable_norm_coef hφ hI 0
  have hs2 := summable_norm_coef hφ hI (I / 2)
  set S := ∑' nr : ℤ × ℤ, (‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
      nr.2 * (0 : ℂ).im))) + ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
      nr.2 * (I / 2 : ℂ).im))))
  refine ⟨Real.exp (π * ((1 / 2) / N) / 2) * S *
      (1 + (N : ℝ) ^ k.toNat * (k.toNat.factorial * (2 / π) ^ k.toNat)),
    fun τ z hv hy0 hyv ↦ ?_⟩
  set v := τ.im
  set y := z.im
  have hv0 : 0 < v := by linarith
  have hsτ := summable_norm_coef hφ hv0 z
  have hterm : ∀ nr : ℤ × ℤ, Real.exp (-(2 * π * N * y ^ 2 / v)) *
      (‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y)))) ≤
      Real.exp (-(π * ((v - 1 / 2) / N) / 2)) *
        (‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im + nr.2 * (0 : ℂ).im))) +
         ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
          nr.2 * (I / 2 : ℂ).im)))) := by
    rintro ⟨n, r⟩
    simp only
    by_cases h0 : c n r = 0
    · rw [h0, norm_zero]; simp
    have hD : 1 ≤ 4 * (N : ℤ) * n - r ^ 2 := by
      by_contra h'
      exact h0 (hcusp n r (by omega))
    have hD' : (1 : ℝ) ≤ 4 * N * n - r ^ 2 := by exact_mod_cast hD
    set α := y / v
    have hα0 : 0 ≤ α := div_nonneg hy0 hv0.le
    have hα1 : α ≤ 1 := (div_le_one hv0).mpr hyv
    have hyα : y = α * v := by simp only [α]; field_simp
    set Q : ℝ := n + r * α + N * α ^ 2
    have hQ : 1 ≤ 4 * N * Q := by nlinarith [sq_nonneg (2 * N * α + r)]
    have hexp : -(2 * π * N * y ^ 2 / v) + -(2 * π * (n * v + r * y)) = -(2 * π * v * Q) := by
      rw [hyα]; field_simp; ring
    have hvQ : (v - 1 / 2) / N / 2 + Q ≤ 2 * v * Q := by
      have h2v : 0 ≤ 2 * v - 1 := by linarith
      have key : (2 * v - 1) * 1 ≤ (2 * v - 1) * (4 * N * Q) := mul_le_mul_of_nonneg_left hQ h2v
      rw [div_div, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    have hQn : n + min 0 (r : ℝ) ≤ Q := by
      have : min 0 (r : ℝ) ≤ r * α := by
        rcases le_or_gt 0 (r : ℝ) with hr | hr
        · rw [min_eq_left hr]; positivity
        · rw [min_eq_right hr.le]; nlinarith
      nlinarith [mul_nonneg hNpos.le (sq_nonneg α)]
    have hmin : Real.exp (-(π * Q)) ≤ Real.exp (-(π * n)) + Real.exp (-(π * (n + r))) := by
      rcases le_or_gt 0 (r : ℝ) with hr | hr
      · rw [min_eq_left hr] at hQn
        have : Real.exp (-(π * Q)) ≤ Real.exp (-(π * n)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        linarith [Real.exp_pos (-(π * (n + r)))]
      · rw [min_eq_right hr.le] at hQn
        have : Real.exp (-(π * Q)) ≤ Real.exp (-(π * (n + r))) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        linarith [Real.exp_pos (-(π * n))]
    have e1 : Real.exp (-(2 * π * N * y ^ 2 / v)) *
        (‖c n r‖ * Real.exp (-(2 * π * (n * v + r * y)))) =
        ‖c n r‖ * Real.exp (-(2 * π * v * Q)) := by
      rw [← hexp, Real.exp_add]; ring
    have e2 : Real.exp (-(2 * π * v * Q)) ≤
        Real.exp (-(π * ((v - 1 / 2) / N) / 2)) * Real.exp (-(π * Q)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hvQ Real.pi_pos.le
      nlinarith [Real.pi_pos]
    have e3 : (I / 2 : ℂ).im = 1 / 2 := by simp
    rw [e1, e3]
    simp only [Complex.zero_im, mul_zero, add_zero]
    have e4 : Real.exp (-(2 * π * (n * (1 / 2)))) = Real.exp (-(π * n)) := by congr 1; ring
    have e5 : Real.exp (-(2 * π * (n * (1 / 2) + r * (1 / 2)))) = Real.exp (-(π * (n + r))) := by
      congr 1; ring
    rw [e4, e5]
    calc ‖c n r‖ * Real.exp (-(2 * π * v * Q))
        ≤ ‖c n r‖ * (Real.exp (-(π * ((v - 1 / 2) / N) / 2)) *
          (Real.exp (-(π * n)) + Real.exp (-(π * (n + r))))) := by
          gcongr
          exact e2.trans (mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le)
      _ = _ := by ring
  have hφτ : ‖φ.toFun τ z‖ ≤ ∑' nr : ℤ × ℤ,
      ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y))) := by
    rw [← (hφ τ hv0 z).tsum_eq]
    refine (norm_tsum_le_tsum_norm (summable_norm_iff.mpr (hφ τ hv0 z).summable)).trans
      (le_of_eq (tsum_congr fun nr ↦ ?_))
    rw [norm_mul, norm_cexp_two_pi]
  have hexpφ : Real.exp (-(2 * π * N * y ^ 2 / v)) * ‖φ.toFun τ z‖ ≤
      Real.exp (-(π * ((v - 1 / 2) / N) / 2)) * S := by
    calc Real.exp (-(2 * π * N * y ^ 2 / v)) * ‖φ.toFun τ z‖
        ≤ Real.exp (-(2 * π * N * y ^ 2 / v)) * ∑' nr : ℤ × ℤ,
          ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y))) :=
          mul_le_mul_of_nonneg_left hφτ (Real.exp_pos _).le
      _ = ∑' nr : ℤ × ℤ, Real.exp (-(2 * π * N * y ^ 2 / v)) *
          (‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y)))) := by
          rw [tsum_mul_left]
      _ ≤ ∑' nr : ℤ × ℤ, Real.exp (-(π * ((v - 1 / 2) / N) / 2)) *
          (‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im + nr.2 * (0 : ℂ).im))) +
           ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
            nr.2 * (I / 2 : ℂ).im)))) :=
          Summable.tsum_le_tsum hterm (hsτ.mul_left _) ((hs1.add hs2).mul_left _)
      _ = Real.exp (-(π * ((v - 1 / 2) / N) / 2)) * S := by rw [tsum_mul_left]
  have hS : 0 ≤ S := tsum_nonneg fun nr ↦ by positivity
  have hpow := rpow_half_le hk hv0.le
  have hpe := pow_mul_exp_index_le N k.toNat hv0.le
  have hsplit : Real.exp (-(π * ((v - 1 / 2) / N) / 2)) =
      Real.exp (π * ((1 / 2) / N) / 2) * Real.exp (-(π * (v / N) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold jphiIndex
  calc v ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * N * y ^ 2 / v)) * ‖φ.toFun τ z‖
      = v ^ ((k : ℝ) / 2) * (Real.exp (-(2 * π * N * y ^ 2 / v)) * ‖φ.toFun τ z‖) := by ring
    _ ≤ v ^ ((k : ℝ) / 2) * (Real.exp (-(π * ((v - 1 / 2) / N) / 2)) * S) :=
        mul_le_mul_of_nonneg_left hexpφ (by positivity)
    _ = Real.exp (π * ((1 / 2) / N) / 2) * S *
          (v ^ ((k : ℝ) / 2) * Real.exp (-(π * (v / N) / 2))) := by
        rw [hsplit]; ring
    _ ≤ Real.exp (π * ((1 / 2) / N) / 2) * S *
          ((1 + v ^ k.toNat) * Real.exp (-(π * (v / N) / 2))) := by
        gcongr
    _ ≤ Real.exp (π * ((1 / 2) / N) / 2) * S *
          (1 + (N : ℝ) ^ k.toNat * (k.toNat.factorial * (2 / π) ^ k.toNat)) := by
        gcongr
        have : Real.exp (-(π * (v / N) / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := div_nonneg hv0.le hNpos.le; nlinarith [Real.pi_pos])
        nlinarith
    _ = _ := by ring

/-- **`Φ_N` is bounded on `ℍ × ℂ`**, for a cusp form. -/
theorem exists_jphiIndex_le [NeZero N] (hk : 0 ≤ k) (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) :
    ∃ B : ℝ, ∀ τ z : ℂ, 0 < τ.im → jphiIndex N φ τ z ≤ B := by
  obtain ⟨B, hB⟩ := exists_jphiIndex_le_region N hk φ hφ hcusp
  refine ⟨B, fun τ z hτ ↦ ?_⟩
  obtain ⟨τ', z', h1, h2, h3, he⟩ := exists_reduced_index N φ hτ z
  rw [← he]
  exact hB τ' z' h1 h2 h3

/-! ## Hecke's bound -/

/-- **Hecke's bound for Jacobi cusp forms of index `N`**:
`|c(n, r)| ≤ B e^{π/(2N)} (4Nn − r²)^{k/2}`. -/
theorem norm_coef_le_index [NeZero N] (hk : 0 ≤ k) (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n r : ℤ, 1 ≤ 4 * N * n - r ^ 2 →
      ‖c n r‖ ≤ B * Real.exp (π / (2 * N)) * ((4 * N * n - r ^ 2 : ℤ) : ℝ) ^ ((k : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨B, hB⟩ := exists_jphiIndex_le N hk φ hφ hcusp
  have hB0 : 0 ≤ B := by
    have h := hB I 0 (by simp)
    refine le_trans ?_ h
    unfold jphiIndex
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by simp) _) (Real.exp_pos _).le) (norm_nonneg _)
  refine ⟨B, hB0, fun n r hD ↦ ?_⟩
  set D : ℝ := ((4 * N * n - r ^ 2 : ℤ) : ℝ) with hDdef
  have hD1 : (1 : ℝ) ≤ D := by simp only [hDdef]; exact_mod_cast hD
  have hD0 : 0 < D := by linarith
  set v : ℝ := 1 / D
  have hv : 0 < v := by positivity
  set y : ℝ := -(r / (2 * N * D))
  set M : ℝ := B / (v ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * N * y ^ 2 / v)))
  have hpos : 0 < v ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * N * y ^ 2 / v)) := by positivity
  have hM : ∀ u x : ℝ, ‖φ.toFun (u + v * I) (x + y * I)‖ ≤ M := by
    intro u x
    have hτ : 0 < ((u : ℂ) + v * I).im := by simp [hv]
    have h := hB _ ((x : ℂ) + y * I) hτ
    unfold jphiIndex at h
    have e1 : ((u : ℂ) + v * I).im = v := by simp
    have e2 : ((x : ℂ) + y * I).im = y := by simp
    rw [e1, e2] at h
    rw [le_div_iff₀ hpos]
    linarith
  have hcont : ∀ p : ℂ × ℂ, 0 < p.1.im → ContinuousAt (fun p : ℂ × ℂ ↦ φ.toFun p.1 p.2) p :=
    fun p hp ↦ (φ.holo p hp).continuousAt
  have key := norm_coef_mul_exp_le hφ hcont hv y hM n r
  have hexp : 2 * π * (N * y ^ 2 / v + (n * v + r * y)) = π / (2 * N) := by
    simp only [v, y]
    have : D = 4 * N * n - r ^ 2 := by simp [hDdef]
    field_simp
    rw [this]
    ring
  have hE : 0 < Real.exp (-(2 * π * (n * v + r * y))) := Real.exp_pos _
  have hvk : v ^ ((k : ℝ) / 2) = (D ^ ((k : ℝ) / 2))⁻¹ := by
    simp only [v]; rw [one_div, Real.inv_rpow hD0.le]
  have key2 : ‖c n r‖ * Real.exp (-(2 * π * (n * v + r * y))) ≤
      B * D ^ ((k : ℝ) / 2) * (Real.exp (-(2 * π * N * y ^ 2 / v)))⁻¹ := by
    refine key.trans (le_of_eq ?_)
    simp only [M]
    rw [hvk, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hinv : (Real.exp (-(2 * π * N * y ^ 2 / v)))⁻¹ =
      Real.exp (π / (2 * N)) * Real.exp (-(2 * π * (n * v + r * y))) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    linear_combination hexp
  rw [hinv] at key2
  refine le_of_mul_le_mul_right ?_ hE
  calc ‖c n r‖ * Real.exp (-(2 * π * (n * v + r * y)))
      ≤ B * D ^ ((k : ℝ) / 2) *
          (Real.exp (π / (2 * N)) * Real.exp (-(2 * π * (n * v + r * y)))) := key2
    _ = B * Real.exp (π / (2 * N)) * D ^ ((k : ℝ) / 2) *
          Real.exp (-(2 * π * (n * v + r * y))) := by ring

end TauTrack.Siegel
