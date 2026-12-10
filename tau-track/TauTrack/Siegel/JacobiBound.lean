module

public import TauTrack.Siegel.MaassLift
public import TauTrack.Siegel.TorusLift
public import Mathlib.NumberTheory.Modular

/-!
# Hecke's bound for Jacobi cusp forms of index one, and the Maass lift without a growth hypothesis

Let `φ` be a Jacobi form of weight `k ≥ 0` and index `1` with coefficients `c(n, r) = c₀(4n − r²)`,
and `c₀(N) = 0` for `N ≤ 0` (a cusp form). Then:

* `jphi_elliptic`, `jphi_modular`: **`Φ(τ, z) = v^{k/2} e^{−2πy²/v} |φ(τ, z)|`** (`v = Im τ`,
  `y = Im z`) is invariant under the Jacobi group. The modular law uses
  `Im(z/w)²|w|²/v + Im(rz²/w) = y²/v` for `w = rτ + s`.
* `jphi_le_region`: on `Im τ ≥ ½`, `0 ≤ y ≤ v`, `Φ` is bounded. There
  `v·(n + rα + α²) ≥ ½(n + rα + α²) + (v − ½)/4` with `α = y/v ∈ [0, 1]`, because
  `4(n + rα + α²) = (2α + r)² + (4n − r²) ≥ 1`. The cusp condition is used here.
* `jphi_le`: so `Φ` is bounded everywhere. Every point is moved into that region by `SL₂(ℤ)` (into the
  fundamental domain, `Im τ ≥ √3/2`) and a translation `z ↦ z + lτ`.
* `norm_coef_mul_exp_le`: a coefficient of an absolutely convergent expansion is at most the supremum
  on a horizontal torus. This uses Fourier coefficients on `(ℝ/ℤ)²` (`TorusLift.lean`).
* **`jacobi_coeff_bound`**: `|c₀(D)| ≤ C·D^{k}` for every discriminant `D`, by taking `v = 1/D` and
  `y = −r/(2D)`, where `y²/v + nv + ry = 1/4` (Hecke's argument; the exponent `k/2` is weakened to
  `k`).
* `maassLiftOfCusp`, `coeff₂_maassLiftOfCusp`, `hecke_maassLiftOfCusp`: the Maass lift with no growth
  hypothesis. The input `c₀` is first restricted to discriminants (`discPart`).

Credits: Hecke's bound (Hecke 1927); its form for Jacobi forms, Eichler–Zagier (1985), §1–2.
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real

namespace TauTrack.Siegel

variable {k : ℤ} {c₀ : ℤ → ℂ}

/-! ## Coefficients from a supremum -/

theorem norm_cexp_two_pi (n r : ℤ) (τ z : ℂ) :
    ‖cexp (2 * π * I * (n * τ + r * z))‖ = Real.exp (-(2 * π * (n * τ.im + r * z.im))) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- **A coefficient is bounded by the supremum on a horizontal torus**:
`|c(n, r)| e^{−2π(nv + ry)} ≤ sup_{u, x} |f(u + iv, x + iy)|`. -/
theorem norm_coef_mul_exp_le {c : ℤ → ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (hcont : ∀ p : ℂ × ℂ, 0 < p.1.im → ContinuousAt (fun p : ℂ × ℂ ↦ f p.1 p.2) p)
    {v : ℝ} (hv : 0 < v) (y : ℝ) {M : ℝ}
    (hM : ∀ u x : ℝ, ‖f (u + v * I) (x + y * I)‖ ≤ M) (n r : ℤ) :
    ‖c n r‖ * Real.exp (-(2 * π * (n * v + r * y))) ≤ M := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ := finTwoArrowEquiv ℤ
  have he : ∀ m : Fin 2 → ℤ, e m = (m 0, m 1) := fun _ ↦ rfl
  let G : (Fin 2 → ℝ) → ℂ := fun x ↦ f (x 0 + v * I) (x 1 + y * I)
  let b : (Fin 2 → ℤ) → ℂ := fun m ↦
    c (m 0) (m 1) * cexp (2 * π * I * ((m 0 : ℂ) * (v * I) + (m 1 : ℂ) * (y * I)))
  have hsum : ∀ x : Fin 2 → ℝ, HasSum (fun m : Fin 2 → ℤ ↦
      b m * cexp (2 * π * I * ∑ i, (m i : ℂ) * x i)) (G x) := by
    intro x
    have him : 0 < ((x 0 : ℂ) + v * I).im := by simp [hv]
    have h2 := (e.hasSum_iff).mpr (h _ him ((x 1 : ℂ) + y * I))
    convert h2 using 1
    funext m
    simp only [Function.comp_apply, he, b, Fin.sum_univ_two]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hc : Summable fun m ↦ ‖b m‖ := by
    have h0 := summable_norm_iff.mpr (hsum 0).summable
    refine h0.congr fun m ↦ ?_
    simp
  have hG : ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), G (x + fun i ↦ (m i : ℝ)) = G x := by
    intro x m
    have h1 := hsum (x + fun i ↦ (m i : ℝ))
    have h2 : (fun m' : Fin 2 → ℤ ↦ b m' * cexp (2 * π * I * ∑ i, (m' i : ℂ) *
        ((x + fun i ↦ (m i : ℝ)) i : ℝ))) =
        fun m' ↦ b m' * cexp (2 * π * I * ∑ i, (m' i : ℂ) * x i) := by
      funext m'
      have e1 : 2 * π * I * ∑ i, (m' i : ℂ) * ((x + fun i ↦ (m i : ℝ)) i : ℝ) =
          2 * π * I * ∑ i, (m' i : ℂ) * x i + ((∑ i, m' i * m i : ℤ) : ℂ) * (2 * π * I) := by
        simp only [Pi.add_apply, Fin.sum_univ_two]
        push_cast
        ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2] at h1
    exact h1.unique (hsum x)
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    have hp : 0 < ((x 0 : ℂ) + v * I).im := by simp [hv]
    have hin : Continuous fun x : Fin 2 → ℝ ↦ (((x 0 : ℂ) + v * I), ((x 1 : ℂ) + y * I)) := by
      fun_prop
    exact (hcont _ hp).comp hin.continuousAt
  have k1 := TauTrack.mFourierCoeff_torusLift_eq_of_hasSum hG hGc hc hsum (e.symm (n, r))
  have hb := TauTrack.norm_mFourierCoeff_torusLift_le (G := G) (fun x ↦ hM (x 0) (x 1)) (e.symm (n, r))
  rw [k1] at hb
  have hbn : b (e.symm (n, r)) = c n r * cexp (2 * π * I * ((n : ℂ) * (v * I) + (r : ℂ) * (y * I))) :=
    rfl
  rw [hbn, norm_mul, norm_cexp_two_pi] at hb
  simpa using hb

/-! ## The invariant function `Φ` -/

/-- `Φ(τ, z) = (Im τ)^{k/2} e^{−2π (Im z)²/Im τ} |φ(τ, z)|`. -/
noncomputable def jphi (φ : JacobiForm k 1) (τ z : ℂ) : ℝ :=
  τ.im ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * z.im ^ 2 / τ.im)) * ‖φ.toFun τ z‖

theorem jphi_elliptic (φ : JacobiForm k 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (l n : ℤ) :
    jphi φ τ (z + l * τ + n) = jphi φ τ z := by
  unfold jphi
  rw [φ.elliptic l n τ z, norm_mul, Complex.norm_exp]
  have hre : (-(2 * π * I * ((1 : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))).re =
      2 * π * (l ^ 2 * τ.im + 2 * l * z.im) := by
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  have him : (z + l * τ + n).im = z.im + l * τ.im := by simp
  rw [hre, him]
  have hv : τ.im ≠ 0 := hτ.ne'
  have e : Real.exp (-(2 * π * (z.im + l * τ.im) ^ 2 / τ.im)) *
      Real.exp (2 * π * (l ^ 2 * τ.im + 2 * l * z.im)) = Real.exp (-(2 * π * z.im ^ 2 / τ.im)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc τ.im ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * (z.im + l * τ.im) ^ 2 / τ.im)) *
        (Real.exp (2 * π * (l ^ 2 * τ.im + 2 * l * z.im)) * ‖φ.toFun τ z‖)
      = τ.im ^ ((k : ℝ) / 2) * (Real.exp (-(2 * π * (z.im + l * τ.im) ^ 2 / τ.im)) *
        Real.exp (2 * π * (l ^ 2 * τ.im + 2 * l * z.im))) * ‖φ.toFun τ z‖ := by ring
    _ = _ := by rw [e]

theorem den_ne_zero' {p q r s : ℤ} (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    (r : ℂ) * τ + s ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp at him hre
  rcases him with hr | hv
  · subst hr; simp at hre; subst hre; simp at h
  · linarith

theorem jphi_modular (φ : JacobiForm k 1) {p q r s : ℤ} (h : p * s - q * r = 1) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    jphi φ ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) = jphi φ τ z := by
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
  have hre3 : (2 * π * I * ((1 : ℤ) : ℂ) * ((r : ℂ) * z ^ 2 / w)).re =
      -(2 * π * ((r * (2 * x * y) * (r * u + s) - r * (x ^ 2 - y ^ 2) * (r * v)) /
        Complex.normSq w)) := by
    have : ((r : ℂ) * z ^ 2 / w).im =
        (r * (2 * x * y) * (r * u + s) - r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w := by
      rw [Complex.div_im, hwre, hwim]
      simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, pow_two,
        zero_mul, sub_zero, add_zero]
      ring
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Int.cast_one, Complex.one_re,
      Complex.one_im]
    rw [this]
    ring
  unfold jphi
  rw [φ.modular p q r s h τ hτ z, norm_mul, norm_mul, norm_zpow, Complex.norm_exp, hre3, him1, him2]
  -- the power of `v`
  have hP : (v / Complex.normSq w) ^ ((k : ℝ) / 2) * ‖w‖ ^ k = v ^ ((k : ℝ) / 2) := by
    have hn : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [Real.div_rpow hτ.le hN.le, hn, ← Real.rpow_natCast ‖w‖ 2,
      ← Real.rpow_mul hw'.le, ← Real.rpow_intCast]
    have : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = k := by push_cast; ring
    rw [this, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hw' _).ne']
  -- the exponential
  have hE : Real.exp (-(2 * π * ((y * (r * u + s) - x * (r * v)) / Complex.normSq w) ^ 2 /
      (v / Complex.normSq w))) * Real.exp (-(2 * π * ((r * (2 * x * y) * (r * u + s) -
        r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w))) =
      Real.exp (-(2 * π * y ^ 2 / v)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    rw [hNe]
    ring
  calc (v / Complex.normSq w) ^ ((k : ℝ) / 2) *
        Real.exp (-(2 * π * ((y * (r * u + s) - x * (r * v)) / Complex.normSq w) ^ 2 /
          (v / Complex.normSq w))) *
        (‖w‖ ^ k * Real.exp (-(2 * π * ((r * (2 * x * y) * (r * u + s) -
          r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w))) * ‖φ.toFun τ z‖)
      = ((v / Complex.normSq w) ^ ((k : ℝ) / 2) * ‖w‖ ^ k) *
        (Real.exp (-(2 * π * ((y * (r * u + s) - x * (r * v)) / Complex.normSq w) ^ 2 /
          (v / Complex.normSq w))) * Real.exp (-(2 * π * ((r * (2 * x * y) * (r * u + s) -
            r * (x ^ 2 - y ^ 2) * (r * v)) / Complex.normSq w)))) * ‖φ.toFun τ z‖ := by ring
    _ = _ := by rw [hP, hE]

/-! ## Reduction to `Im τ ≥ ½`, `0 ≤ Im z ≤ Im τ` -/

theorem exists_reduced (φ : JacobiForm k 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ∃ τ' z' : ℂ, 1 / 2 ≤ τ'.im ∧ 0 ≤ z'.im ∧ z'.im ≤ τ'.im ∧ jphi φ τ' z' = jphi φ τ z := by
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
  have hj1 : jphi φ τ1 z1 = jphi φ τ z := jphi_modular φ hdet hτ z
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
  · rw [jphi_elliptic φ (by linarith) z1 l 0, hj1]

/-! ## The bound on the reduced region -/

theorem pow_mul_exp_le (K : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v ^ K * Real.exp (-(π * v / 2)) ≤ K.factorial * (2 / π) ^ K := by
  have h := Real.pow_div_factorial_le_exp (x := π * v / 2) (by positivity) K
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  rw [div_le_iff₀ hf] at h
  have he : Real.exp (π * v / 2) * Real.exp (-(π * v / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have e1 : (π * v / 2) ^ K = (π / 2) ^ K * v ^ K := by rw [← mul_pow]; ring
  rw [e1] at h
  have hp : (0 : ℝ) < (π / 2) ^ K := by positivity
  have e2 : (2 / π) ^ K * (π / 2) ^ K = 1 := by
    rw [← mul_pow]; field_simp; simp
  calc v ^ K * Real.exp (-(π * v / 2))
      = (2 / π) ^ K * ((π / 2) ^ K * v ^ K) * Real.exp (-(π * v / 2)) := by
        rw [← mul_assoc, e2, one_mul]
    _ ≤ (2 / π) ^ K * (Real.exp (π * v / 2) * K.factorial) * Real.exp (-(π * v / 2)) := by
        gcongr
    _ = K.factorial * (2 / π) ^ K * (Real.exp (π * v / 2) * Real.exp (-(π * v / 2))) := by ring
    _ = K.factorial * (2 / π) ^ K := by rw [he, mul_one]

theorem rpow_half_le {k : ℤ} (hk : 0 ≤ k) {v : ℝ} (hv : 0 ≤ v) :
    v ^ ((k : ℝ) / 2) ≤ 1 + v ^ k.toNat := by
  rcases le_or_gt v 1 with h1 | h1
  · have : v ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one hv h1 (by positivity)
    linarith [pow_nonneg hv k.toNat]
  · have e : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
    have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have : v ^ ((k : ℝ) / 2) ≤ v ^ (k.toNat : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by rw [e]; linarith)
    rw [Real.rpow_natCast] at this
    linarith [zero_le_one' ℝ]

theorem summable_norm_jc {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun nr : ℤ × ℤ ↦ ‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * τ.im + nr.2 * z.im))) := by
  have := summable_norm_iff.mpr (h τ hτ z).summable
  refine this.congr fun nr ↦ ?_
  rw [norm_mul, norm_cexp_two_pi]

theorem disc_pos_of_jc_ne_zero (hneg : ∀ N ≤ 0, c₀ N = 0) {n r : ℤ} (h : jc c₀ n r ≠ 0) :
    1 ≤ 4 * n - r ^ 2 := by
  by_contra h'
  exact h (hneg _ (by omega))

/-- **`Φ` is bounded on `Im τ ≥ ½`, `0 ≤ Im z ≤ Im τ`.** -/
theorem exists_jphi_le_region (hk : 0 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ B : ℝ, ∀ τ z : ℂ, 1 / 2 ≤ τ.im → 0 ≤ z.im → z.im ≤ τ.im → jphi φ τ z ≤ B := by
  have hI : (0 : ℝ) < ((I / 2 : ℂ)).im := by simp
  have hs1 := summable_norm_jc hφ hI 0
  have hs2 := summable_norm_jc hφ hI (I / 2)
  set S := ∑' nr : ℤ × ℤ, (‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
      nr.2 * (0 : ℂ).im))) + ‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
      nr.2 * (I / 2 : ℂ).im))))
  refine ⟨(1 + k.toNat.factorial * (2 / π) ^ k.toNat) * Real.exp (π / 4) * S,
    fun τ z hv hy0 hyv ↦ ?_⟩
  set v := τ.im
  set y := z.im
  have hv0 : 0 < v := by linarith
  have hsτ := summable_norm_jc hφ hv0 z
  -- `e^{−2πy²/v} |φ| ≤ e^{−π(v − 1/2)/2} · S`
  have hterm : ∀ nr : ℤ × ℤ, Real.exp (-(2 * π * y ^ 2 / v)) *
      (‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y)))) ≤
      Real.exp (-(π * (v - 1 / 2) / 2)) *
        (‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im + nr.2 * (0 : ℂ).im))) +
         ‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
          nr.2 * (I / 2 : ℂ).im)))) := by
    rintro ⟨n, r⟩
    simp only
    by_cases h0 : jc c₀ n r = 0
    · rw [h0, norm_zero]; simp
    have hD := disc_pos_of_jc_ne_zero hneg h0
    have hD' : (1 : ℝ) ≤ 4 * n - r ^ 2 := by exact_mod_cast hD
    set α := y / v
    have hα0 : 0 ≤ α := div_nonneg hy0 hv0.le
    have hα1 : α ≤ 1 := (div_le_one hv0).mpr hyv
    have hyα : y = α * v := by simp only [α]; field_simp
    set Q : ℝ := n + r * α + α ^ 2
    have hQ : 1 / 4 ≤ Q := by nlinarith [sq_nonneg (2 * α + r)]
    have hexp : -(2 * π * y ^ 2 / v) + -(2 * π * (n * v + r * y)) = -(2 * π * v * Q) := by
      rw [hyα]; field_simp; ring
    have hvQ : Q / 2 + (v - 1 / 2) / 4 ≤ v * Q := by nlinarith
    have hQn : n + min 0 (r : ℝ) ≤ Q := by
      have : min 0 (r : ℝ) ≤ r * α := by
        rcases le_or_gt 0 (r : ℝ) with hr | hr
        · rw [min_eq_left hr]; positivity
        · rw [min_eq_right hr.le]; nlinarith
      nlinarith [sq_nonneg α]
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
    have e1 : Real.exp (-(2 * π * y ^ 2 / v)) * (‖jc c₀ n r‖ * Real.exp (-(2 * π * (n * v + r * y)))) =
        ‖jc c₀ n r‖ * Real.exp (-(2 * π * v * Q)) := by
      rw [← hexp, Real.exp_add]; ring
    have e2 : Real.exp (-(2 * π * v * Q)) ≤ Real.exp (-(π * (v - 1 / 2) / 2)) * Real.exp (-(π * Q)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have e3 : (I / 2 : ℂ).im = 1 / 2 := by simp
    rw [e1, e3]
    simp only [Complex.zero_im, mul_zero, add_zero]
    have e4 : Real.exp (-(2 * π * (n * (1 / 2)))) = Real.exp (-(π * n)) := by congr 1; ring
    have e5 : Real.exp (-(2 * π * (n * (1 / 2) + r * (1 / 2)))) = Real.exp (-(π * (n + r))) := by
      congr 1; ring
    rw [e4, e5]
    calc ‖jc c₀ n r‖ * Real.exp (-(2 * π * v * Q))
        ≤ ‖jc c₀ n r‖ * (Real.exp (-(π * (v - 1 / 2) / 2)) *
          (Real.exp (-(π * n)) + Real.exp (-(π * (n + r))))) := by
          gcongr
          exact e2.trans (mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le)
      _ = _ := by ring
  have hφτ : ‖φ.toFun τ z‖ ≤ ∑' nr : ℤ × ℤ,
      ‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y))) := by
    rw [← (hφ τ hv0 z).tsum_eq]
    refine (norm_tsum_le_tsum_norm (summable_norm_iff.mpr (hφ τ hv0 z).summable)).trans
      (le_of_eq (tsum_congr fun nr ↦ ?_))
    rw [norm_mul, norm_cexp_two_pi]
  have hexpφ : Real.exp (-(2 * π * y ^ 2 / v)) * ‖φ.toFun τ z‖ ≤
      Real.exp (-(π * (v - 1 / 2) / 2)) * S := by
    calc Real.exp (-(2 * π * y ^ 2 / v)) * ‖φ.toFun τ z‖
        ≤ Real.exp (-(2 * π * y ^ 2 / v)) * ∑' nr : ℤ × ℤ,
          ‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y))) :=
          mul_le_mul_of_nonneg_left hφτ (Real.exp_pos _).le
      _ = ∑' nr : ℤ × ℤ, Real.exp (-(2 * π * y ^ 2 / v)) *
          (‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * v + nr.2 * y)))) := by
          rw [tsum_mul_left]
      _ ≤ ∑' nr : ℤ × ℤ, Real.exp (-(π * (v - 1 / 2) / 2)) *
          (‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im + nr.2 * (0 : ℂ).im))) +
           ‖jc c₀ nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * (I / 2 : ℂ).im +
            nr.2 * (I / 2 : ℂ).im)))) :=
          Summable.tsum_le_tsum hterm (hsτ.mul_left _) ((hs1.add hs2).mul_left _)
      _ = Real.exp (-(π * (v - 1 / 2) / 2)) * S := by rw [tsum_mul_left]
  have hS : 0 ≤ S := tsum_nonneg fun nr ↦ by positivity
  have hpow := rpow_half_le hk hv0.le
  have hpe := pow_mul_exp_le k.toNat hv0.le
  have hsplit : Real.exp (-(π * (v - 1 / 2) / 2)) = Real.exp (π / 4) * Real.exp (-(π * v / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold jphi
  calc v ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * y ^ 2 / v)) * ‖φ.toFun τ z‖
      = v ^ ((k : ℝ) / 2) * (Real.exp (-(2 * π * y ^ 2 / v)) * ‖φ.toFun τ z‖) := by ring
    _ ≤ v ^ ((k : ℝ) / 2) * (Real.exp (-(π * (v - 1 / 2) / 2)) * S) :=
        mul_le_mul_of_nonneg_left hexpφ (by positivity)
    _ = Real.exp (π / 4) * S * (v ^ ((k : ℝ) / 2) * Real.exp (-(π * v / 2))) := by
        rw [hsplit]; ring
    _ ≤ Real.exp (π / 4) * S * ((1 + v ^ k.toNat) * Real.exp (-(π * v / 2))) := by
        gcongr
    _ ≤ Real.exp (π / 4) * S * (1 + k.toNat.factorial * (2 / π) ^ k.toNat) := by
        gcongr
        have : Real.exp (-(π * v / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
        nlinarith
    _ = _ := by ring

/-- **`Φ` is bounded on `ℍ × ℂ`.** -/
theorem exists_jphi_le (hk : 0 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ B : ℝ, ∀ τ z : ℂ, 0 < τ.im → jphi φ τ z ≤ B := by
  obtain ⟨B, hB⟩ := exists_jphi_le_region hk hneg φ hφ
  refine ⟨B, fun τ z hτ ↦ ?_⟩
  obtain ⟨τ', z', h1, h2, h3, he⟩ := exists_reduced φ hτ z
  rw [← he]
  exact hB τ' z' h1 h2 h3

/-! ## Hecke's bound -/

theorem jphi_pos_factor {v : ℝ} (hv : 0 < v) (y : ℝ) :
    0 < v ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * y ^ 2 / v)) := by positivity

/-- **Hecke's bound for Jacobi cusp forms of index one**: `|c(n, r)| ≤ B e^{π/2} (4n − r²)^{k/2}`. -/
theorem norm_jc_le (hk : 0 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n r : ℤ, 1 ≤ 4 * n - r ^ 2 →
      ‖jc c₀ n r‖ ≤ B * Real.exp (π / 2) * ((4 * n - r ^ 2 : ℤ) : ℝ) ^ ((k : ℝ) / 2) := by
  obtain ⟨B, hB⟩ := exists_jphi_le hk hneg φ hφ
  have hB0 : 0 ≤ B := by
    have h := hB I 0 (by simp)
    refine le_trans ?_ h
    unfold jphi
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by simp) _) (Real.exp_pos _).le) (norm_nonneg _)
  refine ⟨B, hB0, fun n r hD ↦ ?_⟩
  set D : ℝ := ((4 * n - r ^ 2 : ℤ) : ℝ) with hDdef
  have hD1 : (1 : ℝ) ≤ D := by simp only [hDdef]; exact_mod_cast hD
  have hD0 : 0 < D := by linarith
  set v : ℝ := 1 / D
  have hv : 0 < v := by positivity
  set y : ℝ := -(r / (2 * D))
  set M : ℝ := B / (v ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * y ^ 2 / v)))
  have hpos := jphi_pos_factor (k := k) hv y
  have hM : ∀ u x : ℝ, ‖φ.toFun (u + v * I) (x + y * I)‖ ≤ M := by
    intro u x
    have hτ : 0 < ((u : ℂ) + v * I).im := by simp [hv]
    have h := hB _ ((x : ℂ) + y * I) hτ
    unfold jphi at h
    have e1 : ((u : ℂ) + v * I).im = v := by simp
    have e2 : ((x : ℂ) + y * I).im = y := by simp
    rw [e1, e2] at h
    rw [le_div_iff₀ hpos]
    linarith
  have hcont : ∀ p : ℂ × ℂ, 0 < p.1.im → ContinuousAt (fun p : ℂ × ℂ ↦ φ.toFun p.1 p.2) p :=
    fun p hp ↦ (φ.holo p hp).continuousAt
  have key := norm_coef_mul_exp_le hφ hcont hv y hM n r
  have hexp : 2 * π * (y ^ 2 / v + (n * v + r * y)) = π / 2 := by
    simp only [v, y]
    have : D = 4 * n - r ^ 2 := by simp [hDdef]
    field_simp
    rw [this]
    ring
  have hE : 0 < Real.exp (-(2 * π * (n * v + r * y))) := Real.exp_pos _
  have hvk : v ^ ((k : ℝ) / 2) = (D ^ ((k : ℝ) / 2))⁻¹ := by
    simp only [v]; rw [one_div, Real.inv_rpow hD0.le]
  have key2 : ‖jc c₀ n r‖ * Real.exp (-(2 * π * (n * v + r * y))) ≤
      B * D ^ ((k : ℝ) / 2) * (Real.exp (-(2 * π * y ^ 2 / v)))⁻¹ := by
    refine key.trans (le_of_eq ?_)
    simp only [M]
    rw [hvk, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hinv : (Real.exp (-(2 * π * y ^ 2 / v)))⁻¹ =
      Real.exp (π / 2) * Real.exp (-(2 * π * (n * v + r * y))) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    linear_combination hexp
  rw [hinv] at key2
  refine le_of_mul_le_mul_right ?_ hE
  calc ‖jc c₀ n r‖ * Real.exp (-(2 * π * (n * v + r * y)))
      ≤ B * D ^ ((k : ℝ) / 2) * (Real.exp (π / 2) * Real.exp (-(2 * π * (n * v + r * y)))) := key2
    _ = B * Real.exp (π / 2) * D ^ ((k : ℝ) / 2) * Real.exp (-(2 * π * (n * v + r * y))) := by
        ring

/-- **Polynomial growth of `c₀` on discriminants.** -/
theorem jacobi_coeff_bound (hk : 0 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ C : ℝ, ∀ N : ℤ, N % 4 = 0 ∨ N % 4 = 3 → ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ k.toNat := by
  obtain ⟨B, hB0, hB⟩ := norm_jc_le hk hneg φ hφ
  refine ⟨B * Real.exp (π / 2), fun N hN ↦ ?_⟩
  by_cases hN0 : N ≤ 0
  · rw [hneg N hN0, norm_zero]; positivity
  push_neg at hN0
  obtain ⟨n, r, hnr⟩ : ∃ n r : ℤ, 4 * n - r ^ 2 = N := by
    rcases hN with h | h
    · exact ⟨N / 4, 0, by omega⟩
    · exact ⟨(N + 1) / 4, 1, by omega⟩
  have h := hB n r (by omega)
  rw [jc, hnr] at h
  refine h.trans ?_
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  rw [abs_of_pos (by linarith : (0 : ℝ) < N)]
  have hle : (N : ℝ) ^ ((k : ℝ) / 2) ≤ (1 + N) ^ k.toNat := by
    have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have e : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
    calc (N : ℝ) ^ ((k : ℝ) / 2) ≤ (N : ℝ) ^ (k.toNat : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by rw [e]; linarith)
      _ = (N : ℝ) ^ k.toNat := Real.rpow_natCast _ _
      _ ≤ (1 + N) ^ k.toNat := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpush : ((N : ℤ) : ℝ) = (N : ℝ) := rfl
  calc B * Real.exp (π / 2) * ((N : ℤ) : ℝ) ^ ((k : ℝ) / 2)
      ≤ B * Real.exp (π / 2) * (1 + N) ^ k.toNat :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := rfl

/-! ## The Maass lift with no growth hypothesis -/

/-- `c₀` restricted to the discriminants `N ≡ 0, 3 (mod 4)`. -/
def discPart (c₀ : ℤ → ℂ) (N : ℤ) : ℂ := if N % 4 = 0 ∨ N % 4 = 3 then c₀ N else 0

theorem jc_discPart (c₀ : ℤ → ℂ) (n r : ℤ) : jc (discPart c₀) n r = jc c₀ n r := by
  have h := disc3_mod4 n r 1
  simp only [disc3, mul_one] at h
  simp only [jc, discPart, if_pos h]

theorem discPart_neg (hneg : ∀ N ≤ 0, c₀ N = 0) : ∀ N ≤ 0, discPart c₀ N = 0 := by
  intro N hN
  unfold discPart
  split_ifs
  · exact hneg N hN
  · rfl

theorem discSupported_discPart (c₀ : ℤ → ℂ) : DiscSupported (discPart c₀) := by
  intro N hN
  unfold discPart
  rw [if_neg (by omega)]

theorem poly_discPart (hk : 0 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖discPart c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K := by
  obtain ⟨C, hC⟩ := jacobi_coeff_bound hk hneg φ hφ
  have hC0 : 0 ≤ C := by
    have := hC 0 (by norm_num)
    simp at this
    exact (norm_nonneg _).trans this
  refine ⟨C, k.toNat, fun N ↦ ?_⟩
  unfold discPart
  split_ifs with h
  · exact hC N h
  · rw [norm_zero]; positivity

theorem hφ_discPart {φ : JacobiForm k 1}
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc (discPart c₀) nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z) := by
  intro τ hτ z
  simpa only [jc_discPart] using hφ τ hτ z

/-- **The Maass lift of a Jacobi cusp form of even weight and index one**, with no growth
hypothesis: Hecke's bound supplies it. -/
noncomputable def maassLiftOfCusp (hk : 1 ≤ k) (hke : Even k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) : SiegelModularForm (Fin 2) k :=
  maassLift hk hke (discPart_neg hneg) (poly_discPart (by linarith) hneg φ hφ) φ (hφ_discPart hφ)

theorem coeff₂_maassLiftOfCusp (hk : 1 ≤ k) (hke : Even k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) (t : ℤ × ℤ × ℤ) :
    (maassLiftOfCusp hk hke hneg φ hφ).coeff₂ t = maassG k (discPart c₀) t :=
  coeff₂_maassLift hk hke _ _ φ _ t

/-- **The Saito–Kurokawa eigenvalue**, with no growth hypothesis. -/
theorem hecke_maassLiftOfCusp {p : ℕ} [NeZero p] (hp : p.Prime) (hk : 1 ≤ k) (hke : Even k)
    (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) (a : ℂ) (hK : KohnenEigen p k (discPart c₀) a) :
    hecke k p (maassLiftOfCusp hk hke hneg φ hφ) =
      (a + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) • maassLiftOfCusp hk hke hneg φ hφ :=
  hecke_maassLift hp hk hke _ _ φ _ a hK (discSupported_discPart c₀)

end TauTrack.Siegel
