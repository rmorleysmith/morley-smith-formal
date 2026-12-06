module

public import TauTrack.HeckeCharacters.GaussPowerL
import Mathlib.Tactic

/-!
# The Hecke L-function of `ψ` (the CM form `η(4z)⁶`): continuation and functional equation

`ψ((α)) = α²` for `α ≡ 1 mod 2` is the Hecke character of `ℚ(i)` of conductor `(2)` and infinity type
`z²` whose theta series is `η(4z)⁶`. Its Dirichlet series is a sum over the coset `1 + 2ℤ[i]`
(`a` odd, `b` even), which we write as a weighted sum over `ℤ[i]`:

`S(t) = ∑_{α ∈ ℤ[i]} w(α) α² e^{−πt|α|²}`, `w(a + bi) = ((1 − (−1)^a)/2)·((1 + (−1)^b)/2)`

(`psiWeight`, `psiTheta`), with `(−1)^a` written `e^{πia}` (`sgnPi`).

* `psiTheta_eq_coset`: `S(t)/4 = ∑_{ℓ ∈ ℤ[i]} (½ + ℓ)² e^{−4πt|½ + ℓ|²}`, the sum over the coset.
* `altTheta_eq`: **the twisted sum `∑ (−1)^{Re α} α² e^{−πu|α|²}` equals `−2 S(u)`** (rotation by `i` and
  the identity `(−1)^a − (−1)^b = −2w(α) + 2w(iα)`).
* `psiTheta_inv`: **`S(t) = 8 (4t)^{−3} S(1/(4t))`**: Poisson summation over `ℤ[i]` shifted by `½`
  (TauCeti's `SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis` with `v = ½`) turns the coset
  sum into the twisted sum. This is the Fricke involution of level 16, sign `+1`.
* `psiFEPair`: `f(t) = S(t/2)` satisfies `f(1/x) = x³ f(x)`: a strong functional-equation pair of
  weight 3 and root number 1.
* `completedPsiL`: its Mellin transform `Λ_ψ`, **entire** (`differentiable_completedPsiL`), with
  **`Λ_ψ(3 − s) = Λ_ψ(s)`** (`completedPsiL_sub`), and **`Λ_ψ(s) = 2^s π^{−s} Γ(s) Z_ψ(s)`** for
  `Re s > 2` (`completedPsiL_eq`), `Z_ψ(s) = ∑ w(α) α²/|α|^{2s} = 2 L(ψ, s)`.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex Filter Asymptotics Set Submodule FourierTransform
open scoped Real Topology SchwartzMap RealInnerProductSpace

namespace TauTrack.HeckeCharacters

/-! ## Signs and the weight of the coset `1 + 2ℤ[i]` -/

/-- `e^{πix}`; for an integer `x` it is `(−1)^x`. -/
noncomputable def sgnPi (x : ℝ) : ℂ := cexp (π * I * x)

theorem norm_sgnPi (x : ℝ) : ‖sgnPi x‖ = 1 := by
  rw [sgnPi, show (π : ℂ) * I * x = ((π * x : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

theorem sgnPi_two_mul (k : ℤ) : sgnPi (2 * k) = 1 := by
  rw [sgnPi, show (π : ℂ) * I * ((2 * k : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring,
    exp_int_mul_two_pi_mul_I]

theorem sgnPi_two_mul_add_one (k : ℤ) : sgnPi (2 * k + 1) = -1 := by
  rw [sgnPi, show (π : ℂ) * I * ((2 * k + 1 : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) + π * I by
    push_cast; ring, Complex.exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]

theorem sgnPi_int_of_even {a : ℤ} (h : Even a) : sgnPi a = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [show ((k + k : ℤ) : ℝ) = 2 * (k : ℝ) by push_cast; ring, sgnPi_two_mul]

theorem sgnPi_int_of_odd {a : ℤ} (h : Odd a) : sgnPi a = -1 := by
  obtain ⟨k, rfl⟩ := h
  rw [show ((2 * k + 1 : ℤ) : ℝ) = 2 * (k : ℝ) + 1 by push_cast; ring, sgnPi_two_mul_add_one]

theorem sgnPi_neg_int (a : ℤ) : sgnPi (-(a : ℝ)) = sgnPi a := by
  rcases Int.even_or_odd a with h | h
  · rw [← Int.cast_neg, sgnPi_int_of_even h, sgnPi_int_of_even h.neg]
  · rw [← Int.cast_neg, sgnPi_int_of_odd h, sgnPi_int_of_odd h.neg]

/-- **The weight of the coset `1 + 2ℤ[i]`**: `1` if `Re z` is odd and `Im z` even, `0` on the other
Gaussian integers. -/
noncomputable def psiWeight (z : ℂ) : ℂ := ((1 - sgnPi z.re) / 2) * ((1 + sgnPi z.im) / 2)

/-- The weight of the coset `i + 2ℤ[i]`. -/
noncomputable def psiWeight' (z : ℂ) : ℂ := ((1 + sgnPi z.re) / 2) * ((1 - sgnPi z.im) / 2)

theorem norm_half_le (σ : ℂ) (hσ : ‖σ‖ = 1) : ‖(1 - σ) / 2‖ ≤ 1 ∧ ‖(1 + σ) / 2‖ ≤ 1 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  constructor
  · rw [norm_div, h2, div_le_one (by norm_num)]
    calc ‖1 - σ‖ ≤ ‖(1 : ℂ)‖ + ‖σ‖ := norm_sub_le _ _
      _ = 2 := by rw [hσ, norm_one]; norm_num
  · rw [norm_div, h2, div_le_one (by norm_num)]
    calc ‖1 + σ‖ ≤ ‖(1 : ℂ)‖ + ‖σ‖ := norm_add_le _ _
      _ = 2 := by rw [hσ, norm_one]; norm_num

theorem norm_psiWeight_le (z : ℂ) : ‖psiWeight z‖ ≤ 1 := by
  rw [psiWeight, norm_mul]
  have h1 := (norm_half_le _ (norm_sgnPi z.re)).1
  have h2 := (norm_half_le _ (norm_sgnPi z.im)).2
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_psiWeight'_le (z : ℂ) : ‖psiWeight' z‖ ≤ 1 := by
  rw [psiWeight', norm_mul]
  have h1 := (norm_half_le _ (norm_sgnPi z.re)).2
  have h2 := (norm_half_le _ (norm_sgnPi z.im)).1
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **`(−1)^a − (−1)^b = −2w(α) + 2w'(α)`** (pure algebra). -/
theorem sgnPi_sub_sgnPi (z : ℂ) :
    sgnPi z.re - sgnPi z.im = -2 * psiWeight z + 2 * psiWeight' z := by
  rw [psiWeight, psiWeight']
  ring

theorem re_im_of_mem {z : ℂ} (hz : z ∈ gaussLat) : ∃ a b : ℤ, z.re = a ∧ z.im = b := by
  obtain ⟨a, b, rfl⟩ := mem_gaussLat.mp hz
  exact ⟨a, b, by simp, by simp⟩

/-- Rotation by `i` exchanges the two weights. -/
theorem psiWeight_I_mul {z : ℂ} (hz : z ∈ gaussLat) : psiWeight (I * z) = psiWeight' z := by
  obtain ⟨a, b, ha, hb⟩ := re_im_of_mem hz
  have hre : (I * z).re = -(b : ℝ) := by simp [hb]
  have him : (I * z).im = a := by simp [ha]
  rw [psiWeight, psiWeight', hre, him, sgnPi_neg_int, ha, hb]
  ring

theorem sgnPi_re_I_mul {z : ℂ} (hz : z ∈ gaussLat) : sgnPi (I * z).re = sgnPi z.im := by
  obtain ⟨a, b, ha, hb⟩ := re_im_of_mem hz
  have hre : (I * z).re = -(b : ℝ) := by simp [hb]
  rw [hre, sgnPi_neg_int, hb]

theorem psiWeight_zero : psiWeight 0 = 0 := by
  simp [psiWeight, sgnPi]

/-! ## The theta series of `ψ` -/

/-- **`S(t) = ∑_{α ≡ 1 mod 2} α² e^{−πt|α|²}`**, written over all of `ℤ[i]` with the weight `w`. -/
noncomputable def psiTheta (t : ℝ) : ℂ :=
  ∑' ℓ : gaussLat, psiWeight ℓ * ((ℓ : ℂ) ^ 2 * cexp (-((π * t : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2))

/-- The twisted sum `∑ (−1)^{Re α} α² e^{−πu|α|²}`. -/
noncomputable def altTheta (u : ℝ) : ℂ :=
  ∑' ℓ : gaussLat, sgnPi (ℓ : ℂ).re * ((ℓ : ℂ) ^ 2 * cexp (-((π * u : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2))

theorem summable_mul_gaussTerm {c : ℂ → ℂ} (hc : ∀ z, ‖c z‖ ≤ 1) {u : ℝ} (hu : 0 < u) :
    Summable fun ℓ : gaussLat ↦
      c ℓ * ((ℓ : ℂ) ^ 2 * cexp (-((π * u : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2)) := by
  refine Summable.of_norm_bounded (summable_gaussTerm 2 hu).norm fun ℓ ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc ℓ)

/-- **The twisted sum is `−2 S`.** -/
theorem altTheta_eq {u : ℝ} (hu : 0 < u) : altTheta u = -2 * psiTheta u := by
  set E : gaussLat → ℂ := fun ℓ ↦ (ℓ : ℂ) ^ 2 * cexp (-((π * u : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2)
  have hE (ℓ : gaussLat) : E (mulI ℓ) = -E ℓ := by
    change (I * (ℓ : ℂ)) ^ 2 * cexp (-((π * u : ℝ) : ℂ) * ‖I * (ℓ : ℂ)‖ ^ 2) = _
    rw [mul_pow, I_sq, norm_mul, norm_I, one_mul]
    ring
  -- B = ∑ (−1)^{Im α} E, S' = ∑ w' E
  have hA : altTheta u = -∑' ℓ : gaussLat, sgnPi (ℓ : ℂ).im * E ℓ := by
    rw [altTheta, ← mulI.tsum_eq, ← tsum_neg]
    refine tsum_congr fun ℓ ↦ ?_
    change sgnPi (I * (ℓ : ℂ)).re * E (mulI ℓ) = _
    rw [sgnPi_re_I_mul ℓ.2, hE]
    ring
  have hS : psiTheta u = -∑' ℓ : gaussLat, psiWeight' ℓ * E ℓ := by
    rw [psiTheta, ← mulI.tsum_eq, ← tsum_neg]
    refine tsum_congr fun ℓ ↦ ?_
    change psiWeight (I * (ℓ : ℂ)) * E (mulI ℓ) = _
    rw [psiWeight_I_mul ℓ.2, hE]
    ring
  have hsA := summable_mul_gaussTerm (fun z ↦ (norm_sgnPi z.re).le) hu
  have hsB := summable_mul_gaussTerm (fun z ↦ (norm_sgnPi z.im).le) hu
  have hsS := summable_mul_gaussTerm norm_psiWeight_le hu
  have hsS' := summable_mul_gaussTerm norm_psiWeight'_le hu
  have hlin : altTheta u - ∑' ℓ : gaussLat, sgnPi (ℓ : ℂ).im * E ℓ =
      -2 * psiTheta u + 2 * ∑' ℓ : gaussLat, psiWeight' ℓ * E ℓ := by
    rw [altTheta, psiTheta, ← hsA.tsum_sub hsB, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsS.mul_left _).tsum_add (hsS'.mul_left _)]
    refine tsum_congr fun ℓ ↦ ?_
    have h := sgnPi_sub_sgnPi (ℓ : ℂ)
    linear_combination E ℓ * h
  have hB : ∑' ℓ : gaussLat, sgnPi (ℓ : ℂ).im * E ℓ = -altTheta u := by rw [hA]; ring
  have hS' : ∑' ℓ : gaussLat, psiWeight' ℓ * E ℓ = -psiTheta u := by rw [hS]; ring
  rw [hB, hS'] at hlin
  linear_combination hlin / 2

/-! ## The coset and Poisson summation -/

theorem one_add_two_mul_mem {z : ℂ} (hz : z ∈ gaussLat) : 1 + 2 * z ∈ gaussLat := by
  obtain ⟨a, b, rfl⟩ := mem_gaussLat.mp hz
  exact mem_gaussLat.mpr ⟨2 * a + 1, 2 * b, by push_cast; ring⟩

/-- `ℓ ↦ 1 + 2ℓ`, onto the coset `1 + 2ℤ[i]`. -/
noncomputable def cosetMap (ℓ : gaussLat) : gaussLat := ⟨1 + 2 * ℓ, one_add_two_mul_mem ℓ.2⟩

theorem cosetMap_injective : Function.Injective cosetMap := by
  intro x y h
  have h' : (1 : ℂ) + 2 * x = 1 + 2 * y := congrArg Subtype.val h
  exact Subtype.ext (by linear_combination h' / 2)

theorem psiWeight_cosetMap (ℓ : gaussLat) : psiWeight (cosetMap ℓ) = 1 := by
  obtain ⟨a, b, ha, hb⟩ := re_im_of_mem ℓ.2
  have hre : ((cosetMap ℓ : gaussLat) : ℂ).re = ((2 * a + 1 : ℤ) : ℝ) := by
    change (1 + 2 * (ℓ : ℂ)).re = _
    simp [ha]
    ring
  have him : ((cosetMap ℓ : gaussLat) : ℂ).im = ((2 * b : ℤ) : ℝ) := by
    change (1 + 2 * (ℓ : ℂ)).im = _
    simp [hb]
  rw [psiWeight, hre, him, sgnPi_int_of_odd (odd_two_mul_add_one a),
    sgnPi_int_of_even (even_two_mul b)]
  norm_num

/-- The weight vanishes off the coset. -/
theorem mem_range_cosetMap {ℓ : gaussLat} (h : psiWeight ℓ ≠ 0) : ℓ ∈ range cosetMap := by
  obtain ⟨a, b, ha, hb⟩ := re_im_of_mem ℓ.2
  rw [psiWeight, ha, hb] at h
  have hodd : Odd a := by
    rcases Int.even_or_odd a with he | ho
    · exact absurd (by rw [sgnPi_int_of_even he]; ring) h
    · exact ho
  have heven : Even b := by
    rcases Int.even_or_odd b with he | ho
    · exact he
    · exact absurd (by rw [sgnPi_int_of_odd ho]; ring) h
  obtain ⟨c, rfl⟩ := hodd
  obtain ⟨d, rfl⟩ := heven
  refine ⟨⟨c + d * I, mem_gaussLat.mpr ⟨c, d, rfl⟩⟩, Subtype.ext ?_⟩
  change 1 + 2 * ((c : ℂ) + d * I) = ℓ
  apply Complex.ext <;> simp [ha, hb] <;> ring

/-- **`S(t)/4` is the sum over the coset `½ + ℤ[i]`** at `4t`. -/
theorem psiTheta_eq_coset (t : ℝ) :
    psiTheta t / 4 = ∑' ℓ : gaussLat,
      ((1 / 2 : ℂ) + ℓ) ^ 2 * cexp (-((π * (4 * t) : ℝ) : ℂ) * ‖(1 / 2 : ℂ) + ℓ‖ ^ 2) := by
  set G : gaussLat → ℂ := fun m ↦
    psiWeight m * ((m : ℂ) ^ 2 * cexp (-((π * t : ℝ) : ℂ) * ‖(m : ℂ)‖ ^ 2))
  have hsupp : Function.support G ⊆ range cosetMap := fun m hm ↦
    mem_range_cosetMap (left_ne_zero_of_mul hm)
  have h := cosetMap_injective.tsum_eq hsupp
  rw [psiTheta, ← h, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun ℓ ↦ ?_
  change psiWeight (cosetMap ℓ) * ((1 + 2 * (ℓ : ℂ)) ^ 2 *
    cexp (-((π * t : ℝ) : ℂ) * ‖1 + 2 * (ℓ : ℂ)‖ ^ 2)) * 4⁻¹ = _
  rw [psiWeight_cosetMap, one_mul]
  have hn : ‖(1 : ℂ) + 2 * ℓ‖ = 2 * ‖(1 / 2 : ℂ) + ℓ‖ := by
    rw [show (1 : ℂ) + 2 * ℓ = 2 * ((1 / 2 : ℂ) + ℓ) by ring, norm_mul]
    norm_num
  rw [hn]
  push_cast
  ring_nf

/-- **Theta inversion for `ψ`: `S(t) = 8 (4t)^{−3} S(1/(4t))`.** -/
theorem psiTheta_inv {t : ℝ} (ht : 0 < t) :
    psiTheta t = 8 * ((4 * t : ℂ)⁻¹) ^ 3 * psiTheta (4 * t)⁻¹ := by
  have ht4 : 0 < 4 * t := by positivity
  have hb : 0 < ((π * (4 * t) : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  have h4t : ((4 * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht4.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis
    (SchwartzMap.complexPowMulGaussian hb 2) Complex.orthonormalBasisOneI (1 / 2 : ℂ)
  have hcoe : (SchwartzMap.complexPowMulGaussian hb 2 : ℂ → ℂ) =
      fun z ↦ z ^ 2 * cexp (-((π * (4 * t) : ℝ) : ℂ) * ‖z‖ ^ 2) :=
    funext (SchwartzMap.complexPowMulGaussian_apply hb 2)
  simp only [hcoe, TauCeti.fourier_pow_mul_cexp_neg_mul_norm_sq hb] at h
  -- left side: the coset sum
  have hL := psiTheta_eq_coset t
  -- right side: the twisted sum at `1/(4t)`
  have hR : ∑' m : gaussLat, (π / ((π * (4 * t) : ℝ) : ℂ)) ^ (2 + 1) * (-I) ^ 2 * (m : ℂ) ^ 2 *
        cexp (-(π : ℂ) ^ 2 * ‖(m : ℂ)‖ ^ 2 / ((π * (4 * t) : ℝ) : ℂ)) *
        cexp (2 * π * I * ((⟪(1 / 2 : ℂ), (m : ℂ)⟫ : ℝ) : ℂ)) =
      -((4 * t : ℂ)⁻¹) ^ 3 * altTheta (4 * t)⁻¹ := by
    rw [altTheta, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have h1 : (π : ℂ) / ((π * (4 * t) : ℝ) : ℂ) = (4 * t : ℂ)⁻¹ := by
      push_cast
      field_simp
    have h2 : -(π : ℂ) ^ 2 * ‖(m : ℂ)‖ ^ 2 / ((π * (4 * t) : ℝ) : ℂ) =
        -((π * (4 * t)⁻¹ : ℝ) : ℂ) * ‖(m : ℂ)‖ ^ 2 := by
      push_cast
      field_simp
    have h3 : cexp (2 * π * I * ((⟪(1 / 2 : ℂ), (m : ℂ)⟫ : ℝ) : ℂ)) = sgnPi (m : ℂ).re := by
      rw [sgnPi, Complex.inner]
      congr 1
      simp
      ring
    rw [h1, h2, h3, neg_sq, I_sq]
    ring
  rw [← hL, hR, altTheta_eq (inv_pos.mpr ht4)] at h
  linear_combination 4 * h

/-! ## The functional-equation pair -/

/-- `f(t) = S(t/2)`: self-dual of weight 3. -/
noncomputable def psiFE (t : ℝ) : ℂ := psiTheta (t / 2)

theorem psiFE_feq {x : ℝ} (hx : 0 < x) :
    psiFE (1 / x) = (((x ^ ((3 : ℕ) : ℝ)) : ℝ) : ℂ) • psiFE x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h := psiTheta_inv (t := x / 2) (by positivity)
  rw [psiFE, psiFE, smul_eq_mul, Real.rpow_natCast, ofReal_pow, h]
  have he : (4 * (x / 2))⁻¹ = 1 / x / 2 := by field_simp; ring
  rw [he]
  push_cast
  field_simp
  ring

theorem psiTerm_eq (t : ℝ) (z : ℂ) :
    psiWeight z * (z ^ 2 * cexp (-((π * (t / 2) : ℝ) : ℂ) * ‖z‖ ^ 2)) =
      psiWeight z * z ^ 2 * ((Real.exp (-π * (‖z‖ ^ 2 / 2) * t) : ℝ) : ℂ) := by
  rw [ofReal_exp, mul_assoc]
  congr 3
  push_cast
  ring

theorem summable_norm_psiTerm {t : ℝ} (ht : 0 < t) :
    Summable fun ℓ : gaussLat ↦ ‖(ℓ : ℂ)‖ ^ 2 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) :=
  summable_norm_gaussTerm 2 ht

theorem hasSum_psiFE {t : ℝ} (ht : 0 < t) :
    HasSum (fun ℓ : gaussLat ↦ psiWeight ℓ * (ℓ : ℂ) ^ 2 *
      ((Real.exp (-π * (‖(ℓ : ℂ)‖ ^ 2 / 2) * t) : ℝ) : ℂ)) (psiFE t) := by
  have h := (summable_mul_gaussTerm norm_psiWeight_le (u := t / 2) (by positivity)).hasSum
  convert h using 1
  · funext ℓ
    exact (psiTerm_eq t ℓ).symm
  · rfl

/-- `∑ |α|² e^{−πt|α|²} ≤ e^{−π(t−1)} ∑ |α|² e^{−π|α|²}` for `t ≥ 1`. -/
theorem tsum_norm_gaussTerm_two_le {t : ℝ} (ht : 1 ≤ t) :
    ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ 2 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) ≤
      Real.exp (-π * (t - 1)) *
        ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ 2 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  rw [← tsum_mul_left]
  refine (summable_norm_gaussTerm 2 ht0).tsum_le_tsum (fun ℓ ↦ ?_)
    ((summable_norm_gaussTerm 2 one_pos).mul_left _)
  by_cases h0 : (ℓ : ℂ) = 0
  · rw [h0, norm_zero]
    simp
  · have hle : 1 ≤ ‖(ℓ : ℂ)‖ := one_le_norm_of_ne_zero ℓ.2 h0
    have hsq : 1 ≤ ‖(ℓ : ℂ)‖ ^ 2 := by nlinarith
    have he : Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) ≤
        Real.exp (-π * (t - 1)) * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht),
        mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hsq)]
    calc ‖(ℓ : ℂ)‖ ^ 2 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t)
        ≤ ‖(ℓ : ℂ)‖ ^ 2 * (Real.exp (-π * (t - 1)) * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring

theorem norm_psiTheta_le {t : ℝ} (ht : 0 < t) :
    ‖psiTheta t‖ ≤ ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ 2 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) := by
  refine (norm_tsum_le_tsum_norm (summable_mul_gaussTerm norm_psiWeight_le ht).norm).trans ?_
  refine (summable_mul_gaussTerm norm_psiWeight_le ht).norm.tsum_le_tsum (fun ℓ ↦ ?_)
    (summable_norm_gaussTerm 2 ht)
  rw [norm_mul, ← norm_gaussTerm]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_psiWeight_le _)

/-- `f` decays faster than every power at infinity. -/
theorem isBigO_psiFE (r : ℝ) : psiFE =O[atTop] (· ^ r) := by
  have h1 : psiFE =O[atTop] fun t ↦ Real.exp (-(π / 2) * t) := by
    refine IsBigO.of_bound (Real.exp π *
      ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ 2 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1)) ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, psiFE]
    have ht1 : 1 ≤ t / 2 := by linarith
    refine (norm_psiTheta_le (by linarith)).trans ((tsum_norm_gaussTerm_two_le ht1).trans
      (le_of_eq ?_))
    rw [show -π * (t / 2 - 1) = π + -(π / 2) * t by ring, Real.exp_add]
    ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) r).isBigO

theorem continuousOn_psiTheta : ContinuousOn psiTheta (Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  have ht2 : 0 < t / 2 := by positivity
  have hcont : ContinuousOn psiTheta (Ioi (t / 2)) := by
    have hfun : psiTheta = fun x ↦ ∑' ℓ : gaussLat,
        psiWeight ℓ * ((ℓ : ℂ) ^ 2 * cexp (-((π * x : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2)) := rfl
    rw [hfun]
    refine continuousOn_tsum (fun ℓ ↦ ?_) (summable_norm_gaussTerm 2 ht2) fun ℓ x hx ↦ ?_
    · fun_prop
    · rw [norm_mul, norm_gaussTerm]
      have hx' : t / 2 < x := hx
      refine (mul_le_of_le_one_left (by positivity) (norm_psiWeight_le _)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [Real.pi_pos, sq_nonneg ‖(ℓ : ℂ)‖,
        mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ‖(ℓ : ℂ)‖)) (sub_nonneg.mpr hx'.le)]
  exact (hcont.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

theorem continuousOn_psiFE : ContinuousOn psiFE (Ioi 0) :=
  continuousOn_psiTheta.comp (continuousOn_id.div_const 2) fun t ht ↦ by
    simp only [mem_Ioi] at ht ⊢
    positivity

/-- **The pair `(f, f)`, `f(t) = S(t/2)`**: weight 3, root number 1, no constant terms. -/
noncomputable def psiFEPair : WeakFEPair ℂ where
  f := psiFE
  g := psiFE
  k := ((3 : ℕ) : ℝ)
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := continuousOn_psiFE.locallyIntegrableOn measurableSet_Ioi
  hg_int := continuousOn_psiFE.locallyIntegrableOn measurableSet_Ioi
  hk := by positivity
  hε := one_ne_zero
  h_feq := fun _ hx ↦ by rw [one_mul]; exact psiFE_feq hx
  hf_top := fun r ↦ by simpa only [sub_zero] using isBigO_psiFE r
  hg_top := fun r ↦ by simpa only [sub_zero] using isBigO_psiFE r

theorem isStrong_psiFEPair : IsStrongFEPair psiFEPair := ⟨rfl, rfl⟩

/-- **The completed L-function `Λ_ψ`**: the Mellin transform of `f`. -/
noncomputable def completedPsiL (s : ℂ) : ℂ := psiFEPair.Λ s

theorem completedPsiL_eq_mellin : completedPsiL = mellin psiFE :=
  isStrong_psiFEPair.Λ_eq

/-- **`Λ_ψ` is entire.** -/
theorem differentiable_completedPsiL : Differentiable ℂ completedPsiL :=
  isStrong_psiFEPair.differentiable_Λ

/-- **The functional equation `Λ_ψ(3 − s) = Λ_ψ(s)`.** -/
theorem completedPsiL_sub (s : ℂ) : completedPsiL (3 - s) = completedPsiL s := by
  have h := psiFEPair.functional_equation s
  have hsymm : psiFEPair.symm.Λ = psiFEPair.Λ := by
    rw [isStrong_psiFEPair.symm_Λ_eq, isStrong_psiFEPair.Λ_eq]
    rfl
  have hk : ((psiFEPair.k : ℝ) : ℂ) = 3 := by
    change (((3 : ℕ) : ℝ) : ℂ) = _
    push_cast
    ring
  rw [hsymm, hk, smul_eq_mul] at h
  change completedPsiL (3 - s) = 1 * completedPsiL s at h
  rw [h, one_mul]

/-! ## The Mellin transform is the Dirichlet series -/

/-- **`Z_ψ(s) = ∑_{α ≡ 1 mod 2} α²/|α|^{2s}`**, twice `L(ψ, s)`. -/
noncomputable def psiZ (s : ℂ) : ℂ :=
  ∑' ℓ : gaussLat, psiWeight ℓ * (ℓ : ℂ) ^ 2 / (((‖(ℓ : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ s

theorem hasSum_mellin_psiFE {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun ℓ : gaussLat ↦ (π : ℂ) ^ (-s) * Gamma s * (psiWeight ℓ * (ℓ : ℂ) ^ 2) /
      (((‖(ℓ : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) ^ s) (mellin psiFE s) := by
  have hs0 : 0 < s.re := by linarith
  refine hasSum_mellin_pi_mul (a := fun ℓ : gaussLat ↦ psiWeight ℓ * (ℓ : ℂ) ^ 2)
    (q := fun ℓ : gaussLat ↦ ‖(ℓ : ℂ)‖ ^ 2 / 2) (fun ℓ ↦ ?_) hs0
    (fun t ht ↦ hasSum_psiFE ht) ?_
  · by_cases h0 : (ℓ : ℂ) = 0
    · exact Or.inl (by rw [h0, zero_pow two_ne_zero, mul_zero])
    · exact Or.inr (by positivity)
  · have hσ : (2 : ℝ) - 2 * s.re < -(Module.finrank ℤ gaussLat : ℝ) := by
      rw [finrank_gaussLat]
      push_cast
      linarith
    have hne : (2 : ℝ) - 2 * s.re ≠ 0 := by linarith
    refine Summable.of_nonneg_of_le (fun ℓ ↦ by positivity) (fun ℓ ↦ ?_)
      ((ZLattice.summable_norm_rpow gaussLat _ hσ).mul_left (2 ^ s.re))
    by_cases h0 : (ℓ : ℂ) = 0
    · rw [h0, zero_pow two_ne_zero, mul_zero, norm_zero, zero_div]
      positivity
    · have hpos : 0 < ‖(ℓ : ℂ)‖ := norm_pos_iff.mpr h0
      rw [Real.div_rpow (by positivity) (by norm_num), div_div_eq_mul_div, norm_mul, norm_pow]
      have hw := norm_psiWeight_le (ℓ : ℂ)
      have h2 := pow_div_sq_rpow (norm_nonneg (ℓ : ℂ)) two_pos hne
      push_cast at h2
      calc ‖psiWeight ↑ℓ‖ * ‖(ℓ : ℂ)‖ ^ 2 * 2 ^ s.re / (‖(ℓ : ℂ)‖ ^ 2) ^ s.re
          ≤ 1 * ‖(ℓ : ℂ)‖ ^ 2 * 2 ^ s.re / (‖(ℓ : ℂ)‖ ^ 2) ^ s.re := by
            gcongr
        _ = 2 ^ s.re * (‖(ℓ : ℂ)‖ ^ 2 / (‖(ℓ : ℂ)‖ ^ 2) ^ s.re) := by ring
        _ = 2 ^ s.re * ‖(ℓ : ℂ)‖ ^ ((2 : ℝ) - 2 * s.re) := by rw [h2]
        _ = 2 ^ s.re * ‖ℓ‖ ^ ((2 : ℝ) - 2 * s.re) := rfl

/-- **`Λ_ψ(s) = 2^s π^{−s} Γ(s) Z_ψ(s)` for `Re s > 2`.** -/
theorem completedPsiL_eq {s : ℂ} (hs : 2 < s.re) :
    completedPsiL s = 2 ^ s * (π : ℂ) ^ (-s) * Gamma s * psiZ s := by
  rw [completedPsiL_eq_mellin, ← (hasSum_mellin_psiFE hs).tsum_eq, psiZ, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  have h2 : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hq : (((‖(ℓ : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) ^ s =
      (((‖(ℓ : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ s / (2 : ℂ) ^ s := by
    rw [ofReal_div, div_cpow_ofReal_nonneg (by positivity) (by norm_num)]
    norm_num
  rw [hq]
  by_cases h0 : (((‖(ℓ : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ s = 0
  · rw [h0, zero_div, div_zero, div_zero, mul_zero]
  · field_simp

end TauTrack.HeckeCharacters
