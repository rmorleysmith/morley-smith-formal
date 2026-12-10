module

public import TauTrack.Siegel.JacobiSL2
public import TauTrack.Siegel.JacobiBound
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The Jacobi cusp form `φ_{10,1} = η¹⁸ ϑ₁²`

* `thetaOne τ z = ∑_n e^{πi(n+½)²τ + 2πi(n+½)(z+½)}`. Up to the factor `i` this is the odd Jacobi
  theta function `ϑ₁ = ∑_n (−1)^n q^{(n+½)²/2} ζ^{n+½}` of Eichler–Zagier. It is
  `e^{πiτ/4 + πi(z+½)} θ(z + ½ + τ/2, τ)` with Mathlib's `jacobiTheta₂` (`thetaOne_eq`).
  - `thetaOne_add_one`: `ϑ(τ + 1, z) = e^{πi/4} ϑ(τ, z)`, because `n² + n` is even.
  - `thetaOne_S`: `ϑ(−1/τ, z/τ) = −i (−iτ)^{1/2} e^{πiz²/τ} ϑ(τ, z)`, from Mathlib's
    `jacobiTheta₂_functional_equation` at `z + τ/2 − ½`.
  - `thetaOne_sq_elliptic`: `ϑ(τ, z + lτ + n)² = e^{−2πi(l²τ + 2lz)} ϑ(τ, z)²`.
* `η(τ + 1)¹⁸ = −i η(τ)¹⁸` and `η(−1/τ)¹⁸ = −i τ⁹ η(τ)¹⁸`, from Mathlib's `eta` and
  `eta_comp_eq_csqrt_I_inv`.
* **`phiTen τ z = −η(τ)¹⁸ ϑ(τ, z)²`** satisfies the laws at `S` and `T` of weight 10 and index 1; the
  phases cancel, `(−i)·i = 1` and `(−i)·(−1)·(−i) = 1`. `modular_of_S_T` gives the law at all of
  `SL(2, ℤ)`.

Credits: Jacobi (theta functions, 1829); Dedekind (η, 1877); Eichler–Zagier, *The Theory of Jacobi
Forms* (1985), Theorem 3.6, for `φ_{10,1} = η¹⁸ϑ₁²`.
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace TauTrack.Siegel

/-! ## The odd theta function -/

/-- The term `e^{πi(n+½)²τ + 2πi(n+½)(z+½)}`. -/
noncomputable def thetaOneTerm (n : ℤ) (τ z : ℂ) : ℂ :=
  cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))

/-- `ϑ(τ, z) = ∑_n e^{πi(n+½)²τ + 2πi(n+½)(z+½)}`. -/
noncomputable def thetaOne (τ z : ℂ) : ℂ := ∑' n : ℤ, thetaOneTerm n τ z

theorem thetaOneTerm_eq (n : ℤ) (τ z : ℂ) :
    thetaOneTerm n τ z = cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) *
      jacobiTheta₂_term n (z + 1 / 2 + τ / 2) τ := by
  rw [thetaOneTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

theorem thetaOne_eq (τ z : ℂ) :
    thetaOne τ z = cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) *
      jacobiTheta₂ (z + 1 / 2 + τ / 2) τ := by
  rw [thetaOne, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr fun n ↦ thetaOneTerm_eq n τ z

theorem hasSum_thetaOneTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun n : ℤ ↦ thetaOneTerm n τ z) (thetaOne τ z) := by
  rw [thetaOne_eq]
  have h := (hasSum_jacobiTheta₂_term (z + 1 / 2 + τ / 2) hτ).mul_left
    (cexp (π * I * τ / 4 + π * I * (z + 1 / 2)))
  simpa only [← thetaOneTerm_eq] using h

theorem summable_norm_thetaOneTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦ ‖thetaOneTerm n τ z‖ :=
  summable_norm_iff.mpr (hasSum_thetaOneTerm hτ z).summable

/-- `n² + n` is even, so `e^{πi(n² + n)} = 1`. -/
theorem cexp_pi_I_mul_sq_add (n : ℤ) : cexp (π * I * ((n : ℂ) ^ 2 + n)) = 1 := by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self n
  have e : (n : ℂ) ^ 2 + n = ((t : ℤ) : ℂ) * 2 := by
    have : ((n * (n + 1) : ℤ) : ℂ) = ((t + t : ℤ) : ℂ) := by rw [ht]
    push_cast at this
    linear_combination this
  rw [e, show π * I * ((t : ℂ) * 2) = t * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]

/-- **`ϑ(τ + 1, z) = e^{πi/4} ϑ(τ, z)`.** -/
theorem thetaOne_add_one (τ z : ℂ) : thetaOne (τ + 1) z = cexp (π * I / 4) * thetaOne τ z := by
  rw [thetaOne, thetaOne, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaOneTerm, thetaOneTerm, ← Complex.exp_add]
  have e : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2) =
      π * I * ((n : ℂ) ^ 2 + n) + (π * I / 4 + (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))) := by ring
  rw [e, Complex.exp_add, cexp_pi_I_mul_sq_add, one_mul]

/-- **The elliptic law of `ϑ²`.** -/
theorem thetaOne_sq_elliptic (l n : ℤ) (τ z : ℂ) :
    thetaOne τ (z + l * τ + n) ^ 2 =
      cexp (-(2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thetaOne τ z ^ 2 := by
  have h : thetaOne τ (z + l * τ + n) =
      (cexp (π * I * ((n : ℂ) - l)) * cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z)))) *
        thetaOne τ z := by
    rw [thetaOne, thetaOne]
    conv_rhs => rw [← tsum_mul_left, ← (Equiv.addRight l).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight, thetaOneTerm, Int.cast_add]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have e : π * I * ((k : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((k : ℂ) + 1 / 2) * (z + l * τ + n + 1 / 2)
        = ((k * n : ℤ) : ℂ) * (2 * π * I) + (π * I * ((n : ℂ) - l) +
          -(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z)) + (π * I * ((k : ℂ) + l + 1 / 2) ^ 2 * τ +
          2 * π * I * ((k : ℂ) + l + 1 / 2) * (z + 1 / 2))) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [h, mul_pow, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  have e2 : ((2 : ℕ) : ℂ) * (π * I * ((n : ℂ) - l)) = ((n - l : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [e2, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  congr 2
  push_cast
  ring

/-- **`ϑ(−1/τ, z/τ) = −i (−iτ)^{1/2} e^{πiz²/τ} ϑ(τ, z)`.** -/
theorem thetaOne_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaOne (-1 / τ) (z / τ) =
      -I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * thetaOne τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set u := z + τ / 2 - 1 / 2
  have hfe := jacobiTheta₂_functional_equation u τ
  have hu1 : jacobiTheta₂ u τ = jacobiTheta₂ (z + 1 / 2 + τ / 2) τ := by
    rw [← jacobiTheta₂_add_left u τ]
    congr 1
    simp only [u]; ring
  have hu2 : u / τ = z / τ + 1 / 2 + -1 / τ / 2 := by
    simp only [u]; field_simp; ring
  rw [hu1, hu2] at hfe
  have hc : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hτ0 (by simpa using h.1)
  have hJ : jacobiTheta₂ (z / τ + 1 / 2 + -1 / τ / 2) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) * jacobiTheta₂ (z + 1 / 2 + τ / 2) τ := by
    have he : cexp (π * I * u ^ 2 / τ) * cexp (-π * I * u ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add, show π * I * u ^ 2 / τ + -π * I * u ^ 2 / τ = 0 by ring,
        Complex.exp_zero]
    calc jacobiTheta₂ (z / τ + 1 / 2 + -1 / τ / 2) (-1 / τ)
        = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
          (cexp (π * I * u ^ 2 / τ) * cexp (-π * I * u ^ 2 / τ)) *
            jacobiTheta₂ (z / τ + 1 / 2 + -1 / τ / 2) (-1 / τ) := by
          rw [mul_one_div_cancel hc, he]; ring
      _ = (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) * (1 / (-I * τ) ^ (1 / 2 : ℂ) *
          cexp (-π * I * u ^ 2 / τ) * jacobiTheta₂ (z / τ + 1 / 2 + -1 / τ / 2) (-1 / τ)) := by
          ring
      _ = _ := by rw [← hfe]
  rw [thetaOne_eq, thetaOne_eq, hJ]
  have hI : cexp (-(π * I / 2)) = -I := by
    rw [Complex.exp_neg, show π * I / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  have hexp : cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2)) * cexp (π * I * u ^ 2 / τ) =
      cexp (-(π * I / 2)) * cexp (π * I * z ^ 2 / τ) *
        cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [u]
    field_simp
    ring
  rw [hI] at hexp
  calc cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2)) *
        ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) * jacobiTheta₂ (z + 1 / 2 + τ / 2) τ)
      = (-I * τ) ^ (1 / 2 : ℂ) * (cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2)) *
          cexp (π * I * u ^ 2 / τ)) * jacobiTheta₂ (z + 1 / 2 + τ / 2) τ := by ring
    _ = _ := by rw [hexp]; ring

/-! ## `η¹⁸` -/

theorem eta_add_one (τ : ℂ) : η (τ + 1) = cexp (2 * π * I / 24) * η τ := by
  unfold ModularForm.eta
  have hq : Function.Periodic.qParam 24 (τ + 1) =
      cexp (2 * π * I / 24) * Function.Periodic.qParam 24 τ := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hp : ∀ n, eta_q n (τ + 1) = eta_q n τ := by
    intro n
    rw [eta_q_eq_cexp, eta_q_eq_cexp]
    have : 2 * π * I * ((n : ℂ) + 1) * (τ + 1) =
        2 * π * I * ((n : ℂ) + 1) * τ + ((n + 1 : ℕ) : ℤ) * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hq]
  simp only [hp]
  ring

theorem eta_pow_add_one (τ : ℂ) : η (τ + 1) ^ 18 = -I * η τ ^ 18 := by
  rw [eta_add_one, mul_pow, ← Complex.exp_natCast_mul]
  have : ((18 : ℕ) : ℂ) * (2 * π * I / 24) = π / 2 * I + π * I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
  ring

theorem csqrt_sq' {w : ℂ} (hw : w ≠ 0) : Complex.sqrt w ^ 2 = w := by
  rw [sqrt_eq_exp hw, ← Complex.exp_natCast_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.log w / 2) = Complex.log w by push_cast; ring,
    Complex.exp_log hw]

theorem eta_pow_S {τ : ℂ} (hτ : 0 < τ.im) : η (-1 / τ) ^ 18 = -I * τ ^ 9 * η τ ^ 18 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h := eta_comp_eq_csqrt_I_inv (show τ ∈ UpperHalfPlane.upperHalfPlaneSet from hτ)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  rw [h, mul_pow, mul_pow, inv_pow]
  have h1 : Complex.sqrt I ^ 18 = I := by
    rw [show 18 = 2 * 9 by rfl, pow_mul, csqrt_sq' I_ne_zero]
    rw [show 9 = 4 * 2 + 1 by rfl, pow_succ, pow_mul, I_pow_four, one_pow, one_mul]
  have h2 : Complex.sqrt τ ^ 18 = τ ^ 9 := by
    rw [show 18 = 2 * 9 by rfl, pow_mul, csqrt_sq' hτ0]
  rw [h1, h2, Complex.inv_I]
  ring

/-! ## `φ_{10,1}` and its transformation laws -/

/-- **`φ_{10,1}(τ, z) = −η(τ)¹⁸ ϑ(τ, z)²`** `= η¹⁸ϑ₁²` in Eichler–Zagier's normalisation. -/
noncomputable def phiTen (τ z : ℂ) : ℂ := -(η τ ^ 18 * thetaOne τ z ^ 2)

theorem phiTen_T (τ z : ℂ) : phiTen (τ + 1) z = phiTen τ z := by
  unfold phiTen
  rw [eta_pow_add_one, thetaOne_add_one, mul_pow, ← Complex.exp_natCast_mul]
  have : ((2 : ℕ) : ℂ) * (π * I / 4) = π / 2 * I := by push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]
  ring_nf
  rw [I_sq]
  ring

theorem phiTen_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    phiTen (-1 / τ) (z / τ) =
      τ ^ (10 : ℤ) * cexp (2 * π * I * ((1 : ℤ) : ℂ) * (z ^ 2 / τ)) * phiTen τ z := by
  unfold phiTen
  rw [eta_pow_S hτ, thetaOne_S hτ z]
  have hsq : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have he : cexp (π * I * z ^ 2 / τ) ^ 2 = cexp (2 * π * I * ((1 : ℤ) : ℂ) * (z ^ 2 / τ)) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have : (-I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * thetaOne τ z) ^ 2 =
      (-I) ^ 2 * ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 * cexp (π * I * z ^ 2 / τ) ^ 2 * thetaOne τ z ^ 2 := by
    ring
  rw [this, hsq, he]
  rw [show (τ ^ (10 : ℤ)) = τ ^ 10 by norm_cast]
  linear_combination (1 - I ^ 2) * (τ ^ 10 * η τ ^ 18 * cexp (2 * π * I * ((1 : ℤ) : ℂ) * (z ^ 2 / τ)) *
    thetaOne τ z ^ 2) * I_sq

theorem phiTen_elliptic (l n : ℤ) (τ z : ℂ) :
    phiTen τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((1 : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * phiTen τ z := by
  unfold phiTen
  rw [thetaOne_sq_elliptic]
  push_cast
  ring_nf

theorem phiTen_modular : ∀ p q r s : ℤ, p * s - q * r = 1 → ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    phiTen ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ (10 : ℤ) * cexp (2 * π * I * ((1 : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) *
        phiTen τ z :=
  modular_of_S_T (k := 10) (m := 1) (fun _ hτ z ↦ phiTen_S hτ z) (fun τ _ z ↦ phiTen_T τ z)

end TauTrack.Siegel
