module

public import TauTrack.EtaQuotients.Level11Function
public import TauTrack.ElevenFive.Congruence
public import TauCeti.NumberTheory.ModularForms.EisensteinIdeal.CuspidalIndex
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Tactic

/-!
# The logarithmic derivative of `η(z)/η(Nz)` is the Eisenstein series `E₂(z) − N·E₂(Nz)`

For every `N ≥ 1` and every `z` in the upper half-plane,

**`logDeriv (w ↦ η(w)/η(Nw)) (z) = (πi/12)·(E₂(z) − N·E₂(Nz))`**   (`logDeriv_eta_div_eta_mul`),

with the right side TauCeti's `correctedE2 N`, a modular form of weight 2 on `Γ₀(N)`. For the power `r`,
`logDeriv ((η(w)/η(Nw))^r) = 2πi·(r/24)·correctedE2 N` (`logDeriv_eta_div_eta_mul_pow`). With `θ = q·d/dq =
(2πi)⁻¹·d/dz`, this reads `θ log (η/η_N)^r = (r/24)·(E₂(z) − N·E₂(Nz))`.

## Objects and morphisms

* Objects: the function `u_N = (η(z)/η(Nz))^r` on the upper half-plane; the weight-2 form `correctedE2 N` on
  `Γ₀(N)`; the differential `ω_N = correctedE2 N·dz` on the modular curve.
* The morphism: `dlog`, from functions without zeros to differentials. `dlog u_N = 2πi·(r/24)·ω_N`. It takes the
  divisor of `u_N` to the residues of the differential: the order of `u_N` at the cusp `∞` is the constant term of
  `θ log u_N`.

## The constant term is the order at the cusp

The constant term of `correctedE2 N` is `1 − N` (TauCeti's `qExpansion_coeff_correctedE2`). With the exponent
`r_N = 24/gcd(N − 1, 12)` (`etaRootExponent`: twice the denominator of `(N − 1)/12`), the constant term of
`θ log u_N = (r_N/24)·correctedE2 N` is `−n_N` (`etaRootExponent_div_mul_coeff_zero`), where `n_N` is TauCeti's
`cuspidalIndex N`, the numerator of `(N − 1)/12`: `5, 11, 3, 97, 423` at `N = 11, 23, 37, 389, 5077`, with
`r_N = 12, 12, 2, 6, 2`. For `n ≥ 1` the coefficient of `qⁿ` is `−r·σ*_N(n)`, `σ*_N(n) = σ(n) − N·σ(n/N)`
(`div_mul_coeff_correctedE2`). So

`θ log (η(z)/η(Nz))^{r_N} = −n_N − r_N·Σ_{n ≥ 1} σ*_N(n)·qⁿ`.

## Level 11

`u = (η(z)/η(11z))¹²` is S48's `etaQuot11` (`etaQuot11_eq`), the function on `X₀(11)` with divisor
`5(0) − 5(∞)`. `logDeriv u = πi·correctedE2 11` (`logDeriv_etaQuot11`), so `θ log u = E/2` with
`E = −10 − 24·Σ σ*(n)qⁿ`: the constant term `−5` is the order of `u` at `∞`, found in S48 from the product
(`tendsto_etaQuot11_mul_qParam`), and the higher coefficients are `−12·σ*(n)`; the newform satisfies `a(n) ≡ σ*(n)`
modulo the same 5 (S35's `newform11_modEq_sigmaStar`). `eta_arrow_eleven` puts the four statements side by side.

S51 stage 1 (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm Complex TauCeti TauCeti.EisensteinSeries TauTrack.ElevenFive
open scoped MatrixGroups Real ArithmeticFunction.sigma

namespace TauTrack

/-! ### Every level -/

/-- **`logDeriv (η(w)/η(Nw)) = (πi/12)·(E₂(z) − N·E₂(Nz))`**, for every `N ≥ 1`. -/
theorem logDeriv_eta_div_eta_mul (N : ℕ) [NeZero N] (z : ℍ) :
    logDeriv (fun w : ℂ => η w / η ((N : ℂ) * w)) z = (π * I / 12) * correctedE2 N z := by
  have hw : ((scaleGL N • z : ℍ) : ℂ) = N * z := coe_scaleGL_smul z
  have hηd : DifferentiableAt ℂ η ((N : ℂ) * z) := by
    rw [← hw]; exact differentiableAt_eta_of_mem_upperHalfPlaneSet (scaleGL N • z).coe_im_pos
  have hmul : DifferentiableAt ℂ (fun x : ℂ => (N : ℂ) * x) z := differentiableAt_id.const_mul _
  have hderiv : deriv (fun x : ℂ => (N : ℂ) * x) z = N := by simp
  have hlog : logDeriv (fun x : ℂ => η ((N : ℂ) * x)) z = N * logDeriv η (scaleGL N • z : ℍ) := by
    have h := logDeriv_comp (f := η) (g := fun x : ℂ => (N : ℂ) * x) (x := (z : ℂ)) hηd hmul
    rw [hderiv] at h
    rw [hw, mul_comm]
    exact h
  have hne : η ((N : ℂ) * z) ≠ 0 := by
    rw [← hw]; exact eta_ne_zero (scaleGL N • z).coe_im_pos
  have hdiv := logDeriv_fun_div (f := η) (g := fun x : ℂ => η ((N : ℂ) * x)) (z : ℂ)
    (eta_ne_zero z.coe_im_pos) hne (differentiableAt_eta_of_mem_upperHalfPlaneSet z.coe_im_pos)
    (hηd.comp (z : ℂ) hmul)
  rw [hdiv, hlog, logDeriv_eta_eq_E2, logDeriv_eta_eq_E2, correctedE2_apply]
  ring

/-- `w ↦ η(w)/η(Nw)` is differentiable at every point of the upper half-plane. -/
theorem differentiableAt_eta_div_eta_mul (N : ℕ) [NeZero N] (z : ℍ) :
    DifferentiableAt ℂ (fun w : ℂ => η w / η ((N : ℂ) * w)) z := by
  have hw : ((scaleGL N • z : ℍ) : ℂ) = N * z := coe_scaleGL_smul z
  have hηd : DifferentiableAt ℂ η ((N : ℂ) * z) := by
    rw [← hw]; exact differentiableAt_eta_of_mem_upperHalfPlaneSet (scaleGL N • z).coe_im_pos
  have hmul : DifferentiableAt ℂ (fun x : ℂ => (N : ℂ) * x) z := differentiableAt_id.const_mul _
  have hne : η ((N : ℂ) * z) ≠ 0 := by
    rw [← hw]; exact eta_ne_zero (scaleGL N • z).coe_im_pos
  exact (differentiableAt_eta_of_mem_upperHalfPlaneSet z.coe_im_pos).div (hηd.comp (z : ℂ) hmul) hne

/-- **`logDeriv ((η(w)/η(Nw))^r) = 2πi·(r/24)·(E₂(z) − N·E₂(Nz))`**: in the variable `q`,
`θ log u = (r/24)·correctedE2 N`. -/
theorem logDeriv_eta_div_eta_mul_pow (N : ℕ) [NeZero N] (r : ℕ) (z : ℍ) :
    logDeriv (fun w : ℂ => (η w / η ((N : ℂ) * w)) ^ r) z =
      2 * π * I * ((r : ℂ) / 24 * correctedE2 N z) := by
  rw [logDeriv_fun_pow (differentiableAt_eta_div_eta_mul N z) r, logDeriv_eta_div_eta_mul]
  ring

/-! ### The exponent and the order at the cusp -/

/-- `r_N = 24/gcd(N − 1, 12)`: the least even power of `η(z)/η(Nz)` whose order at `∞`,
`r·(N − 1)/24`, is an integer. -/
def etaRootExponent (N : ℕ) : ℕ := 24 / (N - 1).gcd 12

/-- `r_N = 2·(12/gcd(N − 1, 12))`. -/
theorem etaRootExponent_eq_two_mul (N : ℕ) : etaRootExponent N = 2 * (12 / (N - 1).gcd 12) := by
  have h : 2 * 12 / (N - 1).gcd 12 = 2 * (12 / (N - 1).gcd 12) :=
    Nat.mul_div_assoc 2 (Nat.gcd_dvd_right _ _)
  simpa [etaRootExponent] using h

/-- `r_N` is twice the denominator of `(N − 1)/12`; TauCeti's `cuspidalIndex N` is the numerator. -/
theorem etaRootExponent_eq_two_mul_den {N : ℕ} (hN : N ≠ 0) :
    etaRootExponent N = 2 * (((N : ℚ) - 1) / 12).den := by
  rw [den_natCast_sub_one_div_twelve hN, etaRootExponent_eq_two_mul]

/-- `r_N` is even: `(η(z)/η(Nz))^{r_N}` is a power of `η(z)²/η(Nz)²`. -/
theorem even_etaRootExponent (N : ℕ) : Even (etaRootExponent N) :=
  ⟨12 / (N - 1).gcd 12, by rw [etaRootExponent_eq_two_mul]; ring⟩

/-- `r_N·(N − 1) = 24·n_N`, with `n_N` TauCeti's `cuspidalIndex N = (N − 1)/gcd(N − 1, 12)`: for a prime `N`,
the order of the class of `(0) − (∞)` in the Jacobian of `X₀(N)` (Ogg; Mazur). -/
theorem etaRootExponent_mul (N : ℕ) : etaRootExponent N * (N - 1) = 24 * cuspidalIndex N := by
  rw [cuspidalIndex_def, etaRootExponent]
  have h24 : (N - 1).gcd 12 ∣ 24 := (Nat.gcd_dvd_right (N - 1) 12).trans (by norm_num)
  have hN : (N - 1).gcd 12 ∣ N - 1 := Nat.gcd_dvd_left (N - 1) 12
  have hg : 0 < (N - 1).gcd 12 := Nat.gcd_pos_of_pos_right _ (by norm_num)
  generalize (N - 1).gcd 12 = g at h24 hN hg
  generalize N - 1 = m at hN
  obtain ⟨a, ha⟩ := h24
  obtain ⟨b, rfl⟩ := hN
  rw [Nat.mul_div_cancel_left b hg, ha, Nat.mul_div_cancel_left a hg]
  ring

theorem etaRootExponent_values :
    etaRootExponent 11 = 12 ∧ etaRootExponent 23 = 12 ∧ etaRootExponent 37 = 2 ∧
      etaRootExponent 389 = 6 ∧ etaRootExponent 5077 = 2 := by decide

theorem cuspidalIndex_values :
    cuspidalIndex 11 = 5 ∧ cuspidalIndex 23 = 11 ∧ cuspidalIndex 37 = 3 ∧
      cuspidalIndex 389 = 97 ∧ cuspidalIndex 5077 = 423 := by
  simp only [cuspidalIndex_def]
  decide

/-- **The constant term of `θ log (η(z)/η(Nz))^{r_N}` is `−n_N`**: the order at the cusp `∞`. -/
theorem etaRootExponent_div_mul_coeff_zero (N : ℕ) [NeZero N] :
    (etaRootExponent N : ℂ) / 24 * (qExpansion 1 (correctedE2 N)).coeff 0 = -(cuspidalIndex N : ℂ) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h : (etaRootExponent N : ℂ) * ((N : ℂ) - 1) = 24 * (cuspidalIndex N : ℂ) := by
    have := congrArg (Nat.cast (R := ℂ)) (etaRootExponent_mul N)
    push_cast [Nat.cast_sub hN] at this
    exact this
  rw [qExpansion_coeff_correctedE2, ite_eq_left rfl]
  linear_combination (-(1 : ℂ) / 24) * h

/-- For `n ≥ 1`, the coefficient of `qⁿ` in `θ log (η(z)/η(Nz))^r = (r/24)·correctedE2 N` is `−r·σ*_N(n)`,
with `σ*_N(n) = σ(n) − N·σ(n/N)` (the second term only when `N ∣ n`). -/
theorem div_mul_coeff_correctedE2 (N : ℕ) [NeZero N] (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (r : ℂ) / 24 * (qExpansion 1 (correctedE2 N)).coeff n =
      -(r : ℂ) * ((σ 1 n : ℂ) - if N ∣ n then (N : ℂ) * (σ 1 (n / N) : ℂ) else 0) := by
  rw [qExpansion_coeff_correctedE2, ite_eq_right hn]
  ring

/-! ### Level 11 -/

/-- S48's `u` is `(η(z)/η(11z))¹²`. -/
theorem etaQuot11_eq (z : ℍ) : etaQuot11 z = (η z / η (11 * z)) ^ 12 := by
  have hw : ((scaleGL 11 • z : ℍ) : ℂ) = 11 * z := by simp
  rw [etaQuot11, etaSq, etaSq, hw, ← div_pow, ← pow_mul]

/-- **`logDeriv u = πi·(E₂(z) − 11·E₂(11z))`** for `u = (η(z)/η(11z))¹²`. -/
theorem logDeriv_etaQuot11 (z : ℍ) :
    logDeriv (fun w : ℂ => (η w / η (11 * w)) ^ 12) z = π * I * correctedE2 11 z := by
  have h := logDeriv_eta_div_eta_mul_pow 11 12 z
  simp only [Nat.cast_ofNat] at h
  rw [h]
  ring

/-- **The arrow from the divisor to the congruence, at level 11.** For `u = (η(z)/η(11z))¹²`, with divisor
`5(0) − 5(∞)` on `X₀(11)`:

* `θ log u = E/2`, where `E = E₂(z) − 11·E₂(11z)`;
* the constant term of `E/2` is `−5`, the order of `u` at `∞`;
* the coefficient of `qⁿ` in `E/2` is `−12·σ*(n)`;
* the newform of level 11 has `a(n) ≡ σ*(n) (mod 5)` (S35).

The first statement is this file's; the second and third are TauCeti's expansion of `correctedE2`; the fourth is
`newform11_modEq_sigmaStar`. -/
theorem eta_arrow_eleven :
    (∀ z : ℍ, logDeriv (fun w : ℂ => (η w / η (11 * w)) ^ 12) z =
      2 * π * I * (correctedE2 11 z / 2)) ∧
    (qExpansion 1 (correctedE2 11)).coeff 0 / 2 = -5 ∧
    (∀ n : ℕ, n ≠ 0 → (qExpansion 1 (correctedE2 11)).coeff n / 2 = -12 * (sigmaStar n : ℂ)) ∧
    ∀ n : ℕ, n ≠ 0 → newform11 n ≡ sigmaStar n [ZMOD 5] := by
  refine ⟨fun z => ?_, ?_, fun n hn => ?_, fun n hn => newform11_modEq_sigmaStar hn⟩
  · rw [logDeriv_etaQuot11]; ring
  · rw [coeff_zero_correctedE2]; norm_num
  · rw [coeff_correctedE2 hn]; ring

end TauTrack
