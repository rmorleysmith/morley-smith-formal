module

public import TauTrack.ElevenFunctionalEquation.Fricke
public import TauTrack.LevelEleven.QExpansion
import Mathlib.Tactic

/-!
# The function `(η(z)/η(11z))¹²` on `X₀(11)`: divisor `5(0) − 5(∞)`

`u(z) = (η(z)/η(11z))¹²` (`etaQuot11`). The four facts that make up "`u` is a function on `X₀(11)` with divisor
`5(0) − 5(∞)`":

* `etaQuot11_smul`: **`u(γz) = u(z)` for `γ ∈ Γ₀(11)`**: a function on the modular curve. (From the multiplier of
  `η²`, `etaSq_smul`, and `etaSqExp_conjScale`: the two multipliers are inverse, and their ratio is a 6th root of 1.)
* `etaQuot11_ne_zero`: `u` has no zero and no pole on the upper half-plane.
* `etaQuot11_mul_qParam`, `tendsto_etaQuot11_mul_qParam`: **`u(z)·q⁵ = ∏ ((1 − qⁿ)/(1 − q¹¹ⁿ))¹² → 1`** as `Im z → ∞`:
  a pole of order 5 at the cusp `∞`, with leading coefficient 1.
* `etaQuot11_S_smul`: **`u(−1/w)·u(w/11) = 11⁶`**; with `w = 11z`: `u(−1/(11z)) = 11⁶/u(z)`. The involution
  `z ↦ −1/(11z)` exchanges the cusps `∞` and `0`, so the pole of order 5 at `∞` is a zero of order 5 at `0`.

So `5·((0) − (∞))` is the divisor of a function: the class of `(0) − (∞)` in the Jacobian of `X₀(11)` is killed by 5.
`Manin/Level11Order.lean` proves through periods that its order is exactly 5.

S48 stage 7(b) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm Complex Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup TauCeti Filter
  Function
open scoped MatrixGroups Real Topology

namespace TauTrack

/-- `u(z) = (η(z)/η(11z))¹²`, written with `η²`. -/
noncomputable def etaQuot11 (z : ℍ) : ℂ := (etaSq z / etaSq (scaleGL 11 • z)) ^ 6

theorem etaSq_ne_zero (z : ℍ) : etaSq z ≠ 0 :=
  pow_ne_zero 2 (eta_ne_zero z.coe_im_pos)

/-- `u` has no zero on the upper half-plane (and no pole: it is a quotient of nowhere-zero functions). -/
theorem etaQuot11_ne_zero (z : ℍ) : etaQuot11 z ≠ 0 :=
  pow_ne_zero 6 (div_ne_zero (etaSq_ne_zero z) (etaSq_ne_zero _))

/-- **`u` is invariant under `Γ₀(11)`.** -/
theorem etaQuot11_smul (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 11) (z : ℍ) :
    etaQuot11 (γ • z) = etaQuot11 z := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ 1 0 = (11 : ℕ) * c := by
    obtain ⟨c, hc⟩ := mem_Gamma0_iff_dvd.mp hγ
    exact ⟨c, by simpa using hc⟩
  have hconj : (scaleGL 11 • (γ • z) : ℍ) = conjScale 11 γ c hc • (scaleGL 11 • z : ℍ) := by
    rw [sl_moeb, sl_moeb, ← mul_smul, ← mul_smul]
    congr 1
    have := mapGL_conjScale (d := 11) γ c hc
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this
  have hden : denom (conjScale 11 γ c hc) ((scaleGL 11 • z : ℍ) : ℂ) = denom γ z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_scaleGL_smul]
    have : ((γ 1 0 : ℤ) : ℂ) = 11 * (c : ℂ) := by rw [hc]; push_cast; ring
    simp [this]
    ring
  have hχ : (ZMod.stdAddChar (etaSqExp γ) : ℂ) * ZMod.stdAddChar (etaSqExp (conjScale 11 γ c hc))
      = 1 := by
    rw [← AddChar.map_add_eq_mul, etaSqExp_conjScale, AddChar.map_zero_eq_one]
  have h12 : (ZMod.stdAddChar (etaSqExp γ) : ℂ) ^ 12 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have h0 : (12 : ℕ) • etaSqExp γ = 0 := by
      rw [nsmul_eq_mul]
      have : ((12 : ℕ) : ZMod 12) = 0 := by decide
      rw [this, zero_mul]
    rw [h0, AddChar.map_zero_eq_one]
  have hd : denom γ z ≠ 0 := denom_ne_zero _ z
  have hs := etaSq_ne_zero z
  have ht := etaSq_ne_zero (scaleGL 11 • z)
  have hA : (ZMod.stdAddChar (etaSqExp γ) : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hχ
    exact zero_ne_one hχ
  have hB : (ZMod.stdAddChar (etaSqExp (conjScale 11 γ c hc)) : ℂ) =
      (ZMod.stdAddChar (etaSqExp γ) : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right hχ
  rw [etaQuot11, etaQuot11, hconj, etaSq_smul, etaSq_smul, hden, hB]
  have key : (ZMod.stdAddChar (etaSqExp γ) : ℂ) * etaSq z * denom γ z /
      ((ZMod.stdAddChar (etaSqExp γ) : ℂ)⁻¹ * etaSq (scaleGL 11 • z) * denom γ z) =
      (ZMod.stdAddChar (etaSqExp γ) : ℂ) ^ 2 * (etaSq z / etaSq (scaleGL 11 • z)) := by
    field_simp
  rw [key, mul_pow, ← pow_mul, h12, one_mul]

/-- **`u(z)·q⁵ = ∏ ((1 − qⁿ)/(1 − q¹¹ⁿ))¹²`**: the `q`-expansion of `u` starts with `q⁻⁵`. -/
theorem etaQuot11_mul_qParam (z : ℍ) :
    etaQuot11 z * Periodic.qParam 1 z ^ 5 =
      ((∏' n : ℕ, (1 - Periodic.qParam 1 z ^ (n + 1))) /
        (∏' n : ℕ, (1 - (Periodic.qParam 1 z ^ 11) ^ (n + 1)))) ^ 12 := by
  have h1 : Periodic.qParam 24 (z : ℂ) ^ 12 * Periodic.qParam 1 z ^ 5 =
      Periodic.qParam 24 (11 * (z : ℂ)) ^ 12 := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : ∀ n : ℕ, eta_q n (z : ℂ) = Periodic.qParam 1 z ^ (n + 1) := fun n ↦ rfl
  have h3 : ∀ n : ℕ, eta_q n (11 * (z : ℂ)) = (Periodic.qParam 1 z ^ 11) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ha : Periodic.qParam 24 (z : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
  have hq : Periodic.qParam 1 (z : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
  have hη11 : ModularForm.eta (11 * (z : ℂ)) ≠ 0 := by
    have h := eta_ne_zero (scaleGL 11 • z).coe_im_pos
    rwa [coe_scaleGL_smul] at h
  have hP' : (∏' n : ℕ, (1 - eta_q n (11 * (z : ℂ)))) ≠ 0 := by
    intro h
    apply hη11
    rw [ModularForm.eta, h, mul_zero]
  have e : etaQuot11 z = (Periodic.qParam 24 (z : ℂ) * ∏' n : ℕ, (1 - eta_q n (z : ℂ))) ^ 12 /
      (Periodic.qParam 24 (11 * (z : ℂ)) * ∏' n : ℕ, (1 - eta_q n (11 * (z : ℂ)))) ^ 12 := by
    simp only [etaQuot11, etaSq, ModularForm.eta, coe_scaleGL_smul]
    push_cast
    ring
  rw [e, mul_pow, mul_pow, ← h1, div_pow]
  simp only [h3] at hP' ⊢
  field_simp

/-- **`u(z)·q⁵ → 1` as `Im z → ∞`**: a pole of order 5 at the cusp `∞`, with leading coefficient 1. -/
theorem tendsto_etaQuot11_mul_qParam :
    Tendsto (fun z : ℍ ↦ etaQuot11 z * Periodic.qParam 1 z ^ 5) atImInfty (𝓝 1) := by
  have hq : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
  have hq11 : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 (z : ℂ) ^ 11) atImInfty (𝓝 0) := by
    simpa using hq.pow 11
  have h := ((tendsto_tprod_one_sub_pow.comp hq).div (tendsto_tprod_one_sub_pow.comp hq11)
    one_ne_zero).pow 12
  simp only [div_one, one_pow] at h
  refine h.congr fun z ↦ ?_
  rw [etaQuot11_mul_qParam]
  rfl

/-- **The Fricke relation for `u`**: `u(−1/w)·u(w/11) = 11⁶`. With `w = 11z`: `u(−1/(11z)) = 11⁶/u(z)`. -/
theorem etaQuot11_S_smul (w : ℍ) : etaQuot11 (S • w) * etaQuot11 (div11 w) = 11 ^ 6 := by
  have hw : (w : ℂ) ≠ 0 := ne_zero w
  have h1 := etaSq_ne_zero w
  have h2 := etaSq_ne_zero (div11 w)
  rw [etaQuot11, etaQuot11, scaleGL_smul_S_smul, scaleGL_smul_div11, etaSq_S_smul, etaSq_S_smul,
    coe_div11, ← mul_pow]
  have key : -I * (w : ℂ) * etaSq w / (-I * ((w : ℂ) / 11) * etaSq (div11 w)) *
      (etaSq (div11 w) / etaSq w) = 11 := by
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp
  rw [key]

end TauTrack
