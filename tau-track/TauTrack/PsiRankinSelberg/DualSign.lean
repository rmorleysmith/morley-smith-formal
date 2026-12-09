module

public import TauTrack.PsiRankinSelberg.DualUnfold

/-!
# The constants of the dual side: `W = −1`

S69 stage 5(c), Lean piece (f) (`docs/S69-RANKIN-SELBERG-P.md`).

Piece (e) (`integral_dual_unfolded`) wrote `(1 + x) ∫_{D₁₄₄} f₁ f̄₂ y² E'(144z, s)`, with
`x = 3^{1−2s}`, as `2 L(2s − 1, η)` times

  `−82944 · 12^{1−2s} (1 + 3x) Σ cₙ(g + h) b̄ₙ (…) − 13824 · 144^{1−s} Σ cₙ(g) b̄ₙ (…)`.

* **The supports.** `h` lives on `n ≡ 5 (12)` and `f₂` has no coefficient there
  (`coeff_eta26Series_five`), so `cₙ(g + h) b̄ₙ = cₙ(g) b̄ₙ = aₙ(f₁) b̄ₙ` for every `n`
  (`coeff_gh_mul_eta26`, `coeff_g_mul_eta26`).
* **The constants.** `12^{1−2s} = 12 · 144^{−s}` and `144^s · 144^{1−2s} = 144 · 144^{−s}`, and
  `82944 · 12 (1 + 3x) + 13824 · 144 = 144³ (1 + x)`. Since `|x| < 1` for `Re s > 1/2`, the factor
  `1 + x` cancels: **`∫ f₁ f̄₂ y² E'(144z, s) = −144^{3−s} · 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−s−1} Γ(s + 1)`**
  (`integral_dual_closed`, `Re s > 5/2`).
* **The dual `Λ`.** By Fubini (`shimuraΛ_eq_integral`) and `Λ_φ = 144^s π^{−s} Γ(s) E_φ`,
  `Λ_I(φ_η', s) = −144³ · 144^{−2s} Λ_I(φ_η, s)` for `Re s > 5/2`, hence for every `s` by the identity
  theorem (`shimuraΛ_symplFT_eta`).
* **The sign.** With `shimuraΛ_two_sub`, the completed Rankin–Selberg function
  `Λ_RS(s) = 144^{−s} Λ_I(φ_η, s) = 144^s π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`
  is entire and satisfies **`Λ_RS(2 − s) = −Λ_RS(s)`** (`rsΛ_two_sub`): the root number is `−1`.

This is the sign found cusp by cusp in `scripts/numerics/s69_dual_cusps.py` and by PARI's
`lfuncheckfeq` at stage 0; it is the `W` of stage 5. Turning `Σ aₙ b̄ₙ n^{−s−1}` into `L(ψ, s + 1)`
(the Euler factors at 2 and 3) is stage 5(d).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.PsiRankinSelberg.DualSign

open TauTrack TauTrack.PsiRankinSelberg TwistTheta TwistFE ShimuraLink ShimuraUnfold PairingWeight
  ShimuraInputs ShimuraContinuation DualWeight DualSeries F1Form F1Shifts
  Eta26Form DualDropH EisensteinDual DualUnfold

/-! ### The supports of the coefficients -/

/-- `cₙ(h) b̄ₙ = 0`: `h` lives on `n ≡ 5 (12)`, where `f₂` has no coefficient. -/
theorem coeff_f1H_mul_eta26 (n : ℕ) :
    (qExpansion 1 f1H).coeff n * conj ((qExpansion 1 eta26Form).coeff n) = 0 := by
  by_cases h : n % 12 = 5
  · rw [qExpansion_eta26Form_coeff, coeff_eta26Series_five h]
    simp
  · rw [coeff_f1H, coeff_cSer_one_eq_zero h]
    simp

theorem coeff_g_mul_eta26 (n : ℕ) :
    (qExpansion 1 f1G).coeff n * conj ((qExpansion 1 eta26Form).coeff n) =
      (qExpansion 1 f1Form).coeff n * conj ((qExpansion 1 eta26Form).coeff n) := by
  rw [f1Form_eq, cf_add, cf_smul]
  linear_combination (-((w24 ^ 3 + w24 ^ 9) / 2)) * coeff_f1H_mul_eta26 n

theorem coeff_gh_mul_eta26 (n : ℕ) :
    (qExpansion 1 (⇑f1G + ⇑f1H)).coeff n * conj ((qExpansion 1 eta26Form).coeff n) =
      (qExpansion 1 f1Form).coeff n * conj ((qExpansion 1 eta26Form).coeff n) := by
  rw [← FunLike.coe_add, cf_add, ← coeff_g_mul_eta26]
  linear_combination coeff_f1H_mul_eta26 n

/-- The Rankin–Selberg sum `Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)` of `f₁ ⊗ f₂`. -/
noncomputable def rsSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, (qExpansion 1 f1Form).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
    ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1))

theorem tsum_gh_eq_rsSum (s : ℂ) :
    ∑' n : ℕ, (qExpansion 1 (⇑f1G + ⇑f1H)).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
      ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1)) = rsSum s :=
  tsum_congr fun n ↦ by rw [coeff_gh_mul_eta26]

theorem tsum_g_eq_rsSum (s : ℂ) :
    ∑' n : ℕ, (qExpansion 1 f1G).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
      ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1)) = rsSum s :=
  tsum_congr fun n ↦ by rw [coeff_g_mul_eta26]

/-! ### The constants -/

theorem cpow_144_ne_zero (s : ℂ) : (144 : ℂ) ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (by norm_num))

theorem scl_twelve (s : ℂ) : scl 12 s = 12 * ((144 : ℂ) ^ s)⁻¹ := by
  rw [scl, div_eq_mul_inv]
  congr 3
  push_cast
  norm_num

theorem cpow_mul_scl_144 (s : ℂ) : (144 : ℂ) ^ s * scl 144 s = 144 * ((144 : ℂ) ^ s)⁻¹ := by
  have h : ((((144 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ s = (144 : ℂ) ^ s * (144 : ℂ) ^ s := by
    rw [sq, ofReal_mul, Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ ((144 : ℕ) : ℝ))]
    push_cast
    rfl
  have h0 := cpow_144_ne_zero s
  rw [scl, h]
  field_simp
  push_cast
  ring

/-- `1 + 3^{1−2s} ≠ 0` for `Re s > 1/2`: its second term has modulus `3^{1−2σ} < 1`. -/
theorem one_add_scl_three_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : 1 + scl 3 s ≠ 0 := by
  intro h
  have hx : scl 3 s = -1 := by linear_combination h
  have hn : ‖scl 3 s‖ = 3 / (9 : ℝ) ^ s.re := by
    rw [scl, norm_div, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    norm_num
  rw [hx, norm_neg, norm_one] at hn
  have h9 : (3 : ℝ) < (9 : ℝ) ^ s.re := by
    calc (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ < (9 : ℝ) ^ s.re := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
  have hpos : (0 : ℝ) < (9 : ℝ) ^ s.re := by positivity
  rw [eq_div_iff hpos.ne'] at hn
  linarith

/-- **The dual integral in closed form**: for `Re s > 5/2`,
`∫_{D₁₄₄} f₁ f̄₂ y² E'(144z, s) = −144³ · 144^{−s} · 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−s−1} Γ(s + 1)`. -/
theorem integral_dual_closed {s : ℂ} (hs : 5 / 2 < s.re) :
    ∫ z in domainN 144, dualIntegrand f1Form eta26Form dualPhi s z =
      -(144 : ℂ) ^ 3 * ((144 : ℂ) ^ s)⁻¹ *
        (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) * rsSum s) := by
  have h := integral_dual_unfolded hs
  rw [tsum_gh_eq_rsSum, tsum_g_eq_rsSum, scl_twelve, mul_assoc (-13824 : ℂ),
    cpow_mul_scl_144] at h
  have hx := one_add_scl_three_ne_zero (s := s) (by linarith)
  refine mul_left_cancel₀ hx ?_
  rw [h]
  ring

/-! ### The dual `Λ` and the sign -/

/-- **The dual `Λ` on the half-plane**: `Λ_I(φ_η', s) = −144³ · 144^{−2s} Λ_I(φ_η, s)`, `Re s > 5/2`. -/
theorem shimuraΛ_symplFT_eta_of_re {s : ℂ} (hs : 5 / 2 < s.re) :
    shimuraΛ (symplFT etaWeight) s =
      -(144 : ℂ) ^ 3 * ((144 : ℂ) ^ (-s) * (144 : ℂ) ^ (-s)) * shimuraΛ etaWeight s := by
  have hs' : 3 / 2 < s.re := by linarith
  have hD : shimuraΛ (symplFT etaWeight) s = (144 : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s *
      ∫ z in domainN 144, dualIntegrand f1Form eta26Form dualPhi s z := by
    rw [shimuraΛ_eq_integral _ hs', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hc := completedTwist_eq (scalePt 144 z) (symplFT etaWeight) hs'
    simp only [Nat.cast_ofNat] at hc
    change _ * completedTwist (scalePt 144 z) (symplFT etaWeight) s = _ * (pairing 2 f1Form eta26Form z *
      ((z.im : ℂ))⁻¹ * twistSeries (scalePt 144 z) (symplFT etaWeight) s)
    rw [hc]
    ring
  have hP : shimuraΛ etaWeight s = (144 : ℂ) ^ s * (144 : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s *
      (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) * rsSum s) := by
    have h := shimuraΛ_eta_eq hs
    simp only [Nat.cast_ofNat] at h
    exact h
  rw [hD, integral_dual_closed hs, hP, cpow_neg (144 : ℂ) s]
  have h0 := cpow_144_ne_zero s
  generalize (144 : ℂ) ^ s = A at *
  generalize 2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) * rsSum s = X
  field_simp

theorem differentiable_cpow_neg_144 : Differentiable ℂ fun s : ℂ ↦ (144 : ℂ) ^ (-s) :=
  differentiable_const_cpow (by norm_num) differentiable_id.neg

/-- **The dual `Λ` for every `s`** (identity theorem). -/
theorem shimuraΛ_symplFT_eta (s : ℂ) :
    shimuraΛ (symplFT etaWeight) s =
      -(144 : ℂ) ^ 3 * ((144 : ℂ) ^ (-s) * (144 : ℂ) ^ (-s)) * shimuraΛ etaWeight s :=
  eq_of_eq_on_re_gt (differentiable_shimuraΛ _)
    (((differentiable_const _).mul (differentiable_cpow_neg_144.mul differentiable_cpow_neg_144)).mul
      (differentiable_shimuraΛ _))
    (5 / 2) (fun _ h ↦ shimuraΛ_symplFT_eta_of_re h) s

/-- **The functional equation of `Λ_I(φ_η)`**: `Λ_I(φ_η, 2 − s) = −144² · 144^{−2s} Λ_I(φ_η, s)`. -/
theorem shimuraΛ_eta_two_sub_eq (s : ℂ) :
    shimuraΛ etaWeight (2 - s) =
      -(144 : ℂ) ^ 2 * ((144 : ℂ) ^ (-s) * (144 : ℂ) ^ (-s)) * shimuraΛ etaWeight s := by
  rw [shimuraΛ_two_sub, shimuraΛ_symplFT_eta]
  push_cast
  ring

/-- **The completed Rankin–Selberg function** `Λ_RS(s) = 144^{−s} Λ_I(φ_η, s)`. -/
noncomputable def rsΛ (s : ℂ) : ℂ := (144 : ℂ) ^ (-s) * shimuraΛ etaWeight s

theorem differentiable_rsΛ : Differentiable ℂ rsΛ :=
  differentiable_cpow_neg_144.mul (differentiable_shimuraΛ _)

/-- **The Dirichlet side of `Λ_RS`**: for `Re s > 5/2`,
`Λ_RS(s) = 144^s π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`. -/
theorem rsΛ_eq {s : ℂ} (hs : 5 / 2 < s.re) :
    rsΛ s = (144 : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s *
      (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) * rsSum s) := by
  have hP : shimuraΛ etaWeight s = (144 : ℂ) ^ s * (144 : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s *
      (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) * rsSum s) := by
    have h := shimuraΛ_eta_eq hs
    simp only [Nat.cast_ofNat] at h
    exact h
  rw [rsΛ, hP, cpow_neg (144 : ℂ) s]
  have h0 := cpow_144_ne_zero s
  generalize (144 : ℂ) ^ s = A at *
  generalize 2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) * rsSum s = X
  field_simp

/-- **`W = −1`**: `Λ_RS(2 − s) = −Λ_RS(s)` for every `s`. -/
theorem rsΛ_two_sub (s : ℂ) : rsΛ (2 - s) = -rsΛ s := by
  rw [rsΛ, rsΛ, shimuraΛ_eta_two_sub_eq, neg_sub, cpow_sub _ _ (by norm_num : (144 : ℂ) ≠ 0),
    cpow_neg]
  have h0 := cpow_144_ne_zero s
  norm_num
  field_simp

end TauTrack.PsiRankinSelberg.DualSign
