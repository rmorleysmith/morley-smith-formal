module

public import TauTrack.PsiRankinSelberg.DualSign

/-!
# The Rankin–Selberg `L`-function of `f₁ ⊗ f₂` as one Dirichlet series

S69 stage 5(d), first layer (`docs/S69-RANKIN-SELBERG-P.md`).

Stage 5(c) gave the completed function `Λ_RS(s) = 144^{−s} Λ_I(φ_η, s)`, entire, with
`Λ_RS(2 − s) = −Λ_RS(s)` (`rsΛ_two_sub`), and for `Re s > 5/2`
`Λ_RS(s) = 144^s π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`.

Here the product `L(2s − 1, η) Σ aₙ b̄ₙ n^{−s−1}` becomes a single Dirichlet series in `t = s + 1`:
* `η(m) m^{1−2s} = η(m) m³ (m²)^{−t}`, so `L(2s − 1, η)` is the `L`-series of `sqEta`, the sequence
  `η(m) m³` on the squares `n = m²` (`LSeries_sqEta`);
* the coefficients of `L(f₁ ⊗ f₂, t)` are the Dirichlet convolution `rsCoeff = sqEta ⍟ (aₙ b̄ₙ)`
  (`LSeries_rsCoeff`, Mathlib's `LSeries_convolution'`), absolutely convergent for `Re t > 7/2`;
* `Λ_ψ(t) = Λ_RS(t − 1)` is entire with **`Λ_ψ(4 − t) = −Λ_ψ(t)`** (`completedRS_four_sub`), and
  `Λ_ψ(t) = 2 · 144^{t−1} π^{1−t} (4π)^{−t} Γ(t − 1) Γ(t) L_RS(t)` for `Re t > 7/2` (`completedRS_eq`).

Since `2 · 144^{t−1} π^{1−t}(4π)^{−t} Γ(t − 1)Γ(t) = 144^t Γ_ℂ(t) Γ_ℂ(t − 1)/576`, this is the shape
`Λ(s) = 20736^{s/2} Γ_ℂ(s) Γ_ℂ(s − 1) L(ψ, s)`, `Λ(4 − s) = −Λ(s)` of stage 0, for the Dirichlet
series `L_RS`. Its Euler product and the comparison with `ψ` are the next layers of 5(d).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm LSeries
open scoped Real ComplexConjugate MatrixGroups ModularForm LSeries.notation

namespace TauTrack.PsiRankinSelberg.RankinL

open TauTrack TauTrack.PsiRankinSelberg ShimuraInputs ShimuraContinuation F1Form Eta26Form EisensteinDual
  DualSign

/-! ### The coefficients -/

/-- `aₙ b̄ₙ`, the coefficients of `D(t) = Σ aₙ b̄ₙ n^{−t}`. -/
noncomputable def abCoeff (n : ℕ) : ℂ :=
  (qExpansion 1 f1Form).coeff n * conj ((qExpansion 1 eta26Form).coeff n)

/-- `η(m) m³` on `n = m²`, zero off the squares. -/
noncomputable def sqEta (n : ℕ) : ℂ :=
  if Nat.sqrt n * Nat.sqrt n = n then etaShimura (Nat.sqrt n : ZMod 144) * (Nat.sqrt n : ℂ) ^ 3
  else 0

/-- **The coefficients of `L(f₁ ⊗ f₂, t)`**: `Σ_{m²n = N} η(m) m³ aₙ b̄ₙ`. -/
noncomputable def rsCoeff : ℕ → ℂ := sqEta ⍟ abCoeff

theorem sqEta_mul_self (m : ℕ) : sqEta (m * m) = etaShimura (m : ZMod 144) * (m : ℂ) ^ 3 := by
  simp [sqEta, Nat.sqrt_eq]

theorem sqEta_eq_zero {n : ℕ} (hn : n ∉ Set.range fun m : ℕ ↦ m * m) : sqEta n = 0 := by
  rw [sqEta, ite_eq_right_iff.mpr]
  intro h
  exact absurd ⟨_, h⟩ hn

theorem mul_self_injective : Function.Injective fun m : ℕ ↦ m * m :=
  fun _ _ h ↦ Nat.mul_self_inj.mp h

theorem term_sqEta_mul_self (t : ℂ) (m : ℕ) :
    term sqEta t (m * m) = term (fun n ↦ (etaShimura (n : ZMod 144) : ℂ)) (2 * t - 3) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [term]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmm : m * m ≠ 0 := mul_ne_zero hm hm
  rw [term_of_ne_zero hmm, term_of_ne_zero hm, sqEta_mul_self, Nat.cast_mul,
    natCast_mul_cpow, show 2 * t - 3 = t + t - ((3 : ℕ) : ℂ) by push_cast; ring,
    cpow_sub _ _ hm', cpow_add _ _ hm', cpow_natCast]
  have h1 : (m : ℂ) ^ t ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hm')
  field_simp

theorem term_sqEta_eq_zero (t : ℂ) {n : ℕ} (hn : n ∉ Set.range fun m : ℕ ↦ m * m) :
    term sqEta t n = 0 := by
  rw [term_def, sqEta_eq_zero hn, zero_div, ite_self]

/-- `L(sqEta, t) = L(η, 2t − 3)` and both converge for `Re t > 2`. -/
theorem LSeriesSummable_sqEta {t : ℂ} (ht : 2 < t.re) : LSeriesSummable sqEta t := by
  have h := etaShimura.LSeriesSummable_of_one_lt_re (s := 2 * t - 3) (by simp; linarith)
  have h' : Summable (term sqEta t ∘ fun m : ℕ ↦ m * m) := by
    refine h.congr fun m ↦ ?_
    simp only [Function.comp_apply, term_sqEta_mul_self]
  exact (mul_self_injective.summable_iff fun n hn ↦ term_sqEta_eq_zero t hn).mp h'

theorem LSeries_sqEta (t : ℂ) :
    LSeries sqEta t = LSeries (fun n ↦ (etaShimura (n : ZMod 144) : ℂ)) (2 * t - 3) := by
  rw [LSeries, LSeries, ← mul_self_injective.tsum_eq fun n hn ↦ ?_]
  · exact tsum_congr fun m ↦ term_sqEta_mul_self t m
  · by_contra h
    exact hn (term_sqEta_eq_zero t h)

/-! ### The weighted sum as an `L`-series -/

theorem abCoeff_zero : abCoeff 0 = 0 := by
  rw [abCoeff, qExpansion_coeff_zero_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) f1Form,
    zero_mul]

theorem weight_eq (t : ℂ) (n : ℕ) (hn : n ≠ 0) :
    ((1 / (4 * π * n : ℝ) : ℂ) ^ t) = ((4 * π : ℝ) : ℂ) ^ (-t) * ((n : ℂ) ^ t)⁻¹ := by
  have h4 : (0 : ℝ) ≤ (4 * π)⁻¹ := by positivity
  have e : (1 / ((4 * π * n : ℝ) : ℂ)) = (((4 * π)⁻¹ : ℝ) : ℂ) * ((((n : ℝ))⁻¹ : ℝ) : ℂ) := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    field_simp
  have hA : ((4 * π : ℝ) : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
  have hB : ((n : ℝ) : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
  rw [e, Complex.ofReal_mul_cpow h4, ofReal_inv, ofReal_inv, inv_cpow _ _ hA, inv_cpow _ _ hB, cpow_neg,
    ofReal_natCast]

theorem rsSum_eq_LSeries {s : ℂ} (hs : -1 < s.re) :
    rsSum s = ((4 * π : ℝ) : ℂ) ^ (-(s + 1)) * Gamma (s + 1) * LSeries abCoeff (s + 1) := by
  have ht : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [rsSum, LSeries, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 := qExpansion_coeff_zero_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) f1Form
    simp at h0
    simp [term, h0]
  rw [term_of_ne_zero hn, weight_eq _ n hn]
  change abCoeff n * _ = _
  ring

/-- `Σ aₙ b̄ₙ n^{−t}` converges absolutely for `Re t > 7/2` (Hecke's bound, via
`summable_shimura_coeff`). -/
theorem summable_norm_term_abCoeff {s : ℂ} (hs : 5 / 2 < s.re) :
    Summable fun n ↦ ‖term abCoeff (s + 1) n‖ := by
  have h := summable_shimura_coeff (k := 2) (width_Gamma1 144) (width_Gamma1 12) f1Form eta26Form hs
  set σ : ℝ := (s + ((2 : ℕ) : ℂ) - 1).re with hσ
  have hσ' : σ = (s + 1).re := by rw [hσ]; push_cast; ring_nf
  have hσ0 : 0 < σ := by rw [hσ']; simp; linarith
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (h.mul_left ((4 * π) ^ σ / Real.Gamma σ))
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [term, ite_true, norm_zero]
    positivity
  simp only [norm_term_eq, hn, ↓reduceIte]
  rw [← hσ']
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  apply le_of_eq
  rw [show (1 / (4 * π * n) : ℝ) = (4 * π)⁻¹ * (n : ℝ)⁻¹ by field_simp,
    Real.mul_rpow (x := (4 * π)⁻¹) (y := (n : ℝ)⁻¹) (by positivity) (by positivity),
    Real.inv_rpow (by positivity), Real.inv_rpow hn'.le]
  have h4 : 0 < (4 * π) ^ σ := by positivity
  have hnσ : 0 < (n : ℝ) ^ σ := by positivity
  simp only [abCoeff]
  field_simp

theorem LSeriesSummable_abCoeff {s : ℂ} (hs : 5 / 2 < s.re) : LSeriesSummable abCoeff (s + 1) :=
  (summable_norm_term_abCoeff hs).of_norm

/-! ### `L(f₁ ⊗ f₂)` as one Dirichlet series -/

/-- **`L(2s − 1, η) Σ aₙ b̄ₙ n^{−s−1} = L_RS(s + 1)`** for `Re s > 5/2`. -/
theorem LSeries_rsCoeff {s : ℂ} (hs : 5 / 2 < s.re) :
    LSeries rsCoeff (s + 1) =
      LSeries (fun m ↦ (etaShimura (m : ZMod 144) : ℂ)) (2 * s - 1) * LSeries abCoeff (s + 1) := by
  rw [rsCoeff, LSeries_convolution' (LSeriesSummable_sqEta (by simp; linarith))
    (LSeriesSummable_abCoeff hs), LSeries_sqEta]
  congr 2
  ring

theorem LSeriesSummable_rsCoeff {s : ℂ} (hs : 5 / 2 < s.re) : LSeriesSummable rsCoeff (s + 1) :=
  (LSeriesSummable_sqEta (by simp; linarith)).convolution (LSeriesSummable_abCoeff hs)

/-- `Λ_RS` through `L_RS`: for `Re s > 5/2`,
`Λ_RS(s) = 2 · 144^s π^{−s} (4π)^{−(s+1)} Γ(s) Γ(s + 1) L_RS(s + 1)`. -/
theorem rsΛ_eq_LSeries {s : ℂ} (hs : 5 / 2 < s.re) :
    rsΛ s = 2 * (144 : ℂ) ^ s * (π : ℂ) ^ (-s) * ((4 * π : ℝ) : ℂ) ^ (-(s + 1)) * Gamma s *
      Gamma (s + 1) * LSeries rsCoeff (s + 1) := by
  rw [rsΛ_eq hs, rsSum_eq_LSeries (by linarith), LSeries_rsCoeff hs]
  ring

/-! ### The completed function in `t = s + 1` -/

/-- **The completed Rankin–Selberg function** `Λ_ψ(t) = Λ_RS(t − 1)`. -/
noncomputable def completedRS (t : ℂ) : ℂ := rsΛ (t - 1)

theorem differentiable_completedRS : Differentiable ℂ completedRS :=
  differentiable_rsΛ.comp (differentiable_id.sub_const 1)

/-- **`Λ_ψ(4 − t) = −Λ_ψ(t)`**: the sign `W = −1`, at the centre `t = 2`. -/
theorem completedRS_four_sub (t : ℂ) : completedRS (4 - t) = -completedRS t := by
  rw [completedRS, completedRS, show 4 - t - 1 = 2 - (t - 1) by ring, rsΛ_two_sub]

/-- **The Dirichlet side**: for `Re t > 7/2`,
`Λ_ψ(t) = 2 · 144^{t−1} π^{1−t} (4π)^{−t} Γ(t − 1) Γ(t) L_RS(t)`. -/
theorem completedRS_eq {t : ℂ} (ht : 7 / 2 < t.re) :
    completedRS t = 2 * (144 : ℂ) ^ (t - 1) * (π : ℂ) ^ (1 - t) * ((4 * π : ℝ) : ℂ) ^ (-t) *
      Gamma (t - 1) * Gamma t * LSeries rsCoeff t := by
  have hs : 5 / 2 < (t - 1).re := by simp; linarith
  rw [completedRS, rsΛ_eq_LSeries hs, sub_add_cancel, neg_sub]

end TauTrack.PsiRankinSelberg.RankinL
