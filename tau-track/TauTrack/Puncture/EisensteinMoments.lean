module

public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauTrack.Dedekind.ThetaLFunction
import Mathlib.Tactic

/-!
# The moments of `E_k` at the puncture

For a modular form `f` of weight `k` at level one, Mathlib's completed `L`-function
`Λ(f, s)` is the regularised Mellin transform of `t ↦ f(it) − a₀` along the imaginary axis,
i.e. the regularised moment `∫₀^∞ f(it) t^{s−1} dt` at the puncture `i∞`. For a cusp form it is the
honest integral and is entire; the moments `Λ(f, n + 1)`, `0 ≤ n ≤ k − 2`, are the period
coefficients (TauCeti's `cuspIntegral_mul_pow_zero_infty`; for `Δ` see `Cohomology/`). For a form
with constant term `a₀ ≠ 0` the integral diverges at both ends and the regularisation has poles at
`s = 0` and `s = k`.

For the normalised Eisenstein series `E_k` (`k ≥ 4` even), with `L(E_k, s) = −(2k/B_k) ζ(s) ζ(s − k + 1)`
(`L_E`, first for `Re s > k + 1`, then on `ℂ ∖ {0, 1, k}` by analytic continuation):

* `tendsto_mul_Λ_E_zero`: the pole at `s = 0` has residue `−a₀ = −1`: **the divergence at the
  puncture**;
* `Λ_E_two_mul`: **the even moments are rational**,
  `Λ(E_k, 2m) = (−1)^{m+1} k B_{2m} B_{k−2m} / (2m (k − 2m) B_k)` for `2 ≤ 2m ≤ k − 2`;
* `Λ_E_two_mul_add_one`: **the odd moments vanish**, `Λ(E_k, 2m + 1) = 0` for
  `3 ≤ 2m + 1 ≤ k − 3` (trivial zeros of `ζ(s − k + 1)`).

So the period polynomial of `E_k` (Kohnen–Zagier, Zagier; from memory) has rational interior
coefficients, products of Bernoulli numbers, half of them zero. Those of `Δ` are rational multiples
of two periods `ω₊`, `ω₋` (Manin; the ratios are in `Cohomology/DeltaLValues.lean`), not of `1`.

From the libraries: Mathlib's `E_qExpansion_coeff`, `WeakFEPair.Λ_residue_zero`,
`riemannZeta_two_mul_nat`, `riemannZeta_neg_nat_eq_bernoulli` and
`riemannZeta_neg_two_mul_nat_add_one`; TauCeti's `ModularForm.LSeries_qExpansion_coeff_eq` and
`ModularForm.Λ_natCast_add_one`; this library's `LSeries_sigma` (`Dedekind/ThetaLFunction.lean`).

Part of S34(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex ModularForm EisensteinSeries Filter
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma MatrixGroups Topology Nat

namespace TauTrack.Puncture

variable {k : ℕ}

theorem weight_pos (hk : 3 ≤ k) : (0 : ℤ) < (k : ℤ) := by
  omega

/-- The constant `−2k / B_k` of the normalised Eisenstein series. -/
noncomputable abbrev cE (k : ℕ) : ℂ := -(2 * k / bernoulli k : ℂ)

/-- `L(E_k, s) = −(2k/B_k) ζ(s) ζ(s − k + 1)` on the half-plane of convergence. -/
theorem L_E_of_re (hk : 3 ≤ k) (hke : Even k) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    L (weight_pos hk) (E hk) s = cE k * (riemannZeta s * riemannZeta (s - ((k - 1 : ℕ) : ℂ))) := by
  have h := ModularForm.LSeries_qExpansion_coeff_eq (weight_pos hk) (E hk) (s := s)
    (by exact_mod_cast hs)
  rw [Subgroup.strictWidthInfty_SL2Z, Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  rw [← h, LSeries_congr (fun {n} hn ↦ by rw [E_qExpansion_coeff hk hke, ite_eq_right hn])
    (f := fun n ↦ (qExpansion 1 (E hk)).coeff n) (g := fun n ↦ cE k * (σ (k - 1) n : ℂ)),
    show (fun n ↦ cE k * (σ (k - 1) n : ℂ)) = cE k • (fun n ↦ (σ (k - 1) n : ℂ)) from rfl,
    LSeries_smul, TauTrack.LSeries_sigma (k - 1) (by
      have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      linarith)]

/-- `L(E_k, s)` is differentiable away from `s = 0` and `s = k`. -/
theorem differentiableAt_L_E (hk : 3 ≤ k) {s : ℂ} (hs0 : s ≠ 0) (hsk : s ≠ k) :
    DifferentiableAt ℂ (L (weight_pos hk) (E hk)) s := by
  have hΛ : DifferentiableAt ℂ (Λ (weight_pos hk) (E hk)) s :=
    (weakFEPair (weight_pos hk) (E hk)).differentiableAt_Λ (Or.inl hs0)
      (Or.inl (by simpa [weakFEPair] using hsk))
  have hG : DifferentiableAt ℂ (fun s ↦ Λ (weight_pos hk) (E hk) s * (2 / Gammaℂ s)) s := by
    refine hΛ.mul ?_
    simp_rw [div_eq_mul_inv]
    exact (differentiable_Gammaℂ_inv s).const_mul 2
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hs0] with z hz
  exact L_apply_of_ne_zero (weight_pos hk) (E hk) hz

/-- **`L(E_k, s) = −(2k/B_k) ζ(s) ζ(s − k + 1)` on `ℂ ∖ {0, 1, k}`**, by analytic continuation. -/
theorem L_E (hk : 3 ≤ k) (hke : Even k) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsk : s ≠ k) :
    L (weight_pos hk) (E hk) s = cE k * (riemannZeta s * riemannZeta (s - ((k - 1 : ℕ) : ℂ))) := by
  set U : Set ℂ := ({0, 1, (k : ℂ)} : Set ℂ)ᶜ
  have hfin : ({0, 1, (k : ℂ)} : Set ℂ).Finite := by simp
  have hUo : IsOpen U := hfin.isClosed.isOpen_compl
  have hUc : IsPreconnected U :=
    (hfin.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hkm1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hL : AnalyticOnNhd ℂ (L (weight_pos hk) (E hk)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact (differentiableAt_L_E hk hz.1 hz.2.2).differentiableWithinAt
  have hR : AnalyticOnNhd ℂ
      (fun z ↦ cE k * (riemannZeta z * riemannZeta (z - ((k - 1 : ℕ) : ℂ)))) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
    refine (differentiableAt_riemannZeta hz.2.1).mul ?_
    refine (differentiableAt_riemannZeta ?_).comp z (differentiableAt_id.sub_const _)
    rw [hkm1]
    intro h
    exact hz.2.2 (by linear_combination h)
  have hz₀ : ((k : ℂ) + 2) ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · have := congrArg Complex.re h
      simp at this
  have heq : L (weight_pos hk) (E hk) =ᶠ[𝓝 ((k : ℂ) + 2)]
      fun z ↦ cE k * (riemannZeta z * riemannZeta (z - ((k - 1 : ℕ) : ℂ))) := by
    have hopen : IsOpen {z : ℂ | (k : ℝ) + 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by simp)] with z hz
    exact L_E_of_re hk hke hz
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR hUc hz₀ heq ?_
  simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hs0, hs1, hsk⟩

/-! ## The divergence at the puncture -/

theorem valueAtInfty_E (hk : 3 ≤ k) (hke : Even k) : valueAtInfty (E hk) = 1 := by
  rw [← UpperHalfPlane.qExpansion_coeff_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero (E hk) one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex (E hk) one_mem_strictPeriods_SL)]
  exact E_qExpansion_coeff_zero hk hke

/-- **The regularised moment of `E_k` has a pole at `s = 0` with residue `−a₀ = −1`**: the
integral `∫ (E_k(it) − 1) t^{s−1} dt` diverges at the puncture. (For a cusp form `Λ` is entire.) -/
theorem tendsto_mul_Λ_E_zero (hk : 3 ≤ k) (hke : Even k) :
    Tendsto (fun s ↦ s * Λ (weight_pos hk) (E hk) s) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h := (weakFEPair (weight_pos hk) (E hk)).Λ_residue_zero
  simp only [weakFEPair_f₀, valueAtInfty_E hk hke, smul_eq_mul] at h
  exact h

/-! ## The moments at the critical integers -/

theorem bernoulli_ne_zero_of_even (hk : 3 ≤ k) (hke : Even k) : (bernoulli k : ℂ) ≠ 0 := by
  obtain ⟨r, rfl⟩ := hke
  have hr : r ≠ 0 := by omega
  have hz := riemannZeta_ne_zero_of_one_lt_re (s := 2 * (r : ℂ)) (by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    linarith)
  rw [riemannZeta_two_mul_nat hr] at hz
  intro hB
  apply hz
  rw [show r + r = 2 * r by ring] at hB
  rw [hB]
  simp

/-- **The even moments of `E_k` are rational**: for `2 ≤ 2m ≤ k − 2`,
`Λ(E_k, 2m) = (−1)^{m+1} k B_{2m} B_{k−2m} / (2m (k − 2m) B_k)`. -/
theorem Λ_E_two_mul (hk : 3 ≤ k) (hke : Even k) {m : ℕ} (hm : 1 ≤ m) (hmk : 2 * m + 2 ≤ k) :
    Λ (weight_pos hk) (E hk) (2 * m) =
      (((-1) ^ (m + 1) * k * bernoulli (2 * m) * bernoulli (k - 2 * m) /
        (2 * m * (k - 2 * m : ℕ) * bernoulli k) : ℚ) : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  have hcast : ((2 * m - 1 : ℕ) : ℂ) + 1 = 2 * (m : ℂ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hΛ := ModularForm.Λ_natCast_add_one (weight_pos hk) (E hk) (2 * m - 1)
  rw [hcast, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at hΛ
  have hs0 : (2 * (m : ℂ)) ≠ 0 := by exact_mod_cast (show 2 * m ≠ 0 by omega)
  have hs1 : (2 * (m : ℂ)) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsk : (2 * (m : ℂ)) ≠ k := by exact_mod_cast (show 2 * m ≠ k by omega)
  rw [hΛ, L_E hk hke hs0 hs1 hsk, riemannZeta_two_mul_nat hm0]
  -- `ζ(2m − (k − 1)) = ζ(−(k − 1 − 2m))`
  have hneg : 2 * (m : ℂ) - ((k - 1 : ℕ) : ℂ) = -((k - 1 - 2 * m : ℕ) : ℂ) := by
    have h1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((k - 1 - 2 * m : ℕ) : ℂ) = (k : ℂ) - 1 - 2 * m := by
      rw [Nat.cast_sub (by omega), h1]
      push_cast
      ring
    rw [h1, h2]
    ring
  rw [hneg, riemannZeta_neg_nat_eq_bernoulli]
  have hodd : Odd (k - 1 - 2 * m) := by
    obtain ⟨r, rfl⟩ := hke
    exact ⟨r - m - 1, by omega⟩
  have hj : (k - 1 - 2 * m : ℕ) + 1 = k - 2 * m := by omega
  rw [hodd.neg_one_pow, ← Nat.cast_add_one, hj]
  have hfac : ((2 * m).factorial : ℂ) = 2 * m * ((2 * m - 1).factorial : ℂ) := by
    rw [← Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)]
    push_cast
    ring
  have hpow : (2 : ℂ) ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hB := bernoulli_ne_zero_of_even hk hke
  have hkm : ((k - 2 * m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k - 2 * m ≠ 0 by omega)
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf1 : ((2 * m - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  rw [hfac, mul_pow, hpow]
  push_cast
  field_simp

/-- **The odd moments of `E_k` vanish**: `Λ(E_k, 2m + 1) = 0` for `3 ≤ 2m + 1 ≤ k − 3`, by the
trivial zeros of `ζ(s − k + 1)`. -/
theorem Λ_E_two_mul_add_one (hk : 3 ≤ k) (hke : Even k) {m : ℕ} (hm : 1 ≤ m)
    (hmk : 2 * m + 4 ≤ k) : Λ (weight_pos hk) (E hk) (2 * m + 1) = 0 := by
  have hΛ := ModularForm.Λ_natCast_add_one (weight_pos hk) (E hk) (2 * m)
  push_cast at hΛ
  have hs0 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
  have hs1 : (2 * (m : ℂ) + 1) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsk : (2 * (m : ℂ) + 1) ≠ k := by exact_mod_cast (show 2 * m + 1 ≠ k by omega)
  obtain ⟨r, rfl⟩ := hke
  have hneg : 2 * (m : ℂ) + 1 - ((r + r - 1 : ℕ) : ℂ) = -2 * (((r - m - 2 : ℕ) : ℂ) + 1) := by
    have h1 : ((r + r - 1 : ℕ) : ℂ) = (r : ℂ) + r - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((r - m - 2 : ℕ) : ℂ) = (r : ℂ) - m - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h1, h2]
    ring
  rw [hΛ, L_E hk ⟨r, rfl⟩ hs0 hs1 hsk, hneg, riemannZeta_neg_two_mul_nat_add_one]
  simp

end TauTrack.Puncture
