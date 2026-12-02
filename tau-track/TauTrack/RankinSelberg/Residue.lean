module

public import TauTrack.RankinSelberg.Identity
public import TauTrack.RankinSelberg.EisensteinBound
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

/-!
# The residue of the Rankin–Selberg Dirichlet series

For a level-one cusp form `f = ∑ aₙ qⁿ` of weight `k > 0`, with
`D(s) = ∑ₙ |aₙ|² n^{−s}` and `⟨f, f⟩ = ∫_𝒟 |f|² yᵏ dμ`,

**`(s − k) D(s) → (3/π) (4π)ᵏ/Γ(k) ⟨f, f⟩`  as `s → k⁺`**   (`tendsto_residue`).

Proof. Multiply the Rankin–Selberg identity (`rankinSelberg`) by `σ − 1` and let `σ → 1⁺`:

* pointwise `(σ − 1) E(z, σ) → π/ζ(2) = 6/π` (`tendsto_sub_one_mul_coprimeEisenstein`: S27's residue
  `(s − 1) E*(z, s) → π`, and `E* = ζ(2s) E`);
* on `𝒟`, `(σ − 1) E(z, σ) ≤ C E(z, 3)` for `σ ∈ (1, 2]` (`EisensteinBound.lean`), and
  `∫_𝒟 |f|² yᵏ E(z, 3) dμ < ∞` by the identity at `σ = 3` and Hecke's bound `aₙ = O(n^{k/2})`
  (Mathlib's `CuspFormClass.qExpansion_isBigO`) (`lintegral_E3_ne_top`);
* so by dominated convergence `(σ − 1) ∫_𝒟 |f|² yᵏ E(z, σ) dμ → (6/π) ⟨f, f⟩`
  (`tendsto_sub_one_mul_lintegral`); the right side of the identity is
  `2 (σ − 1) Γ(s) (4π)^{−s} D(s)`, `s = σ + k − 1`.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, the residue).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup Filter Topology
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm Real

namespace TauTrack.RankinSelberg

variable {k : ℤ}

/-- `z ↦ E(z, σ)` is measurable (as an extended real): it is twice the coset sum. -/
theorem measurable_ofReal_coprimeEisenstein {σ : ℝ} (hσ : 1 < σ) :
    Measurable fun z : ℍ ↦ ENNReal.ofReal (coprimeEisenstein σ z) := by
  have h : (fun z : ℍ ↦ ENNReal.ofReal (coprimeEisenstein σ z)) =
      fun z ↦ 2 * ∑' q : PSL(2, ℤ) ⧸ GammaInf, imPow σ ((q.out)⁻¹ • z) :=
    funext fun z ↦ (two_mul_tsum_imPow_coset hσ z).symm
  rw [h]
  exact (Measurable.tsum fun q ↦ measurable_imPow_smul σ _).const_mul 2

/-- `ζ(2σ) → ζ(2) = π²/6` as `σ → 1`, for the real series `∑ n^{−2σ}`. -/
theorem tendsto_tsum_rpow_two_mul :
    Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) (𝓝[>] 1) (𝓝 (π ^ 2 / 6)) := by
  have hz : Tendsto (fun σ : ℝ ↦ riemannZeta (2 * σ)) (𝓝[>] 1) (𝓝 ((π : ℂ) ^ 2 / 6)) := by
    rw [← riemannZeta_two]
    have hc : ContinuousAt riemannZeta 2 :=
      (differentiableAt_riemannZeta (by norm_num)).continuousAt
    have hm : Tendsto (fun σ : ℝ ↦ (2 * σ : ℂ)) (𝓝[>] 1) (𝓝 2) := by
      have : Continuous fun σ : ℝ ↦ (2 * σ : ℂ) := continuous_const.mul continuous_ofReal
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp (by simpa using hm)
  have hre := (Complex.continuous_re.tendsto _).comp hz
  have h6 : ((π : ℂ) ^ 2 / 6).re = π ^ 2 / 6 := by
    rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [h6] at hre
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  simp only [Function.comp_apply]
  rw [show (2 * σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring,
    zeta_eq_tsum_one_div_nat_cpow (by rw [ofReal_re]; linarith)]
  have : ∀ n : ℕ, 1 / (n : ℂ) ^ ((2 * σ : ℝ) : ℂ) = (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) := by
    intro n
    rw [ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast, ofReal_neg, cpow_neg, one_div]
  simp_rw [this]
  rw [← ofReal_tsum, ofReal_re]

/-- **The pointwise limit**: `(σ − 1) E(z, σ) → 6/π` as `σ → 1⁺`. -/
theorem tendsto_sub_one_mul_coprimeEisenstein (z : ℍ) :
    Tendsto (fun σ : ℝ ↦ (σ - 1) * coprimeEisenstein σ z) (𝓝[>] 1) (𝓝 (6 / π)) := by
  -- `(σ − 1) E*(z, σ) → π`
  have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h
      have := congrArg Complex.re h
      simp only [ofReal_re, one_re] at this
      exact (ne_of_gt (show (1 : ℝ) < σ from hσ)) this
  have hS := (Complex.continuous_re.tendsto _).comp ((tendsto_eisensteinCont_residue z).comp hmap)
  have hE : Tendsto (fun σ : ℝ ↦ (σ - 1) * realEisenstein σ z) (𝓝[>] 1) (𝓝 π) := by
    rw [show π = (π : ℂ).re from (ofReal_re π).symm]
    refine hS.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [Function.comp_apply]
    rw [eisensteinCont_ofReal z hσ]
    rw [show ((σ : ℂ) - 1) * (realEisenstein σ z : ℂ) = (((σ - 1) * realEisenstein σ z : ℝ) : ℂ) by
      push_cast; ring, ofReal_re]
  have hζ := tendsto_tsum_rpow_two_mul
  have hne : π ^ 2 / 6 ≠ 0 := by positivity
  have h := hE.div hζ hne
  rw [show π / (π ^ 2 / 6) = 6 / π by field_simp] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  have hpos : 0 < ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ)) := by
    have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(2 * σ)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have := hs.le_tsum 1 fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _
    simp at this
    linarith
  simp only [Pi.div_apply]
  rw [realEisenstein_eq_tsum_mul_coprimeEisenstein hσ' z, mul_left_comm,
    mul_div_cancel_left₀ _ hpos.ne']

theorem coprimeEisenstein_nonneg (σ : ℝ) (z : ℍ) : 0 ≤ coprimeEisenstein σ z :=
  tsum_nonneg fun _ ↦ epsteinTerm_nonneg _ _ _

/-- **Hecke's bound** `aₙ = O(n^{k/2})` (Mathlib) makes `∑ |aₙ|² (4πn)^{−s} Γ(s)` converge for
`s > k + 1`. -/
theorem summable_norm_sq_mul_rpow (f : CuspForm 𝒮ℒ k) {s : ℝ} (hs : (k : ℝ) + 1 < s) :
    Summable fun n : ℕ ↦
      ‖(qExpansion 1 f).coeff n‖ ^ 2 * ((1 / (4 * π * n)) ^ s * Real.Gamma s) := by
  have hH := CuspFormClass.qExpansion_isBigO f
  rw [Subgroup.strictWidthInfty_SL2Z] at hH
  have hA : (fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n‖ ^ 2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) := by
    refine (hH.norm_left.pow 2).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun n ↦ ?_)
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hB : (fun n : ℕ ↦ (1 / (4 * π * n)) ^ s * Real.Gamma s) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-s) := by
    refine ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-s)) atTop).const_mul_left
      ((4 * π) ^ (-s) * Real.Gamma s)).congr' (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp only
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (Nat.cast_nonneg n),
      Real.rpow_neg (by positivity), Real.rpow_neg (Nat.cast_nonneg n), mul_inv]
    ring
  refine summable_of_isBigO_nat' (Real.summable_nat_rpow.mpr (show (k : ℝ) - s < -1 by linarith))
    ((hA.mul hB).congr' (Eventually.of_forall fun _ ↦ rfl) ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.rpow_add (by exact_mod_cast hn)]
  ring_nf

/-- The Rankin–Selberg integral is finite for `σ > 2`. -/
theorem lintegral_ne_top (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 2 < σ) :
    ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) *
      ENNReal.ofReal (coprimeEisenstein σ z) ≠ ∞ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [rankinSelberg hk f (by linarith : 1 < σ), ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.Gamma_nonneg_of_nonneg (by linarith))))
    (summable_norm_sq_mul_rpow f (by linarith))]
  exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top

/-- **Dominated convergence**: `(σ − 1) ∫_𝒟 |f|² yᵏ E(z, σ) dμ → (6/π) ∫_𝒟 |f|² yᵏ dμ`. -/
theorem tendsto_sub_one_mul_lintegral (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    Tendsto (fun σ : ℝ ↦ ENNReal.ofReal (σ - 1) *
        ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (coprimeEisenstein σ z))
      (𝓝[>] 1) (𝓝 (ENNReal.ofReal (6 / π) * ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k))) := by
  obtain ⟨C, hC⟩ := exists_sub_one_mul_coprimeEisenstein_le
  set C' := max C 0
  have hC' : ∀ σ ∈ Ioc (1 : ℝ) 2, ∀ z ∈ fd,
      (σ - 1) * coprimeEisenstein σ z ≤ C' * coprimeEisenstein 3 z := fun σ hσ z hz ↦
    (hC σ hσ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (coprimeEisenstein_nonneg _ _))
  set F : ℍ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k)
  have hcont : Continuous fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k :=
    ((ModularFormClass.continuous f).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.zpow₀ k fun z ↦ Or.inl z.im_ne_zero)
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hcont.measurable
  have hrw : ∀ σ : ℝ, 1 ≤ σ → ENNReal.ofReal (σ - 1) *
      ∫⁻ z in fdo, F z * ENNReal.ofReal (coprimeEisenstein σ z) =
      ∫⁻ z in fdo, F z * ENNReal.ofReal ((σ - 1) * coprimeEisenstein σ z) := by
    intro σ hσ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_mul (by linarith)]
    ring
  rw [mul_comm, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have key : Tendsto (fun σ : ℝ ↦ ∫⁻ z in fdo, F z * ENNReal.ofReal ((σ - 1) * coprimeEisenstein σ z))
      (𝓝[>] 1) (𝓝 (∫⁻ z in fdo, F z * ENNReal.ofReal (6 / π))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun z ↦ F z * ENNReal.ofReal (C' * coprimeEisenstein 3 z)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ' : (1 : ℝ) < σ := hσ
      have h : (fun z ↦ F z * ENNReal.ofReal ((σ - 1) * coprimeEisenstein σ z)) =
          fun z ↦ F z * (ENNReal.ofReal (σ - 1) * ENNReal.ofReal (coprimeEisenstein σ z)) :=
        funext fun z ↦ by rw [ENNReal.ofReal_mul (by linarith)]
      rw [h]
      exact hFm.mul (measurable_const.mul (measurable_ofReal_coprimeEisenstein hσ'))
    · filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with σ hσ
      refine (ae_restrict_iff' isOpen_fdo.measurableSet).mpr (Eventually.of_forall fun z hz ↦ ?_)
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hC' σ hσ z (fdo_subset_fd hz))) _
    · have h : (fun z ↦ F z * ENNReal.ofReal (C' * coprimeEisenstein 3 z)) =
          fun z ↦ ENNReal.ofReal C' * (F z * ENNReal.ofReal (coprimeEisenstein 3 z)) :=
        funext fun z ↦ by rw [ENNReal.ofReal_mul (le_max_right _ _)]; ring
      rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_ne_top hk f (by norm_num))
    · refine ae_of_all _ fun z ↦ ?_
      exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_sub_one_mul_coprimeEisenstein z)) (Or.inr ENNReal.ofReal_ne_top)
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (hrw σ (le_of_lt hσ)).symm

/-- The Gamma factor `Γ(s) (4π)^{−s}`. -/
noncomputable def gammaFactor (s : ℝ) : ℝ := Real.Gamma s * (4 * π) ^ (-s)

theorem gammaFactor_pos {s : ℝ} (hs : 0 < s) : 0 < gammaFactor s :=
  mul_pos (Real.Gamma_pos_of_pos hs) (Real.rpow_pos_of_pos (by positivity) _)

/-- The Rankin–Selberg identity with the Gamma factor pulled out: for `σ > 1`, `s = σ + k − 1`,
`∫_𝒟 |f|² yᵏ E(z, σ) dμ = 2 Γ(s) (4π)^{−s} ∑ |aₙ|² n^{−s}`. -/
theorem lintegral_eq_mul_tsum (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (coprimeEisenstein σ z) =
      2 * ENNReal.ofReal (gammaFactor (σ + k - 1)) *
        ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < σ + (k : ℝ) - 1 := by linarith
  rw [rankinSelberg hk f hσ]
  have hterm : ∀ n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 *
      ((1 / (4 * π * n)) ^ (σ + (k : ℝ) - 1) * Real.Gamma (σ + k - 1)) =
      gammaFactor (σ + k - 1) * (‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1))) := by
    intro n
    rw [gammaFactor, one_div, Real.inv_rpow (by positivity),
      Real.mul_rpow (by positivity) (Nat.cast_nonneg n), Real.rpow_neg (by positivity),
      Real.rpow_neg (Nat.cast_nonneg n), mul_inv]
    ring
  simp_rw [hterm, ENNReal.ofReal_mul (gammaFactor_pos hs).le, ENNReal.tsum_mul_left]
  ring

/-- **The Rankin–Selberg identity, real-valued**: for `σ > 1` and `s = σ + k − 1`,
`(∫_𝒟 |f|² yᵏ E(z, σ) dμ).toReal = 2 Γ(s) (4π)^{−s} ∑ |aₙ|² n^{−s}` (the series converges:
`summable_norm_sq_mul_rpow_neg`). -/
theorem toReal_lintegral_eq (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    (∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) *
        ENNReal.ofReal (coprimeEisenstein σ z)).toReal =
      2 * gammaFactor (σ + k - 1) *
        ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < σ + (k : ℝ) - 1 := by linarith
  rw [lintegral_eq_mul_tsum hk f hσ, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (gammaFactor_pos hs).le,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  simp only [ENNReal.toReal_ofNat]

/-- The Rankin–Selberg integral is finite for every `σ > 1`. -/
theorem lintegral_ne_top_of_one_lt (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) *
      ENNReal.ofReal (coprimeEisenstein σ z) ≠ ∞ := by
  rcases lt_or_ge 2 σ with h2 | h2
  · exact lintegral_ne_top hk f h2
  obtain ⟨C, hC⟩ := exists_sub_one_mul_coprimeEisenstein_le
  set C' := max C 0
  have hσ1 : 0 < σ - 1 := by linarith
  have hle : ∀ z ∈ fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) *
      ENNReal.ofReal (coprimeEisenstein σ z) ≤ ENNReal.ofReal (C' / (σ - 1)) *
        (ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (coprimeEisenstein 3 z)) := by
    intro z hz
    have h := (hC σ ⟨hσ, h2⟩ z (fdo_subset_fd hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (coprimeEisenstein_nonneg 3 z))
    have h' : coprimeEisenstein σ z ≤ C' / (σ - 1) * coprimeEisenstein 3 z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ1]
      linarith
    rw [mul_left_comm, ← ENNReal.ofReal_mul (div_nonneg (le_max_right _ _) hσ1.le)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h') _
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono_ae' isOpen_fdo.measurableSet
    (ae_of_all _ hle))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_ne_top hk f (by norm_num))

/-- **Convergence**: `∑ |aₙ|² n^{−s}` converges for every `s > k` (beyond the range `s > k + 1`
given by Hecke's bound). -/
theorem summable_norm_sq_mul_rpow_neg (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s : ℝ} (hs : (k : ℝ) < s) :
    Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-s) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hσ : 1 < s - k + 1 := by linarith
  have h := lintegral_ne_top_of_one_lt hk f hσ
  rw [lintegral_eq_mul_tsum hk f hσ, show s - k + 1 + k - 1 = s by ring] at h
  have ht : ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-s)) ≠ ∞ :=
    fun h' ↦ h (by
      rw [h', ENNReal.mul_top]
      exact mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr (gammaFactor_pos (by linarith))).ne')
  refine (ENNReal.summable_toReal ht).congr fun n ↦ ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- `∫_𝒟 |f|² yᵏ dμ < ∞` (TauCeti's `integrableOn_petersson_fd_left`). -/
theorem integrableOn_norm_sq_mul_fdo (f : CuspForm 𝒮ℒ k) :
    IntegrableOn (fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k) fdo := by
  have h0 : IntegrableOn (fun τ ↦ ‖petersson k f f τ‖) fd :=
    (integrableOn_petersson_fd_left k 𝒮ℒ f f).norm
  have h := h0.mono_set fdo_subset_fd
  refine h.congr_fun (fun z _ ↦ ?_) isOpen_fdo.measurableSet
  simp only
  rw [petersson_self_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _)),
    Complex.normSq_eq_norm_sq]

/-- `(∫_𝒟ᵒ |f|² yᵏ dμ).toReal = ⟨f, f⟩`. -/
theorem toReal_lintegral_fdo_eq (f : CuspForm 𝒮ℒ k) :
    (∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k)).toReal = (peterssonInner k fd f f).re := by
  rw [peterssonInner_def]
  rw [setIntegral_congr_set fd_ae_eq_fdo]
  simp_rw [petersson_self_eq_ofReal, Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal, ofReal_re, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (zpow_nonneg z.im_pos.le _))
    (integrableOn_norm_sq_mul_fdo f).aestronglyMeasurable]

/-- **The residue of the Rankin–Selberg series**: for a level-one cusp form `f = ∑ aₙ qⁿ` of weight
`k > 0`, `(s − k) ∑ |aₙ|² n^{−s} → (3/π) (4π)ᵏ/Γ(k) ⟨f, f⟩` as `s → k⁺`. -/
theorem tendsto_residue (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    Tendsto (fun s : ℝ ↦ (s - k) * ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-s))
      (𝓝[>] (k : ℝ))
      (𝓝 (3 / π * (4 * π) ^ (k : ℝ) / Real.Gamma k * (peterssonInner k fd f f).re)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfin := (integrableOn_norm_sq_mul_fdo f).lintegral_lt_top.ne
  -- the limit in `σ`, as real numbers
  have h1 := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).comp
    (tendsto_sub_one_mul_lintegral hk f)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_lintegral_fdo_eq] at h1
  have h2 : Tendsto (fun σ : ℝ ↦ (σ - 1) * (2 * gammaFactor (σ + k - 1)) *
      ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1)))
      (𝓝[>] 1) (𝓝 (6 / π * (peterssonInner k fd f f).re)) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 : ℝ) < σ := hσ
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), toReal_lintegral_eq hk f hσ']
    ring
  -- the Gamma factor is continuous at `σ = 1`
  have hg : Tendsto (fun σ : ℝ ↦ 2 * gammaFactor (σ + k - 1)) (𝓝[>] 1)
      (𝓝 (2 * gammaFactor (1 + k - 1))) := by
    have hΓ : ContinuousAt Real.Gamma (1 + (k : ℝ) - 1) := by
      refine (Real.differentiableAt_Gamma fun m h ↦ ?_).continuousAt
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hc : ContinuousAt (fun σ : ℝ ↦ 2 * gammaFactor (σ + k - 1)) 1 := by
      unfold gammaFactor
      refine continuousAt_const.mul (ContinuousAt.mul ?_ ?_)
      · exact hΓ.comp (f := fun σ : ℝ ↦ σ + k - 1) (by fun_prop)
      · exact (Real.continuousAt_const_rpow (by positivity)).comp
          (f := fun σ : ℝ ↦ -(σ + k - 1)) (by fun_prop)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : 0 < 2 * gammaFactor (1 + k - 1) := by
    have := gammaFactor_pos (show 0 < 1 + (k : ℝ) - 1 by linarith)
    positivity
  have h3 := h2.div hg hpos.ne'
  have h4 : Tendsto (fun σ : ℝ ↦ (σ - 1) *
      ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1)))
      (𝓝[>] 1) (𝓝 (6 / π * (peterssonInner k fd f f).re / (2 * gammaFactor (1 + k - 1)))) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 : ℝ) < σ := hσ
    have hgp := gammaFactor_pos (show 0 < σ + (k : ℝ) - 1 by linarith)
    simp only [Pi.div_apply]
    field_simp
  -- substitute `σ = s − k + 1`
  have hmap : Tendsto (fun s : ℝ ↦ s - k + 1) (𝓝[>] (k : ℝ)) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun s : ℝ ↦ s - k + 1 := by fun_prop
      simpa using (hc.tendsto (k : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (k : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      show 1 < s - k + 1
      have : (k : ℝ) < s := hs
      linarith
  have h5 := h4.comp hmap
  have hconst : 6 / π * (peterssonInner k fd f f).re / (2 * gammaFactor (1 + k - 1)) =
      3 / π * (4 * π) ^ (k : ℝ) / Real.Gamma k * (peterssonInner k fd f f).re := by
    have hΓ := Real.Gamma_pos_of_pos (show (0 : ℝ) < k by linarith)
    have h4π : 0 < (4 * π) ^ (k : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [show (1 : ℝ) + k - 1 = k by ring, gammaFactor, Real.rpow_neg (by positivity)]
    field_simp
    ring
  rw [hconst] at h5
  refine h5.congr fun s ↦ ?_
  simp only [Function.comp_apply]
  rw [show s - k + 1 + k - 1 = s by ring, show s - k + 1 - 1 = s - k by ring]

end TauTrack.RankinSelberg
