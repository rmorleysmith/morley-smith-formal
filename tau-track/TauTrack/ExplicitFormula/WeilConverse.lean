module

public import TauTrack.ExplicitFormula.RieszWeil
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# The converse of Weil positivity (S80, stages W2–W3)

Let `ξ : ℂ → ℂ` be an entire function whose zeros lie in the closed critical strip `0 ≤ Re ρ ≤ 1`
and satisfy `Σ_ρ m_ρ / (1 + ‖ρ‖)² < ∞` (automatic for `OrderLE ξ A` with `A < 2`). This file
proves the converse of Weil's positivity criterion:

* **Complex `C²_c` form** (`re_eq_half_of_zeroSide_weilConv_nonneg`,
  `re_eq_half_of_explicitFormula_weil_positivity`): if `zeroSide ξ (u ⋆ ũ) ≥ 0` for every
  `u ∈ C²_c(ℝ, ℂ)`, then every zero `ρ` of `ξ` lies on the critical line `Re ρ = 1/2`. No zero
  symmetry is needed, so this covers non-self-dual `L`-functions (complex Dirichlet and Hecke
  characters) as well as self-dual ones.
* **Real `C^∞_c` pole-annihilated form** (`re_eq_half_of_zeroSide_real_pole_zero_nonneg`): if
  `ξ(0) ≠ 0`, `ξ(1) ≠ 0`, and `m_{1 − ρ} = m_ρ`, then positivity of `zeroSide ξ (g ⋆ g̃)` restricted
  to real-valued `g ∈ C^∞_c(ℝ, ℝ)` with `ĝ(0) = ĝ(1) = 0` already forces every zero onto
  `Re ρ = 1/2`.

## Proof outline

1. **Strip decay.** Pairing `L = D² − 1/4` with `e^{(s − 1/2)x}` (`integral_cexp_mul_weilLap`)
   gives `Re(s(1 − s)) = σ(1 − σ) + t² ≥ t²` for `σ ∈ [0, 1]`, hence
   `‖û(s)‖ ≤ 6 C_u / (1 + ‖s‖)²` uniformly on the closed strip
   (`norm_bilatFourier_le_div_one_add_norm_sq`), making `zeroSide ξ u` absolutely summable for
   every `u ∈ C²_c`.
2. **Polarization.** For a fixed `φ ∈ C²_c` and `x ∈ ℝ`, `c ∈ ℂ`, set `u(t) = φ(t − x) + c φ(t)`.
   Then `zeroSide ξ (u ⋆ ũ) = (1 + ‖c‖²) A + conj c · B(x) + c · B(−x)` with
   `A = zeroSide ξ (φ ⋆ φ̃)` and `B(x) = Σ_ρ m_ρ c_ρ e^{(ρ − 1/2)x}`
   (`zeroSide_weilConv_shift_add`). Evaluating at `c = ±1, ±i` bounds `‖B(x)‖ ≤ 2 Re A` for all
   `x ∈ ℝ` (`norm_shiftZeroSide_le_complex`); for real `g` and `m_{1 − ρ} = m_ρ`, `B` is even and
   `c = ±1` alone gives `‖B(x)‖ ≤ Re A` (`norm_shiftZeroSide_le_real`).
3. **Laplace transform & analytic continuation** (`eq_zero_of_bounded_zeroExpSum`). For any off-line
   zero `ρ₀` (`Re ρ₀ ≠ 1/2`), choose `sgn = ±1` so `z₀ = sgn · (ρ₀ − 1/2)` has `Re z₀ > 0`. The
   one-sided Laplace transform `L(z) = ∫_0^∞ B(sgn · x) e^{−zx} dx` is holomorphic on `Re z > 0`
   since `B` is bounded, and agrees on `Re z > 1` with the resolvent
   `R(z) = Σ_ρ c_ρ / (z − sgn · (ρ − 1/2))`. Both are holomorphic on the open connected region
   `U = {Re z > 0} \ Z`, so `L = R` on `U` by the identity theorem. Multiplying by `z − z₀` and
   letting `z → z₀` forces `c_{ρ₀} = 0`.
4. **Nonvanishing bump.** Choosing a smooth bump `φ` supported in `(−δ, δ)` with
   `δ = 1 / (2(|Im ρ₀| + 1))` makes `cos(Im ρ₀ · x) > 0` on the support, so
   `Re φ̂(ρ₀) > 0` and `Re φ̂(1 − ρ̄₀) > 0` (`exists_bump_re_bilatFourier_pos`), hence `c_{ρ₀} ≠ 0`
   (and for `g = L φ`, `ĝ(0) = ĝ(1) = 0` while `−ρ₀(1 − ρ₀) ≠ 0` preserves `c_{ρ₀} ≠ 0`).

Classical: Weil (1952), Bombieri (2000), Barner (1981).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology TauCeti
open scoped ComplexConjugate ComplexOrder ContDiff

/-! ### Zero-set properties and summability from finite order -/

/-- If every zero of `ξ` lies in `0 ≤ Re ρ ≤ 1`, then `ξ(2) ≠ 0`. -/
theorem ne_zero_two_of_zeros_in_Icc {ξ : ℂ → ℂ} (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) :
    ξ 2 ≠ 0 := by
  intro h
  have := hstrip 2 h
  simp at this

/-- An entire function nonzero at `2` has positive analytic order at every zero. -/
theorem analyticOrderNatAt_ne_zero_of_eq_zero {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (h2 : ξ 2 ≠ 0) {ρ : ℂ} (hρ : ξ ρ = 0) : analyticOrderNatAt ξ ρ ≠ 0 := by
  have hm : MeromorphicOn ξ univ := fun z _ ↦ (hdiff.analyticAt z).meromorphicAt
  have htop2 : meromorphicOrderAt ξ 2 ≠ ⊤ := by
    rw [(hdiff.analyticAt 2).meromorphicOrderAt_eq,
      (hdiff.analyticAt 2).analyticOrderAt_eq_zero.mpr h2]
    simp
  have htop : meromorphicOrderAt ξ ρ ≠ ⊤ :=
    hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
      (mem_univ ρ) htop2
  rw [(hdiff.analyticAt ρ).meromorphicOrderAt_eq] at htop
  have hat_ne_top : analyticOrderAt ξ ρ ≠ ⊤ := by
    intro h
    rw [h] at htop
    exact htop rfl
  have hat_ne_zero : analyticOrderAt ξ ρ ≠ 0 := by
    intro h
    exact (hdiff.analyticAt ρ).analyticOrderAt_eq_zero.mp h hρ
  rw [analyticOrderNatAt]
  intro h0
  rcases ENat.toNat_eq_zero.mp h0 with h | h
  · exact hat_ne_zero h
  · exact hat_ne_top h

/-- An entire function nonzero at `2` has only finitely many zeros in any bounded set. -/
theorem finite_inter_zeros_of_isBounded {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (h2 : ξ 2 ≠ 0) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ {ρ : ℂ | ξ ρ = 0}).Finite := by
  have hm : MeromorphicOn ξ univ := fun z _ ↦ (hdiff.analyticAt z).meromorphicAt
  refine (MeromorphicOn.divisor_finite_inter_support (f := ξ) hS (subset_univ _)).subset ?_
  rintro ρ ⟨hρS, hρ⟩
  refine ⟨hρS, ?_⟩
  rw [Function.mem_support, hm.divisor_eq_analyticOrderNatAt (hdiff.analyticAt ρ) (mem_univ ρ)]
  exact_mod_cast analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 hρ

/-- The zero set of an entire function nonzero at `2` is countable. -/
theorem countable_zeros_of_differentiable {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (h2 : ξ 2 ≠ 0) : Countable {ρ : ℂ // ξ ρ = 0} := by
  have hcov : ({ρ : ℂ | ξ ρ = 0} : Set ℂ) =
      ⋃ n : ℕ, (Metric.closedBall (0 : ℂ) n ∩ {ρ : ℂ | ξ ρ = 0}) := by
    ext ρ
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun h ↦ ⟨⌈‖ρ‖⌉₊, Nat.le_ceil ‖ρ‖, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hc : ({ρ : ℂ | ξ ρ = 0} : Set ℂ).Countable := by
    rw [hcov]
    exact Set.countable_iUnion fun n ↦
      (finite_inter_zeros_of_isBounded hdiff h2 Metric.isBounded_closedBall).countable
  exact hc.to_subtype

/-- An entire function of order `< 2` has `Σ_ρ m_ρ / (1 + ‖ρ‖)² < ∞` over its zero set. -/
theorem summable_analyticOrderNatAt_div_one_add_norm_sq {ξ : ℂ → ℂ} {A : ℝ}
    (hord : OrderLE ξ A) (hdiff : Differentiable ℂ ξ) (hA : A < 2) :
    Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2 := by
  have hsub := hord.summable_divisor_toNat_mul_norm_inv_sq hdiff hA
  have hall : Summable fun ρ : ℂ ↦ (analyticOrderNatAt ξ ρ : ℝ) * ‖ρ⁻¹‖ ^ 2 := by
    refine (Function.Injective.summable_iff
      (g := fun ρ : (MeromorphicOn.divisor ξ univ).support ↦ (ρ : ℂ))
      Subtype.val_injective fun ρ hρ ↦ ?_).1 ?_
    · have h0 : MeromorphicOn.divisor ξ univ ρ = 0 := by
        simpa using fun h ↦ hρ ⟨⟨ρ, h⟩, rfl⟩
      rw [← toNat_divisor_eq_analyticOrderNatAt hdiff ρ, h0]
      simp
    · refine hsub.congr fun ρ ↦ ?_
      simp [toNat_divisor_eq_analyticOrderNatAt hdiff]
  have hzero : Summable fun ρ : ℂ ↦ if ρ = 0 then (analyticOrderNatAt ξ 0 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun ρ hρ ↦ by
      simp only [Finset.mem_singleton] at hρ
      simp [hρ]
  have hC : Summable fun ρ : ℂ ↦ (analyticOrderNatAt ξ ρ : ℝ) / (1 + ‖ρ‖) ^ 2 := by
    refine (hall.add hzero).of_nonneg_of_le (fun ρ ↦ by positivity) fun ρ ↦ ?_
    rcases eq_or_ne ρ 0 with rfl | hρ
    · simp
    · simp only [hρ, ite_false, add_zero, norm_inv, inv_pow, ← div_eq_mul_inv]
      have hpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
      gcongr
      linarith
  exact hC.comp_injective Subtype.val_injective

/-! ### `bilatFourier` algebra, strip decay, and zero-side expansion -/

theorem bilatFourier_add {u v : ℝ → ℂ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv : Continuous v) (hvs : HasCompactSupport v) (s : ℂ) :
    bilatFourier (fun x ↦ u x + v x) s = bilatFourier u s + bilatFourier v s := by
  unfold bilatFourier
  simp_rw [add_mul]
  exact integral_add
    ((hu.mul (by fun_prop)).integrable_of_hasCompactSupport hus.mul_right)
    ((hv.mul (by fun_prop)).integrable_of_hasCompactSupport hvs.mul_right)

theorem bilatFourier_const_mul (c : ℂ) (u : ℝ → ℂ) (s : ℂ) :
    bilatFourier (fun x ↦ c * u x) s = c * bilatFourier u s := by
  unfold bilatFourier
  simp_rw [mul_assoc]
  exact integral_const_mul c _

theorem bilatFourier_shift (u : ℝ → ℂ) (a : ℝ) (s : ℂ) :
    bilatFourier (fun x ↦ u (x - a)) s = cexp ((s - 1 / 2) * a) * bilatFourier u s := by
  unfold bilatFourier
  rw [← integral_add_right_eq_self _ a, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [add_sub_cancel_right]
  have h : cexp ((s - 1 / 2) * ((x + a : ℝ) : ℂ)) =
      cexp ((s - 1 / 2) * a) * cexp ((s - 1 / 2) * x) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

theorem bilatFourier_weilLap {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u)
    (s : ℂ) : bilatFourier (weilLap u) s = -(s * (1 - s)) * bilatFourier u s := by
  rw [← integral_cexp_mul_weilLap hu hus s, bilatFourier]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **Uniform strip decay**: for `u ∈ C²_c(ℝ, ℂ)` and `0 ≤ Re s ≤ 1`,
`‖û(s)‖ ≤ 6 (∫ e^{|x|/2} ‖u(x)‖ + ∫ e^{|x|/2} ‖(L u)(x)‖) / (1 + ‖s‖)²`. -/
theorem norm_bilatFourier_le_div_one_add_norm_sq {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) {s : ℂ} (hs : s.re ∈ Icc 0 1) :
    ‖bilatFourier u s‖ ≤
      6 * ((∫ x : ℝ, Real.exp (|x| / 2) * ‖u x‖) +
          (∫ x : ℝ, Real.exp (|x| / 2) * ‖weilLap u x‖)) / (1 + ‖s‖) ^ 2 := by
  have hexp_bound : ∀ x : ℝ, ‖cexp ((s - 1 / 2) * x)‖ ≤ Real.exp (|x| / 2) := fun x ↦ by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, sub_re, div_ofNat_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> nlinarith [hs.1, hs.2]
  have hInt : ∀ v : ℝ → ℂ, Continuous v → HasCompactSupport v →
      Integrable (fun x : ℝ ↦ Real.exp (|x| / 2) * ‖v x‖) := fun v hv hvs ↦
    ((Real.continuous_exp.comp (continuous_abs.div_const 2)).mul
      hv.norm).integrable_of_hasCompactSupport hvs.norm.mul_left
  have hC0 : ‖bilatFourier u s‖ ≤ ∫ x : ℝ, Real.exp (|x| / 2) * ‖u x‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono
      ((hu.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hus.mul_right).norm
      (hInt u hu.continuous hus) fun x ↦ ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hexp_bound x) (norm_nonneg _)
  have hC2 : s.im ^ 2 * ‖bilatFourier u s‖ ≤ ∫ x : ℝ, Real.exp (|x| / 2) * ‖weilLap u x‖ := by
    have him : s.im ^ 2 ≤ ‖-(s * (1 - s))‖ := by
      rw [norm_neg]
      refine le_trans ?_ (Complex.abs_re_le_norm (s * (1 - s)))
      have hre : (s * (1 - s)).re = s.re * (1 - s.re) + s.im ^ 2 := by
        simp [mul_re]
        ring
      rw [hre, abs_of_nonneg (by nlinarith [hs.1, hs.2, sq_nonneg s.im])]
      nlinarith [hs.1, hs.2]
    have hL : ‖-(s * (1 - s))‖ * ‖bilatFourier u s‖ ≤
        ∫ x : ℝ, Real.exp (|x| / 2) * ‖weilLap u x‖ := by
      rw [← norm_mul, ← integral_cexp_mul_weilLap hu hus s]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono
        (((by fun_prop : Continuous fun x : ℝ ↦ cexp ((s - 1 / 2) * x)).mul
          (continuous_weilLap hu)).integrable_of_hasCompactSupport
          (hasCompactSupport_weilLap hus).mul_left).norm
        (hInt (weilLap u) (continuous_weilLap hu) (hasCompactSupport_weilLap hus)) fun x ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hexp_bound x) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right him (norm_nonneg _)).trans hL
  have hnorm_sq : (1 + ‖s‖) ^ 2 ≤ 6 * (1 + s.im ^ 2) := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have hre : |s.re| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    have h2 : 1 + ‖s‖ ≤ 2 + |s.im| := by linarith
    have h3 : (1 + ‖s‖) ^ 2 ≤ (2 + |s.im|) ^ 2 := by nlinarith [norm_nonneg s]
    have h4 : (2 + |s.im|) ^ 2 = 4 + 4 * |s.im| + s.im ^ 2 := by
      rw [add_sq, sq_abs]; ring
    nlinarith [sq_nonneg (|s.im| - 1)]
  rw [le_div_iff₀ (by positivity)]
  calc ‖bilatFourier u s‖ * (1 + ‖s‖) ^ 2
      ≤ ‖bilatFourier u s‖ * (6 * (1 + s.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm_sq (norm_nonneg _)
    _ = 6 * (‖bilatFourier u s‖ + s.im ^ 2 * ‖bilatFourier u s‖) := by ring
    _ ≤ 6 * ((∫ x : ℝ, Real.exp (|x| / 2) * ‖u x‖) +
          (∫ x : ℝ, Real.exp (|x| / 2) * ‖weilLap u x‖)) := by linarith

/-- Every `u ∈ C²_c(ℝ, ℂ)` has an absolutely summable zero side. -/
theorem summable_norm_zeroSide {ξ : ℂ → ℂ} (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hsum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      ‖(analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier u ρ.1‖ := by
  set C : ℝ := 6 * ((∫ x : ℝ, Real.exp (|x| / 2) * ‖u x‖) +
    (∫ x : ℝ, Real.exp (|x| / 2) * ‖weilLap u x‖))
  refine (hsum.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ρ ↦ ?_
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt ξ ρ.1 : ℝ) * ‖bilatFourier u ρ.1‖
      ≤ (analyticOrderNatAt ξ ρ.1 : ℝ) * (C / (1 + ‖ρ.1‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_bilatFourier_le_div_one_add_norm_sq hu hus
          (hstrip ρ.1 ρ.2)) (Nat.cast_nonneg _)
    _ = C * ((analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2) := by ring

/-- The shifted zero sum `B(x) = Σ_ρ m_ρ (φ ⋆ φ̃)^(ρ) e^{(ρ − 1/2)x}` associated to `φ`. -/
noncomputable def shiftZeroSide (ξ : ℂ → ℂ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' ρ : {ρ : ℂ // ξ ρ = 0},
    (analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier (weilConv φ (weilAdjoint φ)) ρ.1 *
      cexp ((ρ.1 - 1 / 2) * x)

/-- **Polarization identity**: for `u(t) = φ(t − x) + c φ(t)`,
`zeroSide ξ (u ⋆ ũ) = (1 + ‖c‖²) zeroSide ξ (φ ⋆ φ̃) + conj c · B(x) + c · B(−x)`. -/
theorem zeroSide_weilConv_shift_add {ξ : ℂ → ℂ} (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hsum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) (x : ℝ) (c : ℂ) :
    zeroSide ξ (weilConv (fun t ↦ φ (t - x) + c * φ t)
        (weilAdjoint (fun t ↦ φ (t - x) + c * φ t))) =
      ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) * zeroSide ξ (weilConv φ (weilAdjoint φ)) +
        conj c * shiftZeroSide ξ φ x + c * shiftZeroSide ξ φ (-x) := by
  have hshc : Continuous (fun t ↦ φ (t - x)) :=
    hφ.continuous.comp (continuous_id.sub continuous_const)
  have hshs : HasCompactSupport (fun t ↦ φ (t - x)) :=
    hφs.comp_homeomorph (Homeomorph.subRight x)
  have hcm : Continuous (fun t ↦ c * φ t) := continuous_const.mul hφ.continuous
  have hcms : HasCompactSupport (fun t ↦ c * φ t) := hφs.mul_left
  have huc : Continuous (fun t ↦ φ (t - x) + c * φ t) := hshc.add hcm
  have hus : HasCompactSupport (fun t ↦ φ (t - x) + c * φ t) := hshs.add hcms
  have hF : ContDiff ℝ 2 (weilConv φ (weilAdjoint φ)) := contDiff_weilConv_weilAdjoint hφ hφs
  have hFs : HasCompactSupport (weilConv φ (weilAdjoint φ)) :=
    hasCompactSupport_weilConv_weilAdjoint hφs
  have hbase : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      ‖(analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier (weilConv φ (weilAdjoint φ)) ρ.1‖ :=
    summable_norm_zeroSide hstrip hsum hF hFs
  have hsum_exp : ∀ y : ℝ, Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier (weilConv φ (weilAdjoint φ)) ρ.1 *
        cexp ((ρ.1 - 1 / 2) * y) := fun y ↦ by
    refine Summable.of_norm ((hbase.mul_right (Real.exp (|y| / 2))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ρ ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre := hstrip ρ.1 ρ.2
    simp only [mul_re, sub_re, div_ofNat_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rw [hy] <;> nlinarith [hre.1, hre.2]
  have hterm : ∀ ρ : {ρ : ℂ // ξ ρ = 0},
      (analyticOrderNatAt ξ ρ.1 : ℂ) *
          bilatFourier (weilConv (fun t ↦ φ (t - x) + c * φ t)
            (weilAdjoint (fun t ↦ φ (t - x) + c * φ t))) ρ.1 =
        ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) *
            ((analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier (weilConv φ (weilAdjoint φ)) ρ.1) +
          conj c * ((analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier (weilConv φ (weilAdjoint φ)) ρ.1 *
            cexp ((ρ.1 - 1 / 2) * x)) +
          c * ((analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier (weilConv φ (weilAdjoint φ)) ρ.1 *
            cexp ((ρ.1 - 1 / 2) * (-x : ℝ))) := fun ρ ↦ by
    rw [bilatFourier_weilConv huc hus (continuous_weilAdjoint huc)
        (hasCompactSupport_weilAdjoint hus),
      bilatFourier_weilAdjoint,
      bilatFourier_weilConv hφ.continuous hφs (continuous_weilAdjoint hφ.continuous)
        (hasCompactSupport_weilAdjoint hφs),
      bilatFourier_weilAdjoint,
      bilatFourier_add hshc hshs hcm hcms,
      bilatFourier_add hshc hshs hcm hcms,
      bilatFourier_shift, bilatFourier_shift, bilatFourier_const_mul, bilatFourier_const_mul]
    simp only [map_add, map_mul, ← Complex.exp_conj]
    have hexp_conj : conj (1 - conj ρ.1 - 1 / 2) * conj (x : ℂ) =
        (ρ.1 - 1 / 2) * ((-x : ℝ) : ℂ) := by
      simp only [map_sub, map_one, Complex.conj_conj, Complex.conj_ofReal, map_div₀,
        map_ofNat, Complex.ofReal_neg]
      ring
    have hexp_mul : cexp ((ρ.1 - 1 / 2) * (x : ℂ)) * cexp ((ρ.1 - 1 / 2) * ((-x : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : (ρ.1 - 1 / 2) * (x : ℂ) + (ρ.1 - 1 / 2) * ((-x : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hexp_conj]
    push_cast at hexp_mul hcc ⊢
    linear_combination
      ((analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier φ ρ.1 *
          conj (bilatFourier φ (1 - conj ρ.1))) * (hexp_mul + hcc)
  rw [zeroSide, tsum_congr hterm,
    Summable.tsum_add (((hbase.of_norm.mul_left _).add ((hsum_exp x).mul_left _)))
      ((hsum_exp (-x)).mul_left _),
    Summable.tsum_add (hbase.of_norm.mul_left _) ((hsum_exp x).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, zeroSide, shiftZeroSide, shiftZeroSide]

/-- For a real test function `g` and `ξ` with `m_{1 − ρ} = m_ρ`, `shiftZeroSide` is even. -/
theorem shiftZeroSide_neg_of_real_sym {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (h2 : ξ 2 ≠ 0) (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    {g : ℝ → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) (x : ℝ) :
    shiftZeroSide ξ (fun t ↦ (g t : ℂ)) (-x) = shiftZeroSide ξ (fun t ↦ (g t : ℂ)) x := by
  have hgc : Continuous (fun t ↦ (g t : ℂ)) := Complex.continuous_ofReal.comp hg
  have hgsc : HasCompactSupport (fun t ↦ (g t : ℂ)) := hgs.comp_left Complex.ofReal_zero
  have hzero_sym : ∀ ρ : ℂ, ξ ρ = 0 → ξ (1 - ρ) = 0 := fun ρ hρ ↦ by
    have hm : analyticOrderNatAt ξ (1 - ρ) ≠ 0 := by
      rw [hsym]
      exact analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 hρ
    by_contra hne
    have : analyticOrderAt ξ (1 - ρ) = 0 := (hdiff.analyticAt _).analyticOrderAt_eq_zero.mpr hne
    exact hm (by simp [analyticOrderNatAt, this])
  let e : {ρ : ℂ // ξ ρ = 0} ≃ {ρ : ℂ // ξ ρ = 0} :=
    { toFun := fun ρ ↦ ⟨1 - ρ.1, hzero_sym ρ.1 ρ.2⟩
      invFun := fun ρ ↦ ⟨1 - ρ.1, hzero_sym ρ.1 ρ.2⟩
      left_inv := fun ρ ↦ by ext; simp
      right_inv := fun ρ ↦ by ext; simp }
  have hconj : ∀ s : ℂ, conj (bilatFourier (fun t ↦ (g t : ℂ)) (1 - conj s)) =
      bilatFourier (fun t ↦ (g t : ℂ)) (1 - s) := fun s ↦ by
    unfold bilatFourier
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_sub, map_one,
      Complex.conj_conj, map_div₀, map_ofNat]
  rw [shiftZeroSide, shiftZeroSide]
  refine Eq.trans ?_ (e.tsum_eq _)
  refine tsum_congr fun ρ ↦ ?_
  have hc : bilatFourier (weilConv (fun t ↦ (g t : ℂ)) (weilAdjoint (fun t ↦ (g t : ℂ))))
      (1 - ρ.1) = bilatFourier (weilConv (fun t ↦ (g t : ℂ))
        (weilAdjoint (fun t ↦ (g t : ℂ)))) ρ.1 := by
    rw [bilatFourier_weilConv hgc hgsc (continuous_weilAdjoint hgc)
        (hasCompactSupport_weilAdjoint hgsc),
      bilatFourier_weilAdjoint, hconj,
      bilatFourier_weilConv hgc hgsc (continuous_weilAdjoint hgc)
        (hasCompactSupport_weilAdjoint hgsc),
      bilatFourier_weilAdjoint, hconj, sub_sub_cancel, mul_comm]
  have hexp : (1 - ρ.1 - 1 / 2) * (x : ℂ) = (ρ.1 - 1 / 2) * ((-x : ℝ) : ℂ) := by
    push_cast; ring
  simp only [e, Equiv.coe_fn_mk, hsym, hc, hexp]

/-! ### Polarization bounds -/

/-- If `z : ℂ` satisfies `0 ≤ M + z` and `0 ≤ M - z` (in `ComplexOrder`) with `0 ≤ M`, then
`‖z‖ ≤ M.re`. -/
private theorem norm_le_re_of_add_sub_nonneg {M z : ℂ} (hM : 0 ≤ M)
    (hadd : 0 ≤ M + z) (hsub : 0 ≤ M - z) : ‖z‖ ≤ M.re := by
  have hMi : M.im = 0 := (Complex.le_def.mp hM).2.symm
  have h1 := Complex.le_def.mp hadd
  have h2 := Complex.le_def.mp hsub
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, hMi, zero_add, zero_sub] at h1 h2
  have hzi : z.im = 0 := h1.2.symm
  have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzi])
  rw [hzreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Complex polarization bound**: if `zeroSide ξ (u ⋆ ũ) ≥ 0` on `C²_c(ℝ, ℂ)`, then
`‖shiftZeroSide ξ φ x‖ ≤ 2 Re (zeroSide ξ (φ ⋆ φ̃))` for all `x ∈ ℝ`. -/
theorem norm_shiftZeroSide_le_complex {ξ : ℂ → ℂ} (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hsum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2)
    (hpos : ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
      0 ≤ zeroSide ξ (weilConv u (weilAdjoint u)))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) (x : ℝ) :
    ‖shiftZeroSide ξ φ x‖ ≤ 2 * (zeroSide ξ (weilConv φ (weilAdjoint φ))).re := by
  set A := zeroSide ξ (weilConv φ (weilAdjoint φ))
  set B := shiftZeroSide ξ φ x
  set Bm := shiftZeroSide ξ φ (-x)
  have hA : 0 ≤ A := hpos φ hφ hφs
  have h2A : 0 ≤ (2 : ℂ) * A := by
    rw [Complex.le_def] at hA ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero] at hA ⊢
    exact ⟨by linarith [hA.1], by rw [← hA.2, mul_zero]⟩
  have htest : ∀ c : ℂ, 0 ≤ ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) * A + conj c * B + c * Bm := fun c ↦ by
    rw [← zeroSide_weilConv_shift_add hstrip hsum hφ hφs x c]
    refine hpos _ ((hφ.comp (contDiff_id.sub contDiff_const)).add (contDiff_const.mul hφ))
      ((hφs.comp_homeomorph (Homeomorph.subRight x)).add hφs.mul_left)
  have hc1 : 0 ≤ (2 : ℂ) * A + (B + Bm) := by
    have h := htest 1
    simp only [norm_one, one_pow, map_one, one_mul] at h
    convert h using 1; push_cast; ring
  have hcm1 : 0 ≤ (2 : ℂ) * A - (B + Bm) := by
    have h := htest (-1)
    simp only [norm_neg, norm_one, one_pow, map_neg, map_one, neg_mul, one_mul] at h
    convert h using 1; push_cast; ring
  have hcI : 0 ≤ (2 : ℂ) * A - I * (B - Bm) := by
    have h := htest I
    simp only [Complex.norm_I, one_pow, Complex.conj_I] at h
    convert h using 1; push_cast; ring
  have hcmI : 0 ≤ (2 : ℂ) * A + I * (B - Bm) := by
    have h := htest (-I)
    simp only [norm_neg, Complex.norm_I, one_pow, map_neg, Complex.conj_I, neg_neg] at h
    convert h using 1; push_cast; ring
  have hS : ‖B + Bm‖ ≤ 2 * A.re := by
    simpa using norm_le_re_of_add_sub_nonneg h2A hc1 hcm1
  have hD : ‖B - Bm‖ ≤ 2 * A.re := by
    have h := norm_le_re_of_add_sub_nonneg h2A hcmI hcI
    rw [norm_mul, Complex.norm_I, one_mul] at h
    simpa using h
  have h2B : (2 : ℝ) * ‖B‖ ≤ 4 * A.re := by
    have hEq : (2 : ℂ) * B = (B + Bm) + (B - Bm) := by ring
    calc (2 : ℝ) * ‖B‖ = ‖(2 : ℂ) * B‖ := by rw [norm_mul]; simp
      _ = ‖(B + Bm) + (B - Bm)‖ := by rw [hEq]
      _ ≤ ‖B + Bm‖ + ‖B - Bm‖ := norm_add_le _ _
      _ ≤ 2 * A.re + 2 * A.re := add_le_add hS hD
      _ = 4 * A.re := by ring
  linarith

/-- **Real polarization bound**: when `m_{1 − ρ} = m_ρ`, positivity on `g` and `t ↦ g(t − x) ± g(t)`
forces `‖shiftZeroSide ξ (ofReal ∘ g) x‖ ≤ Re (zeroSide ξ ((ofReal ∘ g) ⋆ (ofReal ∘ g)~))`. -/
theorem norm_shiftZeroSide_le_real {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    (hsum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) (x : ℝ)
    (h0 : 0 ≤ zeroSide ξ (weilConv (fun t ↦ (g t : ℂ)) (weilAdjoint (fun t ↦ (g t : ℂ)))))
    (hadd : 0 ≤ zeroSide ξ (weilConv (fun t ↦ ((g (t - x) + g t : ℝ) : ℂ))
      (weilAdjoint (fun t ↦ ((g (t - x) + g t : ℝ) : ℂ)))))
    (hsub : 0 ≤ zeroSide ξ (weilConv (fun t ↦ ((g (t - x) - g t : ℝ) : ℂ))
      (weilAdjoint (fun t ↦ ((g (t - x) - g t : ℝ) : ℂ))))) :
    ‖shiftZeroSide ξ (fun t ↦ (g t : ℂ)) x‖ ≤
      (zeroSide ξ (weilConv (fun t ↦ (g t : ℂ)) (weilAdjoint (fun t ↦ (g t : ℂ))))).re := by
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  have hgc : ContDiff ℝ 2 (fun t ↦ (g t : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  have hgsc : HasCompactSupport (fun t ↦ (g t : ℂ)) := hgs.comp_left Complex.ofReal_zero
  have heven : shiftZeroSide ξ (fun t ↦ (g t : ℂ)) (-x) = shiftZeroSide ξ (fun t ↦ (g t : ℂ)) x :=
    shiftZeroSide_neg_of_real_sym hdiff h2 hsym hg.continuous hgs x
  set A := zeroSide ξ (weilConv (fun t ↦ (g t : ℂ)) (weilAdjoint (fun t ↦ (g t : ℂ))))
  set B := shiftZeroSide ξ (fun t ↦ (g t : ℂ)) x
  have h2A : 0 ≤ (2 : ℂ) * A := by
    rw [Complex.le_def] at h0 ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero] at h0 ⊢
    exact ⟨by linarith [h0.1], by rw [← h0.2, mul_zero]⟩
  have hp : 0 ≤ (2 : ℂ) * A + (2 : ℂ) * B := by
    have h := zeroSide_weilConv_shift_add hstrip hsum hgc hgsc x 1
    simp only [norm_one, one_pow, map_one, one_mul, heven] at h
    have hfun : (fun t ↦ ((g (t - x) + g t : ℝ) : ℂ)) = fun t ↦ (g (t - x) : ℂ) + (g t : ℂ) := by
      ext t; push_cast; rfl
    rw [hfun, h] at hadd
    convert hadd using 1; push_cast; ring
  have hm : 0 ≤ (2 : ℂ) * A - (2 : ℂ) * B := by
    have h := zeroSide_weilConv_shift_add hstrip hsum hgc hgsc x (-1)
    simp only [norm_neg, norm_one, one_pow, map_neg, map_one, neg_mul, one_mul, heven] at h
    have hfun : (fun t ↦ ((g (t - x) - g t : ℝ) : ℂ)) =
        fun t ↦ (g (t - x) : ℂ) + -(g t : ℂ) := by
      ext t; push_cast; ring
    rw [hfun, h] at hsub
    convert hsub using 1; push_cast; ring
  have h2B := norm_le_re_of_add_sub_nonneg h2A hp hm
  rw [norm_mul] at h2B
  simp only [Complex.norm_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at h2B
  linarith

/-! ### Laplace transform and analytic continuation -/

/-- Continuity of an exponential sum `B(x) = Σ_ρ c_ρ e^{(ρ − 1/2)x}` over strip zeros. -/
private theorem continuous_zeroExpSum {ξ : ℂ → ℂ} (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    {c : {ρ : ℂ // ξ ρ = 0} → ℂ} (hc : Summable fun ρ ↦ ‖c ρ‖) :
    Continuous (fun x : ℝ ↦ ∑' ρ : {ρ : ℂ // ξ ρ = 0}, c ρ * cexp ((ρ.1 - 1 / 2) * x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := |x₀| + 1
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑' ρ : {ρ : ℂ // ξ ρ = 0},
      c ρ * cexp ((ρ.1 - 1 / 2) * x)) (Icc (-R) R) := by
    refine continuousOn_tsum (u := fun ρ ↦ ‖c ρ‖ * Real.exp (R / 2))
      (fun ρ ↦ by fun_prop) (hc.mul_right _) fun ρ x hx ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre := hstrip ρ.1 ρ.2
    simp only [mul_re, sub_re, div_ofNat_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith [hre.1, hre.2, hx.1, hx.2]
  exact hcont.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le x₀]) (by linarith [le_abs_self x₀]))

/-- Holomorphy of the one-sided Laplace transform `∫_0^∞ f(x) e^{−zx} dx` on `{Re z > 0}` for
continuous bounded `f`. -/
private theorem differentiableOn_laplace_of_bounded {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x in Ioi (0 : ℝ), f x * cexp (-z * x))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  set r : ℝ := z₀.re / 2 with hr_def
  have hr : 0 < r := half_pos hz₀
  have hs : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hre_ge : ∀ z ∈ Metric.ball z₀ r, r ≤ z.re := fun z hz ↦ by
    have hdist : |z.re - z₀.re| < r := by
      calc |z.re - z₀.re| = |(z - z₀).re| := by simp
        _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
        _ = dist z z₀ := (dist_eq_norm z z₀).symm
        _ < r := Metric.mem_ball.mp hz
    linarith [(abs_lt.mp hdist).1]
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ ↦ f x * cexp (-z * x))
      (volume.restrict (Ioi 0)) := fun z ↦
    (hf.mul (by fun_prop)).aestronglyMeasurable
  have hint_z0 : Integrable (fun x : ℝ ↦ f x * cexp (-z₀ * x)) (volume.restrict (Ioi 0)) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz₀) 0).const_mul M).mono' (hmeas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_exp]
    simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul (hM x) le_rfl (Real.exp_pos _).le hM0
  have hbound_int : Integrable (fun x : ℝ ↦ M * (2 / r) * Real.exp (-(r / 2) * x))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hr)) 0).const_mul _
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z x ↦ f x * cexp (-z * x))
    (F' := fun z x ↦ f x * (-(x : ℂ) * cexp (-z * x)))
    (bound := fun x ↦ M * (2 / r) * Real.exp (-(r / 2) * x))
    hs (Filter.Eventually.of_forall hmeas) hint_z0
    (hf.mul (by fun_prop)).aestronglyMeasurable ?_ hbound_int ?_
  · exact hderiv.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hzr : r ≤ z.re := hre_ge z hz
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le,
      Complex.norm_exp]
    simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero]
    have hxexp : x * Real.exp (-(r / 2) * x) ≤ 2 / r := by
      have h1 : (r / 2) * x ≤ Real.exp ((r / 2) * x) := by
        linarith [Real.add_one_le_exp ((r / 2) * x)]
      have h2 : Real.exp (-(r / 2) * x) = (Real.exp ((r / 2) * x))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have : x * (r / 2) ≤ Real.exp ((r / 2) * x) := by linarith
      have hr2 : 0 < r / 2 := half_pos hr
      calc x = (2 / r) * (x * (r / 2)) := by field_simp
        _ ≤ (2 / r) * Real.exp ((r / 2) * x) := mul_le_mul_of_nonneg_left this (by positivity)
    have hsplit : Real.exp (-z.re * x) ≤ Real.exp (-(r / 2) * x) * Real.exp (-(r / 2) * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖f x‖ * (x * Real.exp (-z.re * x))
        ≤ M * (x * (Real.exp (-(r / 2) * x) * Real.exp (-(r / 2) * x))) :=
          mul_le_mul (hM x) (mul_le_mul_of_nonneg_left hsplit hx0.le) (by positivity) hM0
      _ = M * ((x * Real.exp (-(r / 2) * x)) * Real.exp (-(r / 2) * x)) := by ring
      _ ≤ M * ((2 / r) * Real.exp (-(r / 2) * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxexp (Real.exp_pos _).le) hM0
      _ = M * (2 / r) * Real.exp (-(r / 2) * x) := by ring
  · refine ae_of_all _ fun x z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (x : ℂ)) (-(x : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (x : ℂ))
    have h2 : HasDerivAt (fun w : ℂ ↦ cexp (-w * (x : ℂ))) (-(x : ℂ) * cexp (-z * x)) z := by
      simpa [mul_comm] using h1.cexp
    exact h2.const_mul (f x)

/-- Identification of the Laplace transform with the resolvent series on `{Re z > 1}`. -/
private theorem laplace_zeroExpSum_eq_tsum {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) {c : {ρ : ℂ // ξ ρ = 0} → ℂ}
    (hc : Summable fun ρ ↦ ‖c ρ‖) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {z : ℂ} (hz : 1 < z.re) :
    ∫ x in Ioi (0 : ℝ),
        (∑' ρ : {ρ : ℂ // ξ ρ = 0}, c ρ * cexp ((ρ.1 - 1 / 2) * (sgn * x))) * cexp (-z * x) =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, c ρ / (z - (sgn : ℂ) * (ρ.1 - 1 / 2)) := by
  have : Countable {ρ : ℂ // ξ ρ = 0} :=
    countable_zeros_of_differentiable hdiff (ne_zero_two_of_zeros_in_Icc hstrip)
  let a (ρ : {ρ : ℂ // ξ ρ = 0}) : ℂ := (sgn : ℂ) * (ρ.1 - 1 / 2) - z
  have ha_re : ∀ ρ, (a ρ).re ≤ -(1 / 2) := fun ρ ↦ by
    have hre := hstrip ρ.1 ρ.2
    simp only [a, sub_re, mul_re, ofReal_re, ofReal_im, div_ofNat_re, one_re, zero_mul, sub_zero]
    rcases hsgn with rfl | rfl <;> linarith [hre.1, hre.2]
  have ha_neg : ∀ ρ, (a ρ).re < 0 := fun ρ ↦ (ha_re ρ).trans_lt (by norm_num)
  let F (ρ : {ρ : ℂ // ξ ρ = 0}) (x : ℝ) : ℂ := c ρ * cexp (a ρ * x)
  have hFi : ∀ ρ, Integrable (F ρ) (volume.restrict (Ioi 0)) := fun ρ ↦ by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by norm_num : (0 : ℝ) < 1 / 2))
      0).const_mul ‖c ρ‖).mono' (by fun_prop : Continuous (F ρ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_exp]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ha_re ρ) (mem_Ioi.mp hx).le))
      (norm_nonneg _)
  have hnorm_sum : Summable fun ρ ↦ ∫ x in Ioi (0 : ℝ), ‖F ρ x‖ := by
    have hexp_int : ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x) = 2 := by
      rw [integral_exp_mul_Ioi (by norm_num) 0]
      norm_num
    refine (hc.mul_right 2).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun ρ ↦ ?_
    calc ∫ x in Ioi (0 : ℝ), ‖F ρ x‖
        ≤ ∫ x in Ioi (0 : ℝ), ‖c ρ‖ * Real.exp (-(1 / 2 : ℝ) * x) := by
          refine setIntegral_mono_on (hFi ρ).norm
            ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _) measurableSet_Ioi fun x hx ↦ ?_
          rw [norm_mul, Complex.norm_exp]
          simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ha_re ρ) (mem_Ioi.mp hx).le))
            (norm_nonneg _)
      _ = ‖c ρ‖ * 2 := by rw [integral_const_mul, hexp_int]
  have hHS := hasSum_integral_of_summable_integral_norm hFi hnorm_sum
  have hpt : ∀ x : ℝ,
      (∑' ρ : {ρ : ℂ // ξ ρ = 0}, c ρ * cexp ((ρ.1 - 1 / 2) * (sgn * x))) * cexp (-z * x) =
        ∑' ρ : {ρ : ℂ // ξ ρ = 0}, F ρ x := fun x ↦ by
    rw [← tsum_mul_right]
    refine tsum_congr fun ρ ↦ ?_
    simp only [F, a]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hval : ∀ ρ, ∫ x in Ioi (0 : ℝ), F ρ x = c ρ / (z - (sgn : ℂ) * (ρ.1 - 1 / 2)) := fun ρ ↦ by
    simp only [F]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (ha_neg ρ) 0, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]
    have : a ρ = -(z - (sgn : ℂ) * (ρ.1 - 1 / 2)) := by simp only [a]; ring
    rw [this, neg_div_neg_eq, mul_one_div]
  simp_rw [hpt]
  rw [← hHS.tsum_eq, tsum_congr hval]

/-- The punctured right half-plane `U = {z | 0 < Re z ∧ ξ (sgn · z + 1/2) ≠ 0}` is preconnected:
any two points are joined by a two-segment path through `M + i y` avoiding the locally finite
zero set. -/
private theorem isPreconnected_rightHalfPlane_sdiff_zeros {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    IsPreconnected {z : ℂ | 0 < z.re ∧ ξ ((sgn : ℂ) * z + 1 / 2) ≠ 0} := by
  set U : Set ℂ := {z : ℂ | 0 < z.re ∧ ξ ((sgn : ℂ) * z + 1 / 2) ≠ 0}
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  have hmem2 : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, fun h ↦ ?_⟩
    have hre := hstrip _ h
    rcases hsgn with rfl | rfl <;> norm_num at hre
  have hpath : IsPathConnected U := by
    refine ⟨2, hmem2, fun z₂ hz₂ ↦ ?_⟩
    set z₁ : ℂ := 2
    have hz₁ : z₁ ∈ U := hmem2
    set ε : ℝ := min z₁.re z₂.re
    have hε : 0 < ε := lt_min hz₁.1 hz₂.1
    set M : ℝ := max (max z₁.re z₂.re) 2 + 1
    have hM1 : z₁.re < M :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
    have hM2 : z₂.re < M :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
    set Y₁ : ℝ := min (min z₁.im z₂.im) 0
    set Y₂ : ℝ := max (max z₁.im z₂.im) 1
    set K : Set ℂ := Icc ε M ×ℂ Icc Y₁ Y₂
    have hK_fin : (K ∩ {w : ℂ | ξ ((sgn : ℂ) * w + 1 / 2) = 0}).Finite := by
      have hK_bd : Bornology.IsBounded ((fun w : ℂ ↦ (sgn : ℂ) * w + 1 / 2) '' K) := by
        exact ((isCompact_Icc.reProdIm isCompact_Icc).image
          (by fun_prop : Continuous fun w : ℂ ↦ (sgn : ℂ) * w + 1 / 2)).isBounded
      have hinj : Function.Injective (fun w : ℂ ↦ (sgn : ℂ) * w + 1 / 2) := by
        intro a b hab
        have h1 : (sgn : ℂ) * a = (sgn : ℂ) * b := by linear_combination hab
        have hs0 : (sgn : ℂ) ≠ 0 := by rcases hsgn with rfl | rfl <;> simp
        exact mul_left_cancel₀ hs0 h1
      have hfin := finite_inter_zeros_of_isBounded hdiff h2 hK_bd
      refine (hfin.preimage (hinj.injOn)).subset ?_
      rintro w ⟨hwK, hw0⟩
      exact ⟨⟨w, hwK, rfl⟩, hw0⟩
    let F : Finset ℂ := hK_fin.toFinset
    let bad₁ (w : ℂ) : ℝ :=
      (w.im - (1 - (w.re - z₁.re) / (M - z₁.re)) * z₁.im) / ((w.re - z₁.re) / (M - z₁.re))
    let bad₂ (w : ℂ) : ℝ :=
      (w.im - (1 - (w.re - z₂.re) / (M - z₂.re)) * z₂.im) / ((w.re - z₂.re) / (M - z₂.re))
    let bad : Finset ℝ := F.image bad₁ ∪ F.image bad₂
    have hdiff_ne : ((Icc (0 : ℝ) 1) \ (bad : Set ℝ)).Nonempty :=
      ((Set.Icc_infinite zero_lt_one).sdiff bad.finite_toSet).nonempty
    obtain ⟨y, hyIcc, hy_bad⟩ := hdiff_ne
    set w₀ : ℂ := (M : ℂ) + I * (y : ℂ)
    have hseg : ∀ (z : ℂ), z ∈ U → z.re < M → ε ≤ z.re → Y₁ ≤ z.im → z.im ≤ Y₂ →
        (∀ w ∈ F, y ≠ (w.im - (1 - (w.re - z.re) / (M - z.re)) * z.im) /
          ((w.re - z.re) / (M - z.re))) →
        JoinedIn U z w₀ := by
      intro z hz hzM hze hzY1 hzY2 havoid
      refine ⟨{
        toFun := fun t : unitInterval ↦ (1 - (t : ℝ)) • z + (t : ℝ) • w₀
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }, fun t ↦ ?_⟩
      set p : ℂ := (1 - (t : ℝ)) • z + (t : ℝ) • w₀
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hpre : p.re = (1 - (t : ℝ)) * z.re + (t : ℝ) * M := by
        simp [p, w₀]
      have hpim : p.im = (1 - (t : ℝ)) * z.im + (t : ℝ) * y := by
        simp [p, w₀]
      refine ⟨by change 0 < p.re; nlinarith [hz.1], fun hp0 ↦ ?_⟩
      have hpK : p ∈ K := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hpre, hpim]
        · nlinarith
        · nlinarith
        · have hy1 : Y₁ ≤ y := ((min_le_right _ _).trans hyIcc.1)
          nlinarith
        · have hy2 : y ≤ Y₂ := hyIcc.2.trans (le_max_right _ _)
          nlinarith
      have hpF : p ∈ F := hK_fin.mem_toFinset.mpr ⟨hpK, hp0⟩
      have ht_ne : (t : ℝ) ≠ 0 := by
        intro ht0'
        have hpz : p = z := by simp [p, ht0']
        exact hz.2 (hpz ▸ hp0)
      have hMz : M - z.re ≠ 0 := sub_ne_zero.mpr hzM.ne'
      have ht_eq : (t : ℝ) = (p.re - z.re) / (M - z.re) := by
        rw [hpre]
        field_simp
        ring
      have hy_eq : y = (p.im - (1 - (p.re - z.re) / (M - z.re)) * z.im) /
          ((p.re - z.re) / (M - z.re)) := by
        rw [← ht_eq, hpim]
        field_simp
        ring
      exact havoid p hpF hy_eq
    have h1 : JoinedIn U z₁ w₀ :=
      hseg z₁ hz₁ hM1 (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_left _ _)) fun w hw heq ↦
        hy_bad (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, heq.symm⟩)))
    have h2 : JoinedIn U z₂ w₀ :=
      hseg z₂ hz₂ hM2 (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_left _ _)) fun w hw heq ↦
        hy_bad (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, heq.symm⟩)))
    exact h1.trans h2.symm
  exact hpath.isConnected.isPreconnected

/-- **Core Laplace-uniqueness theorem**: if an absolutely summable exponential sum
`Σ_ρ c_ρ e^{(ρ − 1/2)x}` over the strip zeros of an entire function `ξ` is uniformly bounded on
`ℝ`, then `c_{ρ₀} = 0` at every off-line zero `ρ₀` (`Re ρ₀ ≠ 1/2`). -/
theorem eq_zero_of_bounded_zeroExpSum {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) {c : {ρ : ℂ // ξ ρ = 0} → ℂ}
    (hc : Summable fun ρ ↦ ‖c ρ‖) {M : ℝ}
    (hbound : ∀ x : ℝ, ‖∑' ρ : {ρ : ℂ // ξ ρ = 0}, c ρ * cexp ((ρ.1 - 1 / 2) * x)‖ ≤ M)
    (ρ₀ : {ρ : ℂ // ξ ρ = 0}) (hoff : ρ₀.1.re ≠ 1 / 2) : c ρ₀ = 0 := by
  set sgn : ℝ := if 1 / 2 < ρ₀.1.re then 1 else -1 with hsgn_def
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    rw [hsgn_def]; split_ifs <;> simp
  have hsgn_sq : (sgn : ℂ) * (sgn : ℂ) = 1 := by
    rcases hsgn with h | h <;> rw [h] <;> simp
  set z₀ : ℂ := (sgn : ℂ) * (ρ₀.1 - 1 / 2)
  have hz₀_pos : 0 < z₀.re := by
    simp only [z₀, mul_re, ofReal_re, ofReal_im, sub_re, div_ofNat_re, one_re, zero_mul, sub_zero]
    by_cases h : 1 / 2 < ρ₀.1.re
    · simp only [sgn, h, ↓reduceIte, one_mul]; linarith
    · simp only [sgn, h, ↓reduceIte, neg_mul, one_mul]
      have : ρ₀.1.re < 1 / 2 := lt_of_le_of_ne (not_lt.mp h) hoff
      linarith
  set B : ℝ → ℂ := fun x ↦ ∑' ρ : {ρ : ℂ // ξ ρ = 0}, c ρ * cexp ((ρ.1 - 1 / 2) * x)
  set L : ℂ → ℂ := fun z ↦ ∫ x in Ioi (0 : ℝ), B (sgn * x) * cexp (-z * x)
  set R : ℂ → ℂ := fun z ↦ ∑' ρ : {ρ : ℂ // ξ ρ = 0}, c ρ / (z - (sgn : ℂ) * (ρ.1 - 1 / 2))
  set U : Set ℂ := {z : ℂ | 0 < z.re ∧ ξ ((sgn : ℂ) * z + 1 / 2) ≠ 0}
  have hBcont : Continuous B := continuous_zeroExpSum hstrip hc
  have hLdiff : DifferentiableOn ℂ L {z : ℂ | 0 < z.re} :=
    differentiableOn_laplace_of_bounded (hBcont.comp (continuous_const.mul continuous_id))
      fun x ↦ hbound (sgn * x)
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((hdiff.continuous.comp (by fun_prop)).isOpen_preimage _ isOpen_ne)
  have hLan : AnalyticOnNhd ℂ L U :=
    (hLdiff.mono (fun z (hz : z ∈ U) ↦ hz.1)).analyticOnNhd hUopen
  have hRan : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUopen
    have hcont : Continuous fun z : ℂ ↦ ξ ((sgn : ℂ) * z + 1 / 2) :=
      hdiff.continuous.comp (by fun_prop)
    obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp
      (hcont.isOpen_preimage _ isOpen_ne) w hw.2
    set δ : ℝ := δ' / 2 with hδ_def
    have hδ : 0 < δ := half_pos hδ'
    have hRball : DifferentiableOn ℂ R (Metric.ball w δ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (u := fun ρ ↦ ‖c ρ‖ / δ)
        (hc.div_const δ) (fun ρ z hz ↦ ?_) Metric.isOpen_ball fun ρ z hz ↦ ?_
      · have hne : z - (sgn : ℂ) * (ρ.1 - 1 / 2) ≠ 0 := by
          intro heq
          have hz_eq : z = (sgn : ℂ) * (ρ.1 - 1 / 2) := sub_eq_zero.mp heq
          have hmem : z ∈ Metric.ball w δ' :=
            Metric.ball_subset_ball (half_le_self hδ'.le) hz
          have h0 : ξ ((sgn : ℂ) * z + 1 / 2) = 0 := by
            rw [hz_eq, ← mul_assoc, hsgn_sq, one_mul, sub_add_cancel]
            exact ρ.2
          exact hball hmem h0
        exact ((differentiableAt_const (c ρ)).div
          (differentiableAt_id.sub (differentiableAt_const _)) hne).differentiableWithinAt
      · have hw_out : (sgn : ℂ) * (ρ.1 - 1 / 2) ∉ Metric.ball w δ' := fun hmem ↦ by
          have h0 : ξ ((sgn : ℂ) * ((sgn : ℂ) * (ρ.1 - 1 / 2)) + 1 / 2) = 0 := by
            rw [← mul_assoc, hsgn_sq, one_mul, sub_add_cancel]
            exact ρ.2
          exact hball hmem h0
        rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hw_out
        have hzw : ‖w - z‖ < δ := by
          rw [norm_sub_rev]; simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hge : δ ≤ ‖z - (sgn : ℂ) * (ρ.1 - 1 / 2)‖ := by
          have htri := norm_add_le (w - z) (z - (sgn : ℂ) * (ρ.1 - 1 / 2))
          rw [sub_add_sub_cancel] at htri
          linarith
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hge
    exact (hRball.differentiableAt (Metric.ball_mem_nhds w hδ)).differentiableWithinAt
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, fun h ↦ ?_⟩
    have hre := hstrip _ h
    rcases hsgn with h' | h' <;> rw [h'] at hre <;> norm_num at hre
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    simpa only [L, R, B, Complex.ofReal_mul] using
      laplace_zeroExpSum_eq_tsum hdiff hstrip hc hsgn hz
  have hEqOn : EqOn L R U :=
    hLan.eqOn_of_preconnected_of_eventuallyEq hRan
      (isPreconnected_rightHalfPlane_sdiff_zeros hdiff hstrip hsgn) h2U hev
  -- Isolate `z₀` from the other shifted zeros
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  have hK_fin : (Metric.closedBall z₀ z₀.re ∩ {w : ℂ | ξ ((sgn : ℂ) * w + 1 / 2) = 0}).Finite := by
    have hbd : Bornology.IsBounded
        ((fun w : ℂ ↦ (sgn : ℂ) * w + 1 / 2) '' Metric.closedBall z₀ z₀.re) :=
      ((isCompact_closedBall z₀ z₀.re).image (by fun_prop)).isBounded
    have hinj : Function.Injective (fun w : ℂ ↦ (sgn : ℂ) * w + 1 / 2) := by
      intro a b hab
      have h1 : (sgn : ℂ) * a = (sgn : ℂ) * b := by linear_combination hab
      have hs0 : (sgn : ℂ) ≠ 0 := by rcases hsgn with h | h <;> simp [h]
      exact mul_left_cancel₀ hs0 h1
    refine ((finite_inter_zeros_of_isBounded hdiff h2 hbd).preimage hinj.injOn).subset ?_
    rintro w ⟨hwB, hw0⟩
    exact ⟨⟨w, hwB, rfl⟩, hw0⟩
  let S' : Finset ℂ := hK_fin.toFinset.erase z₀
  obtain ⟨r, hr_pos, hr_re, hr_iso⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r ≤ z₀.re ∧
      ∀ ρ : {ρ : ℂ // ξ ρ = 0}, ρ ≠ ρ₀ → 2 * r ≤ ‖z₀ - (sgn : ℂ) * (ρ.1 - 1 / 2)‖ := by
    by_cases hS : S'.Nonempty
    · set dmin : ℝ := S'.inf' hS (fun w ↦ dist w z₀)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        exact dist_pos.mpr (Finset.mem_erase.mp hw).1
      refine ⟨min (z₀.re / 3) (dmin / 3), lt_min (by linarith) (by linarith),
        by linarith [min_le_left (z₀.re / 3) (dmin / 3)], fun ρ hρ ↦ ?_⟩
      set w := (sgn : ℂ) * (ρ.1 - 1 / 2)
      have hw_ne : w ≠ z₀ := fun heq ↦ hρ (Subtype.ext (by
        have h1 : (sgn : ℂ) * w = (sgn : ℂ) * z₀ := congrArg ((sgn : ℂ) * ·) heq
        simp only [w, z₀, ← mul_assoc, hsgn_sq, one_mul] at h1
        linear_combination h1))
      by_cases hmem : w ∈ Metric.closedBall z₀ z₀.re
      · have hwS : w ∈ S' := Finset.mem_erase.mpr ⟨hw_ne, hK_fin.mem_toFinset.mpr ⟨hmem, by
          show ξ ((sgn : ℂ) * w + 1 / 2) = 0
          simp only [w, ← mul_assoc, hsgn_sq, one_mul, sub_add_cancel]
          exact ρ.2⟩⟩
        have hle : dmin ≤ dist w z₀ := Finset.inf'_le _ hwS
        rw [dist_comm, dist_eq_norm] at hle
        linarith [min_le_right (z₀.re / 3) (dmin / 3)]
      · rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hmem
        linarith [min_le_left (z₀.re / 3) (dmin / 3)]
    · refine ⟨z₀.re / 3, by linarith, by linarith, fun ρ hρ ↦ ?_⟩
      set w := (sgn : ℂ) * (ρ.1 - 1 / 2)
      have hw_ne : w ≠ z₀ := fun heq ↦ hρ (Subtype.ext (by
        have h1 : (sgn : ℂ) * w = (sgn : ℂ) * z₀ := congrArg ((sgn : ℂ) * ·) heq
        simp only [w, z₀, ← mul_assoc, hsgn_sq, one_mul] at h1
        linear_combination h1))
      by_contra hlt
      push Not at hlt
      have hmem : w ∈ Metric.closedBall z₀ z₀.re := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; linarith
      have hwS : w ∈ S' := Finset.mem_erase.mpr ⟨hw_ne, hK_fin.mem_toFinset.mpr ⟨hmem, by
        show ξ ((sgn : ℂ) * w + 1 / 2) = 0
        simp only [w, ← mul_assoc, hsgn_sq, one_mul, sub_add_cancel]
        exact ρ.2⟩⟩
      exact hS ⟨w, hwS⟩
  -- Split off `ρ₀` on `ball z₀ r \ {z₀} ⊆ U`
  have hnorm_other : ∀ (z : ℂ), z ∈ Metric.ball z₀ r → ∀ ρ : {ρ : ℂ // ξ ρ = 0}, ρ ≠ ρ₀ →
      r ≤ ‖z - (sgn : ℂ) * (ρ.1 - 1 / 2)‖ := fun z hz ρ hρ ↦ by
    have htri := norm_add_le (z₀ - z) (z - (sgn : ℂ) * (ρ.1 - 1 / 2))
    rw [sub_add_sub_cancel] at htri
    have hdz : ‖z₀ - z‖ < r := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    linarith [hr_iso ρ hρ]
  set R_rest : ℂ → ℂ := fun z ↦ ∑' ρ : {ρ : ℂ // ξ ρ = 0},
    if ρ = ρ₀ then 0 else c ρ / (z - (sgn : ℂ) * (ρ.1 - 1 / 2))
  have hR_rest_cont : ContinuousOn R_rest (Metric.ball z₀ r) := by
    refine continuousOn_tsum (u := fun ρ ↦ ‖c ρ‖ / r) (fun ρ ↦ ?_) (hc.div_const r) fun ρ z hz ↦ ?_
    · by_cases hρ : ρ = ρ₀
      · simp only [hρ, ↓reduceIte]; exact continuousOn_const
      · simp only [hρ, ↓reduceIte]
        refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
          fun z hz ↦ norm_ne_zero_iff.mp (hr_pos.trans_le (hnorm_other z hz ρ hρ)).ne'
    · by_cases hρ : ρ = ρ₀
      · simp only [hρ, ↓reduceIte, norm_zero]; positivity
      · simp only [hρ, ↓reduceIte, norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hr_pos (hnorm_other z hz ρ hρ)
  have hident : ∀ z ∈ Metric.ball z₀ r \ {z₀}, c ρ₀ = (z - z₀) * (L z - R_rest z) := by
    intro z ⟨hzB, hzne⟩
    have hzne' : z ≠ z₀ := hzne
    have hzU : z ∈ U := by
      refine ⟨?_, fun h0 ↦ ?_⟩
      · have hdist : |z.re - z₀.re| < r :=
          (Complex.abs_re_le_norm (z - z₀)).trans_lt
            (by simpa [dist_eq_norm] using Metric.mem_ball.mp hzB)
        linarith [(abs_lt.mp hdist).1]
      · set ρ' : {ρ : ℂ // ξ ρ = 0} := ⟨(sgn : ℂ) * z + 1 / 2, h0⟩
        have hρ'_ne : ρ' ≠ ρ₀ := fun heq ↦ hzne' (by
          have h1 : (sgn : ℂ) * z + 1 / 2 = ρ₀.1 := congrArg Subtype.val heq
          have h2 : (sgn : ℂ) * ((sgn : ℂ) * z) = (sgn : ℂ) * (ρ₀.1 - 1 / 2) := by
            congr 1; linear_combination h1
          rwa [← mul_assoc, hsgn_sq, one_mul] at h2)
        have hle := hr_iso ρ' hρ'_ne
        have hsimp : (sgn : ℂ) * (ρ'.1 - 1 / 2) = z := by
          simp only [ρ', add_sub_cancel_right, ← mul_assoc, hsgn_sq, one_mul]
        rw [hsimp, norm_sub_rev] at hle
        have hdz : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hzB
        linarith
    have hsumR : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
        c ρ / (z - (sgn : ℂ) * (ρ.1 - 1 / 2)) := by
      set δ₁ := min r ‖z - z₀‖
      have hδ₁ : 0 < δ₁ := lt_min hr_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzne'))
      refine Summable.of_norm ((hc.div_const δ₁).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ρ ↦ ?_)
      rw [norm_div]
      refine div_le_div_of_nonneg_left (norm_nonneg _) hδ₁ ?_
      by_cases hρ : ρ = ρ₀
      · subst hρ; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hnorm_other z hzB ρ hρ)
    have hsplit : R z = c ρ₀ / (z - z₀) + R_rest z := by
      simpa [R, R_rest, z₀] using hsumR.tsum_eq_add_tsum_ite ρ₀
    rw [hEqOn hzU, hsplit]
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne'
    field_simp
    ring
  have hLcont : ContinuousAt L z₀ :=
    (hLdiff.continuousOn).continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_pos)
  have hRcont : ContinuousAt R_rest z₀ := hR_rest_cont.continuousAt (Metric.ball_mem_nhds z₀ hr_pos)
  have htend : Tendsto (fun z : ℂ ↦ (z - z₀) * (L z - R_rest z)) (𝓝[≠] z₀)
      (𝓝 ((z₀ - z₀) * (L z₀ - R_rest z₀))) :=
    ((continuousAt_id.sub continuousAt_const).mul (hLcont.sub hRcont)).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [sub_self, zero_mul] at htend
  have hev_eq : (fun _ : ℂ ↦ c ρ₀) =ᶠ[𝓝[≠] z₀] (fun z : ℂ ↦ (z - z₀) * (L z - R_rest z)) := by
    have hmem : Metric.ball z₀ r \ {z₀} ∈ 𝓝[≠] z₀ := by
      rw [Set.sdiff_eq, Set.inter_comm]
      exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z₀ hr_pos)
    exact Filter.eventually_of_mem hmem hident
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev_eq) htend

/-! ### Nonvanishing smooth bump and main converse theorems -/

/-- For any `ρ₀ : ℂ`, there exists a smooth compactly supported real function `φ` with
`Re φ̂(ρ₀) > 0` and `Re φ̂(1 − ρ̄₀) > 0`. -/
theorem exists_bump_re_bilatFourier_pos (ρ₀ : ℂ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      0 < (bilatFourier (fun x ↦ (φ x : ℂ)) ρ₀).re ∧
      0 < (bilatFourier (fun x ↦ (φ x : ℂ)) (1 - conj ρ₀)).re := by
  set δ : ℝ := 1 / (2 * (|ρ₀.im| + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hpos : ∀ s : ℂ, |s.im| = |ρ₀.im| → 0 < (bilatFourier (fun x ↦ (b x : ℂ)) s).re := by
    intro s him
    have hint : Integrable fun x : ℝ ↦ (b x : ℂ) * cexp ((s - 1 / 2) * x) :=
      ((Complex.continuous_ofReal.comp b.continuous).mul
        (by fun_prop)).integrable_of_hasCompactSupport
        (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    have hre_eq : (bilatFourier (fun x ↦ (b x : ℂ)) s).re =
        ∫ x : ℝ, b x * Real.exp ((s.re - 1 / 2) * x) * Real.cos (s.im * x) := by
      unfold bilatFourier
      change Complex.reCLM (∫ x : ℝ, (b x : ℂ) * cexp ((s - 1 / 2) * x)) = _
      rw [← Complex.reCLM.integral_comp_comm hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_re]
      rw [mul_assoc]
      congr 1
      congr 1
      · congr 1
        simp only [sub_re, div_ofNat_re, one_re]
        ring
      · congr 1
        simp only [mul_im, sub_re, div_ofNat_re, one_re, ofReal_im, sub_im,
          div_ofNat_im, one_im, ofReal_re]
        ring
    rw [hre_eq]
    have hcont : Continuous fun x : ℝ ↦
        b x * Real.exp ((s.re - 1 / 2) * x) * Real.cos (s.im * x) := by
      have := b.continuous
      fun_prop
    have hsupp : HasCompactSupport fun x : ℝ ↦
        b x * Real.exp ((s.re - 1 / 2) * x) * Real.cos (s.im * x) :=
      (b.hasCompactSupport.mul_right).mul_right
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp (fun x ↦ ?_) (x := 0) ?_
    · by_cases hx : x ∈ Function.support (b : ℝ → ℝ)
      · rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx
        have hcos : 0 < Real.cos (s.im * x) := by
          refine Real.cos_pos_of_mem_Ioo ?_
          have habs : |s.im * x| < Real.pi / 2 := by
            rw [abs_mul, him]
            have h1 : |ρ₀.im| * |x| ≤ |ρ₀.im| * δ :=
              mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
            have h2 : |ρ₀.im| * δ < 1 / 2 := by
              rw [hδ_def, mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]
              linarith
            linarith [Real.two_le_pi]
          exact abs_lt.mp habs
        exact mul_nonneg (mul_nonneg b.nonneg (Real.exp_pos _).le) hcos.le
      · rw [Function.notMem_support.mp hx]
        simp
    · have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le)
      simp [h0]
  exact ⟨b, b.contDiff (n := ⊤), b.hasCompactSupport, hpos ρ₀ rfl, hpos (1 - conj ρ₀) (by simp)⟩

/-- **Converse of Weil positivity (complex `C²_c` form, general)**: for any entire `ξ` with zeros
in `0 ≤ Re ρ ≤ 1` and `Σ m_ρ / (1 + ‖ρ‖)² < ∞`, positivity of `zeroSide ξ (u ⋆ ũ)` on `C²_c(ℝ, ℂ)`
forces every zero onto `Re ρ = 1/2`. -/
theorem re_eq_half_of_zeroSide_weilConv_nonneg {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hsum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2)
    (hpos : ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
      0 ≤ zeroSide ξ (weilConv u (weilAdjoint u)))
    {ρ : ℂ} (hρ : ξ ρ = 0) : ρ.re = 1 / 2 := by
  by_contra hoff
  obtain ⟨φ, hφ, hφs, hre1, hre2⟩ := exists_bump_re_bilatFourier_pos ρ
  have hφ2 : ContDiff ℝ 2 (fun x ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
  have hφsc : HasCompactSupport (fun x ↦ (φ x : ℂ)) := hφs.comp_left Complex.ofReal_zero
  have hbase := summable_norm_zeroSide hstrip hsum (contDiff_weilConv_weilAdjoint hφ2 hφsc)
    (hasCompactSupport_weilConv_weilAdjoint hφsc)
  have hzero := eq_zero_of_bounded_zeroExpSum hdiff hstrip hbase
    (norm_shiftZeroSide_le_complex hstrip hsum hpos hφ2 hφsc) ⟨ρ, hρ⟩ hoff
  have hm : (analyticOrderNatAt ξ ρ : ℂ) ≠ 0 := by
    exact_mod_cast analyticOrderNatAt_ne_zero_of_eq_zero hdiff
      (ne_zero_two_of_zeros_in_Icc hstrip) hρ
  have h1 : bilatFourier (fun x ↦ (φ x : ℂ)) ρ ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre1; exact lt_irrefl 0 hre1
  have h2 : bilatFourier (fun x ↦ (φ x : ℂ)) (1 - conj ρ) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre2; exact lt_irrefl 0 hre2
  rw [bilatFourier_weilConv hφ2.continuous hφsc (continuous_weilAdjoint hφ2.continuous)
    (hasCompactSupport_weilAdjoint hφsc), bilatFourier_weilAdjoint] at hzero
  exact mul_ne_zero hm (mul_ne_zero h1 ((map_ne_zero _).mpr h2)) hzero

/-- **Converse of Weil positivity from `OrderLE ξ A` (`A < 2`)**: complex `C²_c` form. -/
theorem re_eq_half_of_orderLE_zeroSide_weilConv_nonneg {ξ : ℂ → ℂ} {A : ℝ} (hord : OrderLE ξ A)
    (hdiff : Differentiable ℂ ξ) (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hpos : ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
      0 ≤ zeroSide ξ (weilConv u (weilAdjoint u)))
    {ρ : ℂ} (hρ : ξ ρ = 0) : ρ.re = 1 / 2 :=
  re_eq_half_of_zeroSide_weilConv_nonneg hdiff hstrip
    (summable_analyticOrderNatAt_div_one_add_norm_sq hord hdiff hA) hpos hρ

/-- **Converse of Weil positivity for any `ExplicitFormulaFor`**: if an entire `ξ` of order `< 2`
with zeros in `0 ≤ Re ρ ≤ 1` satisfies `ExplicitFormulaFor ξ pole arch a b`, then positivity of
the arithmetic/archimedean side `pole + arch − primeSide` on all `u ⋆ ũ` (`u ∈ C²_c`) implies
every zero of `ξ` lies on `Re ρ = 1/2`. -/
theorem re_eq_half_of_explicitFormula_weil_positivity {ξ : ℂ → ℂ} {A : ℝ} {pole arch : (ℝ → ℂ) → ℂ}
    {a b : ℕ → ℂ} (hEF : ExplicitFormulaFor ξ pole arch a b) (hord : OrderLE ξ A)
    (hdiff : Differentiable ℂ ξ) (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hpos : ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
      0 ≤ pole (weilConv u (weilAdjoint u)) + arch (weilConv u (weilAdjoint u)) -
        primeSide a b (weilConv u (weilAdjoint u)))
    {ρ : ℂ} (hρ : ξ ρ = 0) : ρ.re = 1 / 2 :=
  re_eq_half_of_orderLE_zeroSide_weilConv_nonneg hord hdiff hA hstrip (fun u hu hus ↦ by
    rw [hEF _ (contDiff_weilConv_weilAdjoint hu hus) (hasCompactSupport_weilConv_weilAdjoint hus)]
    exact hpos u hu hus) hρ

/-- **Full equivalence for any `ExplicitFormulaFor`**: under `OrderLE ξ A` (`A < 2`) and strip
containment `0 ≤ Re ρ ≤ 1`, all zeros of `ξ` lie on `Re ρ = 1/2` if and only if Weil's functional
`pole + arch − primeSide` is nonnegative on `u ⋆ ũ` for every `u ∈ C²_c(ℝ, ℂ)`. -/
theorem forall_re_eq_half_iff_explicitFormula_weil_positivity {ξ : ℂ → ℂ} {A : ℝ}
    {pole arch : (ℝ → ℂ) → ℂ} {a b : ℕ → ℂ} (hEF : ExplicitFormulaFor ξ pole arch a b)
    (hord : OrderLE ξ A) (hdiff : Differentiable ℂ ξ) (hA : A < 2)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) :
    (∀ ρ, ξ ρ = 0 → ρ.re = 1 / 2) ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        0 ≤ pole (weilConv u (weilAdjoint u)) + arch (weilConv u (weilAdjoint u)) -
          primeSide a b (weilConv u (weilAdjoint u)) := by
  refine ⟨fun hcrit u hu hus ↦ ?_, fun hpos _ hρ ↦
    re_eq_half_of_explicitFormula_weil_positivity hEF hord hdiff hA hstrip hpos hρ⟩
  rw [← hEF _ (contDiff_weilConv_weilAdjoint hu hus) (hasCompactSupport_weilConv_weilAdjoint hus)]
  exact zeroSide_weilConv_nonneg hcrit hu.continuous hus

/-! ### Real-valued, pole-annihilated `C^∞_c(ℝ, ℝ)` converse -/

/-- The real Weil Laplacian `L_ℝ φ = φ'' − φ/4` on `ℝ → ℝ`. -/
noncomputable def weilLapReal (φ : ℝ → ℝ) (x : ℝ) : ℝ := deriv (deriv φ) x - φ x / 4

theorem contDiff_weilLapReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (weilLapReal φ) := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := by
    have h' : ContDiff ℝ ((∞ : ℕ∞ω) + 1) φ := by simpa using hφ
    exact h'.deriv'
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := by
    have h' : ContDiff ℝ ((∞ : ℕ∞ω) + 1) (deriv φ) := by simpa using h1
    exact h'.deriv'
  exact h2.sub (hφ.div_const 4)

theorem hasCompactSupport_weilLapReal {φ : ℝ → ℝ} (hφs : HasCompactSupport φ) :
    HasCompactSupport (weilLapReal φ) :=
  hφs.deriv.deriv.sub (hφs.comp_left (g := fun y : ℝ ↦ y / 4) (by norm_num))

theorem ofReal_weilLapReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    ((weilLapReal φ x : ℝ) : ℂ) = weilLap (fun t ↦ (φ t : ℂ)) x := by
  have hd1 : deriv (fun t : ℝ ↦ (φ t : ℂ)) = fun t ↦ ((deriv φ t : ℝ) : ℂ) := by
    ext t
    exact ((hφ.differentiable (by norm_num) t).hasDerivAt.ofReal_comp).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ (φ t : ℂ))) x = ((deriv (deriv φ) x : ℝ) : ℂ) := by
    rw [hd1]
    have h1 : ContDiff ℝ 1 (deriv φ) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl] at hφ
      exact hφ.deriv'
    exact ((h1.differentiable one_ne_zero x).hasDerivAt.ofReal_comp).deriv
  rw [weilLapReal, weilLap, hd2]
  push_cast
  rfl

theorem bilatFourier_ofReal_weilLapReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) (s : ℂ) :
    bilatFourier (fun t ↦ (weilLapReal φ t : ℂ)) s =
      -(s * (1 - s)) * bilatFourier (fun t ↦ (φ t : ℂ)) s := by
  have hfun : (fun t ↦ (weilLapReal φ t : ℂ)) = weilLap (fun t ↦ (φ t : ℂ)) :=
    funext (ofReal_weilLapReal hφ)
  have hφc : ContDiff ℝ 2 (fun t ↦ (φ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  rw [hfun, bilatFourier_weilLap hφc (hφs.comp_left Complex.ofReal_zero)]

/-- **Converse of Weil positivity (real `C^∞_c(ℝ, ℝ)`, pole-annihilated `ĝ(0) = ĝ(1) = 0`)**:
for an entire `ξ` with `ξ(0) ≠ 0`, `ξ(1) ≠ 0`, `0 ≤ Re ρ ≤ 1`, `m_{1 − ρ} = m_ρ`, and
`Σ m_ρ / (1 + ‖ρ‖)² < ∞`, positivity on real pole-annihilated `g ∈ C^∞_c(ℝ, ℝ)` already implies
every zero lies on `Re ρ = 1/2`. -/
theorem re_eq_half_of_zeroSide_real_pole_zero_nonneg {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    (hsum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) / (1 + ‖ρ.1‖) ^ 2)
    (hpos : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
      0 ≤ zeroSide ξ (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))))
    {ρ : ℂ} (hρ : ξ ρ = 0) : ρ.re = 1 / 2 := by
  by_contra hoff
  obtain ⟨φ, hφ, hφs, hre1, hre2⟩ := exists_bump_re_bilatFourier_pos ρ
  set g : ℝ → ℝ := weilLapReal φ
  have hg : ContDiff ℝ ∞ g := contDiff_weilLapReal hφ
  have hgs : HasCompactSupport g := hasCompactSupport_weilLapReal hφs
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hgc : ContDiff ℝ 2 (fun t ↦ (g t : ℂ)) := Complex.ofRealCLM.contDiff.comp hg2
  have hgsc : HasCompactSupport (fun t ↦ (g t : ℂ)) := hgs.comp_left Complex.ofReal_zero
  have hg0 : bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 := by
    rw [bilatFourier_ofReal_weilLapReal hφ2 hφs]; simp
  have hg1 : bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 := by
    rw [bilatFourier_ofReal_weilLapReal hφ2 hφs]; simp
  have hbound : ∀ x : ℝ, ‖shiftZeroSide ξ (fun t ↦ (g t : ℂ)) x‖ ≤
      (zeroSide ξ (weilConv (fun t ↦ (g t : ℂ)) (weilAdjoint (fun t ↦ (g t : ℂ))))).re := by
    intro x
    have hshc : ContDiff ℝ ∞ (fun t ↦ g (t - x)) := hg.comp (contDiff_id.sub contDiff_const)
    have hshs : HasCompactSupport (fun t ↦ g (t - x)) := hgs.comp_homeomorph (Homeomorph.subRight x)
    have hsh_cont : Continuous (fun t ↦ (g (t - x) : ℂ)) :=
      hgc.continuous.comp (continuous_id.sub continuous_const)
    have hsh_supp : HasCompactSupport (fun t ↦ (g (t - x) : ℂ)) :=
      hgsc.comp_homeomorph (Homeomorph.subRight x)
    have hneg_cont : Continuous (fun t ↦ (-1 : ℂ) * (g t : ℂ)) :=
      continuous_const.mul hgc.continuous
    have hneg_supp : HasCompactSupport (fun t ↦ (-1 : ℂ) * (g t : ℂ)) := hgsc.mul_left
    have hsh_add : ∀ s : ℂ, bilatFourier (fun t ↦ (g t : ℂ)) s = 0 →
        bilatFourier (fun t ↦ ((g (t - x) + g t : ℝ) : ℂ)) s = 0 := fun s hs ↦ by
      have hfun : (fun t ↦ ((g (t - x) + g t : ℝ) : ℂ)) =
          fun t ↦ (g (t - x) : ℂ) + (g t : ℂ) := by ext t; push_cast; rfl
      rw [hfun, bilatFourier_add hsh_cont hsh_supp hgc.continuous hgsc,
        bilatFourier_shift (fun t ↦ (g t : ℂ)) x s, hs, mul_zero, add_zero]
    have hsh_sub : ∀ s : ℂ, bilatFourier (fun t ↦ (g t : ℂ)) s = 0 →
        bilatFourier (fun t ↦ ((g (t - x) - g t : ℝ) : ℂ)) s = 0 := fun s hs ↦ by
      have hfun : (fun t ↦ ((g (t - x) - g t : ℝ) : ℂ)) =
          fun t ↦ (g (t - x) : ℂ) + (-1 : ℂ) * (g t : ℂ) := by ext t; push_cast; ring
      rw [hfun, bilatFourier_add hsh_cont hsh_supp hneg_cont hneg_supp,
        bilatFourier_shift (fun t ↦ (g t : ℂ)) x s, bilatFourier_const_mul, hs, mul_zero, mul_zero,
        add_zero]
    exact norm_shiftZeroSide_le_real hdiff hstrip hsym hsum hg2 hgs x
      (hpos g hg hgs hg0 hg1)
      (hpos _ (hshc.add hg) (hshs.add hgs) (hsh_add 0 hg0) (hsh_add 1 hg1))
      (hpos _ (hshc.sub hg) (hshs.sub hgs) (hsh_sub 0 hg0) (hsh_sub 1 hg1))
  have hbase := summable_norm_zeroSide hstrip hsum (contDiff_weilConv_weilAdjoint hgc hgsc)
    (hasCompactSupport_weilConv_weilAdjoint hgsc)
  have hzero := eq_zero_of_bounded_zeroExpSum hdiff hstrip hbase hbound ⟨ρ, hρ⟩ hoff
  have hm : (analyticOrderNatAt ξ ρ : ℂ) ≠ 0 := by
    exact_mod_cast analyticOrderNatAt_ne_zero_of_eq_zero hdiff
      (ne_zero_two_of_zeros_in_Icc hstrip) hρ
  have hρ0 : ρ ≠ 0 := fun h ↦ hξ0 (h ▸ hρ)
  have hρ1 : 1 - ρ ≠ 0 := fun h ↦ hξ1 (sub_eq_zero.mp h ▸ hρ)
  have hρ0' : 1 - conj ρ ≠ 0 := fun h ↦ by
    have : ρ = 1 := by
      have := congrArg (starRingEnd ℂ) (sub_eq_zero.mp h)
      simpa using this.symm
    exact hξ1 (this ▸ hρ)
  have hρ1' : 1 - (1 - conj ρ) ≠ 0 := by
    rw [sub_sub_cancel]
    exact (map_ne_zero _).mpr hρ0
  have hφ_ne1 : bilatFourier (fun x ↦ (φ x : ℂ)) ρ ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre1; exact lt_irrefl 0 hre1
  have hφ_ne2 : bilatFourier (fun x ↦ (φ x : ℂ)) (1 - conj ρ) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre2; exact lt_irrefl 0 hre2
  rw [bilatFourier_weilConv hgc.continuous hgsc (continuous_weilAdjoint hgc.continuous)
      (hasCompactSupport_weilAdjoint hgsc),
    bilatFourier_weilAdjoint,
    bilatFourier_ofReal_weilLapReal hφ2 hφs,
    bilatFourier_ofReal_weilLapReal hφ2 hφs] at hzero
  have hg_ne1 : -(ρ * (1 - ρ)) * bilatFourier (fun x ↦ (φ x : ℂ)) ρ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hρ0 hρ1)) hφ_ne1
  have hg_ne2 : -((1 - conj ρ) * (1 - (1 - conj ρ))) *
      bilatFourier (fun x ↦ (φ x : ℂ)) (1 - conj ρ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hρ0' hρ1')) hφ_ne2
  exact mul_ne_zero hm (mul_ne_zero hg_ne1 ((map_ne_zero _).mpr hg_ne2)) hzero

/-- **Converse of Weil positivity from `OrderLE ξ A` (`A < 2`)**: real `C^∞_c(ℝ, ℝ)`
pole-annihilated form (`ĝ(0) = ĝ(1) = 0`). -/
theorem re_eq_half_of_orderLE_real_pole_zero_nonneg {ξ : ℂ → ℂ} {A : ℝ} (hord : OrderLE ξ A)
    (hdiff : Differentiable ℂ ξ) (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    (hpos : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
      0 ≤ zeroSide ξ (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))))
    {ρ : ℂ} (hρ : ξ ρ = 0) : ρ.re = 1 / 2 :=
  re_eq_half_of_zeroSide_real_pole_zero_nonneg hdiff hstrip hξ0 hξ1 hsym
    (summable_analyticOrderNatAt_div_one_add_norm_sq hord hdiff hA) hpos hρ

end TauTrack.ExplicitFormula
