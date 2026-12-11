module

import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Li's criterion (weighted, multiplicity-weighted, and distinct-zero) and zero unboundedness (S80)

Let `ξ : ℂ → ℂ` be an entire function with `ξ(0) ≠ 0`, `ξ(1) ≠ 0`, zeros in the closed critical
strip `0 ≤ Re ρ ≤ 1`, and `Σ_ρ m_ρ / (1 + ‖ρ‖)² < ∞` (automatic for `OrderLE ξ A`, `A < 2`).
This file develops the generic analytic engine for Li's criterion (stages L1, L2, and L4):

* **Li terms and weighted coefficients**: `liTerm ρ n = Re (1 − (1 − 1/ρ)^n)`,
  `weightedLiCoeff ξ w n = Σ_ρ w(ρ) · liTerm ρ n`, specializing to the **multiplicity-weighted**
  Li coefficients `liCoeff ξ n` (`w(ρ) = analyticOrderNatAt ξ ρ`) and the **distinct-zero**
  Bombieri–Lagarias coefficients `liCoeffDistinct ξ n` (`w(ρ) = 1`).
* **Absolute summability** (`summable_weightedLiTerm`, `summable_liTerm`,
  `summable_liTerm_distinct`): for `0 ≤ Re ρ ≤ 1`, `|liTerm ρ n| = O_n(1 / (1 + ‖ρ‖)²)`.
* **Forward direction**: if every zero of `ξ` lies on `Re ρ = 1/2`, then `‖1 − 1/ρ‖ = 1` gives
  `liTerm ρ n ≥ 0` termwise (`weightedLiCoeff_nonneg_of_forall_re_eq_half`). If moreover `ξ` has
  unbounded zeros, then any zero with `‖ρ‖ > n` satisfies `(1 − 1/ρ)^n ≠ 1` (by `geom_sum_mul`),
  so `0 < weightedLiCoeff ξ w n` for every `n ≥ 1`
  (`weightedLiCoeff_pos_of_forall_re_eq_half_of_unbounded`).
* **Converse direction** (`forall_re_eq_half_of_weightedLiCoeff_nonneg`): assuming only that every
  zero with `Re ρ > 1/2` is paired with some zero with `Re ρ' < 1/2` (automatic under either
  `m_{1 − ρ} = m_ρ` or `m_{1 − ρ̄} = m_ρ`, covering both self-dual and non-self-dual `L`-functions),
  nonnegativity `0 ≤ weightedLiCoeff ξ w n` for all `n ≥ 1` forces every zero onto `Re ρ = 1/2`.
  The proof uses a self-contained Pigeonhole simultaneous Dirichlet approximation
  (`exists_ge_forall_cos_ge_half`) on the finite maximizing set `S = argmax ‖1 − 1/ρ‖` together
  with the elementary binomial tail bound `C(n, k) ≤ n² C(n − 2, k − 2)`.
* **Zero unboundedness (stage L1)** (`tendsto_re_digamma_add_atTop`,
  `unbounded_zeros_of_unbounded_logDeriv`): if `OrderLE F 1`, `F(0) ≠ 0`, and `logDeriv F σ` is
  unbounded for large real `σ`, then `F` has zeros of arbitrarily large norm (since finitely many
  zeros would make `logDeriv F σ` bounded as `σ → +∞` via Hadamard's partial fractions).

Classical: Li (1997), Bombieri–Lagarias (1999), Lagarias (2007).
-/

@[expose] public section

namespace TauTrack.LiCriterionGRH

open Complex Set Filter Topology TauCeti
open scoped ComplexConjugate

/-! ### Zero-set properties and summability from finite order -/

/-- For an entire function the divisor counts zeros with their analytic order. -/
theorem toNat_divisor_eq_analyticOrderNatAt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ρ : ℂ) :
    (MeromorphicOn.divisor f univ ρ).toNat = analyticOrderNatAt f ρ := by
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt (fun z _ ↦ (hf.analyticAt z).meromorphicAt)
    (hf.analyticAt ρ) (mem_univ ρ), Int.toNat_natCast]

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

/-! ### Li terms and elementary bounds -/

/-- The `n`-th Li summand at a complex number `ρ`: `Re (1 − (1 − 1 / ρ)^n)`. -/
noncomputable def liTerm (ρ : ℂ) (n : ℕ) : ℝ :=
  (1 - (1 - 1 / ρ) ^ n).re

/-- Weighted `n`-th Li coefficient `Σ_ρ w(ρ) · Re (1 − (1 − 1 / ρ)^n)` over the zeros of `ξ`. -/
noncomputable def weightedLiCoeff (ξ : ℂ → ℂ) (w : {ρ : ℂ // ξ ρ = 0} → ℝ) (n : ℕ) : ℝ :=
  ∑' ρ : {ρ : ℂ // ξ ρ = 0}, w ρ * liTerm ρ.1 n

/-- **Multiplicity-weighted `n`-th Li coefficient**:
`λ_n(ξ) = Σ_ρ m_ρ · Re (1 − (1 − 1 / ρ)^n)`. -/
noncomputable def liCoeff (ξ : ℂ → ℂ) (n : ℕ) : ℝ :=
  weightedLiCoeff ξ (fun ρ ↦ (analyticOrderNatAt ξ ρ.1 : ℝ)) n

/-- **Distinct-zero `n`-th Li coefficient** (Bombieri–Lagarias form):
`Σ_ρ Re (1 − (1 − 1 / ρ)^n)` over distinct zeros of `ξ`. -/
noncomputable def liCoeffDistinct (ξ : ℂ → ℂ) (n : ℕ) : ℝ :=
  weightedLiCoeff ξ (fun _ ↦ 1) n

/-- `‖1 − 1 / ρ‖² = 1 + (1 − 2 Re ρ) / ‖ρ‖²` for `ρ ≠ 0`. -/
theorem norm_one_sub_inv_sq {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖1 - 1 / ρ‖ ^ 2 = 1 + (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := by
  have hρn : (0 : ℝ) < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ)
  have heq : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
  rw [heq, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero, ← sq]
  have hden : ρ.re ^ 2 + ρ.im ^ 2 ≠ 0 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact hρn.ne'
  field_simp [hden]
  ring

/-- On the critical line `Re ρ = 1 / 2`, `‖1 − 1 / ρ‖ = 1`. -/
theorem norm_one_sub_inv_eq_one_of_re_eq_half {ρ : ℂ} (h : ρ.re = 1 / 2) :
    ‖1 - 1 / ρ‖ = 1 := by
  have hρ : ρ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at h; norm_num at h
  have hsq : ‖1 - 1 / ρ‖ ^ 2 = 1 := by rw [norm_one_sub_inv_sq hρ, h]; norm_num
  nlinarith [norm_nonneg (1 - 1 / ρ)]

/-- To the left of the critical line (`Re ρ < 1 / 2`, `ρ ≠ 0`), `1 < ‖1 − 1 / ρ‖`. -/
theorem one_lt_norm_one_sub_inv_of_re_lt_half {ρ : ℂ} (hρ : ρ ≠ 0) (h : ρ.re < 1 / 2) :
    1 < ‖1 - 1 / ρ‖ := by
  have hsq : 1 < ‖1 - 1 / ρ‖ ^ 2 := by
    rw [norm_one_sub_inv_sq hρ]
    have hnum : 0 < 1 - 2 * ρ.re := by linarith
    have hden : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ)
    linarith [div_pos hnum hden]
  nlinarith [norm_nonneg (1 - 1 / ρ)]

/-- On the critical line `Re ρ = 1 / 2`, `0 ≤ liTerm ρ n`. -/
theorem liTerm_nonneg_of_re_eq_half {ρ : ℂ} (h : ρ.re = 1 / 2) (n : ℕ) : 0 ≤ liTerm ρ n := by
  unfold liTerm
  simp only [sub_re, one_re, sub_nonneg]
  calc ((1 - 1 / ρ) ^ n).re ≤ ‖(1 - 1 / ρ) ^ n‖ := Complex.re_le_norm _
    _ = ‖1 - 1 / ρ‖ ^ n := norm_pow _ n
    _ = 1 := by rw [norm_one_sub_inv_eq_one_of_re_eq_half h, one_pow]

/-- On the unit circle, a nontrivial `n`-th root of unity satisfies `1 / n ≤ ‖1 − z‖`. -/
private theorem one_div_le_norm_one_sub_of_pow_eq_one {z : ℂ} (hz1 : ‖z‖ = 1) {n : ℕ}
    (hn : 1 ≤ n) (hpow : z ^ n = 1) (hne : z ≠ 1) : (1 : ℝ) / n ≤ ‖1 - z‖ := by
  have hsum_zero : ∑ j ∈ Finset.range n, z ^ j = 0 := by
    have h := geom_sum_mul z n
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hn_eq : (n : ℂ) = ∑ j ∈ Finset.range n, (1 - z ^ j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hsum_zero, sub_zero]
  have hpow_bound : ∀ j : ℕ, ‖1 - z ^ j‖ ≤ (j : ℝ) * ‖1 - z‖ := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      have hsplit : 1 - z ^ (k + 1) = (1 - z ^ k) + z ^ k * (1 - z) := by ring
      calc ‖1 - z ^ (k + 1)‖ = ‖(1 - z ^ k) + z ^ k * (1 - z)‖ := by rw [hsplit]
        _ ≤ ‖1 - z ^ k‖ + ‖z ^ k * (1 - z)‖ := norm_add_le _ _
        _ = ‖1 - z ^ k‖ + ‖1 - z‖ := by rw [norm_mul, norm_pow, hz1, one_pow, one_mul]
        _ ≤ (k : ℝ) * ‖1 - z‖ + ‖1 - z‖ := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * ‖1 - z‖ := by push_cast; ring
  have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 * ‖1 - z‖ := by
    calc (n : ℝ) = ‖(n : ℂ)‖ := by rw [Complex.norm_natCast]
      _ = ‖∑ j ∈ Finset.range n, (1 - z ^ j)‖ := by rw [hn_eq]
      _ ≤ ∑ j ∈ Finset.range n, ‖1 - z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n, (j : ℝ) * ‖1 - z‖ :=
          Finset.sum_le_sum fun j _ ↦ hpow_bound j
      _ ≤ ∑ _j ∈ Finset.range n, (n : ℝ) * ‖1 - z‖ := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact_mod_cast (Finset.mem_range.mp hj).le
      _ = (n : ℝ) ^ 2 * ‖1 - z‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn0]
  nlinarith

/-- On `Re ρ = 1 / 2`, if `(n : ℝ) < ‖ρ‖` (`n ≥ 1`), then `0 < liTerm ρ n` strictly. -/
theorem liTerm_pos_of_re_eq_half_of_lt_norm {ρ : ℂ} (h : ρ.re = 1 / 2) {n : ℕ} (hn : 1 ≤ n)
    (hnorm : (n : ℝ) < ‖ρ‖) : 0 < liTerm ρ n := by
  have hρ : ρ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at h; norm_num at h
  have hwn : ‖1 - 1 / ρ‖ = 1 := norm_one_sub_inv_eq_one_of_re_eq_half h
  have hw_ne : 1 - 1 / ρ ≠ 1 := by
    intro heq
    have : 1 / ρ = 0 := by linear_combination -heq
    exact one_div_ne_zero hρ this
  have hpow_ne : (1 - 1 / ρ) ^ n ≠ 1 := by
    intro hpow
    have hge := one_div_le_norm_one_sub_of_pow_eq_one hwn hn hpow hw_ne
    have hsub : 1 - (1 - 1 / ρ) = 1 / ρ := by ring
    rw [hsub, norm_div, norm_one] at hge
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hρ0 : (0 : ℝ) < ‖ρ‖ := norm_pos_iff.mpr hρ
    rw [div_le_div_iff₀ hn0 hρ0] at hge
    linarith
  unfold liTerm
  simp only [sub_re, one_re, sub_pos]
  by_contra hle
  push Not at hle
  have hre : ((1 - 1 / ρ) ^ n).re = 1 :=
    le_antisymm ((Complex.re_le_norm _).trans (by rw [norm_pow, hwn, one_pow])) hle
  have hsq : ((1 - 1 / ρ) ^ n).re ^ 2 + ((1 - 1 / ρ) ^ n).im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq ((1 - 1 / ρ) ^ n)
    rw [norm_pow, hwn, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have him : ((1 - 1 / ρ) ^ n).im = 0 := by nlinarith
  exact hpow_ne (Complex.ext hre him)

/-- Elementary binomial inequality `C(n, k) ≤ n² · C(n − 2, k − 2)` for `2 ≤ k ≤ n`. -/
private theorem choose_le_sq_mul_choose_sub_two {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    n.choose k ≤ n ^ 2 * (n - 2).choose (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp only [add_tsub_cancel_right]
  have h1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
  have h2 := Nat.add_one_mul_choose_eq m j
  have hprod : (m + 2).choose (j + 2) * ((j + 2) * (j + 1)) =
      (m + 2) * (m + 1) * m.choose j := by
    calc (m + 2).choose (j + 2) * ((j + 2) * (j + 1))
        = (m + 2).choose (j + 2) * (j + 2) * (j + 1) := by ring
      _ = (m + 2) * (m + 1).choose (j + 1) * (j + 1) := by rw [← h1]
      _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by ring
      _ = (m + 2) * ((m + 1) * m.choose j) := by rw [← h2]
      _ = (m + 2) * (m + 1) * m.choose j := by ring
  have hge1 : 1 ≤ (j + 2) * (j + 1) := by nlinarith
  calc (m + 2).choose (j + 2) ≤ (m + 2).choose (j + 2) * ((j + 2) * (j + 1)) :=
        Nat.le_mul_of_pos_right _ hge1
    _ = (m + 2) * (m + 1) * m.choose j := hprod
    _ ≤ (m + 2) ^ 2 * m.choose j := by nlinarith

/-- **Key binomial tail bound**: for any `ρ ≠ 0` with `0 ≤ Re ρ ≤ 1` and `n : ℕ`,
`|liTerm ρ n| ≤ (n + n² · (1 + 1 / ‖ρ‖)^n) / ‖ρ‖²`. -/
theorem abs_liTerm_le {ρ : ℂ} (hρ : ρ ≠ 0) (hre : ρ.re ∈ Icc 0 1) (n : ℕ) :
    |liTerm ρ n| ≤ ((n : ℝ) + (n : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ n) / ‖ρ‖ ^ 2 := by
  rcases n with _ | _ | m
  · simp [liTerm]
  · simp only [liTerm, zero_add, pow_one, sub_sub_cancel, Nat.cast_one, one_pow, one_mul]
    have hre1 : (1 / ρ).re = ρ.re / ‖ρ‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1, abs_div, abs_of_nonneg hre.1, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hρ))]
    have hpos : 0 ≤ (1 + 1 / ‖ρ‖ : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (by linarith [hre.2]) (sq_nonneg _)
  · set N : ℕ := m + 2
    have hbinom : (1 - 1 / ρ) ^ N =
        ∑ k ∈ Finset.range (N + 1), ((-1 / ρ) ^ k * (N.choose k : ℂ)) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [neg_div]
    have hsplit : 1 - (1 - 1 / ρ) ^ N =
        (N : ℂ) / ρ - ∑ k ∈ Finset.Icc 2 N, ((-1 / ρ) ^ k * (N.choose k : ℂ)) := by
      rw [hbinom]
      have hrange : Finset.range (N + 1) = {0, 1} ∪ Finset.Icc 2 N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
        simp only [Finset.mem_Icc] at hk2
        omega
      rw [hrange, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
        Nat.choose_one_right, neg_div]
      ring
    have hre_first : |((N : ℂ) / ρ).re| ≤ (N : ℝ) / ‖ρ‖ ^ 2 := by
      have h1 : ((N : ℂ) / ρ).re = (N : ℝ) * ρ.re / ‖ρ‖ ^ 2 := by
        rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
          sub_zero, Complex.inv_re, Complex.normSq_eq_norm_sq, mul_div_assoc]
      rw [h1, abs_div, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hre.1),
        abs_of_nonneg (sq_nonneg ‖ρ‖)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg N) hre.2)
        (sq_nonneg _)
    have hre_tail : |(∑ k ∈ Finset.Icc 2 N, ((-1 / ρ) ^ k * (N.choose k : ℂ))).re| ≤
        (N : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ N / ‖ρ‖ ^ 2 := by
      have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
      have hnorm : ‖∑ k ∈ Finset.Icc 2 N, ((-1 / ρ) ^ k * (N.choose k : ℂ))‖ ≤
          (N : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ m / ‖ρ‖ ^ 2 := by
        calc ‖∑ k ∈ Finset.Icc 2 N, ((-1 / ρ) ^ k * (N.choose k : ℂ))‖
            ≤ ∑ k ∈ Finset.Icc 2 N, ‖(-1 / ρ) ^ k * (N.choose k : ℂ)‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.Icc 2 N, (N.choose k : ℝ) * (1 / ‖ρ‖) ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [norm_mul, norm_pow, norm_div, norm_neg, norm_one, Complex.norm_natCast, mul_comm]
          _ ≤ ∑ k ∈ Finset.Icc 2 N,
                ((N : ℝ) ^ 2 * ((m.choose (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2))) / ‖ρ‖ ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
              have hch : (N.choose k : ℝ) ≤ (N : ℝ) ^ 2 * (m.choose (k - 2) : ℝ) := by
                exact_mod_cast choose_le_sq_mul_choose_sub_two hk2 hkN
              have hpow : (1 / ‖ρ‖) ^ k = (1 / ‖ρ‖) ^ (k - 2) / ‖ρ‖ ^ 2 := by
                have hk_eq : k = k - 2 + 2 := by omega
                conv_lhs => rw [hk_eq, pow_add]
                simp only [div_pow, one_pow, mul_one_div]
              rw [hpow, ← mul_div_assoc]
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              calc (N.choose k : ℝ) * (1 / ‖ρ‖) ^ (k - 2)
                  ≤ ((N : ℝ) ^ 2 * (m.choose (k - 2) : ℝ)) * (1 / ‖ρ‖) ^ (k - 2) :=
                    mul_le_mul_of_nonneg_right hch (by positivity)
                _ = (N : ℝ) ^ 2 * ((m.choose (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2)) := by ring
          _ = (N : ℝ) ^ 2 * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (1 / ‖ρ‖) ^ j) /
                ‖ρ‖ ^ 2 := by
              rw [← Finset.sum_div, ← Finset.mul_sum]
              congr 2
              refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
              · intro k hk
                rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hk).2; omega
              · intro k₁ hk₁ k₂ hk₂ heq
                have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega
              · intro j hj
                refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
                have := Finset.mem_range.mp hj; omega
              · intro k _; rfl
          _ = (N : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ m / ‖ρ‖ ^ 2 := by
              congr 2
              conv_rhs => rw [add_comm, add_pow]
              refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      have hpow_le : (1 + 1 / ‖ρ‖) ^ m ≤ (1 + 1 / ‖ρ‖) ^ N :=
        pow_le_pow_right₀ (by linarith [div_pos one_pos hρpos]) (by omega)
      exact (Complex.abs_re_le_norm _).trans (hnorm.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)) (sq_nonneg _)))
    rw [liTerm, hsplit, sub_re]
    calc |((N : ℂ) / ρ).re - (∑ k ∈ Finset.Icc 2 N, ((-1 / ρ) ^ k * (N.choose k : ℂ))).re|
        ≤ |((N : ℂ) / ρ).re| + |(∑ k ∈ Finset.Icc 2 N, ((-1 / ρ) ^ k * (N.choose k : ℂ))).re| :=
          abs_sub _ _
      _ ≤ (N : ℝ) / ‖ρ‖ ^ 2 + (N : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ N / ‖ρ‖ ^ 2 :=
          add_le_add hre_first hre_tail
      _ = ((N : ℝ) + (N : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ N) / ‖ρ‖ ^ 2 := (add_div _ _ _).symm

/-- Summability of `w(ρ) · liTerm ρ n` whenever `Σ |w(ρ)| / (1 + ‖ρ‖)² < ∞` and `ξ(0) ≠ 0`. -/
theorem summable_weightedLiTerm {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0)
    {w : {ρ : ℂ // ξ ρ = 0} → ℝ}
    (hw : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ |w ρ| / (1 + ‖ρ.1‖) ^ 2) (n : ℕ) :
    Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ w ρ * liTerm ρ.1 n := by
  classical
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  have hfin : (Metric.closedBall (0 : ℂ) 1 ∩ {ρ : ℂ | ξ ρ = 0}).Finite :=
    finite_inter_zeros_of_isBounded hdiff h2 Metric.isBounded_closedBall
  -- Compare outside `‖ρ‖ ≤ 1`, where `1 + ‖ρ‖ ≤ 2 ‖ρ‖` and `1 + 1/‖ρ‖ ≤ 2`
  set C : ℝ := 4 * ((n : ℝ) + (n : ℝ) ^ 2 * 2 ^ n)
  have hdom : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      C * (|w ρ| / (1 + ‖ρ.1‖) ^ 2) +
        if ρ.1 ∈ Metric.closedBall (0 : ℂ) 1 then |w ρ * liTerm ρ.1 n| else 0 := by
    refine (hw.mul_left C).add (summable_of_ne_finset_zero (s := hfin.toFinset.preimage Subtype.val
      (Set.injOn_of_injective Subtype.val_injective)) fun ρ hρ ↦ ?_)
    have hnot : ρ.1 ∉ Metric.closedBall (0 : ℂ) 1 := fun hmem ↦
      hρ (Finset.mem_preimage.mpr (hfin.mem_toFinset.mpr ⟨hmem, ρ.2⟩))
    simp [hnot]
  refine Summable.of_abs (hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun ρ ↦ ?_)
  by_cases hmem : ρ.1 ∈ Metric.closedBall (0 : ℂ) 1
  · simp only [hmem, ↓reduceIte]
    have : 0 ≤ C * (|w ρ| / (1 + ‖ρ.1‖) ^ 2) := by positivity
    linarith
  · simp only [hmem, ↓reduceIte, add_zero, abs_mul]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
    have hρ0 : ρ.1 ≠ 0 := fun h ↦ hξ0 (by have h' := ρ.2; rw [h] at h'; exact h')
    have hle := abs_liTerm_le hρ0 (hstrip ρ.1 ρ.2) n
    have hinv : 1 + 1 / ‖ρ.1‖ ≤ 2 := by
      have : 1 / ‖ρ.1‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hsq : (1 + ‖ρ.1‖) ^ 2 ≤ 4 * ‖ρ.1‖ ^ 2 := by nlinarith
    have hli : |liTerm ρ.1 n| ≤ C / (1 + ‖ρ.1‖) ^ 2 := by
      calc |liTerm ρ.1 n|
          ≤ ((n : ℝ) + (n : ℝ) ^ 2 * (1 + 1 / ‖ρ.1‖) ^ n) / ‖ρ.1‖ ^ 2 := hle
        _ ≤ ((n : ℝ) + (n : ℝ) ^ 2 * 2 ^ n) / ‖ρ.1‖ ^ 2 := by gcongr
        _ = C / (4 * ‖ρ.1‖ ^ 2) := by simp only [C]; ring
        _ ≤ C / (1 + ‖ρ.1‖) ^ 2 := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    calc |w ρ| * |liTerm ρ.1 n|
        ≤ |w ρ| * (C / (1 + ‖ρ.1‖) ^ 2) := mul_le_mul_of_nonneg_left hli (abs_nonneg _)
      _ = C * (|w ρ| / (1 + ‖ρ.1‖) ^ 2) := by ring

/-- Summability of the multiplicity-weighted Li series for any entire `ξ` of order `< 2`. -/
theorem summable_liTerm {ξ : ℂ → ℂ} {A : ℝ} (hord : OrderLE ξ A) (hdiff : Differentiable ℂ ξ)
    (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0) (n : ℕ) :
    Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ (analyticOrderNatAt ξ ρ.1 : ℝ) * liTerm ρ.1 n := by
  refine summable_weightedLiTerm hdiff hstrip hξ0 ?_ n
  refine (summable_analyticOrderNatAt_div_one_add_norm_sq hord hdiff hA).congr fun ρ ↦ ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]

/-- Summability of the distinct-zero Li series for any entire `ξ` of order `< 2`. -/
theorem summable_liTerm_distinct {ξ : ℂ → ℂ} {A : ℝ} (hord : OrderLE ξ A)
    (hdiff : Differentiable ℂ ξ) (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (n : ℕ) :
    Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ liTerm ρ.1 n := by
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  have hsum := summable_analyticOrderNatAt_div_one_add_norm_sq hord hdiff hA
  have h1 : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ |(1 : ℝ)| / (1 + ‖ρ.1‖) ^ 2 := by
    refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun ρ ↦ ?_
    have hm : (1 : ℝ) ≤ (analyticOrderNatAt ξ ρ.1 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 ρ.2)
    simpa only [abs_one] using div_le_div_of_nonneg_right hm (by positivity)
  simpa only [one_mul] using summable_weightedLiTerm hdiff hstrip hξ0 h1 n

/-! ### Forward direction of Li's criterion -/

/-- **Forward direction (nonnegativity)**: if all zeros of `ξ` lie on `Re ρ = 1 / 2` and `w ≥ 0`,
then `0 ≤ weightedLiCoeff ξ w n` for every `n : ℕ`. -/
theorem weightedLiCoeff_nonneg_of_forall_re_eq_half {ξ : ℂ → ℂ}
    {w : {ρ : ℂ // ξ ρ = 0} → ℝ} (hw_nn : ∀ ρ, 0 ≤ w ρ)
    (hcrit : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re = 1 / 2) (n : ℕ) :
    0 ≤ weightedLiCoeff ξ w n :=
  tsum_nonneg fun ρ ↦ mul_nonneg (hw_nn ρ) (liTerm_nonneg_of_re_eq_half (hcrit ρ.1 ρ.2) n)

/-- **Forward direction (strict positivity)**: if all zeros of `ξ` lie on `Re ρ = 1 / 2`, `w > 0`,
the series is summable, and `ξ` has unbounded zeros, then `0 < weightedLiCoeff ξ w n` for every
`n ≥ 1`. -/
theorem weightedLiCoeff_pos_of_forall_re_eq_half_of_unbounded {ξ : ℂ → ℂ}
    (hdiff : Differentiable ℂ ξ) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0)
    {w : {ρ : ℂ // ξ ρ = 0} → ℝ} (hw_pos : ∀ ρ, 0 < w ρ)
    (hw_sum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ |w ρ| / (1 + ‖ρ.1‖) ^ 2)
    (hunb : ∀ R : ℝ, ∃ ρ : ℂ, ξ ρ = 0 ∧ R < ‖ρ‖)
    (hcrit : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re = 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    0 < weightedLiCoeff ξ w n := by
  obtain ⟨ρ₀, hρ₀, hnorm⟩ := hunb (n : ℝ)
  have hsum := summable_weightedLiTerm hdiff hstrip hξ0 hw_sum n
  have hterm_pos : 0 < w ⟨ρ₀, hρ₀⟩ * liTerm ρ₀ n :=
    mul_pos (hw_pos ⟨ρ₀, hρ₀⟩) (liTerm_pos_of_re_eq_half_of_lt_norm (hcrit ρ₀ hρ₀) hn hnorm)
  have hge : w ⟨ρ₀, hρ₀⟩ * liTerm ρ₀ n ≤ weightedLiCoeff ξ w n :=
    hsum.le_tsum ⟨ρ₀, hρ₀⟩ fun ρ _ ↦
      mul_nonneg (hw_pos ρ).le (liTerm_nonneg_of_re_eq_half (hcrit ρ.1 ρ.2) n)
  exact hterm_pos.trans_le hge

/-! ### Simultaneous Dirichlet approximation via Pigeonhole -/

/-- **Simultaneous Dirichlet approximation (arbitrarily large `n`)**: given a finite family of
angles `θ : S → ℝ` and a lower bound `N₀ ≥ 1`, there exists `n ≥ N₀` such that
`1 / 2 ≤ cos (n · θ i)` for every `i ∈ S`. -/
theorem exists_ge_forall_cos_ge_half {ι : Type*} (S : Finset ι) (θ : ι → ℝ)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ n : ℕ, N₀ ≤ n ∧ ∀ i ∈ S, (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * θ i) := by
  classical
  let Q : ℕ := 8
  let α (i : S) : ℝ := (N₀ : ℝ) * θ i.1 / (2 * Real.pi)
  let box : Fin (Q ^ S.card + 1) → (S → Fin Q) := fun j i ↦
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((j : ℕ) * α i)), by
      have h1 : (Q : ℝ) * Int.fract ((j : ℕ) * α i) < Q := by
        have hf := Int.fract_lt_one ((j : ℕ) * α i)
        have hQ : (0 : ℝ) < Q := by norm_num [Q]
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))).mpr h1⟩
  have hcard : Fintype.card (S → Fin Q) < Fintype.card (Fin (Q ^ S.card + 1)) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hlt_or : (j₁ : ℕ) < j₂ ∨ (j₂ : ℕ) < j₁ :=
    lt_or_gt_of_ne fun h ↦ hne (Fin.ext h)
  obtain ⟨a, b, hab, hbox⟩ : ∃ a b : Fin (Q ^ S.card + 1), (a : ℕ) < b ∧ box a = box b := by
    rcases hlt_or with h | h
    · exact ⟨j₁, j₂, h, heq⟩
    · exact ⟨j₂, j₁, h, heq.symm⟩
  set d : ℕ := (b : ℕ) - (a : ℕ) with hd_def
  have hd_pos : 1 ≤ d := by omega
  refine ⟨d * N₀, Nat.le_mul_of_pos_left N₀ hd_pos, fun i hi ↦ ?_⟩
  let i' : S := ⟨i, hi⟩
  have hbi : (box a i' : ℕ) = (box b i' : ℕ) := congrArg (fun f ↦ (f i' : ℕ)) hbox
  set fa : ℝ := Int.fract ((a : ℕ) * α i')
  set fb : ℝ := Int.fract ((b : ℕ) * α i')
  have hfloor : Nat.floor ((Q : ℝ) * fa) = Nat.floor ((Q : ℝ) * fb) := hbi
  have hdiff_fract : |fb - fa| ≤ 1 / (Q : ℝ) := by
    have hQpos : (0 : ℝ) < Q := by norm_num [Q]
    have ha1 : (Nat.floor ((Q : ℝ) * fa) : ℝ) ≤ (Q : ℝ) * fa :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have ha2 : (Q : ℝ) * fa < (Nat.floor ((Q : ℝ) * fa) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb1 : (Nat.floor ((Q : ℝ) * fb) : ℝ) ≤ (Q : ℝ) * fb :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have hb2 : (Q : ℝ) * fb < (Nat.floor ((Q : ℝ) * fb) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [← hfloor] at hb1 hb2
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hQpos]; nlinarith
    · rw [le_div_iff₀ hQpos]; nlinarith
  set m : ℤ := ⌊(b : ℕ) * α i'⌋ - ⌊(a : ℕ) * α i'⌋
  have hangle : ((d * N₀ : ℕ) : ℝ) * θ i = (m : ℝ) * (2 * Real.pi) + (fb - fa) * (2 * Real.pi) := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hd_cast : (d : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [hd_def, Nat.cast_sub hab.le]
    have hda : (d : ℝ) * α i' = (m : ℝ) + (fb - fa) := by
      have ha_eq : ((a : ℕ) : ℝ) * α i' = (⌊((a : ℕ) : ℝ) * α i'⌋ : ℝ) + fa :=
        (Int.floor_add_fract _).symm
      have hb_eq : ((b : ℕ) : ℝ) * α i' = (⌊((b : ℕ) : ℝ) * α i'⌋ : ℝ) + fb :=
        (Int.floor_add_fract _).symm
      rw [hd_cast, sub_mul, ha_eq, hb_eq]
      simp only [m, Int.cast_sub]
      ring
    have hα : ((d * N₀ : ℕ) : ℝ) * θ i = (d : ℝ) * α i' * (2 * Real.pi) := by
      simp only [α, i', Nat.cast_mul]
      field_simp [hpi]
    rw [hα, hda]
    ring
  rw [hangle, add_comm, Real.cos_add_int_mul_two_pi]
  have hδ : |(fb - fa) * (2 * Real.pi)| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc |fb - fa| * (2 * Real.pi) ≤ (1 / (Q : ℝ)) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hdiff_fract (by positivity)
      _ = Real.pi / 4 := by norm_num [Q]; ring
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos ((fb - fa) * (2 * Real.pi)) := by
    rw [← Real.cos_abs ((fb - fa) * (2 * Real.pi))]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hδ.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδ
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    linarith
  rw [Real.cos_pi_div_four] at hcos_ge
  linarith

/-! ### Converse direction of Li's criterion -/

/-- **Converse of Li's criterion (general weighted form)**: for an entire `ξ` with `ξ(0) ≠ 0`,
zeros in `0 ≤ Re ρ ≤ 1`, reflection across the critical line (every zero with `Re ρ > 1/2` yields
some zero with `Re ρ' < 1/2`), and weights `1 ≤ w(ρ)` with `Σ w(ρ) / (1 + ‖ρ‖)² < ∞`,
nonnegativity `0 ≤ weightedLiCoeff ξ w n` for all `n ≥ 1` forces every zero onto `Re ρ = 1/2`. -/
theorem forall_re_eq_half_of_weightedLiCoeff_nonneg {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0)
    (hpair : ∀ ρ : ℂ, ξ ρ = 0 → 1 / 2 < ρ.re → ∃ ρ' : ℂ, ξ ρ' = 0 ∧ ρ'.re < 1 / 2)
    {w : {ρ : ℂ // ξ ρ = 0} → ℝ} (hw1 : ∀ ρ, 1 ≤ w ρ)
    (hw_sum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ w ρ / (1 + ‖ρ.1‖) ^ 2)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ weightedLiCoeff ξ w n)
    {ρ : ℂ} (hρ : ξ ρ = 0) : ρ.re = 1 / 2 := by
  classical
  have hw_abs : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ |w ρ| / (1 + ‖ρ.1‖) ^ 2 :=
    hw_sum.congr fun ρ ↦ by rw [abs_of_nonneg (zero_le_one.trans (hw1 ρ))]
  by_contra hne
  -- Obtain a zero `ρ₀` with `Re ρ₀ < 1 / 2`, hence `1 < ‖1 − 1 / ρ₀‖`
  obtain ⟨ρ₀, hρ₀, hρ₀_lt⟩ : ∃ ρ₀ : ℂ, ξ ρ₀ = 0 ∧ ρ₀.re < 1 / 2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨ρ, hρ, h⟩
    · exact hpair ρ hρ h
  have hρ₀_ne : ρ₀ ≠ 0 := fun h0 ↦ hξ0 (h0 ▸ hρ₀)
  set r₀ : ℝ := ‖1 - 1 / ρ₀‖
  have hr₀ : 1 < r₀ := one_lt_norm_one_sub_inv_of_re_lt_half hρ₀_ne hρ₀_lt
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  -- All zeros with `‖1 − 1/ρ‖ ≥ (1 + r₀) / 2` lie in a bounded disk, hence are finite
  set B₀ : ℝ := 2 / (r₀ - 1)
  have hfin_B₀ : (Metric.closedBall (0 : ℂ) B₀ ∩ {z : ℂ | ξ z = 0}).Finite :=
    finite_inter_zeros_of_isBounded hdiff h2 Metric.isBounded_closedBall
  let Z₀ : Finset {z : ℂ // ξ z = 0} :=
    hfin_B₀.toFinset.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
  have hρ₀_mem : (⟨ρ₀, hρ₀⟩ : {z : ℂ // ξ z = 0}) ∈ Z₀ := by
    refine Finset.mem_preimage.mpr (hfin_B₀.mem_toFinset.mpr ⟨?_, hρ₀⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : r₀ ≤ 1 + 1 / ‖ρ₀‖ := by
      calc r₀ = ‖1 - 1 / ρ₀‖ := rfl
        _ ≤ ‖(1 : ℂ)‖ + ‖1 / ρ₀‖ := norm_sub_le _ _
        _ = 1 + 1 / ‖ρ₀‖ := by simp
    have hρ₀_pos : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀_ne
    have hsub : r₀ - 1 ≤ 1 / ‖ρ₀‖ := by linarith
    rw [le_div_iff₀ hρ₀_pos] at hsub
    rw [le_div_iff₀ (by linarith : 0 < r₀ - 1)]
    linarith
  have hZ₀_ne : Z₀.Nonempty := ⟨⟨ρ₀, hρ₀⟩, hρ₀_mem⟩
  -- Maximum radius `R = max_{z ∈ Z₀} ‖1 − 1/z‖ ≥ r₀ > 1`
  set R : ℝ := Z₀.sup' hZ₀_ne fun z ↦ ‖1 - 1 / z.1‖
  have hR_ge : r₀ ≤ R := Finset.le_sup' (fun z : {z : ℂ // ξ z = 0} ↦ ‖1 - 1 / z.1‖) hρ₀_mem
  have hR_gt : 1 < R := hr₀.trans_le hR_ge
  -- Finite nonempty maximizing set `S`
  let S : Finset {z : ℂ // ξ z = 0} := Z₀.filter fun z ↦ ‖1 - 1 / z.1‖ = R
  have hS_ne : S.Nonempty := by
    obtain ⟨z, hzZ, hzR⟩ := Finset.exists_mem_eq_sup' hZ₀_ne (fun z ↦ ‖1 - 1 / z.1‖)
    exact ⟨z, Finset.mem_filter.mpr ⟨hzZ, hzR.symm⟩⟩
  have hR_all : ∀ z : {z : ℂ // ξ z = 0}, ‖1 - 1 / z.1‖ ≤ R := fun z ↦ by
    by_cases hz : z ∈ Z₀
    · exact Finset.le_sup' (fun z : {z : ℂ // ξ z = 0} ↦ ‖1 - 1 / z.1‖) hz
    · have hout : B₀ < ‖z.1‖ := by
        by_contra hle
        push Not at hle
        exact hz (Finset.mem_preimage.mpr (hfin_B₀.mem_toFinset.mpr
          ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hle, z.2⟩))
      have hz_pos : 0 < ‖z.1‖ := (div_pos two_pos (by linarith : 0 < r₀ - 1)).trans hout
      have htri : ‖1 - 1 / z.1‖ ≤ 1 + 1 / ‖z.1‖ :=
        (norm_sub_le _ _).trans (by simp)
      have hinv : 1 / ‖z.1‖ < (r₀ - 1) / 2 := by
        rw [div_lt_div_iff₀ hz_pos two_pos]
        have : 2 < ‖z.1‖ * (r₀ - 1) := by
          have := (div_lt_iff₀ (by linarith : 0 < r₀ - 1)).mp hout
          linarith
        linarith
      linarith
  -- Cutoff `M₀ = max 2 (2 / (R - 1))` so `1 + 1 / M₀ ≤ (1 + R) / 2 < R`
  set M₀ : ℝ := max 2 (2 / (R - 1))
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith
  have hfin_M₀ : (Metric.closedBall (0 : ℂ) M₀ ∩ {z : ℂ | ξ z = 0}).Finite :=
    finite_inter_zeros_of_isBounded hdiff h2 Metric.isBounded_closedBall
  let Z_M : Finset {z : ℂ // ξ z = 0} :=
    hfin_M₀.toFinset.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
  have hS_sub_ZM : S ⊆ Z_M := fun z hz ↦ by
    have hzR : ‖1 - 1 / z.1‖ = R := (Finset.mem_filter.mp hz).2
    refine Finset.mem_preimage.mpr (hfin_M₀.mem_toFinset.mpr ⟨?_, z.2⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz0 : z.1 ≠ 0 := fun h0 ↦ hξ0 (by have h' := z.2; rw [h0] at h'; exact h')
    have hz_pos : 0 < ‖z.1‖ := norm_pos_iff.mpr hz0
    have htri : R ≤ 1 + 1 / ‖z.1‖ := by
      rw [← hzR]; exact (norm_sub_le _ _).trans (by simp)
    have h1 : ‖z.1‖ ≤ 1 / (R - 1) := by
      rw [le_div_iff₀ (by linarith : 0 < R - 1)]
      have : R - 1 ≤ 1 / ‖z.1‖ := by linarith
      rw [le_div_iff₀ hz_pos] at this
      linarith
    have h2' : 1 / (R - 1) ≤ 2 / (R - 1) :=
      div_le_div_of_nonneg_right (by norm_num) (by linarith)
    exact h1.trans (h2'.trans (le_max_right _ _))
  -- Middle finite set `U = Z_M \ S`, where every element has `‖1 − 1/z‖ < R`
  let U : Finset {z : ℂ // ξ z = 0} := Z_M \ S
  set R₁ : ℝ :=
    if hU : U.Nonempty then max ((1 + R) / 2) (U.sup' hU fun z ↦ ‖1 - 1 / z.1‖) else (1 + R) / 2
  have hR₁_ge : (1 + R) / 2 ≤ R₁ := by
    simp only [R₁]; split_ifs with hU
    · exact le_max_left _ _
    · exact le_rfl
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_gt1 : 1 < R₁ := by linarith
  have hR₁_lt : R₁ < R := by
    simp only [R₁]; split_ifs with hU
    · refine max_lt (by linarith) ?_
      rw [Finset.sup'_lt_iff]
      intro z hzU
      have hzS : z ∉ S := (Finset.mem_sdiff.mp hzU).2
      refine lt_of_le_of_ne (hR_all z) fun heq ↦ hzS (Finset.mem_filter.mpr ⟨?_, heq⟩)
      -- If `‖1 − 1/z‖ = R ≥ r₀`, then `‖z‖ ≤ B₀`, so `z ∈ Z₀`
      refine Finset.mem_preimage.mpr (hfin_B₀.mem_toFinset.mpr ⟨?_, z.2⟩)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz0 : z.1 ≠ 0 := fun h0 ↦ hξ0 (by have h' := z.2; rw [h0] at h'; exact h')
      have hz_pos : 0 < ‖z.1‖ := norm_pos_iff.mpr hz0
      have htri : R ≤ 1 + 1 / ‖z.1‖ := by
        rw [← heq]; exact (norm_sub_le _ _).trans (by simp)
      have hsub : r₀ - 1 ≤ 1 / ‖z.1‖ := by linarith
      rw [le_div_iff₀ hz_pos] at hsub
      rw [le_div_iff₀ (by linarith : 0 < r₀ - 1)]
      linarith
    · linarith
  have hU_bound : ∀ z ∈ U, ‖1 - 1 / z.1‖ ≤ R₁ := fun z hzU ↦ by
    have hUne : U.Nonempty := ⟨z, hzU⟩
    simp only [R₁, hUne, ↓reduceDIte]
    exact (Finset.le_sup' (fun z : {z : ℂ // ξ z = 0} ↦ ‖1 - 1 / z.1‖) hzU).trans (le_max_right _ _)
  -- Summability of the tail weight `K_tail = ∑'_{z ∉ Z_M} w z / ‖z‖²`
  have htail_sum : Summable fun z : {z : ℂ // ξ z = 0} ↦
      if z ∈ Z_M then (0 : ℝ) else w z / ‖z.1‖ ^ 2 := by
    refine (hw_sum.mul_left 4).of_nonneg_of_le (fun z ↦ by
      split_ifs <;> [exact le_rfl; exact div_nonneg (zero_le_one.trans (hw1 z)) (sq_nonneg _)])
      fun z ↦ ?_
    by_cases hz : z ∈ Z_M
    · simp only [hz, ↓reduceIte]
      exact mul_nonneg (by norm_num) (div_nonneg (zero_le_one.trans (hw1 z)) (sq_nonneg _))
    · simp only [hz, ↓reduceIte]
      have hout : M₀ < ‖z.1‖ := by
        by_contra hle; push Not at hle
        exact hz (Finset.mem_preimage.mpr (hfin_M₀.mem_toFinset.mpr
          ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hle, z.2⟩))
      have hsq : (1 + ‖z.1‖) ^ 2 ≤ 4 * ‖z.1‖ ^ 2 := by nlinarith
      calc w z / ‖z.1‖ ^ 2 = 4 * w z / (4 * ‖z.1‖ ^ 2) := by ring
        _ ≤ 4 * w z / (1 + ‖z.1‖) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith [hw1 z]) (by positivity) hsq
        _ = 4 * (w z / (1 + ‖z.1‖) ^ 2) := by ring
  set c_S : ℝ := ∑ z ∈ S, w z
  have hcS_ge : 1 ≤ c_S := by
    obtain ⟨z₀, hz₀⟩ := hS_ne
    calc (1 : ℝ) ≤ w z₀ := hw1 z₀
      _ ≤ ∑ z ∈ S, w z := Finset.single_le_sum (fun z _ ↦ zero_le_one.trans (hw1 z)) hz₀
  set K_U : ℝ := ∑ z ∈ U, w z
  have hKU_nn : 0 ≤ K_U := Finset.sum_nonneg fun z _ ↦ zero_le_one.trans (hw1 z)
  set K_tail : ℝ := ∑' z : {z : ℂ // ξ z = 0}, if z ∈ Z_M then (0 : ℝ) else w z / ‖z.1‖ ^ 2
  have hKt_nn : 0 ≤ K_tail := tsum_nonneg fun z ↦ by
    split_ifs <;> [exact le_rfl; exact div_nonneg (zero_le_one.trans (hw1 z)) (sq_nonneg _)]
  -- Pick `N₀ ≥ 2` large enough so `(c_S + 2 K_U + 2 K_tail) * n^2 * (R₁ / R)^n < (1 / 2) * c_S`
  set C_all : ℝ := c_S + 2 * K_U + 2 * K_tail
  have hCall_pos : 0 < C_all := by linarith
  have hratio_lt : R₁ / R < 1 := (div_lt_one (by linarith)).mpr hR₁_lt
  have htend := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (div_nonneg hR₁_pos.le (by linarith : (0 : ℝ) ≤ R)) hratio_lt
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * (R₁ / R) ^ n < (1 / 2) * c_S / C_all :=
    htend.eventually (gt_mem_nhds (div_pos (by linarith) hCall_pos))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  -- Simultaneous Dirichlet approximation on `S` with `n ≥ max N₁ 2`
  obtain ⟨n, hn_ge, hcos⟩ :=
    exists_ge_forall_cos_ge_half S (fun z ↦ (1 - 1 / z.1).arg)
      (N₀ := max N₁ 2) (by omega)
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := (le_max_right N₁ 2).trans hn_ge
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ 2).trans hn_ge
  -- Split `weightedLiCoeff ξ w n` into `S`, `U`, and the tail outside `Z_M`
  have hsum_n := summable_weightedLiTerm hdiff hstrip hξ0 hw_abs n
  have h1_sum : Summable fun z : {z : ℂ // ξ z = 0} ↦
      if z ∈ Z_M then w z * liTerm z.1 n else (0 : ℝ) :=
    summable_of_ne_finset_zero (s := Z_M) fun z hz ↦ by simp [hz]
  have h2_sum : Summable fun z : {z : ℂ // ξ z = 0} ↦
      if z ∈ Z_M then (0 : ℝ) else w z * liTerm z.1 n := by
    refine (hsum_n.sub h1_sum).congr fun z ↦ ?_
    by_cases hz : z ∈ Z_M <;> simp [hz]
  have hsplit_all : weightedLiCoeff ξ w n =
      (∑ z ∈ S, w z * liTerm z.1 n) + (∑ z ∈ U, w z * liTerm z.1 n) +
        (∑' z : {z : ℂ // ξ z = 0}, if z ∈ Z_M then (0 : ℝ) else w z * liTerm z.1 n) := by
    have hZM_split : ∑ z ∈ Z_M, w z * liTerm z.1 n =
        (∑ z ∈ S, w z * liTerm z.1 n) + (∑ z ∈ U, w z * liTerm z.1 n) := by
      have hunion : S ∪ U = Z_M := Finset.union_sdiff_of_subset hS_sub_ZM
      rw [← hunion, Finset.sum_union Finset.disjoint_sdiff]
    have htsum_eq : weightedLiCoeff ξ w n =
        (∑ z ∈ Z_M, w z * liTerm z.1 n) +
          ∑' z : {z : ℂ // ξ z = 0}, if z ∈ Z_M then (0 : ℝ) else w z * liTerm z.1 n := by
      have hsum_eq : ∑ z ∈ Z_M, w z * liTerm z.1 n =
          ∑' z : {z : ℂ // ξ z = 0}, if z ∈ Z_M then w z * liTerm z.1 n else 0 := by
        rw [tsum_eq_sum (s := Z_M) fun z hz ↦ by simp [hz]]
        exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]
      rw [weightedLiCoeff, hsum_eq, ← h1_sum.tsum_add h2_sum]
      refine tsum_congr fun z ↦ ?_
      by_cases hz : z ∈ Z_M <;> simp [hz]
    rw [htsum_eq, hZM_split]
  -- Bound 1: maximizing set `S`
  have hS_bound : ∑ z ∈ S, w z * liTerm z.1 n ≤ c_S - (1 / 2) * c_S * R ^ n := by
    have hterm : ∀ z ∈ S, w z * liTerm z.1 n ≤ w z * (1 - (1 / 2) * R ^ n) := fun z hz ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hw1 z))
      have hzR : ‖1 - 1 / z.1‖ = R := (Finset.mem_filter.mp hz).2
      have hpolar : (1 - 1 / z.1) ^ n =
          ((R : ℂ) ^ n) * cexp ((((n : ℝ) * (1 - 1 / z.1).arg : ℝ) : ℂ) * I) := by
        have h1 := (Complex.norm_mul_exp_arg_mul_I (1 - 1 / z.1)).symm
        rw [hzR] at h1
        conv_lhs => rw [h1]
        rw [mul_pow, ← Complex.exp_natCast_mul]
        congr 2
        push_cast
        ring
      have hre_pow : ((1 - 1 / z.1) ^ n).re = R ^ n * Real.cos ((n : ℝ) * (1 - 1 / z.1).arg) := by
        rw [hpolar, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      rw [liTerm, sub_re, one_re, hre_pow]
      have hRnn : 0 ≤ R ^ n := pow_nonneg (by linarith) n
      nlinarith [hcos z hz]
    calc ∑ z ∈ S, w z * liTerm z.1 n
        ≤ ∑ z ∈ S, w z * (1 - (1 / 2) * R ^ n) := Finset.sum_le_sum hterm
      _ = (∑ z ∈ S, w z) * (1 - (1 / 2) * R ^ n) := (Finset.sum_mul _ _ _).symm
      _ = c_S - (1 / 2) * c_S * R ^ n := by ring
  -- Bound 2: finite middle set `U`
  have hU_sum_bound : ∑ z ∈ U, w z * liTerm z.1 n ≤ 2 * K_U * R₁ ^ n := by
    have hR1n : (1 : ℝ) ≤ R₁ ^ n := one_le_pow₀ hR₁_gt1.le
    have hterm : ∀ z ∈ U, w z * liTerm z.1 n ≤ w z * (2 * R₁ ^ n) := fun z hz ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hw1 z))
      have h1 : liTerm z.1 n ≤ 1 + R₁ ^ n := by
        unfold liTerm
        simp only [sub_re, one_re]
        have habs : |((1 - 1 / z.1) ^ n).re| ≤ R₁ ^ n :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hU_bound z hz) n)
        linarith [(abs_le.mp habs).1]
      linarith
    calc ∑ z ∈ U, w z * liTerm z.1 n
        ≤ ∑ z ∈ U, w z * (2 * R₁ ^ n) := Finset.sum_le_sum hterm
      _ = (∑ z ∈ U, w z) * (2 * R₁ ^ n) := (Finset.sum_mul _ _ _).symm
      _ = 2 * K_U * R₁ ^ n := by ring
  -- Bound 3: infinite tail outside `Z_M`
  have htail_bound :
      (∑' z : {z : ℂ // ξ z = 0}, if z ∈ Z_M then (0 : ℝ) else w z * liTerm z.1 n) ≤
        2 * K_tail * (n : ℝ) ^ 2 * R₁ ^ n := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hR1n : (1 : ℝ) ≤ R₁ ^ n := one_le_pow₀ hR₁_gt1.le
    have hdom_tail : Summable fun z : {z : ℂ // ξ z = 0} ↦
        (2 * (n : ℝ) ^ 2 * R₁ ^ n) * (if z ∈ Z_M then (0 : ℝ) else w z / ‖z.1‖ ^ 2) :=
      htail_sum.mul_left _
    have hle : (∑' z : {z : ℂ // ξ z = 0}, if z ∈ Z_M then (0 : ℝ) else w z * liTerm z.1 n) ≤
        ∑' z : {z : ℂ // ξ z = 0},
          (2 * (n : ℝ) ^ 2 * R₁ ^ n) * (if z ∈ Z_M then (0 : ℝ) else w z / ‖z.1‖ ^ 2) := by
      refine h2_sum.tsum_le_tsum (fun z ↦ ?_) hdom_tail
      by_cases hz : z ∈ Z_M
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        have hout : M₀ < ‖z.1‖ := by
          by_contra hle; push Not at hle
          exact hz (Finset.mem_preimage.mpr (hfin_M₀.mem_toFinset.mpr
            ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hle, z.2⟩))
        have hz0 : z.1 ≠ 0 := fun h0 ↦ hξ0 (by have h' := z.2; rw [h0] at h'; exact h')
        have hinv : 1 + 1 / ‖z.1‖ ≤ R₁ := by
          have h1 : 2 / (R - 1) < ‖z.1‖ := (le_max_right _ _).trans_lt hout
          have h2' : 1 / ‖z.1‖ ≤ (R - 1) / 2 := by
            rw [div_le_div_iff₀ (norm_pos_iff.mpr hz0) two_pos]
            have := (div_lt_iff₀ (by linarith : 0 < R - 1)).mp h1
            linarith
          linarith
        have hli : liTerm z.1 n ≤ 2 * (n : ℝ) ^ 2 * R₁ ^ n / ‖z.1‖ ^ 2 := by
          calc liTerm z.1 n ≤ |liTerm z.1 n| := le_abs_self _
            _ ≤ ((n : ℝ) + (n : ℝ) ^ 2 * (1 + 1 / ‖z.1‖) ^ n) / ‖z.1‖ ^ 2 :=
                abs_liTerm_le hz0 (hstrip z.1 z.2) n
            _ ≤ ((n : ℝ) + (n : ℝ) ^ 2 * R₁ ^ n) / ‖z.1‖ ^ 2 := by gcongr
            _ ≤ (2 * (n : ℝ) ^ 2 * R₁ ^ n) / ‖z.1‖ ^ 2 := by
                refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                nlinarith
        calc w z * liTerm z.1 n
            ≤ w z * (2 * (n : ℝ) ^ 2 * R₁ ^ n / ‖z.1‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hli (zero_le_one.trans (hw1 z))
          _ = 2 * (n : ℝ) ^ 2 * R₁ ^ n * (w z / ‖z.1‖ ^ 2) := by ring
    rw [tsum_mul_left] at hle
    linarith
  -- Combine all three bounds for the contradiction `weightedLiCoeff ξ w n < 0`
  have hRn_pos : 0 < R ^ n := pow_pos (by linarith) n
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hR1_ge1 : (1 : ℝ) ≤ R₁ ^ n := one_le_pow₀ hR₁_gt1.le
  have hsmall : C_all * (n : ℝ) ^ 2 * R₁ ^ n < (1 / 2) * c_S * R ^ n := by
    have h1 := hN₁ n hnN₁
    rw [div_pow] at h1
    have h2' : (n : ℝ) ^ 2 * (R₁ ^ n / R ^ n) * C_all < (1 / 2) * c_S :=
      (lt_div_iff₀ hCall_pos).mp h1
    have h3' : C_all * (n : ℝ) ^ 2 * R₁ ^ n / R ^ n < (1 / 2) * c_S := by
      convert h2' using 1; ring
    exact (div_lt_iff₀ hRn_pos).mp h3'
  have hneg : weightedLiCoeff ξ w n < 0 := by
    have hcS_le : c_S ≤ c_S * (n : ℝ) ^ 2 * R₁ ^ n := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * R₁ ^ n := by nlinarith
      nlinarith
    have hKU_le : 2 * K_U * R₁ ^ n ≤ 2 * K_U * (n : ℝ) ^ 2 * R₁ ^ n := by
      have : 0 ≤ 2 * K_U * R₁ ^ n := by positivity
      nlinarith
    have hsum_le : c_S + 2 * K_U * R₁ ^ n + 2 * K_tail * (n : ℝ) ^ 2 * R₁ ^ n ≤
        C_all * (n : ℝ) ^ 2 * R₁ ^ n := by
      simp only [C_all]; linarith
    linarith [hsplit_all, hS_bound, hU_sum_bound, htail_bound, hsum_le, hsmall]
  exact not_lt_of_ge (hpos n hn1) hneg

/-! ### Reflection helpers and packaged equivalences (multiplicity-weighted & distinct-zero) -/

/-- Zero symmetry `m_{1 − ρ} = m_ρ` supplies the pairing hypothesis of Li's converse. -/
theorem pair_of_analyticOrderNatAt_one_sub {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ) :
    ∀ ρ : ℂ, ξ ρ = 0 → 1 / 2 < ρ.re → ∃ ρ' : ℂ, ξ ρ' = 0 ∧ ρ'.re < 1 / 2 := by
  intro ρ hρ hgt
  refine ⟨1 - ρ, ?_, by simp only [sub_re, one_re]; linarith⟩
  have hm := analyticOrderNatAt_ne_zero_of_eq_zero hdiff (ne_zero_two_of_zeros_in_Icc hstrip) hρ
  rw [← hsym] at hm
  by_contra hne
  have : analyticOrderAt ξ (1 - ρ) = 0 := (hdiff.analyticAt _).analyticOrderAt_eq_zero.mpr hne
  exact hm (by simp [analyticOrderNatAt, this])

/-- Conjugate zero symmetry `m_{1 − ρ̄} = m_ρ` supplies the pairing hypothesis of Li's converse. -/
theorem pair_of_analyticOrderNatAt_one_sub_conj {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - conj ρ) = analyticOrderNatAt ξ ρ) :
    ∀ ρ : ℂ, ξ ρ = 0 → 1 / 2 < ρ.re → ∃ ρ' : ℂ, ξ ρ' = 0 ∧ ρ'.re < 1 / 2 := by
  intro ρ hρ hgt
  refine ⟨1 - conj ρ, ?_, by simp only [sub_re, one_re, conj_re]; linarith⟩
  have hm := analyticOrderNatAt_ne_zero_of_eq_zero hdiff (ne_zero_two_of_zeros_in_Icc hstrip) hρ
  rw [← hsym] at hm
  by_contra hne
  have : analyticOrderAt ξ (1 - conj ρ) = 0 :=
    (hdiff.analyticAt _).analyticOrderAt_eq_zero.mpr hne
  exact hm (by simp [analyticOrderNatAt, this])

/-- **Generic multiplicity-weighted Li equivalence (nonnegativity form)**: under `OrderLE ξ A`
(`A < 2`), `ξ(0) ≠ 0`, strip containment `0 ≤ Re ρ ≤ 1`, and critical-line pairing, all zeros of
`ξ` lie on `Re ρ = 1 / 2` if and only if `0 ≤ liCoeff ξ n` for all `n ≥ 1`. -/
theorem forall_re_eq_half_iff_liCoeff_nonneg {ξ : ℂ → ℂ} {A : ℝ} (hord : OrderLE ξ A)
    (hdiff : Differentiable ℂ ξ) (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0)
    (hpair : ∀ ρ : ℂ, ξ ρ = 0 → 1 / 2 < ρ.re → ∃ ρ' : ℂ, ξ ρ' = 0 ∧ ρ'.re < 1 / 2) :
    (∀ ρ : ℂ, ξ ρ = 0 → ρ.re = 1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff ξ n := by
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  refine ⟨fun hcrit n _ ↦
    weightedLiCoeff_nonneg_of_forall_re_eq_half (fun _ ↦ Nat.cast_nonneg _) hcrit n,
    fun hpos ρ hρ ↦ forall_re_eq_half_of_weightedLiCoeff_nonneg hdiff hstrip hξ0 hpair
      (fun z ↦ by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 z.2))
      (summable_analyticOrderNatAt_div_one_add_norm_sq hord hdiff hA) hpos hρ⟩

/-- **Generic multiplicity-weighted Li equivalence (strict positivity form)**: when `ξ` also has
unbounded zeros, all zeros lie on `Re ρ = 1 / 2` if and only if `0 < liCoeff ξ n` for all
`n ≥ 1`. -/
theorem forall_re_eq_half_iff_liCoeff_pos {ξ : ℂ → ℂ} {A : ℝ} (hord : OrderLE ξ A)
    (hdiff : Differentiable ℂ ξ) (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0)
    (hpair : ∀ ρ : ℂ, ξ ρ = 0 → 1 / 2 < ρ.re → ∃ ρ' : ℂ, ξ ρ' = 0 ∧ ρ'.re < 1 / 2)
    (hunb : ∀ R : ℝ, ∃ ρ : ℂ, ξ ρ = 0 ∧ R < ‖ρ‖) :
    (∀ ρ : ℂ, ξ ρ = 0 → ρ.re = 1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff ξ n := by
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  refine ⟨fun hcrit n hn ↦ ?_, fun hpos ↦
    (forall_re_eq_half_iff_liCoeff_nonneg hord hdiff hA hstrip hξ0 hpair).mpr
      fun n hn ↦ (hpos n hn).le⟩
  refine weightedLiCoeff_pos_of_forall_re_eq_half_of_unbounded hdiff hstrip hξ0
    (fun z ↦ by
      exact_mod_cast Nat.pos_of_ne_zero (analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 z.2))
    ?_ hunb hcrit hn
  refine (summable_analyticOrderNatAt_div_one_add_norm_sq hord hdiff hA).congr fun ρ ↦ ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]

/-- **Generic distinct-zero Li equivalence (strict positivity form, Bombieri–Lagarias)**: when `ξ`
has unbounded zeros, all zeros lie on `Re ρ = 1 / 2` if and only if `0 < liCoeffDistinct ξ n` for
all `n ≥ 1`. -/
theorem forall_re_eq_half_iff_liCoeffDistinct_pos {ξ : ℂ → ℂ} {A : ℝ} (hord : OrderLE ξ A)
    (hdiff : Differentiable ℂ ξ) (hA : A < 2) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0)
    (hpair : ∀ ρ : ℂ, ξ ρ = 0 → 1 / 2 < ρ.re → ∃ ρ' : ℂ, ξ ρ' = 0 ∧ ρ'.re < 1 / 2)
    (hunb : ∀ R : ℝ, ∃ ρ : ℂ, ξ ρ = 0 ∧ R < ‖ρ‖) :
    (∀ ρ : ℂ, ξ ρ = 0 → ρ.re = 1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffDistinct ξ n := by
  have h2 := ne_zero_two_of_zeros_in_Icc hstrip
  have h1sum : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ (1 : ℝ) / (1 + ‖ρ.1‖) ^ 2 := by
    refine (summable_analyticOrderNatAt_div_one_add_norm_sq hord hdiff hA).of_nonneg_of_le
      (fun _ ↦ by positivity) fun ρ ↦ ?_
    have hm : (1 : ℝ) ≤ (analyticOrderNatAt ξ ρ.1 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 ρ.2)
    exact div_le_div_of_nonneg_right hm (by positivity)
  refine ⟨fun hcrit n hn ↦
    weightedLiCoeff_pos_of_forall_re_eq_half_of_unbounded hdiff hstrip hξ0
      (fun _ ↦ zero_lt_one) (by simpa only [abs_one] using h1sum) hunb hcrit hn,
    fun hpos ρ hρ ↦ forall_re_eq_half_of_weightedLiCoeff_nonneg hdiff hstrip hξ0 hpair
      (fun _ ↦ le_rfl) h1sum (fun n hn ↦ (hpos n hn).le) hρ⟩

/-! ### Stage L1: Digamma lower bound and zero unboundedness from `logDeriv` -/

/-- Elementary lower bound `log (N + 1) ≤ Σ_{k=0}^{N-1} 1 / (k + 1)`. -/
theorem log_nat_add_one_le_sum_inv (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) ≤
        1 / ((n : ℝ) + 1) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← Real.log_div hn2.ne' hn1.ne']
      calc Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1))
          ≤ (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
        _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp; ring
    linarith

/-- Lower bound for `Re ψ(N + a)` from Gauss's series: for `0 < a` and `1 ≤ N`,
`log (N + 1) − 1 − γ ≤ Re ψ(N + a)`. -/
theorem re_digamma_nat_add_ge {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant ≤
      (Complex.digamma ((N : ℂ) + a)).re := by
  have hne : ∀ m : ℕ, ((N : ℂ) + a) ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, ofReal_re, neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.digamma_eq_gaussSeries hne]
  have hsum := summable_gaussSeries ((N : ℂ) + a)
  have hre_sum : Summable fun n : ℕ ↦
      (1 / ((n : ℂ) + 1) - 1 / (((N : ℂ) + a) + n)).re :=
    Complex.reCLM.summable hsum
  have hre_eq : (-(Real.eulerMascheroniConstant : ℂ) +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((N : ℂ) + a) + n))).re =
      -Real.eulerMascheroniConstant +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((N : ℝ) + a + n)) := by
    rw [add_re, neg_re, ofReal_re]
    congr 1
    change Complex.reCLM (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((N : ℂ) + a) + n))) = _
    rw [Complex.reCLM.map_tsum hsum]
    refine tsum_congr fun n ↦ ?_
    have h1 : (1 / ((n : ℂ) + 1) : ℂ) = (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) := by push_cast; rfl
    have h2 : (1 / (((N : ℂ) + a) + n) : ℂ) = (((1 / ((N : ℝ) + a + n) : ℝ)) : ℂ) := by
      push_cast; rfl
    simp only [Complex.reCLM_apply, sub_re, h1, h2, ofReal_re]
  rw [hre_eq]
  have hterm_nn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((N : ℝ) + a + n) := fun n ↦ by
    rw [sub_nonneg]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hre_sum' : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((N : ℝ) + a + n) := by
    refine hre_sum.congr fun n ↦ ?_
    have h1 : (1 / ((n : ℂ) + 1) : ℂ) = (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) := by push_cast; rfl
    have h2 : (1 / (((N : ℂ) + a) + n) : ℂ) = (((1 / ((N : ℝ) + a + n) : ℝ)) : ℂ) := by
      push_cast; rfl
    simp only [sub_re, h1, h2, ofReal_re]
  have hpart : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((N : ℝ) + a + n)) ≤
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((N : ℝ) + a + n)) :=
    hre_sum'.sum_le_tsum (Finset.range N) fun n _ ↦ hterm_nn n
  have hsecond : ∑ n ∈ Finset.range N, 1 / ((N : ℝ) + a + n) ≤ 1 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    calc ∑ n ∈ Finset.range N, 1 / ((N : ℝ) + a + n)
        ≤ ∑ _n ∈ Finset.range N, 1 / (N : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ one_div_le_one_div_of_le hNpos ?_
          linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hNpos.ne']
  rw [Finset.sum_sub_distrib] at hpart
  linarith [log_nat_add_one_le_sum_inv N]

/-- **Generic stage L1 (unbounded zeros from unbounded `logDeriv`)**: if `F` is entire of order
`≤ 1` with `F(0) ≠ 0` and `‖logDeriv F σ‖` is unbounded for arbitrarily large real `σ`, then `F`
has zeros of arbitrarily large norm (in particular, infinitely many zeros). -/
theorem unbounded_zeros_of_unbounded_logDeriv {F : ℂ → ℂ} (hord : OrderLE F 1)
    (hdiff : Differentiable ℂ F) (hF0 : F 0 ≠ 0)
    (hunb : ∀ R₀ M : ℝ, ∃ σ : ℝ, R₀ < σ ∧ F σ ≠ 0 ∧ M < ‖logDeriv F σ‖) :
    ∀ R : ℝ, ∃ ρ : ℂ, F ρ = 0 ∧ R < ‖ρ‖ := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨R, hR⟩ := hnot
  -- Every zero lies in `closedBall 0 (max R 1)`, so the divisor support is finite
  set R' : ℝ := max R 1
  have hsupp_fin : ((MeromorphicOn.divisor F univ).support : Set ℂ).Finite := by
    have hsub : (MeromorphicOn.divisor F univ).support ⊆
        Metric.closedBall (0 : ℂ) R' ∩ Function.support (MeromorphicOn.divisor F univ) := by
      intro ρ hρ
      refine ⟨?_, hρ⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR ρ ((hdiff.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero hρ)).trans
        (le_max_left _ _)
    exact (MeromorphicOn.divisor_finite_inter_support (f := F) Metric.isBounded_closedBall
      (subset_univ _)).subset hsub
  let Z : Finset (MeromorphicOn.divisor F univ).support :=
    hsupp_fin.toFinset.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
  have hZ_all : ∀ ρ : (MeromorphicOn.divisor F univ).support, ρ ∈ Z := fun ρ ↦
    Finset.mem_preimage.mpr (hsupp_fin.mem_toFinset.mpr ρ.2)
  set B : ℝ := ‖logDeriv F 0‖ +
    ∑ ρ ∈ Z, ((MeromorphicOn.divisor F univ ρ).toNat : ℝ) * (1 + 1 / ‖(ρ : ℂ)‖)
  obtain ⟨σ, hσ_gt, hFσ, hlog_gt⟩ := hunb (R' + 1) B
  rw [hord.logDeriv_eq_add_tsum hdiff hF0 hFσ] at hlog_gt
  rw [tsum_eq_sum (s := Z) fun ρ hρ ↦ absurd (hZ_all ρ) hρ] at hlog_gt
  have hle : ‖logDeriv F 0 + ∑ ρ ∈ Z,
      ((MeromorphicOn.divisor F univ ρ).toNat : ℂ) * (1 / ((σ : ℂ) - ρ) + 1 / ρ)‖ ≤ B := by
    calc ‖logDeriv F 0 + ∑ ρ ∈ Z,
            ((MeromorphicOn.divisor F univ ρ).toNat : ℂ) * (1 / ((σ : ℂ) - ρ) + 1 / ρ)‖
        ≤ ‖logDeriv F 0‖ + ∑ ρ ∈ Z,
            ‖((MeromorphicOn.divisor F univ ρ).toNat : ℂ) * (1 / ((σ : ℂ) - ρ) + 1 / ρ)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ B := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun ρ _ ↦ ?_)
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hρ_le : ‖(ρ : ℂ)‖ ≤ R' :=
            (hR ρ ((hdiff.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero ρ.2)).trans
              (le_max_left _ _)
          have hσ_pos : 0 < σ := by linarith [le_max_right R 1]
          have hdist : 1 ≤ ‖(σ : ℂ) - ρ‖ := by
            have htri := norm_sub_norm_le (σ : ℂ) (ρ : ℂ)
            rw [Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at htri
            linarith
          have h1 : ‖1 / ((σ : ℂ) - ρ)‖ ≤ 1 := by
            rw [norm_div, norm_one]
            exact div_le_one_of_le₀ hdist (by linarith)
          calc ‖1 / ((σ : ℂ) - ρ) + 1 / (ρ : ℂ)‖
              ≤ ‖1 / ((σ : ℂ) - ρ)‖ + ‖1 / (ρ : ℂ)‖ := norm_add_le _ _
            _ ≤ 1 + 1 / ‖(ρ : ℂ)‖ := by
                have h2 : ‖1 / (ρ : ℂ)‖ = 1 / ‖(ρ : ℂ)‖ := by rw [norm_div, norm_one]
                linarith
  linarith

end TauTrack.LiCriterionGRH

