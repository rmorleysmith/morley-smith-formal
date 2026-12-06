module

public import TauTrack.HeckeCharacters.GaussPsiSquared
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# `L(χ₄, σ)` and `L(ψ², σ)` do not vanish at real `σ`: positivity of the theta series

`θ₄(t) = ∑_{α ∈ ℤ[i]} α⁴ e^{−πt|α|²}` (`gaussTheta 4 t`) and
`N₄(t) = ∑_{α ∈ ℤ[i]} |α|⁴ e^{−πt|α|²}` (`gaussAbs t`).

The four units `1, i, −1, −i` have `α⁴ = 1`; every other non-zero Gaussian integer has
`|α|² ≥ 2`. So the units dominate `θ₄(t)` for `t ≥ 1`, and theta inversion carries this to `t < 1`.

* `gaussAbs_le`: `N₄(t) ≤ e^{−π(t−1)} N₄(1)` for `t ≥ 1`.
* `gaussAbs_one_lt`: **`N₄(1) < 8 e^{−π}`** (numerically `0.2029881… < 0.3457113…`). The proof
  bounds the term at `a + bi ≠ 0` by `5 e^{−π} 5^{−|a|−|b|}` (`gaussAbs_term_le`, from
  `n² ≤ 4^{n−1}` and `e^π ≥ 20`) and sums the geometric series over `ℤ²`
  (`hasSum_fifthPow_mul`): `N₄(1) ≤ (25/4) e^{−π}`.
* `eight_mul_exp_le`: `8 e^{−πt} ≤ Re θ₄(t) + N₄(t)` for `t > 0` (the terms
  `(Re α⁴ + |α|⁴) e^{−πt|α|²}` are non-negative and equal `2 e^{−πt}` at each unit).
* `re_gaussTheta_four_pos`: **`Re θ₄(t) > 0` for every `t > 0`** (`t ≥ 1` from the three bounds;
  `t < 1` from `θ₄(1/t) = t⁵ θ₄(t)`).
* `re_completedGaussL_four_pos`: **`Re Λ₄(σ) > 0` for every real `σ`**, since
  `Λ₄(σ) = ∫₀^∞ t^{σ−1} θ₄(t) dt`. So `L(χ₄, s)` has no real zero other than the trivial zeros at
  `s = 0, −1, −2, …`; in particular the central value `Λ₄(5/2)` is not `0`
  (`completedGaussL_four_central_ne_zero`).
* `completedPsiSqL_ofReal_ne_zero`, `completedPsiSqL_three_ne_zero`: the continuation
  `(1 + 4 · 2^{−s}) Λ₄(s)` of `π^{−s} Γ(s) L(ψ², s)` does not vanish at real `s`; in particular
  **`L(ψ², 3) ≠ 0`**, the value on the edge `Re s = 3` of the critical strip `2 < Re s < 3`.

The argument is special to real `s`: it says nothing about `L(ψ², 3 + iτ)` with `τ ≠ 0`. That is
the theorem of Hadamard and de la Vallée Poussin for this Hecke character, classically proved
with Mertens's inequality `3 + 4 cos θ + cos 2θ ≥ 0`.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real

namespace TauTrack.HeckeCharacters

/-! ## The four units -/

theorem one_mem_gaussLat : (1 : ℂ) ∈ gaussLat := mem_gaussLat.mpr ⟨1, 0, by simp⟩

theorem I_pow_mem_gaussLat (k : ℕ) : I ^ k ∈ gaussLat := by
  induction k with
  | zero => simpa using one_mem_gaussLat
  | succ k ih =>
    rw [pow_succ']
    exact I_mul_mem_gaussLat ih

/-- **The four units `1, i, −1, −i` of `ℤ[i]`**, as lattice points. -/
noncomputable def gaussUnit (k : Fin 4) : gaussLat := ⟨I ^ (k : ℕ), I_pow_mem_gaussLat k⟩

theorem gaussUnit_injective : Function.Injective gaussUnit := fun a b h ↦
  Fin.ext (Complex.isPrimitiveRoot_I.pow_inj a.2 b.2 (congrArg Subtype.val h))

theorem norm_gaussUnit (k : Fin 4) : ‖(gaussUnit k : ℂ)‖ = 1 := by
  change ‖I ^ (k : ℕ)‖ = 1
  rw [norm_pow, norm_I, one_pow]

theorem gaussUnit_pow_four (k : Fin 4) : (gaussUnit k : ℂ) ^ 4 = 1 := by
  change (I ^ (k : ℕ)) ^ 4 = 1
  rw [← pow_mul, mul_comm, pow_mul, I_pow_four, one_pow]

/-! ## The theta series with absolute values -/

/-- **`N₄(t) = ∑_α |α|⁴ e^{−πt|α|²}`** over the Gaussian integers. -/
noncomputable def gaussAbs (t : ℝ) : ℝ :=
  ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ 4 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t)

theorem hasSum_gaussAbs {t : ℝ} (ht : 0 < t) :
    HasSum (fun ℓ : gaussLat ↦ ‖(ℓ : ℂ)‖ ^ 4 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t)) (gaussAbs t) :=
  (summable_norm_gaussTerm 4 ht).hasSum

/-- `N₄(t) ≤ e^{−π(t−1)} N₄(1)` for `t ≥ 1`: every non-zero `α` has `|α| ≥ 1`. -/
theorem gaussAbs_le {t : ℝ} (ht : 1 ≤ t) :
    gaussAbs t ≤ Real.exp (-π * (t - 1)) * gaussAbs 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hs := summable_norm_gaussTerm 4 ht0
  have h1 := summable_norm_gaussTerm 4 one_pos
  calc gaussAbs t
      ≤ ∑' ℓ : gaussLat, Real.exp (-π * (t - 1)) *
          (‖(ℓ : ℂ)‖ ^ 4 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1)) := by
        refine hs.tsum_le_tsum (fun ℓ ↦ ?_) (h1.mul_left _)
        by_cases h0 : (ℓ : ℂ) = 0
        · rw [h0, norm_zero, zero_pow (by norm_num), zero_mul, zero_mul, mul_zero]
        · have hle : 1 ≤ ‖(ℓ : ℂ)‖ := one_le_norm_of_ne_zero ℓ.2 h0
          have he : Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) ≤
              Real.exp (-π * (t - 1)) * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hsq : 1 ≤ ‖(ℓ : ℂ)‖ ^ 2 := by nlinarith
            nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht),
              mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hsq)]
          calc ‖(ℓ : ℂ)‖ ^ 4 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t)
              ≤ ‖(ℓ : ℂ)‖ ^ 4 *
                  (Real.exp (-π * (t - 1)) * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1)) :=
                mul_le_mul_of_nonneg_left he (by positivity)
            _ = _ := by ring
    _ = _ := tsum_mul_left

/-! ## The numeric inequality `N₄(1) < 8 e^{−π}` -/

/-- `e^π ≥ 20` (from `e > 2.718` and `π > 3`). -/
theorem twenty_le_exp_pi : (20 : ℝ) ≤ Real.exp π := by
  have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    rw [h3]
    calc (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  exact h20.trans (Real.exp_le_exp.mpr Real.pi_gt_three.le)

theorem exp_neg_pi_le : Real.exp (-π) ≤ 1 / 20 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) twenty_le_exp_pi

/-- `(k + 1)² ≤ 4^k`. -/
theorem succ_sq_le_four_pow (k : ℕ) : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast at ih ⊢
    rw [pow_succ (4 : ℝ) k]
    nlinarith

/-- **The term at norm `n = k + 1`**: `n² e^{−πn} ≤ e^{−π} 5^{−k}`, from `n² ≤ 4^k` and
`e^{−π} ≤ 1/20`. This uses that `n` is an integer; it fails at `n = 3/2`. -/
theorem sq_mul_exp_le (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-π * ((k + 1 : ℕ) : ℝ)) ≤
      Real.exp (-π) * (1 / 5 : ℝ) ^ k := by
  have hE : 0 < Real.exp (-π) := Real.exp_pos _
  have hsplit : Real.exp (-π * ((k + 1 : ℕ) : ℝ)) = Real.exp (-π) * Real.exp (-π) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hpow : Real.exp (-π) ^ k ≤ (1 / 20 : ℝ) ^ k := pow_le_pow_left₀ hE.le exp_neg_pi_le k
  rw [hsplit]
  calc ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-π) * Real.exp (-π) ^ k)
      = Real.exp (-π) * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-π) ^ k) := by ring
    _ ≤ Real.exp (-π) * (4 ^ k * (1 / 20 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (succ_sq_le_four_pow k) hpow (by positivity) (by positivity)) hE.le
    _ = Real.exp (-π) * (1 / 5 : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num

/-- Pairs of integers as lattice points: `(a, b) ↦ a + b i`. -/
noncomputable def gaussPairEquiv : ℤ × ℤ ≃ gaussLat :=
  Equiv.ofBijective (fun p ↦ ⟨(p.1 : ℂ) + p.2 * I, mem_gaussLat.mpr ⟨p.1, p.2, rfl⟩⟩)
    ⟨fun p q h ↦ by
      have h' : (p.1 : ℂ) + p.2 * I = (q.1 : ℂ) + q.2 * I := congrArg Subtype.val h
      have hre := congrArg Complex.re h'
      have him := congrArg Complex.im h'
      simp at hre him
      exact Prod.ext hre him, fun ℓ ↦ by
      obtain ⟨a, b, hab⟩ := mem_gaussLat.mp ℓ.2
      exact ⟨(a, b), Subtype.ext hab.symm⟩⟩

theorem norm_sq_gaussPair (p : ℤ × ℤ) :
    ‖(gaussPairEquiv p : ℂ)‖ ^ 2 = ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
  change ‖(p.1 : ℂ) + p.2 * I‖ ^ 2 = _
  rw [Complex.sq_norm, ← ofReal_intCast p.1, ← ofReal_intCast p.2, normSq_add_mul_I]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem gaussAbs_term_pair (p : ℤ × ℤ) :
    ‖(gaussPairEquiv p : ℂ)‖ ^ 4 * Real.exp (-π * ‖(gaussPairEquiv p : ℂ)‖ ^ 2 * 1) =
      ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-π * ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) := by
  have h4 : ‖(gaussPairEquiv p : ℂ)‖ ^ 4 = (‖(gaussPairEquiv p : ℂ)‖ ^ 2) ^ 2 := by ring
  rw [h4, norm_sq_gaussPair, mul_one]

/-- The geometric weight `5^{−|a|}` on the integers. -/
noncomputable def fifthPow (a : ℤ) : ℝ := (1 / 5 : ℝ) ^ a.natAbs

theorem fifthPow_nonneg (a : ℤ) : 0 ≤ fifthPow a := by
  unfold fifthPow
  positivity

/-- `∑_{a ∈ ℤ} 5^{−|a|} = 3/2`. -/
theorem hasSum_fifthPow : HasSum fifthPow (3 / 2) := by
  have h0 : HasSum (fun n : ℕ ↦ (1 / 5 : ℝ) ^ n) (5 / 4) := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    norm_num
  have h1 : HasSum (fun n : ℕ ↦ fifthPow (n : ℤ)) (5 / 4) := by
    simpa only [fifthPow, Int.natAbs_natCast] using h0
  have h2 : HasSum (fun n : ℕ ↦ fifthPow (-((n : ℤ) + 1))) (1 / 4) := by
    have hfun : (fun n : ℕ ↦ fifthPow (-((n : ℤ) + 1))) =
        fun n : ℕ ↦ (1 / 5 : ℝ) * (1 / 5 : ℝ) ^ n := by
      funext n
      have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [fifthPow, hn, pow_succ']
    rw [hfun]
    convert h0.mul_left (1 / 5 : ℝ) using 1
    norm_num
  convert HasSum.of_nat_of_neg_add_one h1 h2 using 1
  norm_num

/-- `∑_{(a, b) ∈ ℤ²} 5^{−|a|−|b|} = 9/4`. -/
theorem hasSum_fifthPow_mul : HasSum (fun p : ℤ × ℤ ↦ fifthPow p.1 * fifthPow p.2) (9 / 4) := by
  have h := hasSum_fifthPow.mul hasSum_fifthPow
    (hasSum_fifthPow.summable.mul_of_nonneg hasSum_fifthPow.summable fifthPow_nonneg
      fifthPow_nonneg)
  convert h using 1
  norm_num

/-- The term of `N₄(1)` at `a + b i ≠ 0` is at most `5 e^{−π} 5^{−|a|−|b|}`, and it is `0` at
`0`. -/
theorem gaussAbs_term_le (p : ℤ × ℤ) :
    ‖(gaussPairEquiv p : ℂ)‖ ^ 4 * Real.exp (-π * ‖(gaussPairEquiv p : ℂ)‖ ^ 2 * 1) ≤
      5 * Real.exp (-π) * (fifthPow p.1 * fifthPow p.2) -
        (if p = 0 then 5 * Real.exp (-π) else 0) := by
  rw [gaussAbs_term_pair]
  by_cases hp : p = 0
  · subst hp
    simp [fifthPow]
  · rw [ite_eq_right hp, sub_zero]
    have hm1 : 1 ≤ p.1.natAbs + p.2.natAbs := by
      by_contra h
      have h0 : p.1.natAbs = 0 ∧ p.2.natAbs = 0 := by omega
      exact hp (Prod.ext (Int.natAbs_eq_zero.mp h0.1) (Int.natAbs_eq_zero.mp h0.2))
    have hmn : p.1.natAbs + p.2.natAbs ≤ p.1.natAbs ^ 2 + p.2.natAbs ^ 2 :=
      add_le_add (Nat.le_self_pow (by norm_num) _) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨k, hk⟩ : ∃ k, p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = k + 1 :=
      ⟨p.1.natAbs ^ 2 + p.2.natAbs ^ 2 - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, p.1.natAbs + p.2.natAbs = j + 1 :=
      ⟨p.1.natAbs + p.2.natAbs - 1, by omega⟩
    have hjk : j ≤ k := by omega
    rw [hk]
    calc ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-π * ((k + 1 : ℕ) : ℝ))
        ≤ Real.exp (-π) * (1 / 5 : ℝ) ^ k := sq_mul_exp_le k
      _ ≤ Real.exp (-π) * (1 / 5 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk)
            (Real.exp_pos _).le
      _ = 5 * Real.exp (-π) * (fifthPow p.1 * fifthPow p.2) := by
          rw [fifthPow, fifthPow, ← pow_add, hj, pow_succ]
          ring

/-- **`N₄(1) ≤ (25/4) e^{−π}`**: sum the bound `5 e^{−π} 5^{−|a|−|b|}` over `(a, b) ≠ (0, 0)`,
`5 (9/4 − 1) = 25/4`. -/
theorem gaussAbs_one_le : gaussAbs 1 ≤ 25 / 4 * Real.exp (-π) := by
  have hH : HasSum (fun p : ℤ × ℤ ↦ 5 * Real.exp (-π) * (fifthPow p.1 * fifthPow p.2) -
      (if p = 0 then 5 * Real.exp (-π) else 0))
      (5 * Real.exp (-π) * (9 / 4) - 5 * Real.exp (-π)) :=
    (hasSum_fifthPow_mul.mul_left _).sub (hasSum_ite_eq 0 _)
  have hT : HasSum (fun p : ℤ × ℤ ↦ ‖(gaussPairEquiv p : ℂ)‖ ^ 4 *
      Real.exp (-π * ‖(gaussPairEquiv p : ℂ)‖ ^ 2 * 1)) (gaussAbs 1) :=
    gaussPairEquiv.hasSum_iff.mpr (hasSum_gaussAbs one_pos)
  have hle := hasSum_le gaussAbs_term_le hT hH
  linarith

/-- **`N₄(1) < 8 e^{−π}`.** Numerically `0.2029881… < 0.3457113…`. -/
theorem gaussAbs_one_lt : gaussAbs 1 < 8 * Real.exp (-π) := by
  have h := gaussAbs_one_le
  have hE : 0 < Real.exp (-π) := Real.exp_pos _
  linarith

/-! ## The units dominate -/

/-- `Re(z⁴) + |z|⁴ ≥ 0`. -/
theorem re_pow_four_add_nonneg (z : ℂ) : 0 ≤ (z ^ 4).re + ‖z‖ ^ 4 := by
  have h := Complex.abs_re_le_norm (z ^ 4)
  rw [norm_pow] at h
  linarith [neg_abs_le (z ^ 4).re]

/-- **`8 e^{−πt} ≤ Re θ₄(t) + N₄(t)`**: the non-negative terms `(Re α⁴ + |α|⁴) e^{−πt|α|²}` are
`2 e^{−πt}` at each of the four units. -/
theorem eight_mul_exp_le {t : ℝ} (ht : 0 < t) :
    8 * Real.exp (-π * t) ≤ (gaussTheta 4 t).re + gaussAbs t := by
  set F : gaussLat → ℝ := fun ℓ ↦
    ((ℓ : ℂ) ^ 4).re * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) +
      ‖(ℓ : ℂ)‖ ^ 4 * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) with hF
  have hre : HasSum (fun ℓ : gaussLat ↦ ((ℓ : ℂ) ^ 4).re * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t))
      (gaussTheta 4 t).re := by
    have h := Complex.hasSum_re (hasSum_gaussTheta 4 ht)
    simpa only [re_mul_ofReal] using h
  have hsum : HasSum F ((gaussTheta 4 t).re + gaussAbs t) := hre.add (hasSum_gaussAbs ht)
  have hnn : ∀ ℓ, 0 ≤ F ℓ := fun ℓ ↦ by
    have h := mul_nonneg (re_pow_four_add_nonneg (ℓ : ℂ))
      (Real.exp_pos (-π * ‖(ℓ : ℂ)‖ ^ 2 * t)).le
    simp only [hF]
    linarith
  have hunit : ∀ k : Fin 4, F (gaussUnit k) = 2 * Real.exp (-π * t) := fun k ↦ by
    simp only [hF, gaussUnit_pow_four, norm_gaussUnit, one_re, one_pow, mul_one, one_mul]
    ring
  have hle := tsum_comp_le_tsum_of_inj hsum.summable hnn gaussUnit_injective
  rw [hsum.tsum_eq, tsum_fintype] at hle
  simp only [Function.comp_apply, hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith

/-! ## Positivity of `Re θ₄` -/

/-- For `t ≥ 1`: `Re θ₄(t) ≥ e^{−π(t−1)} (8 e^{−π} − N₄(1)) > 0`. -/
theorem re_gaussTheta_four_pos_of_one_le {t : ℝ} (ht : 1 ≤ t) : 0 < (gaussTheta 4 t).re := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have h1 := eight_mul_exp_le ht0
  have h2 := gaussAbs_le ht
  have he : Real.exp (-π * t) = Real.exp (-π * (t - 1)) * Real.exp (-π) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < Real.exp (-π * (t - 1)) * (8 * Real.exp (-π) - gaussAbs 1) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr gaussAbs_one_lt)
  rw [he] at h1
  linarith

/-- **`Re θ₄(t) > 0` for every `t > 0`.** -/
theorem re_gaussTheta_four_pos {t : ℝ} (ht : 0 < t) :
    0 < (gaussTheta 4 t).re := by
  rcases le_or_gt 1 t with h1 | h1
  · exact re_gaussTheta_four_pos_of_one_le h1
  · have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr h1.le
    have hpos := re_gaussTheta_four_pos_of_one_le hinv
    rw [gaussTheta_four_inv ht, ← ofReal_pow, re_ofReal_mul] at hpos
    exact (mul_pos_iff_of_pos_left (pow_pos ht 5)).mp hpos

/-! ## Positivity of the completed L-function on the real axis -/

/-- **`Re Λ₄(σ) > 0` for every real `σ`**: `Re Λ₄(σ) = ∫₀^∞ t^{σ−1} Re θ₄(t) dt`. -/
theorem re_completedGaussL_four_pos (σ : ℝ) :
    0 < (completedGaussL 4 (by norm_num) (σ : ℂ)).re := by
  have hconv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • gaussTheta 4 t) (Ioi 0) :=
    ((isStrong_gaussFEPair 4 (by norm_num)).hasMellin (σ : ℂ)).1
  -- the real part of the integrand
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((σ : ℂ) - 1) • gaussTheta 4 t).re =
      t ^ (σ - 1) * (gaussTheta 4 t).re := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := (mem_Ioi.mp ht).le
    have hc : (t : ℂ) ^ ((σ : ℂ) - 1) = ((t ^ (σ - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0, ofReal_sub, ofReal_one]
    rw [smul_eq_mul, hc, re_ofReal_mul]
  have hre : (completedGaussL 4 (by norm_num) (σ : ℂ)).re =
      ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * (gaussTheta 4 t).re := by
    have h1 : completedGaussL 4 (by norm_num) (σ : ℂ) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((σ : ℂ) - 1) • gaussTheta 4 t :=
      congrFun (completedGaussL_eq_mellin 4 (by norm_num)) (σ : ℂ)
    have h2 : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((σ : ℂ) - 1) • gaussTheta 4 t).re =
        ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((σ : ℂ) - 1) • gaussTheta 4 t).re := by
      have h := Complex.reCLM.integral_comp_comm hconv
      simp only [Complex.reCLM_apply] at h
      exact h.symm
    rw [h1, h2]
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * (gaussTheta 4 t).re) (Ioi 0) := by
    have h' : Integrable (fun t : ℝ ↦ Complex.reCLM ((t : ℂ) ^ ((σ : ℂ) - 1) • gaussTheta 4 t))
        (volume.restrict (Ioi 0)) := Complex.reCLM.integrable_comp hconv
    simp only [Complex.reCLM_apply] at h'
    exact IntegrableOn.congr_fun h' hpt measurableSet_Ioi
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ (σ - 1) * (gaussTheta 4 t).re := fun t ht ↦
    mul_pos (Real.rpow_pos_of_pos ht _) (re_gaussTheta_four_pos ht)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ t ^ (σ - 1) * (gaussTheta 4 t).re :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hpos t ht).le
  have hsupp : Function.support (fun t : ℝ ↦ t ^ (σ - 1) * (gaussTheta 4 t).re) ∩ Ioi 0 =
      Ioi 0 :=
    inter_eq_right.mpr fun t ht ↦ Function.mem_support.mpr (hpos t ht).ne'
  rw [hre, setIntegral_pos_iff_support_of_nonneg_ae hnn hint, hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- `Λ₄(σ) ≠ 0` for every real `σ`: `L(χ₄, s)` has no zero on the real axis apart from the
trivial zeros at `s = 0, −1, −2, …`, where `Γ(s)` has its poles. -/
theorem completedGaussL_four_ne_zero (σ : ℝ) :
    completedGaussL 4 (by norm_num) (σ : ℂ) ≠ 0 := by
  intro h
  have hpos := re_completedGaussL_four_pos σ
  rw [h, zero_re] at hpos
  exact lt_irrefl _ hpos

/-! ## `L(ψ², σ) ≠ 0` at real `σ` -/

/-- **The continuation of `π^{−s} Γ(s) L(ψ², s)` does not vanish at real `s`.** -/
theorem completedPsiSqL_ofReal_ne_zero (σ : ℝ) :
    completedPsiSqL (σ : ℂ) ≠ 0 := by
  rw [completedPsiSqL]
  refine mul_ne_zero ?_ (completedGaussL_four_ne_zero σ)
  have h2 : (2 : ℂ) ^ (-(σ : ℂ)) = (((2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by norm_num), ofReal_neg, ofReal_ofNat]
  have hpos : 0 < 1 + 4 * (2 : ℝ) ^ (-σ) := by positivity
  have hcast : (1 : ℂ) + 4 * (2 : ℂ) ^ (-(σ : ℂ)) = ((1 + 4 * (2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [h2]
    push_cast
    rfl
  rw [hcast]
  exact ofReal_ne_zero.mpr hpos.ne'

/-- **`L(ψ², 3) ≠ 0`**, in completed form: `(1 + 4 · 2^{−3}) Λ₄(3) ≠ 0`. -/
theorem completedPsiSqL_three_ne_zero : completedPsiSqL 3 ≠ 0 := by
  have h := completedPsiSqL_ofReal_ne_zero 3
  rwa [ofReal_ofNat] at h

/-- The central value: `Λ₄(5/2) ≠ 0`. -/
theorem completedGaussL_four_central_ne_zero :
    completedGaussL 4 (by norm_num) (5 / 2) ≠ 0 := by
  have h := completedGaussL_four_ne_zero (5 / 2)
  have hc : (((5 / 2 : ℝ)) : ℂ) = 5 / 2 := by
    push_cast
    rfl
  rwa [hc] at h

end TauTrack.HeckeCharacters
