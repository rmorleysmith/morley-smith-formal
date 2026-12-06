module

public import TauTrack.RankinSelberg.Level11
public import TauTrack.RankinSelberg.SymSquare
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# The symmetric square at level 11

For `f = η(z)²η(11z)² = ∑ aₙqⁿ` (11a), with `χ₀` the trivial character mod 11:

* `a₁₁ = 1` (`newform11_eleven`), so `a(11ʳ) = 1`;
* `L(Sym² f, s) = D(s) L(χ₀, 2s − 2)/L(χ₀, s − 1)`, `D(s) = ∑ aₙ² n^{−s}`, as an arithmetic
  function `symSq11`, has Euler factor `1/((1 − α²X)(1 − pX)(1 − β²X))` at `p ≠ 11`
  (`bellSeries_symSq11`) and `1/(1 − X)` at `p = 11` (`bellSeries_symSq11_eleven`);
* `L(χ₀, s − 1) L(Sym² f, s) = L(χ₀, 2s − 2) D(s)` for `Re s > 2` (`LSeries_symSq11_mul`);
* **the special value**: `L(Sym² f, s) → 8π³⟨f, f⟩_{Γ₀(11)}/11` as `s → 2⁺`
  (`tendsto_LSeries_symSq11`), from the level-11 Rankin–Selberg residue.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg at level 11).
-/

@[expose] public section

open ArithmeticFunction PowerSeries Complex Filter Topology
open scoped Real

namespace TauTrack.RankinSelberg

/-! ## `a₁₁ = 1` -/

theorem not_mem_range_pentagonal {n : ℕ} (hn : n ≤ 11) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2)
    (h5 : n ≠ 5) (h7 : n ≠ 7) : n ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  rw [pentagonal_def] at hk
  have hb : -2 ≤ k ∧ k ≤ 2 := by
    by_contra hc
    have h24 : 24 ≤ k * (3 * k - 1) := by
      rcases not_and_or.mp hc with h | h
      · push Not at h
        nlinarith
      · push Not at h
        nlinarith
    generalize k * (3 * k - 1) = m at hk h24
    omega
  obtain ⟨hl, hu⟩ := hb
  interval_cases k <;> simp_all

theorem pentagonal_coeff_zero_of {n : ℕ} (hn : n ≤ 11) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2)
    (h5 : n ≠ 5) (h7 : n ≠ 7) : (pentagonalSeries ℤ).coeff n = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ (not_mem_range_pentagonal hn h0 h1 h2 h5 h7)

theorem pentagonalSeries_coeff_val (k : ℤ) {n : ℕ} (h : pentagonal k = n) :
    (pentagonalSeries ℤ).coeff n = (Int.negOnePow k : ℤ) := by
  rw [← h, coeff_pentagonalSeries_pentagonal]
  exact Int.cast_id

/-- **`a₁₁ = 1`**: the coefficient of `q¹⁰` in `∏(1 − qⁿ)²` is `1` (from `q⁵ · q⁵`). -/
theorem newform11_eleven : newform11 11 = 1 := by
  have p0 : (pentagonalSeries ℤ).coeff 0 = 1 := pentagonalSeries_coeff_zero
  have p1 : (pentagonalSeries ℤ).coeff 1 = -1 := pentagonalSeries_coeff_one
  have p2 : (pentagonalSeries ℤ).coeff 2 = -1 := by
    rw [pentagonalSeries_coeff_val (-1) (by simp [pentagonal_def])]
    simp
  have p5 : (pentagonalSeries ℤ).coeff 5 = 1 := by
    rw [pentagonalSeries_coeff_val 2 (by simp [pentagonal_def]), Int.negOnePow_even 2 (by decide)]
    rfl
  have p7 : (pentagonalSeries ℤ).coeff 7 = 1 := by
    rw [pentagonalSeries_coeff_val (-2) (by simp [pentagonal_def]),
      Int.negOnePow_even (-2) (by decide)]
    rfl
  have p3 := pentagonal_coeff_zero_of (n := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have p4 := pentagonal_coeff_zero_of (n := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have p6 := pentagonal_coeff_zero_of (n := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have p8 := pentagonal_coeff_zero_of (n := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have p9 := pentagonal_coeff_zero_of (n := 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have p10 := pentagonal_coeff_zero_of (n := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [newform11, eta11Series]
  nth_rw 1 [show (11 : ℕ) = 10 + 1 from rfl]
  rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
    p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]

theorem newform11_eleven_pow' (r : ℕ) : newform11 (11 ^ r) = 1 := by
  induction r with
  | zero => simpa using newform11_one
  | succ r ih => rw [newform11_eleven_pow, newform11_eleven, ih, one_mul]

/-! ## The arithmetic functions -/

local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-- `n ↦ aₙ` for `f = η(z)²η(11z)²`. -/
noncomputable def a11AF : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (newform11 n : ℂ), by simp [newform11_zero]⟩

theorem a11AF_apply (n : ℕ) : a11AF n = newform11 n := rfl

theorem a11_eq (n : ℕ) : a11 n = newform11 n := newform11_spec n

theorem isMultiplicative_a11AF : a11AF.IsMultiplicative :=
  ⟨by simp [a11AF_apply, newform11_one], fun h ↦ by simp [a11AF_apply, newform11_mul_coprime h]⟩

/-- `n ↦ aₙ²`. -/
noncomputable def sq11 : ArithmeticFunction ℂ := pmul a11AF a11AF

/-- The trivial Dirichlet character mod 11. -/
noncomputable abbrev χ₁₁ : DirichletCharacter ℂ 11 := 1

/-- `χ₀` as an arithmetic function. -/
noncomputable def chiAF : ArithmeticFunction ℂ := toArithmeticFunction fun n ↦ χ₁₁ n

theorem chiAF_apply {n : ℕ} (hn : n ≠ 0) : chiAF n = χ₁₁ n := by
  simp [chiAF, toArithmeticFunction, hn]

/-- `n ↦ χ₀(n) μ(n) n`, the coefficients of `1/L(χ₀, s − 1)`. -/
noncomputable def mu11 : ArithmeticFunction ℂ := pmul (pmul chiAF μC) (powC 1)

/-- `m² ↦ χ₀(m) m²`, the coefficients of `L(χ₀, 2s − 2)`. -/
noncomputable def zeta11 : ArithmeticFunction ℂ := sqLift (pmul chiAF (powC 2))

/-- **The symmetric square of `η(z)²η(11z)²`**: `L(Sym² f, s) = D(s) L(χ₀, 2s − 2)/L(χ₀, s − 1)`. -/
noncomputable def symSq11 : ArithmeticFunction ℂ := sq11 * mu11 * zeta11

theorem chi_prime_pow {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) (j : ℕ) : χ₁₁ (p ^ j : ℕ) = 1 := by
  have hc : Nat.Coprime (p ^ j) 11 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp (by norm_num)).mpr hp11)
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)

theorem chi_eleven_pow {j : ℕ} (hj : j ≠ 0) : χ₁₁ (11 ^ j : ℕ) = 0 := by
  refine MulChar.map_nonunit _ fun hu ↦ ?_
  have := (ZMod.isUnit_iff_coprime _ _).mp hu
  rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hj)] at this
  norm_num at this

theorem chi_eleven : χ₁₁ (11 : ℕ) = 0 := by
  simpa using chi_eleven_pow (j := 1) one_ne_zero

theorem bellSeries_sq11 (p : ℕ) : bellSeries p sq11 = PowerSeries.mk fun r ↦ a11AF (p ^ r) ^ 2 := by
  ext r
  simp [sq11, coeff_bellSeries, pmul_apply, sq]

/-- **The Euler factor at `p ≠ 11`**:
`∑_r Sym(p^r) X^r = 1/((1 − (a_p² − 2p)X + p²X²)(1 − pX))`. -/
theorem bellSeries_symSq11 {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) :
    bellSeries p symSq11 * ((1 - C (a11AF p ^ 2 - 2 * (p : ℂ)) * X + C ((p : ℂ) ^ 2) * X ^ 2) *
      (1 - C (p : ℂ) * X)) = 1 := by
  have hA := powerSeries_sq_of_recurrence (a11AF p) (p : ℂ) (fun r ↦ a11AF (p ^ r))
    (by simp [isMultiplicative_a11AF.map_one]) (by simp)
    (fun r ↦ by
      simp only [a11AF_apply]
      rw [newform11_prime_pow hp hp11 r]
      push_cast
      ring)
  rw [← bellSeries_sq11] at hA
  have hM : bellSeries p mu11 = 1 - C (p : ℂ) * X := by
    have h := bellSeries_pmul_moebius_powC hp 1
    rw [Complex.cpow_one] at h
    rw [← h]
    ext j
    simp only [coeff_bellSeries, mu11, pmul_apply, chiAF_apply (pow_ne_zero j hp.ne_zero),
      chi_prime_pow hp hp11, one_mul]
  have hG : (1 - C ((p : ℂ) ^ 2) * X ^ 2) * bellSeries p zeta11 = 1 := by
    have h := bellSeries_sqLift_powC_mul hp 2
    rw [show (p : ℂ) ^ (2 : ℂ) = (p : ℂ) ^ 2 by norm_cast] at h
    convert h using 2
    ext j
    simp only [coeff_bellSeries, zeta11, sqLift_prime_pow _ hp]
    split_ifs
    · simp only [pmul_apply, chiAF_apply (pow_ne_zero _ hp.ne_zero), chi_prime_pow hp hp11,
        one_mul]
    · rfl
  rw [symSq11, bellSeries_mul hp, bellSeries_mul hp, hM]
  simp only [map_pow] at hA hG ⊢
  linear_combination (1 - C (p : ℂ) * X) * bellSeries p zeta11 * hA + hG

/-- **The Euler factor at `11`** is `1/(1 − X)`: `a(11ʳ)² = 1`, and `χ₀` kills the powers of `11`. -/
theorem bellSeries_symSq11_eleven : bellSeries 11 symSq11 * (1 - X) = 1 := by
  have h11 : (11 : ℕ).Prime := by norm_num
  have hA : bellSeries 11 sq11 = PowerSeries.mk 1 := by
    rw [bellSeries_sq11]
    ext r
    simp [a11AF_apply, newform11_eleven_pow']
  have hM : bellSeries 11 mu11 = 1 := by
    ext j
    rw [coeff_bellSeries, coeff_one]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [mu11, chiAF_apply one_ne_zero, powC_apply one_ne_zero]
    · have h := chi_eleven_pow hj
      simp only [mu11, pmul_apply, chiAF_apply (pow_ne_zero j (by norm_num : (11 : ℕ) ≠ 0)), h,
        zero_mul, hj, ↓reduceIte]
  have hG : bellSeries 11 zeta11 = 1 := by
    ext j
    rw [coeff_bellSeries, coeff_one, zeta11, sqLift_prime_pow _ h11]
    split_ifs with he hj hj
    · subst hj
      simp [pmul_apply, chiAF_apply one_ne_zero, powC_apply one_ne_zero]
    · have hj2 : j / 2 ≠ 0 := by
        obtain ⟨m, rfl⟩ := he
        omega
      have h := chi_eleven_pow hj2
      simp only [pmul_apply, chiAF_apply (pow_ne_zero _ (by norm_num : (11 : ℕ) ≠ 0)), h,
        zero_mul]
    · subst hj
      exact absurd (by decide) he
    · rfl
  rw [symSq11, bellSeries_mul h11, bellSeries_mul h11, hA, hM, hG, mul_one, mul_one,
    PowerSeries.mk_one_mul_one_sub_eq_one ℂ]

/-! ## The `L`-series identity and the special value -/

open DirichletCharacter
open scoped LSeries.notation ArithmeticFunction.Moebius

theorem sq11_apply (n : ℕ) : sq11 n = ((‖a11 n‖ ^ 2 : ℝ) : ℂ) := by
  rw [sq11, pmul_apply, a11AF_apply, a11_eq, Complex.norm_intCast, sq_abs]
  push_cast
  ring

theorem LSeriesSummable_sq11 {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (fun n ↦ sq11 n) s := by
  refine Summable.of_norm ((summable_a11_rpow_neg hs).congr fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
  · simp only [hn, ↓reduceIte, sq11_apply, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem LSeries_sq11_ofReal {σ : ℝ} (hσ : 2 < σ) :
    LSeries (fun n ↦ sq11 n) σ = ((∑' n : ℕ, ‖a11 n‖ ^ 2 * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries, ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · simp only [hn, ↓reduceIte, sq11_apply]
    rw [ofReal_mul, ofReal_cpow (Nat.cast_nonneg n), ofReal_neg, cpow_neg, div_eq_mul_inv,
      ofReal_natCast]

theorem LSeries_chiAF (w : ℂ) : LSeries (fun n ↦ chiAF n) w = LSeries (fun n ↦ χ₁₁ n) w :=
  LSeries_congr (fun hn ↦ chiAF_apply hn) w

theorem LSeries_chiAF_mu (w : ℂ) :
    LSeries (fun n ↦ pmul chiAF μC n) w = LSeries (↗χ₁₁ * ↗μ) w :=
  LSeries_congr (fun {n} hn ↦ by simp [pmul_apply, chiAF_apply hn, intCoe_apply]) w

/-- **`L(χ₀, s − 1) L(Sym² f, s) = L(χ₀, 2s − 2) D(s)`** for `Re s > 2`. -/
theorem LSeries_symSq11_mul {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ symSq11 n) s * LFunctionTrivChar 11 (s - 1) =
      LFunctionTrivChar 11 (2 * s - 2) * LSeries (fun n ↦ sq11 n) s := by
  have h1 : 1 < (s - 1).re := by simp; linarith
  have h2 : 1 < (2 * s - 2).re := by simp; linarith
  have sA := LSeriesSummable_sq11 hs
  have sM : LSeriesSummable (fun n ↦ mu11 n) s := by
    rw [mu11, LSeriesSummable_pmul_powC]
    refine (LSeriesSummable_congr _ fun {n} hn ↦ ?_).mpr (LSeriesSummable_mul χ₁₁
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h1))
    simp [pmul_apply, chiAF_apply hn, intCoe_apply]
  have sG : LSeriesSummable (fun n ↦ zeta11 n) s := by
    rw [zeta11, LSeriesSummable_sqLift, LSeriesSummable_pmul_powC,
      show 2 * s - 2 = 2 * s - (2 : ℂ) from rfl]
    exact (LSeriesSummable_congr _ fun hn ↦ chiAF_apply hn).mpr
      (LSeriesSummable_of_one_lt_re χ₁₁ h2)
  have hμ := LSeries.mul_mu_eq_one χ₁₁ h1
  rw [symSq11, LSeries_mul' (LSeriesSummable_mul sA sM) sG, LSeries_mul' sA sM, mu11,
    LSeries_pmul_powC, zeta11, LSeries_sqLift, LSeries_pmul_powC, LSeries_chiAF, LSeries_chiAF_mu,
    LFunctionTrivChar, LFunction_eq_LSeries _ h1, LFunction_eq_LSeries _ h2]
  linear_combination (LSeries (fun n ↦ sq11 n) s * LSeries (fun n ↦ χ₁₁ n) (2 * s - 2)) * hμ

/-- **The special value of the symmetric square at level 11**: for `f = η(z)²η(11z)²`,
`L(Sym² f, s) → 8π³⟨f, f⟩_{Γ₀(11)}/11` as `s → 2⁺`. -/
theorem tendsto_LSeries_symSq11 :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((8 * π ^ 3 / 11 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re : ℝ) : ℂ))) := by
  set P := (CuspForm.peterssonInnerCosets eta11Form eta11Form).re with hP
  have hpf : Nat.primeFactors 11 = {11} := Nat.Prime.primeFactors (by norm_num)
  -- `L(χ₀, 2s − 2) → L(χ₀, 2) = (1 − 11⁻²)ζ(2)`
  have hZ2 : Tendsto (fun s : ℝ ↦ LFunctionTrivChar 11 (2 * s - 2)) (𝓝[>] 2)
      (𝓝 (LFunctionTrivChar 11 2)) := by
    have hc : Continuous fun s : ℝ ↦ (2 * s - 2 : ℂ) := by fun_prop
    have h := (hc.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (2 : ℝ)))
    simp only [show (2 : ℂ) * ((2 : ℝ) : ℂ) - 2 = 2 by push_cast; ring] at h
    exact ((differentiableAt_LFunction _ 2 (Or.inl (by norm_num))).continuousAt.tendsto).comp h
  have hval2 : LFunctionTrivChar 11 2 = (1 - (11 : ℂ) ^ (-(2 : ℂ))) * (π ^ 2 / 6) := by
    rw [LFunctionTrivChar_eq_mul_riemannZeta (by norm_num), hpf, Finset.prod_singleton,
      riemannZeta_two]
    push_cast
    ring
  -- `(s − 2) D(s) → 4πP`
  have hD : Tendsto (fun s : ℝ ↦ ((((s - 2) * ∑' n : ℕ, ‖a11 n‖ ^ 2 * (n : ℝ) ^ (-s)) : ℝ) : ℂ))
      (𝓝[>] 2) (𝓝 ((4 * π * P : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp tendsto_residue_eleven
  -- `(s − 2) L(χ₀, s − 1) → 1 − 1/11`
  have hζ : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 2) * LFunctionTrivChar 11 (s - 1)) (𝓝[>] 2)
      (𝓝 (∏ p ∈ Nat.primeFactors 11, (1 - (p : ℂ)⁻¹))) := by
    have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ) - 1) (𝓝[>] 2) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun s : ℝ ↦ (s : ℂ) - 1 := by fun_prop
        have h := (hc.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (2 : ℝ)))
        have e : ((2 : ℝ) : ℂ) - 1 = 1 := by push_cast; norm_num
        rwa [e] at h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro h
        have h' := congrArg Complex.re (Set.mem_singleton_iff.mp h)
        simp at h'
        have : (2 : ℝ) < s := hs
        linarith
    refine (LFunctionTrivChar_residue_one.comp hmap).congr fun s ↦ ?_
    simp only [Function.comp_apply]
    ring_nf
  have hne : (∏ p ∈ Nat.primeFactors 11, (1 - (p : ℂ)⁻¹)) ≠ 0 := by
    rw [hpf, Finset.prod_singleton]
    norm_num
  have h := (hZ2.mul hD).div hζ hne
  have hval : LFunctionTrivChar 11 2 * ((4 * π * P : ℝ) : ℂ) /
      ∏ p ∈ Nat.primeFactors 11, (1 - (p : ℂ)⁻¹) = ((8 * π ^ 3 / 11 * P : ℝ) : ℂ) := by
    rw [hval2, hpf, Finset.prod_singleton,
      show (11 : ℂ) ^ (-(2 : ℂ)) = 1 / 121 by
        rw [cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
        norm_num]
    push_cast
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (2 : ℝ) < s := hs
  have hs2 : (s : ℂ) - 2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have h1 : 1 < ((s : ℂ) - 1).re := by simp; linarith
  have hL : LFunctionTrivChar 11 ((s : ℂ) - 1) ≠ 0 := by
    rw [LFunctionTrivChar, LFunction_eq_LSeries _ h1]
    exact LSeries_ne_zero_of_one_lt_re _ h1
  have hid := LSeries_symSq11_mul (s := s) (by simpa using hs')
  rw [LSeries_sq11_ofReal hs'] at hid
  simp only [Pi.div_apply]
  rw [div_eq_iff (mul_ne_zero hs2 hL), ofReal_mul, ofReal_sub, Complex.ofReal_ofNat]
  linear_combination (-((s : ℂ) - 2)) * hid

end TauTrack.RankinSelberg
