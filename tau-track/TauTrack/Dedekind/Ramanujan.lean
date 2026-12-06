module

public import TauTrack.Dedekind.BellHom
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic

/-!
# Ramanujan's formula for `∑ σ_α(n) σ_β(n) n^{−s}`

For complex `α, β` and `Re s`, `Re(s − α)`, `Re(s − β)`, `Re(s − α − β) > 1`:

  `ζ(s) ζ(s − α) ζ(s − β) ζ(s − α − β) = ζ(2s − α − β) ∑ σ_α(n) σ_β(n) n^{−s}`

(`riemannZeta_mul_eq_LSeries_sigmaC_mul`). This is formula (1.28) of Iwaniec–Kowalski, *Analytic
Number Theory*; it is stated without proof (`sorry`) in the PNT+ project
(`PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean`, `zeta_mul_zeta_mul_zeta_mul_zeta_eq`, read
17 Nov 2026). The proof here uses the Bell series homomorphism of `BellHom.lean`.

## Proof

* `powC ν`: `n ↦ n^ν`; `sigmaC ν = ζ * powC ν`, so `σ_ν(n) = ∑_{d ∣ n} d^ν` (`sigmaC_apply`). At a
  prime `p`, with `a = p^ν`: the Bell series of `powC ν` is `∑ aᵏXᵏ` and
  `σ_ν(pᵏ) = 1 + a + … + aᵏ`.
* `mk_geomSum_mul`: the power series identity, for all `a, b`,

  `∑ₖ (1 + … + aᵏ)(1 + … + bᵏ) Xᵏ = (1 − abX²) / ((1 − X)(1 − aX)(1 − bX)(1 − abX))`.

  Proof without division by `a − 1`: with `Sₖ = 1 + … + aᵏ`, `Tₖ = 1 + … + bᵏ`,
  `SₖTₖ − Sₖ₋₁Tₖ₋₁ = aᵏTₖ + bᵏSₖ − (ab)ᵏ`, and `∑ aᵏTₖXᵏ = 1/((1 − aX)(1 − abX))`.
* `sqLift f`: the function `m² ↦ f(m)`, zero off the squares. It is multiplicative if `f` is, its
  L-series at `s` is that of `f` at `2s`, and for `f = μ · n^c` its Bell series at `p` is
  `1 − p^c X²`.
* `sigmaC_pmul_eq`: `σ_α · σ_β = ζ * n^α * n^β * n^{α+β} * sqLift(μ · n^{α+β})` as arithmetic
  functions: both sides are multiplicative and have the same Bell series at every prime.
* Take L-series: `sqLift(μ · n^{α+β})` has L-series `1/ζ(2s − α − β)`.

Batch S25(b), application (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack

/-- `ζ` as a complex-valued arithmetic function. -/
local notation "ζC" => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

/-- `μ` as a complex-valued arithmetic function. -/
local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-! ## `n ↦ n^ν` and `σ_ν` -/

/-- The arithmetic function `n ↦ n^ν` (and `0 ↦ 0`). -/
noncomputable def powC (ν : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ ν, by simp⟩

theorem powC_apply {ν : ℂ} {n : ℕ} (hn : n ≠ 0) : powC ν n = (n : ℂ) ^ ν := by
  simp [powC, hn]

theorem isMultiplicative_powC (ν : ℂ) : (powC ν).IsMultiplicative := by
  refine ⟨by simp [powC], fun {m n} _ => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [powC]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [powC]
  rw [powC_apply (mul_ne_zero hm hn), powC_apply hm, powC_apply hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]

theorem powC_prime_pow {p : ℕ} (hp : p.Prime) (ν : ℂ) (k : ℕ) :
    powC ν (p ^ k) = ((p : ℂ) ^ ν) ^ k := by
  rw [powC_apply (pow_ne_zero k hp.ne_zero), Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

theorem bellSeries_powC {p : ℕ} (hp : p.Prime) (ν : ℂ) :
    bellSeries p (powC ν) = geomSeries ((p : ℂ) ^ ν) := by
  ext k
  rw [coeff_bellSeries, powC_prime_pow hp]
  simp [geomSeries]

/-- `σ_ν = ζ * n^ν`, the sum of the `ν`-th powers of the divisors, for complex `ν`. -/
noncomputable def sigmaC (ν : ℂ) : ArithmeticFunction ℂ := ζC * powC ν

theorem sigmaC_apply (ν : ℂ) (n : ℕ) : sigmaC ν n = ∑ d ∈ n.divisors, (d : ℂ) ^ ν := by
  rw [sigmaC, coe_zeta_mul_apply]
  exact Finset.sum_congr rfl fun d hd => powC_apply (Nat.pos_of_mem_divisors hd).ne'

theorem isMultiplicative_sigmaC (ν : ℂ) : (sigmaC ν).IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul (isMultiplicative_powC ν)

theorem coeff_geomSeries_mul_one (a : ℂ) (k : ℕ) :
    coeff k (geomSeries a * geomSeries 1) = ∑ i ∈ Finset.range (k + 1), a ^ i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (geomSeries a) * coeff j (geomSeries 1))]
  simp [geomSeries]

theorem sigmaC_prime_pow {p : ℕ} (hp : p.Prime) (ν : ℂ) (k : ℕ) :
    sigmaC ν (p ^ k) = ∑ i ∈ Finset.range (k + 1), ((p : ℂ) ^ ν) ^ i := by
  rw [← coeff_geomSeries_mul_one, ← bellSeries_powC hp, ← bellSeries_zeta hp, mul_comm, ← bellSeries_mul hp,
    coeff_bellSeries, sigmaC]

/-! ## The power series identity -/

theorem coeff_geomSeries_mul_mul (x y : ℂ) (k : ℕ) :
    coeff k (geomSeries (x * y) * geomSeries x) = x ^ k * ∑ i ∈ Finset.range (k + 1), y ^ i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (geomSeries (x * y)) * coeff j (geomSeries x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hx : x ^ k = x ^ i * x ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
  simp only [geomSeries, coeff_mk]
  rw [hx]
  ring

/-- **`∑ₖ (1 + … + aᵏ)(1 + … + bᵏ) Xᵏ = (1 − abX²)/((1 − X)(1 − aX)(1 − bX)(1 − abX))`.** -/
theorem mk_geomSum_mul (a b : ℂ) :
    PowerSeries.mk (fun k => (∑ i ∈ Finset.range (k + 1), a ^ i) *
        (∑ i ∈ Finset.range (k + 1), b ^ i)) =
      geomSeries 1 * geomSeries a * geomSeries b * geomSeries (a * b) *
        (1 - C (a * b) * X ^ 2) := by
  set Cs : PowerSeries ℂ := PowerSeries.mk (fun k => (∑ i ∈ Finset.range (k + 1), a ^ i) *
        (∑ i ∈ Finset.range (k + 1), b ^ i)) with hCs
  have hC : Cs * (1 - X) = geomSeries (a * b) * geomSeries a +
      geomSeries (a * b) * geomSeries b - geomSeries (a * b) := by
    ext k
    have h2 := coeff_geomSeries_mul_mul b a k
    rw [mul_comm b a] at h2
    rw [mul_sub, mul_one, map_sub, map_sub, map_add, coeff_geomSeries_mul_mul a b k, h2]
    cases k with
    | zero => simp [hCs, geomSeries]
    | succ k =>
      rw [coeff_succ_mul_X]
      simp only [hCs, coeff_mk, geomSeries]
      rw [Finset.sum_range_succ (fun i => a ^ i) (k + 1),
        Finset.sum_range_succ (fun i => b ^ i) (k + 1)]
      ring
  have h1 : geomSeries 1 * (1 - X) = 1 := by
    have := geomSeries_mul 1
    simpa using this
  have hA := geomSeries_mul a
  have hB := geomSeries_mul b
  have e1 : Cs = geomSeries 1 * (Cs * (1 - X)) := by
    rw [mul_left_comm, h1, mul_one]
  have key : geomSeries (a * b) * geomSeries a + geomSeries (a * b) * geomSeries b -
      geomSeries (a * b) =
      geomSeries a * geomSeries b * geomSeries (a * b) * (1 - C (a * b) * X ^ 2) := by
    have h3 : geomSeries a * geomSeries b * (1 - C a * X) = geomSeries b := by
      rw [mul_right_comm, hA, one_mul]
    have h4 : geomSeries a * geomSeries b * (1 - C b * X) = geomSeries a := by
      rw [mul_assoc, hB, mul_one]
    have h5 : geomSeries a * geomSeries b * ((1 - C a * X) * (1 - C b * X)) = 1 := by
      rw [mul_mul_mul_comm, hA, hB, one_mul]
    rw [map_mul]
    linear_combination (-geomSeries (a * b)) * h3 - geomSeries (a * b) * h4 +
      geomSeries (a * b) * h5
  rw [e1, hC, key]
  ring

theorem bellSeries_sigmaC_pmul {p : ℕ} (hp : p.Prime) (α β : ℂ) :
    bellSeries p ((sigmaC α).pmul (sigmaC β)) =
      geomSeries 1 * geomSeries ((p : ℂ) ^ α) * geomSeries ((p : ℂ) ^ β) *
        geomSeries ((p : ℂ) ^ α * (p : ℂ) ^ β) *
        (1 - C ((p : ℂ) ^ α * (p : ℂ) ^ β) * X ^ 2) := by
  rw [← mk_geomSum_mul]
  ext k
  rw [coeff_bellSeries, pmul_apply, sigmaC_prime_pow hp, sigmaC_prime_pow hp, coeff_mk]

/-! ## Functions supported on the squares -/

/-- The arithmetic function `m² ↦ f(m)`, zero off the squares. -/
noncomputable def sqLift (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if Nat.sqrt n ^ 2 = n then f (Nat.sqrt n) else 0, by simp⟩

theorem sqLift_sq (f : ArithmeticFunction ℂ) (m : ℕ) : sqLift f (m ^ 2) = f m := by
  simp [sqLift, Nat.sqrt_eq']

theorem sqLift_of_not_sq (f : ArithmeticFunction ℂ) {n : ℕ} (h : ¬ ∃ m, m ^ 2 = n) :
    sqLift f n = 0 := by
  have : ¬ Nat.sqrt n ^ 2 = n := fun h' => h ⟨_, h'⟩
  simp [sqLift, this]

theorem not_sq_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) (hn : ¬ ∃ b, b ^ 2 = n) :
    ¬ ∃ c, c ^ 2 = m * n := by
  rintro ⟨c, hc⟩
  have hu : IsUnit (gcd n m) := by
    rw [Nat.isUnit_iff]
    exact hmn.symm
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow hu (k := 2) (c := c)
    (by rw [hc, mul_comm])
  exact hn ⟨d, associated_iff_eq.mp hd⟩

theorem isMultiplicative_sqLift {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (sqLift f).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · have := sqLift_sq f 1
    rw [one_pow] at this
    rw [this, hf.1]
  by_cases hm : ∃ a, a ^ 2 = m
  · by_cases hn : ∃ b, b ^ 2 = n
    · obtain ⟨a, rfl⟩ := hm
      obtain ⟨b, rfl⟩ := hn
      have hab : a.Coprime b :=
        Nat.Coprime.coprime_dvd_left (dvd_pow_self a two_ne_zero)
          (Nat.Coprime.coprime_dvd_right (dvd_pow_self b two_ne_zero) hmn)
      rw [← mul_pow, sqLift_sq, sqLift_sq, sqLift_sq, hf.map_mul_of_coprime hab]
    · rw [sqLift_of_not_sq f hn, sqLift_of_not_sq f (not_sq_mul_of_coprime hmn hn), mul_zero]
  · have h := not_sq_mul_of_coprime hmn.symm hm
    rw [mul_comm] at h
    rw [sqLift_of_not_sq f hm, sqLift_of_not_sq f h, zero_mul]

theorem sqLift_prime_pow (f : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sqLift f (p ^ k) = if Even k then f (p ^ (k / 2)) else 0 := by
  split_ifs with hk
  · obtain ⟨j, rfl⟩ := hk
    have e : p ^ (j + j) = (p ^ j) ^ 2 := by rw [← pow_mul, mul_two]
    have e2 : (j + j) / 2 = j := by omega
    rw [e, sqLift_sq, e2]
  · refine sqLift_of_not_sq f ?_
    rintro ⟨m, hm⟩
    have hdvd : m ∣ p ^ k := ⟨m, by rw [← hm, sq]⟩
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [← pow_mul] at hm
    have := Nat.pow_right_injective hp.two_le hm
    exact hk ⟨i, by omega⟩

theorem bellSeries_sqLift_moebius {p : ℕ} (hp : p.Prime) (c : ℂ) :
    bellSeries p (sqLift (pmul μC (powC c))) = 1 - C ((p : ℂ) ^ c) * X ^ 2 := by
  have hval : ∀ j : ℕ, (pmul μC (powC c)) (p ^ j) =
      if j = 0 then 1 else if j = 1 then -(p : ℂ) ^ c else 0 := fun j => by
    rw [pmul_apply, intCoe_apply, powC_prime_pow hp]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [moebius_apply_prime_pow hp hj, ite_eq_right hj]
      split_ifs with h1
      · subst h1
        simp
      · simp
  ext k
  rw [coeff_bellSeries, sqLift_prime_pow _ hp]
  rcases k with _ | _ | _ | k
  · have h := hval 0
    rw [pow_zero] at h
    have he : Even 0 := ⟨0, rfl⟩
    rw [ite_eq_left he, Nat.zero_div, pow_zero, h]
    simp
  · simp
  · have h2 : Even (0 + 1 + 1) := ⟨1, rfl⟩
    rw [ite_eq_left h2, hval]
    simp [coeff_X_pow]
  · have hR : coeff (k + 1 + 1 + 1) (1 - C ((p : ℂ) ^ c) * X ^ 2 : PowerSeries ℂ) = 0 := by
      simp [coeff_X_pow, coeff_one]
    rw [hR]
    split_ifs with hk
    · rw [hval]
      obtain ⟨j, hj⟩ := hk
      have h0 : (k + 1 + 1 + 1) / 2 ≠ 0 := by omega
      have h1 : (k + 1 + 1 + 1) / 2 ≠ 1 := by omega
      rw [ite_eq_right h0, ite_eq_right h1]
    · rfl

/-! ## L-series -/

theorem LSeries_term_pmul_powC (f : ArithmeticFunction ℂ) (c s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (f.pmul (powC c)) n) s n = LSeries.term (fun n => f n) (s - c) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, pmul_apply, powC_apply hn,
      Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), div_div_eq_mul_div]

theorem LSeries_pmul_powC (f : ArithmeticFunction ℂ) (c s : ℂ) :
    LSeries (fun n => (f.pmul (powC c)) n) s = LSeries (fun n => f n) (s - c) :=
  tsum_congr fun n => LSeries_term_pmul_powC f c s n

theorem LSeriesSummable_pmul_powC (f : ArithmeticFunction ℂ) (c s : ℂ) :
    LSeriesSummable (fun n => (f.pmul (powC c)) n) s ↔ LSeriesSummable (fun n => f n) (s - c) := by
  unfold LSeriesSummable
  rw [show LSeries.term (fun n => (f.pmul (powC c)) n) s = LSeries.term (fun n => f n) (s - c)
    from funext fun n => LSeries_term_pmul_powC f c s n]

theorem zeta_pmul_powC (c : ℂ) : pmul ζC (powC c) = powC c := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp

theorem LSeriesSummable_powC {c s : ℂ} (hs : 1 < (s - c).re) :
    LSeriesSummable (fun n => powC c n) s := by
  rw [← zeta_pmul_powC, LSeriesSummable_pmul_powC]
  exact LSeriesSummable_zetaC hs

theorem LSeries_powC {c s : ℂ} (hs : 1 < (s - c).re) :
    LSeries (fun n => powC c n) s = riemannZeta (s - c) := by
  rw [← zeta_pmul_powC, LSeries_pmul_powC]
  exact LSeries_zetaC hs

theorem LSeries_term_sqLift (f : ArithmeticFunction ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term (fun n => sqLift f n) s (m ^ 2) = LSeries.term (fun n => f n) (2 * s) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [LSeries.term_of_ne_zero (pow_ne_zero 2 hm), LSeries.term_of_ne_zero hm, sqLift_sq,
      Nat.cast_pow, ← Nat.cast_ofNat (R := ℂ) (n := 2), ← Complex.natCast_cpow_natCast_mul]

theorem LSeries_term_sqLift_of_not_sq (f : ArithmeticFunction ℂ) (s : ℂ) {n : ℕ}
    (h : n ∉ Set.range fun m : ℕ => m ^ 2) : LSeries.term (fun n => sqLift f n) s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, sqLift_of_not_sq f (fun ⟨m, hm⟩ => h ⟨m, hm⟩), zero_div]

theorem sq_injective : Function.Injective fun m : ℕ => m ^ 2 :=
  Nat.pow_left_injective two_ne_zero

theorem LSeries_sqLift (f : ArithmeticFunction ℂ) (s : ℂ) :
    LSeries (fun n => sqLift f n) s = LSeries (fun n => f n) (2 * s) := by
  unfold LSeries
  rw [← sq_injective.tsum_eq (f := LSeries.term (fun n => sqLift f n) s) (fun n hn => by
    by_contra h
    exact hn (LSeries_term_sqLift_of_not_sq f s h))]
  exact tsum_congr fun m => LSeries_term_sqLift f s m

theorem LSeriesSummable_sqLift (f : ArithmeticFunction ℂ) (s : ℂ) :
    LSeriesSummable (fun n => sqLift f n) s ↔ LSeriesSummable (fun n => f n) (2 * s) := by
  unfold LSeriesSummable
  rw [← sq_injective.summable_iff (f := LSeries.term (fun n => sqLift f n) s)
    (fun n hn => LSeries_term_sqLift_of_not_sq f s hn)]
  exact summable_congr fun m => LSeries_term_sqLift f s m

/-! ## Ramanujan's formula -/

/-- **`σ_α · σ_β = ζ * n^α * n^β * n^{α+β} * sqLift(μ · n^{α+β})`** as arithmetic functions. -/
theorem sigmaC_pmul_eq (α β : ℂ) :
    (sigmaC α).pmul (sigmaC β) =
      ζC * powC α * powC β * powC (α + β) * sqLift (pmul μC (powC (α + β))) := by
  refine eq_of_bellSeries_eq ((isMultiplicative_sigmaC α).pmul (isMultiplicative_sigmaC β))
    ((((isMultiplicative_zeta.natCast.mul (isMultiplicative_powC α)).mul
      (isMultiplicative_powC β)).mul (isMultiplicative_powC (α + β))).mul
      (isMultiplicative_sqLift (isMultiplicative_moebius.intCast.pmul
        (isMultiplicative_powC (α + β))))) fun p hp => ?_
  rw [bellSeries_sigmaC_pmul hp, bellSeries_mul hp, bellSeries_mul hp, bellSeries_mul hp, bellSeries_mul hp, bellSeries_zeta hp,
    bellSeries_powC hp, bellSeries_powC hp, bellSeries_powC hp, bellSeries_sqLift_moebius hp,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]

/-- **Ramanujan's formula** (Iwaniec–Kowalski (1.28)):
`ζ(s) ζ(s − α) ζ(s − β) ζ(s − α − β) = ζ(2s − α − β) ∑ σ_α(n) σ_β(n) n^{−s}`. -/
theorem riemannZeta_mul_eq_LSeries_sigmaC_mul (α β s : ℂ) (h1 : 1 < s.re)
    (h2 : 1 < (s - α).re) (h3 : 1 < (s - β).re) (h4 : 1 < (s - α - β).re) :
    riemannZeta s * riemannZeta (s - α) * riemannZeta (s - β) * riemannZeta (s - α - β) =
      riemannZeta (2 * s - α - β) * LSeries (fun n => sigmaC α n * sigmaC β n) s := by
  have h4' : 1 < (s - (α + β)).re := by rwa [← sub_sub]
  have h5 : 1 < (2 * s - (α + β)).re := by
    have e : 2 * s - (α + β) = s + (s - (α + β)) := by ring
    rw [e, Complex.add_re]
    linarith
  -- the four factors
  have s1 := LSeriesSummable_zetaC h1
  have s2 := LSeriesSummable_powC h2
  have s3 := LSeriesSummable_powC h3
  have s4 := LSeriesSummable_powC h4'
  have s12 := LSeriesSummable_mul s1 s2
  have s123 := LSeriesSummable_mul s12 s3
  have s1234 := LSeriesSummable_mul s123 s4
  have hF : LSeries (fun n => (ζC * powC α * powC β * powC (α + β)) n) s =
      riemannZeta s * riemannZeta (s - α) * riemannZeta (s - β) * riemannZeta (s - (α + β)) := by
    rw [LSeries_mul' s123 s4, LSeries_mul' s12 s3, LSeries_mul' s1 s2, LSeries_zetaC h1,
      LSeries_powC h2, LSeries_powC h3, LSeries_powC h4']
  -- the factor supported on the squares
  have hμ : LSeriesSummable (fun n => μC n) (2 * s - (α + β)) := by
    have := LSeriesSummable_moebius_iff.mpr h5
    exact this.congr fun n => by simp [intCoe_apply]
  have sh : LSeriesSummable (fun n => sqLift (pmul μC (powC (α + β))) n) s := by
    rw [LSeriesSummable_sqLift, LSeriesSummable_pmul_powC]
    exact hμ
  have hh : riemannZeta (2 * s - (α + β)) *
      LSeries (fun n => sqLift (pmul μC (powC (α + β))) n) s = 1 := by
    rw [LSeries_sqLift, LSeries_pmul_powC, ← LSeries_zeta_eq_riemannZeta h5]
    have := LSeries_zeta_mul_Lseries_moebius h5
    convert this using 2
    exact LSeries_congr (fun _ => intCoe_apply) _
  have hL : LSeries (fun n => sigmaC α n * sigmaC β n) s =
      LSeries (fun n => (ζC * powC α * powC β * powC (α + β)) n) s *
        LSeries (fun n => sqLift (pmul μC (powC (α + β))) n) s := by
    rw [← LSeries_mul' s1234 sh, ← sigmaC_pmul_eq]
    rfl
  rw [hL, hF, sub_sub, sub_sub]
  linear_combination
    (-(riemannZeta s * riemannZeta (s - α) * riemannZeta (s - β) * riemannZeta (s - (α + β)))) * hh

end TauTrack
