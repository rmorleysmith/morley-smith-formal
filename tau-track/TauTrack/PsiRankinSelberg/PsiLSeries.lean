module

public import TauTrack.PsiRankinSelberg.PsiPrimes
public import TauTrack.PsiRankinSelberg.RankinTate
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup

/-!
# `L(ψ, s)` over the ideals of `ℤ[ζ₁₂]` is `L_RS`

S69, the ideal layer of stage 5(d) (`docs/S69-RANKIN-SELBERG-P.md`).

`L(ψ, t) = Σ_𝔞 ψ(𝔞) N𝔞^{−t}`, in TauCeti's form `LSeries (normCoeff K ψ)` (the coefficient at `n` is
the sum of `ψ` over the ideals of norm `n`), is the Rankin–Selberg function
`L_RS(t) = Σ_N (Σ_{m²n = N} η(m)m³ aₙb̄ₙ) N^{−t}` of `f₁ ⊗ f₂`, coefficient by coefficient, with no
correction at `2` or `3` (`normCoeff_psi_eq`).

* **At `p ≥ 5`** both coefficient series are `S_p(X)⁻¹`. For `ψ`: TauCeti's Euler factor at `p` is
  the product of `(1 − ψ(𝔓)X^f)⁻¹` over the primes above `p` (`f` the residue degree), and their
  product is `S_p(X)` (`PsiPrimes.localIdentity`). For `L_RS`: the coefficients at `pᵏ` are the
  convolution of `η(p^j)p^{3j}` on squares, the series `(1 − χ₋₄(p)p³X²)⁻¹`, with `a_{pᵏ}b_{pᵏ}`,
  whose series times `S_p(X)` is `1 − χ₋₄(p)p³X²` (`ThetaCoeffs.rankin_local_P`).
* **At `p = 2, 3`** both are `1, 0, 0, …`: `ψ` vanishes on ideals of norm divisible by `p`, and
  `η(p) = 0`, `a_{pᵏ} = 0`.
* **Both are multiplicative**: TauCeti's `IsMultiplicative.normCoeff`; `η(m)m³` on squares and
  `aₙb̄ₙ` are multiplicative, so is their convolution.

Then `L(ψ, t) = L_RS(t)` (`LSeries_psi_eq`), `Λ_ψ` is the completion of the ideal sum
(`completedRS_eq_psi`), and Hecke's functional equation with Tate's root number holds for it
(`completedRS_four_sub_tateW`).
-/

@[expose] public section

open NumberField Ideal TauCeti PowerSeries
open scoped nonZeroDivisors LSeries.notation

namespace TauTrack.PsiRankinSelberg.PsiLSeries

open TauTrack TauTrack.LatticeLadder TauTrack.PsiRankinSelberg CycloTwelve PsiIdeal PsiPrimes ThetaCoeffs RankinL
  RankinEuler RankinHecke ShimuraInputs F1Form Eta26Form

/-! ### Two power series -/

theorem mk_pow_mul_one_sub (a : ℂ) : mk (fun n ↦ a ^ n) * (1 - C a * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  rcases n with _ | n
  · simp [coeff_zero_mul_X]
  · rw [coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_mk, coeff_one, pow_succ]
    simp

/-- `(1 − aX^f)⁻¹ = Σ aⁿ X^{fn}`. -/
theorem subst_mul_one_sub (a : ℂ) {f : ℕ} (hf : f ≠ 0) :
    (mk (fun n ↦ a ^ n)).subst ((X : PowerSeries ℂ) ^ f) * (1 - C a * X ^ f) = 1 := by
  have hS : HasSubst ((X : PowerSeries ℂ) ^ f) := HasSubst.X_pow hf
  have h1 : (1 : PowerSeries ℂ).subst ((X : PowerSeries ℂ) ^ f) = (1 : PowerSeries ℂ) := by
    rw [← coe_substAlgHom hS, map_one]
  have h := congrArg (subst ((X : PowerSeries ℂ) ^ f)) (mk_pow_mul_one_sub a)
  rw [subst_mul hS, subst_sub hS, subst_mul hS, subst_X hS, subst_C, h1] at h
  exact h

theorem eq_of_mul_eq_one {A B S : PowerSeries ℂ} (hA : A * S = 1) (hB : B * S = 1) : A = B :=
  calc A = A * (B * S) := by rw [hB, mul_one]
    _ = B * (A * S) := by ring
    _ = B := by rw [hA, mul_one]

/-! ### The ideal side at `p ≥ 5` -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem normCoeff_series (h5 : 5 ≤ p) :
    mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) * satakePS p = 1 := by
  classical
  obtain ⟨S, hcov, f, hf0, hnorm, hprod⟩ := localIdentity h5
  have hlaf : ∀ P ∈ S, IdealArithmeticFunction.localArithmeticFactor psiArith P =
      ArithmeticFunction.ofPowerSeries p
        ((mk fun n ↦ psiHom P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f)) := by
    intro P hP
    rw [IdealArithmeticFunction.localArithmeticFactor_def, hnorm P hP, ArithmeticFunction.ofPowerSeries_pow p hf0]
    congr 2
    ext n
    rw [IdealArithmeticFunction.coeff_localPowerSeries, coeff_mk]
    show psiHom ((P.primeIdealPow n : (Ideal (𝓞 Kz))⁰) : Ideal (𝓞 Kz)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.coe_primeIdealPow, map_pow]
  have key : mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) =
      ∏ P ∈ S, (mk fun n ↦ psiHom P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f) := by
    ext k
    rw [coeff_mk, IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      isMultiplicative_psiArith hp.out S hcov k, Finset.prod_congr rfl hlaf, ← map_prod,
      ArithmeticFunction.ofPowerSeries_apply_pow hp.out.one_lt]
  rw [key, ← hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun P _ ↦ subst_mul_one_sub _ hf0)

/-! ### The Rankin–Selberg side -/

omit hp in
theorem sqEta_prime_pow (hp' : p.Prime) (k : ℕ) :
    sqEta (p ^ k) =
      if 2 ∣ k then ((etaShimura (p : ZMod 144) : ℂ) * p ^ 3) ^ (k / 2) else 0 := by
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    rw [show p ^ (2 * m) = p ^ m * p ^ m by ring, sqEta_mul_self,
      Nat.mul_div_cancel_left m two_pos, Nat.cast_pow, map_pow]
    push_cast
    ring
  · apply sqEta_eq_zero
    rintro ⟨m, hm⟩
    apply hk
    have hm' : m * m = p ^ k := hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact pow_ne_zero k hp'.ne_zero (by rw [← hm']; rfl)
    have := congrArg (fun n ↦ n.factorization p) hm'
    simp only [Nat.factorization_mul hm0 hm0, Nat.factorization_pow, hp'.factorization_self,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mul_one] at this
    exact ⟨m.factorization p, by omega⟩

omit hp in
theorem rsCoeff_series (hp' : p.Prime) :
    mk (fun k ↦ rsCoeff (p ^ k)) = mk (fun i ↦ sqEta (p ^ i)) * mk (fun j ↦ abCoeff (p ^ j)) := by
  ext k
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, rsCoeff,
    LSeries.convolution, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ toArithmeticFunction sqEta x *
      toArithmeticFunction abCoeff y), Nat.sum_divisors_prime_pow hp']
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [toArithmeticFunction, Nat.pow_div hik hp'.pos, hp'.ne_zero]

omit hp in
theorem sqEta_series (hp' : p.Prime) :
    mk (fun i ↦ sqEta (p ^ i)) * (1 - C ((etaShimura (p : ZMod 144) : ℂ) * p ^ 3) * X ^ 2) = 1 := by
  have h : mk (fun i ↦ sqEta (p ^ i)) =
      (mk fun n ↦ ((etaShimura (p : ZMod 144) : ℂ) * p ^ 3) ^ n).subst
        ((X : PowerSeries ℂ) ^ 2) := by
    ext i
    rw [coeff_mk, coeff_subst_X_pow two_ne_zero, sqEta_prime_pow hp']
    simp
  rw [h]
  exact subst_mul_one_sub _ two_ne_zero

theorem abCoeff_series (h5 : 5 ≤ p) :
    satakePS p * mk (fun k ↦ abCoeff (p ^ k)) = 1 - C ((chiM4 p : ℂ) * p ^ 3) * X ^ 2 := by
  have hP := rankin_local_P w24 w24_rel p h5
  simp only at hP
  have hmk : mk (fun k ↦ abCoeff (p ^ k)) =
      mk (fun k ↦ coeffA w24 w24_rel ((p : ℤ) ^ k) * coeffB w24 w24_rel ((p : ℤ) ^ k)) := by
    ext k
    rw [coeff_mk, coeff_mk, abCoeff_eq]
    push_cast
    rfl
  rw [hmk]
  exact hP

theorem rsCoeff_series_mul (h5 : 5 ≤ p) : mk (fun k ↦ rsCoeff (p ^ k)) * satakePS p = 1 := by
  have hE := sqEta_series hp.out
  rw [eta_prime_ge_five hp.out h5] at hE
  rw [rsCoeff_series hp.out, mul_assoc, mul_comm (mk _) (satakePS p), abCoeff_series h5, hE]

/-! ### `p = 2, 3` -/

theorem small_series (hp2 : p = 2 ∨ p = 3) :
    mk (fun k ↦ rsCoeff (p ^ k)) = 1 ∧ mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) = 1 := by
  constructor
  · rw [rsCoeff_series hp.out]
    have hA : mk (fun j ↦ abCoeff (p ^ j)) = 1 := by
      ext j
      rw [coeff_mk, coeff_one]
      rcases j with _ | j
      · simp [abCoeff_one]
      · rw [if_neg (Nat.succ_ne_zero j)]
        exact abCoeff_pow_small hp2 (Nat.succ_pos j)
    have hE := sqEta_series hp.out
    rw [eta_small hp2, zero_mul, map_zero, zero_mul, sub_zero, mul_one] at hE
    rw [hA, hE, mul_one]
  · ext k
    rw [coeff_mk, coeff_one]
    rcases k with _ | k
    · rw [pow_zero, normCoeff_apply_one, if_pos rfl]
      exact isMultiplicative_psiArith.map_one
    · rw [if_neg (Nat.succ_ne_zero k), normCoeff_eq_sum_absNormFiber]
      apply Finset.sum_eq_zero
      intro I hI
      apply psiHom_eq_zero_of_not_coprime
      rw [Ideal.mem_absNormFiber.mp hI]
      intro h
      have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) h
      rcases hp2 with rfl | rfl <;> norm_num at this

/-- **At every prime, the two coefficient series agree.** -/
theorem series_eq : mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) = mk (fun k ↦ rsCoeff (p ^ k)) := by
  by_cases h5 : 5 ≤ p
  · exact eq_of_mul_eq_one (normCoeff_series h5) (rsCoeff_series_mul h5)
  · have hp2 : p = 2 ∨ p = 3 := by
      have h2 := hp.out.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp.out (by decide)
    obtain ⟨h1, h2⟩ := small_series hp2
    rw [h1, h2]

/-! ### Multiplicativity and the global identity -/

theorem isMultiplicative_abCoeff : (toArithmeticFunction abCoeff).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [toArithmeticFunction, abCoeff_one], fun {m n} hm hn hmn ↦ ?_⟩
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn,
    if_false]
  exact abCoeff_mul hmn

theorem sq_of_mul_sq {m n d : ℕ} (hmn : m.Coprime n) (hd : d * d = m * n) : ∃ a, m = a * a := by
  obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow (a := m) (b := n) (c := d) (k := 2)
    (by rw [Nat.isUnit_iff]; exact hmn) (by rw [← hd]; ring)
  exact ⟨e, by rw [he]; ring⟩

theorem isMultiplicative_sqEta : (toArithmeticFunction sqEta).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn hmn ↦ ?_⟩
  · have := sqEta_mul_self 1
    simp only [mul_one, Nat.cast_one, map_one, one_pow] at this
    simp [toArithmeticFunction, this]
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn,
    if_false]
  by_cases hms : ∃ a, m = a * a
  · by_cases hns : ∃ b, n = b * b
    · obtain ⟨a, rfl⟩ := hms
      obtain ⟨b, rfl⟩ := hns
      rw [show a * a * (b * b) = a * b * (a * b) by ring, sqEta_mul_self, sqEta_mul_self,
        sqEta_mul_self, Nat.cast_mul, map_mul]
      push_cast
      ring
    · rw [sqEta_eq_zero (n := n) (fun ⟨d, hd⟩ ↦ hns ⟨d, hd.symm⟩),
        sqEta_eq_zero (n := m * n) (fun ⟨d, hd⟩ ↦ hns (sq_of_mul_sq hmn.symm (d := d)
          (by rw [mul_comm n m]; exact hd))), mul_zero]
  · rw [sqEta_eq_zero (n := m) (fun ⟨d, hd⟩ ↦ hms ⟨d, hd.symm⟩),
      sqEta_eq_zero (n := m * n) (fun ⟨d, hd⟩ ↦ hms (sq_of_mul_sq hmn (d := d) hd)), zero_mul]

/-- **`L(ψ)` over the ideals is `L_RS`**, as arithmetic functions: the sum of `ψ` over the ideals
of `ℤ[ζ₁₂]` of norm `n` is `Σ_{m²k = n} η(m)m³ a_k b̄_k`. -/
theorem normCoeff_psi_eq :
    normCoeff Kz psiArith = toArithmeticFunction sqEta * toArithmeticFunction abCoeff := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    isMultiplicative_psiArith.normCoeff _ (isMultiplicative_sqEta.mul isMultiplicative_abCoeff)]
  intro q i hq
  have : Fact q.Prime := ⟨hq⟩
  have h := congrArg (coeff i) (series_eq (p := q))
  rw [coeff_mk, coeff_mk] at h
  exact h

theorem normCoeff_psi_apply (n : ℕ) : normCoeff Kz psiArith n = rsCoeff n := by
  rw [normCoeff_psi_eq]
  rfl

/-- **`L(ψ, t) = L_RS(t)`** for every `t`. -/
theorem LSeries_psi_eq (t : ℂ) : LSeries (normCoeff Kz psiArith) t = LSeries rsCoeff t := by
  congr 1
  funext n
  exact normCoeff_psi_apply n

/-- `ψ̄` (the conjugate ideal function) gives the same `L`-function: the coefficients are real. -/
theorem LSeries_psi_star_eq (t : ℂ) :
    LSeries (normCoeff Kz (star psiArith)) t = LSeries (normCoeff Kz psiArith) t := by
  congr 1
  funext n
  rw [normCoeff_star_apply, normCoeff_psi_apply]
  exact RankinTate.rsCoeff_conj n

/-! ### The sum over the ideals converges for `Re t > 5/2` -/

theorem norm_w24 : ‖w24‖ = 1 := by
  show ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24)‖ = 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 24 = ((Real.pi / 12 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem w24_pow_six : w24 ^ 6 = Complex.I := by
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24) ^ 6 = Complex.I
  rw [← Complex.exp_nat_mul, show ((6 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 24) =
    ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem w24_pow_eight : w24 ^ 8 = -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h4 : w24 ^ 4 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24) ^ 4 = _
    rw [← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 24) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show w24 ^ 8 = (w24 ^ 4) ^ 2 by ring, h4]
  push_cast
  linear_combination (-1 / 4 : ℂ) * hs + (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq

theorem norm_w24_pow (n : ℕ) : ‖w24 ^ n‖ = 1 := by rw [norm_pow, norm_w24, one_pow]

theorem norm_conjI (α : GaussianInt) :
    ‖conjI w24 α‖ = Real.sqrt (ladderGauss.nrm α) := by
  have h : ‖conjI w24 α‖ ^ 2 = ladderGauss.nrm α := by
    rw [conjI, w24_pow_six, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    show _ = (((α.re ^ 2 + α.im ^ 2 : ℤ)) : ℝ)
    push_cast
    ring
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_embR (β : Zω) : ‖embR w24 β‖ ^ 2 = ladderRho.nrm β := by
  rw [embR, w24_pow_eight, Complex.sq_norm, Complex.normSq_apply]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_re, Complex.div_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im]
  show _ = ((nrmE β : ℤ) : ℝ)
  simp only [nrmE]
  push_cast
  norm_num
  linear_combination ((β.im : ℝ) ^ 2 / 4) * hs

theorem norm_omega1_le (α : GaussianInt) : ‖omega1 w24 α‖ ≤ 1 := by
  unfold omega1
  split_ifs
  · simp
  · rw [norm_w24_pow]

theorem norm_omega2_le (β : Zω) : ‖omega2 w24 β‖ ≤ 1 := by
  unfold omega2
  split_ifs
  · simp
  · rw [norm_w24_pow]

theorem norm_phiI_le {α : GaussianInt} (hα : IsCoprime (ladderGauss.nrm α) 6) :
    ‖phiI α‖ ≤ Real.sqrt (ladderGauss.nrm α) := by
  obtain ⟨u, hu, -, e⟩ := phiI_eq_g1 hα
  rw [e, g1_apply, norm_mul, norm_conjI, ladderGauss.nrm_mul,
    ladderGauss.nrm_eq (N := 1) (by rw [hu]; simp), one_mul]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (norm_omega1_le _)

theorem norm_phiR_le {β : Zω} (hβ : IsCoprime (ladderRho.nrm β) 6) :
    ‖phiR β‖ ≤ ladderRho.nrm β := by
  rw [phiR_eq_g2 hβ, g2_apply, norm_mul, norm_pow, norm_embR]
  exact mul_le_of_le_one_left (by exact_mod_cast ladderRho.nrm_nonneg β) (norm_omega2_le _)

/-- **`|ψ(𝔞)| ≤ N𝔞^{3/2}`**: `ψ` has weight `3/2` (`|φ_i| = N^{1/2}`, `|φ_ρ| = N`). -/
theorem norm_psiHom_le (I : Ideal (𝓞 Kz)) :
    ‖psiHom I‖ ≤ (absNorm I : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨x, rfl⟩ := exists_span I
  have hN : (absNorm (span {x}) : ℝ) = (normC (coords x) : ℝ) := by
    rw [← coord_coords x, absNorm_span_coord, coords_coord]
    exact_mod_cast Int.toNat_of_nonneg (normC_nonneg _)
  rw [psiHom_span, psiElt, hN]
  split_ifs with h
  · have h1 := norm_phiI_le (α := n1 x) (by rwa [nrm_n1])
    have h2 := norm_phiR_le (β := n2 x) (by rwa [nrm_n2])
    rw [nrm_n1] at h1
    rw [nrm_n2] at h2
    have hN0 : (0 : ℝ) ≤ normC (coords x) := by exact_mod_cast normC_nonneg _
    rw [norm_mul, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hN0 (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  · rw [norm_zero]
    exact Real.rpow_nonneg (by exact_mod_cast normC_nonneg _) _

theorem summable_idealTerm_psi {t : ℂ} (ht : 5 / 2 < t.re) :
    Summable (idealTerm Kz psiArith t) := by
  have hs : Summable fun I : (Ideal (𝓞 Kz))⁰ ↦
      (absNorm (I : Ideal (𝓞 Kz)) : ℝ) ^ (-(t.re - 3 / 2)) :=
    summable_absNorm_rpow_ideal_iff.mpr (by linarith)
  refine Summable.of_norm_bounded hs (fun I ↦ ?_)
  have hpos : (0 : ℝ) < absNorm (I : Ideal (𝓞 Kz)) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  rw [norm_idealTerm, show -(t.re - 3 / 2) = 3 / 2 - t.re by ring, Real.rpow_sub hpos]
  exact div_le_div_of_nonneg_right (norm_psiHom_le _) (Real.rpow_nonneg hpos.le _)

/-- **`L_RS(t) = Σ_𝔞 ψ(𝔞) N𝔞^{−t}`**, the sum over the nonzero ideals of `ℤ[ζ₁₂]`, absolutely
convergent for `Re t > 5/2`. -/
theorem LSeries_rsCoeff_eq_tsum_ideals {t : ℂ} (ht : 5 / 2 < t.re) :
    LSeries rsCoeff t =
      ∑' 𝔞 : (Ideal (𝓞 Kz))⁰, psiHom 𝔞 / (absNorm (𝔞 : Ideal (𝓞 Kz)) : ℂ) ^ t := by
  rw [← LSeries_psi_eq, LSeries_normCoeff Kz (summable_idealTerm_psi ht)]
  exact tsum_congr fun I ↦ idealTerm_def Kz psiArith t I

/-! ### The completed function and its functional equation, over the ideals -/

/-- **`Λ(ψ, t)` is the completion of the ideal sum**: for `Re t > 7/2`,
`Λ(ψ, t) = 2 · 144^{t−1} π^{1−t} (4π)^{−t} Γ(t − 1) Γ(t) Σ_𝔞 ψ(𝔞) N𝔞^{−t}`. -/
theorem completedRS_eq_psi {t : ℂ} (ht : 7 / 2 < t.re) :
    completedRS t = 2 * (144 : ℂ) ^ (t - 1) * (Real.pi : ℂ) ^ (1 - t) *
      ((4 * Real.pi : ℝ) : ℂ) ^ (-t) * Complex.Gamma (t - 1) * Complex.Gamma t *
        LSeries (normCoeff Kz psiArith) t := by
  rw [completedRS_eq ht, LSeries_psi_eq]

/-- **`Λ(ψ̄, t)` is the completion of the ideal sum of `ψ̄`**, for `Re t > 7/2`. -/
theorem completedRSbar_eq_psi_star {t : ℂ} (ht : 7 / 2 < t.re) :
    RankinTate.completedRSbar t = 2 * (144 : ℂ) ^ (t - 1) * (Real.pi : ℂ) ^ (1 - t) *
      ((4 * Real.pi : ℝ) : ℂ) ^ (-t) * Complex.Gamma (t - 1) * Complex.Gamma t *
        LSeries (normCoeff Kz (star psiArith)) t := by
  rw [RankinTate.completedRSbar_eq, completedRS_eq_psi ht, LSeries_psi_star_eq]

/-- **Hecke's functional equation over the ideals of `ℤ[ζ₁₂]`**: `Λ(ψ, t)`, entire, completing
`Σ_𝔞 ψ(𝔞)N𝔞^{−t}`, satisfies `Λ(ψ, 4 − t) = W · Λ(ψ̄, t)` with `W` Tate's root number
`W_∞ χ_u(12) τ(χ_f)/√144 = −1`. -/
theorem functional_equation_psi (t : ℂ) :
    completedRS (4 - t) =
      Zeta12.TateGlobal.tateW Complex.I
        (Zeta12.TateGlobal.gaussGlobal Zeta12.TateGlobal.w24) * RankinTate.completedRSbar t :=
  RankinTate.completedRS_four_sub_tateW t

/-! ### The forced central zero -/

/-- **`Λ(ψ, t)` is odd about the centre**: `Λ(ψ, 2 + u) = −Λ(ψ, 2 − u)`, from the sign `W = −1`. -/
theorem completedRS_two_add (u : ℂ) : completedRS (2 + u) = -completedRS (2 - u) := by
  rw [← completedRS_four_sub, show (4 : ℂ) - (2 - u) = 2 + u by ring]

/-- **The forced central zero**: `Λ(ψ, 2) = 0`. The sign `−1` of the functional equation forces
`Λ(ψ, t)` to vanish at the centre; `Λ` is not identically zero (`exists_completedRS_ne_zero`), so
the sign is determined. -/
theorem completedRS_two_eq_zero : completedRS 2 = 0 := by
  have h := completedRS_two_add 0
  rw [add_zero, sub_zero] at h
  linear_combination h / 2

/-! ### `Λ(ψ, t)` is not identically zero

Without this, `Λ ≡ 0` would satisfy every functional equation and the sign `W = −1` would say
nothing. The first coefficient of `L_RS` is `1`, so `L_RS(x) → 1` along real `x → ∞`
(Mathlib's `LSeries_eventually_eq_zero_iff'`), and the Gamma prefactor does not vanish. -/

/-- The first Rankin–Selberg coefficient: `rsCoeff 1 = sqEta 1 · a₁ b̄₁ = 1`. -/
theorem rsCoeff_one : rsCoeff 1 = 1 := by
  have h1 : sqEta 1 = 1 := by simpa using sqEta_mul_self 1
  simp [rsCoeff, LSeries.convolution, ArithmeticFunction.mul_apply]
  simp [_root_.toArithmeticFunction, h1, abCoeff_one]

/-- **`Λ(ψ, t)` is not identically zero**: some `t` has `Λ(ψ, t) ≠ 0`. -/
theorem exists_completedRS_ne_zero : ∃ t : ℂ, completedRS t ≠ 0 := by
  by_contra! h
  have hL : (fun x : ℝ ↦ LSeries rsCoeff x) =ᶠ[Filter.atTop] 0 := by
    filter_upwards [Filter.eventually_gt_atTop (7 / 2 : ℝ)] with x hx
    have ht : (7 / 2 : ℝ) < (x : ℂ).re := by simpa using hx
    have h0 := h x
    rw [completedRS_eq ht] at h0
    have hG1 : Complex.Gamma ((x : ℂ) - 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hG : Complex.Gamma (x : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * Real.pi) ≠ 0)
    simpa [hG1, hG, Complex.cpow_eq_zero_iff, hpi, h4pi] using h0
  rcases LSeries_eventually_eq_zero_iff'.mp hL with h1 | htop
  · exact one_ne_zero (rsCoeff_one.symm.trans (h1 1 one_ne_zero))
  · have hs := LSeriesSummable_rsCoeff (s := (3 : ℂ)) (by norm_num)
    have := hs.abscissaOfAbsConv_le
    rw [htop] at this
    exact absurd this (not_le.mpr (EReal.coe_lt_top _))

end TauTrack.PsiRankinSelberg.PsiLSeries
