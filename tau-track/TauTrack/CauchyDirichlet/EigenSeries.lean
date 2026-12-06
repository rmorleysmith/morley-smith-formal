module

public import TauTrack.CauchyDirichlet.Bell
public import TauTrack.CauchyDirichlet.Hecke
public import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
import Mathlib.Tactic

/-!
# Hecke eigen-series: from the `q`-expansion module to Euler products

A `q`-series lives in the Cauchy algebra. Its coefficient sequence, read as an arithmetic
function, lives in the Dirichlet algebra. This file shows that being a Hecke eigenvector on the
Cauchy side is the same as being an Euler product with quadratic local factors on the Dirichlet
side.

* `coeffAF F`: the coefficients `n ↦ a_n` (`n ≥ 1`) of a power series, as an arithmetic function.
* `coeff_one_heckeSeries`: **the first coefficient of `T_n F` is `a_n`**. This is why an
  eigenvalue is a coefficient.
* `heckeSeries_eigen`: **a purely formal statement.** Let `F ∈ ℂ⟦q⟧` with `a_1 ≠ 0`, and suppose
  `T_n F = λ_n F` for the weight-`k` operators `heckeSeries k n` and every `n ≥ 1`. Then
  `λ_n = a_n/a_1`, `λ` is multiplicative, and its Bell series at every prime is
  `1/(1 − λ_p X + p^{k−1} X²)`. No modularity is used, only the coefficient formula of `T_n`.
  The relations `T(mn) = T(m)T(n)` come out of the eigenvector rather than going in.
* `eigenCoeff_isMultiplicative`, `bellSeries_eigenCoeff`, `eigenCoeff_eq_eulerProduct`: for a
  normalised Hecke eigenform of TauCeti (`HeckeRing.GL2.Eigenform N k`, any level and nebentypus `χ`),
  the coefficient function is the formal Euler product
  `∏_p (1 − a_p p^{−s} + χ(p) p^{k−1} p^{−2s})^{−1}`. TauCeti supplies the two recursions
  (`Eigenform.qExpansion_coeff_mul`, `Eigenform.qExpansion_coeff_prime_pow_add_two`); the Euler
  product packaging is `TauTrack.multiplicativeEquiv`.
* `eigenCoeff_inverse`, `tau_inverse`: the Dirichlet inverse of the coefficients (the "fermionic"
  count of the unpublished notes on physical parallels §A16) is multiplicative, `−a_p` at `p`, `χ(p)p^{k−1}` at `p²`,
  and zero off the cube-free numbers.
* `tau_eq_eulerProduct`: Ramanujan's `τ` is `∏_p (1 − τ(p) X + p^{11} X²)^{−1}` (Mordell, 1917),
  from TauCeti's recursions for `Δ`.

Credits: Hecke (1937); Mordell (1917) for `τ`; the eigenform theory and its recursions are
TauCeti's. No novelty is claimed.
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack.CauchyDirichlet

/-! ## Coefficients as an arithmetic function -/

/-- The coefficients `n ↦ a_n` for `n ≥ 1` of a power series, as an arithmetic function (the
constant term is dropped). -/
noncomputable def coeffAF {R : Type*} [CommRing R] (F : R⟦X⟧) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else coeff n F, by simp⟩

theorem coeffAF_apply {R : Type*} [CommRing R] (F : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) :
    coeffAF F n = coeff n F := by
  simp [coeffAF, hn]

/-- The arithmetic function of a `q`-series without constant term gives back the series. -/
theorem qSeries_coeffAF {R : Type*} [CommRing R] {F : R⟦X⟧} (hF : constantCoeff F = 0) :
    qSeries (coeffAF F) = F := by
  ext n
  rw [coeff_qSeries]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hF]
  · exact coeffAF_apply F hn.ne'

/-! ## Formal eigen-series -/

/-- **The first coefficient of `T_n F` is the `n`-th coefficient of `F`.** -/
theorem coeff_one_heckeSeries (k : ℤ) (n : ℕ) (F : ℂ⟦X⟧) :
    coeff 1 (heckeSeries k n F) = coeff n F := by
  simp [coeff_heckeSeries]

/-- The coefficient identity of an eigen-series: `λ_n a_m = ∑_{d ∣ (m, n)} d^{k−1} a_{mn/d²}`. -/
theorem eigen_coeff (k : ℤ) {F : ℂ⟦X⟧} {lam : ArithmeticFunction ℂ}
    (hF : ∀ n, n ≠ 0 → heckeSeries k n F = lam n • F) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    lam n * coeff m F =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) * coeff (m * n / d ^ 2) F := by
  rw [← coeff_heckeSeries, hF n hn, coeff_smul, smul_eq_mul]

/-- **Hecke eigen-series are Euler products** (formal, any weight `k`). If `a_1 ≠ 0` and
`T_n F = λ_n F` for all `n ≥ 1`, then `λ_n = a_n / a_1`, `λ` is multiplicative, and
`bellSeries p λ · (1 − λ_p X + p^{k−1} X²) = 1` at every prime `p`. -/
theorem heckeSeries_eigen (k : ℤ) {F : ℂ⟦X⟧} (hF1 : coeff 1 F ≠ 0)
    {lam : ArithmeticFunction ℂ} (hF : ∀ n, n ≠ 0 → heckeSeries k n F = lam n • F) :
    (∀ n, n ≠ 0 → lam n * coeff 1 F = coeff n F) ∧ lam.IsMultiplicative ∧
      ∀ p : ℕ, p.Prime → bellSeries p lam * heckePoly (lam p) ((p : ℂ) ^ (k - 1)) = 1 := by
  have hlam : ∀ n, n ≠ 0 → lam n * coeff 1 F = coeff n F := fun n hn => by
    have := eigen_coeff k hF 1 hn
    simpa using this
  have cancel : ∀ x y : ℂ, x * coeff 1 F = y * coeff 1 F → x = y := fun x y h =>
    mul_right_cancel₀ hF1 h
  have hmult : lam.IsMultiplicative := by
    refine ⟨cancel _ _ (by rw [hlam 1 one_ne_zero, one_mul]), fun {m n} hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hc := eigen_coeff k hF m hn.ne'
    rw [Nat.Coprime.gcd_eq_one hmn] at hc
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_zpow, one_mul,
      one_pow, Nat.div_one] at hc
    apply cancel
    rw [hlam _ (Nat.mul_ne_zero hm.ne' hn.ne'), ← hc, ← hlam m hm.ne']
    ring
  refine ⟨hlam, hmult, fun p hp => bellSeries_mul_heckePoly_of_isMultiplicative hmult fun e => ?_⟩
  have hpe : ∀ e, p ^ e ≠ 0 := fun e => pow_ne_zero e hp.ne_zero
  have hc := eigen_coeff k hF (p ^ (e + 1)) hp.ne_zero
  rw [Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero e)), hp.divisors,
    Finset.sum_pair hp.one_lt.ne] at hc
  have e1 : p ^ (e + 1) * p / 1 ^ 2 = p ^ (e + 2) := by rw [one_pow, Nat.div_one, ← pow_succ]
  have e2 : p ^ (e + 1) * p / p ^ 2 = p ^ e :=
    Nat.div_eq_of_eq_mul_left (pow_pos hp.pos 2) (by ring)
  rw [e1, e2, Nat.cast_one, one_zpow, one_mul, ← hlam _ (hpe (e + 1)), ← hlam _ (hpe (e + 2)),
    ← hlam _ (hpe e)] at hc
  apply cancel
  linear_combination -hc

/-! ## TauCeti's Hecke eigenforms as Euler products -/

open HeckeRing.GL2 in
/-- The coefficient function of a TauCeti Hecke eigenform. -/
noncomputable def eigenCoeff {N : ℕ} [NeZero N] {k : ℤ} (f : Eigenform N k) :
    ArithmeticFunction ℂ :=
  coeffAF (UpperHalfPlane.qExpansion 1 f.toCuspForm)

open HeckeRing.GL2 in
theorem eigenCoeff_isMultiplicative {N : ℕ} [NeZero N] {k : ℤ} (f : Eigenform N k)
    (h₁ : coeff 1 (UpperHalfPlane.qExpansion 1 f.toCuspForm) = 1) :
    (eigenCoeff f).IsMultiplicative := by
  refine ⟨by rw [eigenCoeff, coeffAF_apply _ one_ne_zero, h₁], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [eigenCoeff, coeffAF_apply _ (Nat.mul_ne_zero hm.ne' hn.ne'), coeffAF_apply _ hm.ne',
    coeffAF_apply _ hn.ne']
  exact f.qExpansion_coeff_mul h₁ hmn

open HeckeRing.GL2 in
/-- **The local factor of a Hecke eigenform**: at every prime `p`, the Bell series of the
coefficients is `1/(1 − a_p X + χ(p) p^{k−1} X²)`. -/
theorem bellSeries_eigenCoeff {N : ℕ} [NeZero N] {k : ℤ} (f : Eigenform N k)
    (h₁ : coeff 1 (UpperHalfPlane.qExpansion 1 f.toCuspForm) = 1) {p : ℕ} (hp : p.Prime) :
    bellSeries p (eigenCoeff f) * heckePoly (eigenCoeff f p)
      ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1)) = 1 := by
  refine bellSeries_mul_heckePoly_of_isMultiplicative (eigenCoeff_isMultiplicative f h₁) fun e => ?_
  have hpe : ∀ e, p ^ e ≠ 0 := fun e => pow_ne_zero e hp.ne_zero
  simp only [eigenCoeff, coeffAF_apply _ (hpe _), coeffAF_apply _ hp.ne_zero]
  rw [f.qExpansion_coeff_prime_pow_add_two h₁ hp e]

open HeckeRing.GL2 in
/-- **A normalised Hecke eigenform is the Euler product of its local factors**, as formal
Dirichlet series. -/
theorem eigenCoeff_eq_eulerProduct {N : ℕ} [NeZero N] {k : ℤ} (f : Eigenform N k)
    (h₁ : coeff 1 (UpperHalfPlane.qExpansion 1 f.toCuspForm) = 1) :
    eigenCoeff f = eulerProduct fun p : Nat.Primes => ofPowerSeries p
      (invOfUnit (heckePoly (eigenCoeff f p)
        ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) (p : ℕ) * ((p : ℕ) : ℂ) ^ (k - 1))) 1) := by
  conv_lhs => rw [← eulerProduct_bellSeries (eigenCoeff_isMultiplicative f h₁)]
  congr 1
  funext p
  rw [bellSeries_eq_invOfUnit (bellSeries_eigenCoeff f h₁ p.prop)]

/-! ## Ramanujan's `τ` -/

/-- Ramanujan's `τ(n)`, the coefficients of `Δ`, as an arithmetic function. -/
noncomputable def tauAF : ArithmeticFunction ℂ :=
  coeffAF (UpperHalfPlane.qExpansion 1 ModularForm.discriminant)

theorem tauAF_isMultiplicative : tauAF.IsMultiplicative := by
  refine ⟨by rw [tauAF, coeffAF_apply _ one_ne_zero,
    ModularForm.discriminant_qExpansion_coeff_one], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [tauAF, coeffAF_apply _ (Nat.mul_ne_zero hm.ne' hn.ne'), coeffAF_apply _ hm.ne',
    coeffAF_apply _ hn.ne']
  exact TauCeti.ModularForm.discriminant_qExpansion_coeff_mul hmn

/-- `∑_e τ(pᵉ) Xᵉ = 1/(1 − τ(p) X + p^{11} X²)`. -/
theorem bellSeries_tauAF {p : ℕ} (hp : p.Prime) :
    bellSeries p tauAF * heckePoly (tauAF p) ((p : ℂ) ^ 11) = 1 := by
  refine bellSeries_mul_heckePoly_of_isMultiplicative tauAF_isMultiplicative fun e => ?_
  have hpe : ∀ e, p ^ e ≠ 0 := fun e => pow_ne_zero e hp.ne_zero
  simp only [tauAF, coeffAF_apply _ (hpe _), coeffAF_apply _ hp.ne_zero]
  exact TauCeti.ModularForm.discriminant_qExpansion_coeff_prime_pow_add_two hp e

/-- **Ramanujan's `τ` is an Euler product** (Mordell, 1917), as formal Dirichlet series:
`∑ τ(n) n^{−s} = ∏_p (1 − τ(p) p^{−s} + p^{11−2s})^{−1}`. -/
theorem tau_eq_eulerProduct :
    tauAF = eulerProduct fun p : Nat.Primes => ofPowerSeries p
      (invOfUnit (heckePoly (tauAF p) (((p : ℕ) : ℂ) ^ 11)) 1) := by
  conv_lhs => rw [← eulerProduct_bellSeries tauAF_isMultiplicative]
  congr 1
  funext p
  rw [bellSeries_eq_invOfUnit (bellSeries_tauAF p.prop)]


/-! ## The fermionic inverses -/

open HeckeRing.GL2 in
/-- **The fermionic inverse of a Hecke eigenform.** The Dirichlet inverse `μ_f` of the coefficients
of a normalised eigenform is multiplicative, `μ_f(p) = −a_p`, `μ_f(p²) = χ(p)p^{k−1}`, and
`μ_f(n) = 0` whenever a cube divides `n`. -/
theorem eigenCoeff_inverse {N : ℕ} [NeZero N] {k : ℤ} (f : Eigenform N k)
    (h₁ : coeff 1 (UpperHalfPlane.qExpansion 1 f.toCuspForm) = 1) :
    ∃ g : ArithmeticFunction ℂ, g.IsMultiplicative ∧ g * eigenCoeff f = 1 ∧
      ∀ p : ℕ, p.Prime → g p = -eigenCoeff f p ∧
        g (p ^ 2) = (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) ∧
        ∀ n, p ^ 3 ∣ n → g n = 0 := by
  obtain ⟨g, hg, hinv, hb⟩ := exists_inverse_of_bellSeries_mul_heckePoly
    (eigenCoeff_isMultiplicative f h₁) (fun p => eigenCoeff f p)
    (fun p => (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) (p : ℕ) * ((p : ℕ) : ℂ) ^ (k - 1))
    (fun p => bellSeries_eigenCoeff f h₁ p.prop)
  refine ⟨g, hg, hinv, fun p hp => ?_⟩
  obtain ⟨h1, h2, -⟩ := apply_prime_pow_of_bellSeries_eq_heckePoly (hb ⟨p, hp⟩)
  exact ⟨h1, h2, fun n hn => apply_eq_zero_of_cube_dvd hg hb hp hn⟩

/-- **The fermionic inverse of `τ`**: `μ_Δ(p) = −τ(p)`, `μ_Δ(p²) = p^{11}`, and `μ_Δ` vanishes off
the cube-free numbers. -/
theorem tau_inverse :
    ∃ g : ArithmeticFunction ℂ, g.IsMultiplicative ∧ g * tauAF = 1 ∧
      ∀ p : ℕ, p.Prime → g p = -tauAF p ∧ g (p ^ 2) = (p : ℂ) ^ 11 ∧
        ∀ n, p ^ 3 ∣ n → g n = 0 := by
  obtain ⟨g, hg, hinv, hb⟩ := exists_inverse_of_bellSeries_mul_heckePoly tauAF_isMultiplicative
    (fun p => tauAF p) (fun p => ((p : ℕ) : ℂ) ^ 11) (fun p => bellSeries_tauAF p.prop)
  refine ⟨g, hg, hinv, fun p hp => ?_⟩
  obtain ⟨h1, h2, -⟩ := apply_prime_pow_of_bellSeries_eq_heckePoly (hb ⟨p, hp⟩)
  exact ⟨h1, h2, fun n hn => apply_eq_zero_of_cube_dvd hg hb hp hn⟩

end TauTrack.CauchyDirichlet
