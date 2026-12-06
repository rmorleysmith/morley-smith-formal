module

public import TauTrack.Zeros.EisensteinLattice
public import TauTrack.Zeros.EisensteinPrimes
import Mathlib.Tactic

/-!
# Convolving `ζ` with a character counts ideals: `ℤ[i]` and `ℤ[ρ]`

For a quadratic field `K` of discriminant `D`, TauCeti proves that the number of ideals of `𝓞 K`
of norm `n` is `(1 * χ_D)(n) = ∑_{d ∣ n} χ_D(d)`
(`TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors`), the Dirichlet convolution of the constant
function `1` (whose Dirichlet series is `ζ`) with the character `χ_D`. This file states the two
cases used in this library in concrete terms, and reads the earlier results through them.

For `K = ℚ(i)` (any field with `IsCyclotomicExtension {4} ℚ K`):

* `dedekindZetaCoeff_gaussian`: **the number of ideals of `ℤ[i]` of norm `n` is `∑_{d ∣ n} χ₄(d)`**;
  `dedekindZetaCoeff_gaussian_eq_zetaMul`: it is the value at `n` of `ζ * χ₄`.
* `card_sq_add_sq_eq_four_mul`: `#{a² + b² = n} = 4 × (number of ideals of norm n)`.
* `dedekindZetaCoeff_gaussian_prime`: for a prime `p` the number of ideals of norm `p` is
  `1 + χ₄(p)`: **`2` if `p ≡ 1 (mod 4)`, `1` if `p = 2`, `0` if `p ≡ 3 (mod 4)`**
  (`dedekindZetaCoeff_gaussian_prime_eq`).
* `dedekindZeta_gaussian`: `ζ_{ℚ(i)}(s) = ζ(s) L(s, χ₄)` for `Re s > 1`.
* `exists_E₆_zero_iff_exists_ideal`: **`E₆` has a zero at height `1/p` if and only if `ℤ[i]` has an
  ideal of norm `p`.**
* `realEisenstein_I_eq_dedekindZeta`: **`E*(i, s) = 4 ζ_{ℚ(i)}(s)`**.

For `K = ℚ(ρ)` (`IsCyclotomicExtension {3} ℚ K`) the same with `χ₋₃`, six units, `E₄`, and
`E*(ρ, s) = 6 (√3/2)^s ζ_{ℚ(ρ)}(s)`.

Batch S24(a), (b), quadratic case (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open NumberField Ideal Module UpperHalfPlane ModularForm EisensteinSeries
open TauCeti.Multiquadratic

namespace TauTrack

/-! ## The Gaussian integers -/

section Gaussian

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

theorem finrank_gaussian : finrank ℚ K = 2 := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  exact TauCeti.NumberField.GaussianRationals.finrank_eq_two hζ.minpoly_toInteger_eq_X_sq_add_one
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)

theorem discr_gaussian : discr K = -4 := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  exact TauCeti.NumberField.GaussianRationals.discr_eq_neg_four
    hζ.minpoly_toInteger_eq_X_sq_add_one (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)

/-- **The number of ideals of `ℤ[i]` of norm `n` is `∑_{d ∣ n} χ₄(d)`.** -/
theorem dedekindZetaCoeff_gaussian {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.dedekindZetaCoeff K n : ℤ) = ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  rw [TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors (finrank_gaussian K) hn]
  exact Finset.sum_congr rfl fun d _ => fundamentalDiscriminantChar_eq_χ₄ _ (discr_gaussian K) d

/-- The number of ideals of `ℤ[i]` of norm `n` is the value at `n` of the convolution `ζ * χ₄`. -/
theorem dedekindZetaCoeff_gaussian_eq_zetaMul {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.dedekindZetaCoeff K n : ℂ) = chiFour.zetaMul n := by
  rw [zetaMul_chiFour, ← dedekindZetaCoeff_gaussian K hn]
  push_cast
  rfl

/-- The number of representations of `n` as a sum of two squares is four times the number of
ideals of `ℤ[i]` of norm `n`. -/
theorem card_sq_add_sq_eq_four_mul {n : ℕ} (hn : n ≠ 0) :
    Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} =
      4 * TauCeti.dedekindZetaCoeff K n := by
  have h := card_sq_add_sq hn
  rw [← dedekindZetaCoeff_gaussian K hn] at h
  exact_mod_cast h

/-- For a prime `p`, the number of ideals of `ℤ[i]` of norm `p` is `1 + χ₄(p)`. -/
theorem dedekindZetaCoeff_gaussian_prime {p : ℕ} (hp : p.Prime) :
    (TauCeti.dedekindZetaCoeff K p : ℤ) = 1 + ZMod.χ₄ (p : ZMod 4) := by
  rw [dedekindZetaCoeff_gaussian K hp.ne_zero, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp

/-- **The number of ideals of `ℤ[i]` of prime norm `p`**: `1` for `p = 2`, `2` for
`p ≡ 1 (mod 4)`, `0` for `p ≡ 3 (mod 4)`. -/
theorem dedekindZetaCoeff_gaussian_prime_eq {p : ℕ} (hp : p.Prime) :
    TauCeti.dedekindZetaCoeff K p = if p = 2 then 1 else if p % 4 = 1 then 2 else 0 := by
  have h := dedekindZetaCoeff_gaussian_prime K hp
  split_ifs with h2 h1
  · subst h2
    have e : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [e] at h
    exact_mod_cast h
  · rw [ZMod.χ₄_nat_one_mod_four h1] at h
    exact_mod_cast h
  · have h3 : p % 4 = 3 := by
      have := hp.eq_two_or_odd
      omega
    rw [ZMod.χ₄_nat_three_mod_four h3, add_neg_cancel] at h
    exact_mod_cast h

/-- **`ζ_{ℚ(i)}(s) = ζ(s) L(s, χ₄)`** for `Re s > 1`. -/
theorem dedekindZeta_gaussian {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * chiFour.LFunction s := by
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff,
    ← DirichletCharacter.LSeries_zetaMul chiFour hs]
  exact LSeries_congr (fun {n} hn => dedekindZetaCoeff_gaussian_eq_zetaMul K hn) s

/-- `ℤ[i]` has an ideal of prime norm `p` if and only if `p ≢ 3 (mod 4)`. -/
theorem exists_ideal_absNorm_eq_prime_iff_gaussian {p : ℕ} (hp : p.Prime) :
    (∃ I : Ideal (𝓞 K), absNorm I = p) ↔ p % 4 ≠ 3 := by
  have : IsPrincipalIdealRing (𝓞 K) := TauCeti.isPrincipalIdealRing_ringOfIntegers_four K
  constructor
  · rintro ⟨I, hI⟩
    obtain ⟨x, hx⟩ := (gaussCoord_bijective K).2 (Submodule.IsPrincipal.generator I)
    have h := absNorm_span_gaussCoord K x
    rw [hx, Ideal.span_singleton_generator, hI] at h
    have h3 := sq_add_sq_emod_four (x 0) (x 1)
    rw [← h] at h3
    omega
  · intro h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h
    refine ⟨span {gaussCoord K ![(a : ℤ), (b : ℤ)]}, ?_⟩
    have h1 := absNorm_span_gaussCoord K ![(a : ℤ), (b : ℤ)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 : ((a : ℤ)) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    rw [h2] at h1
    exact_mod_cast h1

/-- **`E₆` has a zero at height `1/p` if and only if `ℤ[i]` has an ideal of norm `p`.** -/
theorem exists_E₆_zero_iff_exists_ideal {p : ℕ} (hp : p.Prime) :
    (∃ z : ℍ, E₆ z = 0 ∧ z.im = 1 / (p : ℝ)) ↔ ∃ I : Ideal (𝓞 K), absNorm I = p := by
  rw [exists_E₆_zero_im_eq_inv_prime_iff hp, exists_ideal_absNorm_eq_prime_iff_gaussian K hp]

end Gaussian

/-- **`E*(i, s) = 4 ζ_{ℚ(i)}(s)`** for real `s > 1`: the real-analytic Eisenstein series at `i` is
four times the Dedekind zeta function of `ℚ(i)`. -/
theorem realEisenstein_I_eq_dedekindZeta {s : ℝ} (hs : 1 < s) :
    (realEisenstein s I : ℂ) = 4 * dedekindZeta (CyclotomicField 4 ℚ) s := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [realEisenstein_I_eq hs, dedekindZeta_gaussian _ (by simpa using hs)]

/-! ## The Eisenstein integers -/

section Eisenstein

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem finrank_eisenstein : finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 3) K
    (Polynomial.cyclotomic.irreducible_rat (by norm_num)), Nat.totient_prime Nat.prime_three]

theorem discr_eisenstein : discr K = -3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [IsCyclotomicExtension.Rat.discr_prime 3 K]
  norm_num

/-- **The number of ideals of `ℤ[ρ]` of norm `n` is `∑_{d ∣ n} χ₋₃(d)`.** -/
theorem dedekindZetaCoeff_eisenstein {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.dedekindZetaCoeff K n : ℤ) =
      ∑ d ∈ n.divisors, quadraticChar (ZMod 3) (d : ZMod 3) := by
  rw [TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors (finrank_eisenstein K) hn]
  exact Finset.sum_congr rfl fun d _ =>
    fundamentalDiscriminantChar_eq_quadraticChar_three _ (discr_eisenstein K) d

/-- The number of ideals of `ℤ[ρ]` of norm `n` is the value at `n` of the convolution
`ζ * χ₋₃`. -/
theorem dedekindZetaCoeff_eisenstein_eq_zetaMul {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.dedekindZetaCoeff K n : ℂ) = chiThree.zetaMul n := by
  rw [zetaMul_chiThree, ← dedekindZetaCoeff_eisenstein K hn]
  push_cast
  rfl

/-- The number of representations of `n` by `c² − c d + d²` is six times the number of ideals of
`ℤ[ρ]` of norm `n`. -/
theorem card_sq_sub_mul_add_sq_eq_six_mul {n : ℕ} (hn : n ≠ 0) :
    Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = (n : ℤ)} =
      6 * TauCeti.dedekindZetaCoeff K n := by
  have h := card_sq_sub_mul_add_sq hn
  rw [← dedekindZetaCoeff_eisenstein K hn] at h
  exact_mod_cast h

/-- For a prime `p`, the number of ideals of `ℤ[ρ]` of norm `p` is `1 + χ₋₃(p)`. -/
theorem dedekindZetaCoeff_eisenstein_prime {p : ℕ} (hp : p.Prime) :
    (TauCeti.dedekindZetaCoeff K p : ℤ) = 1 + quadraticChar (ZMod 3) (p : ZMod 3) := by
  rw [dedekindZetaCoeff_eisenstein K hp.ne_zero, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp

/-- **The number of ideals of `ℤ[ρ]` of prime norm `p`**: `1` for `p = 3`, `2` for
`p ≡ 1 (mod 3)`, `0` for `p ≡ 2 (mod 3)`. -/
theorem dedekindZetaCoeff_eisenstein_prime_eq {p : ℕ} (hp : p.Prime) :
    TauCeti.dedekindZetaCoeff K p = if p = 3 then 1 else if p % 3 = 1 then 2 else 0 := by
  have h := dedekindZetaCoeff_eisenstein_prime K hp
  have hmod : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  rw [hmod] at h
  split_ifs with h3 h1
  · subst h3
    have e : quadraticChar (ZMod 3) ((3 % 3 : ℕ) : ZMod 3) = 0 := by decide
    rw [e] at h
    exact_mod_cast h
  · have e : quadraticChar (ZMod 3) ((1 : ℕ) : ZMod 3) = 1 := by decide
    rw [h1, e] at h
    exact_mod_cast h
  · have h2 : p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h0 =>
        h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    have e : quadraticChar (ZMod 3) ((2 : ℕ) : ZMod 3) = -1 := by decide
    rw [h2, e, add_neg_cancel] at h
    exact_mod_cast h

/-- **`ζ_{ℚ(ρ)}(s) = ζ(s) L(s, χ₋₃)`** for `Re s > 1`. -/
theorem dedekindZeta_eisenstein {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * chiThree.LFunction s := by
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff,
    ← DirichletCharacter.LSeries_zetaMul chiThree hs]
  exact LSeries_congr (fun {n} hn => dedekindZetaCoeff_eisenstein_eq_zetaMul K hn) s

/-- `ℤ[ρ]` has an ideal of prime norm `p` if and only if `p ≢ 2 (mod 3)`. -/
theorem exists_ideal_absNorm_eq_prime_iff_eisenstein {p : ℕ} (hp : p.Prime) :
    (∃ I : Ideal (𝓞 K), absNorm I = p) ↔ p % 3 ≠ 2 := by
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  constructor
  · rintro ⟨I, hI⟩
    obtain ⟨x, hx⟩ := (eisCoord_bijective K).2 (Submodule.IsPrincipal.generator I)
    have h := absNorm_span_eisCoord K x
    rw [hx, Ideal.span_singleton_generator, hI] at h
    have h3 := sq_sub_mul_add_sq_emod_three (x 0) (x 1)
    rw [← h] at h3
    omega
  · intro h
    obtain ⟨c, d, hcd⟩ : ∃ c d : ℤ, c ^ 2 - c * d + d ^ 2 = p := by
      have h3 : p % 3 = 0 ∨ p % 3 = 1 := by omega
      rcases h3 with h0 | h1
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
        exact ⟨1, -1, by rw [← this]; norm_num⟩
      · exact prime_eq_sq_sub_mul_add_sq hp h1
    refine ⟨span {eisCoord K ![c, d]}, ?_⟩
    have h1 := absNorm_span_eisCoord K ![c, d]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [hcd] at h1
    exact_mod_cast h1

/-- **`E₄` has a zero at height `(√3/2)/p` if and only if `ℤ[ρ]` has an ideal of norm `p`.** -/
theorem exists_E₄_zero_iff_exists_ideal {p : ℕ} (hp : p.Prime) :
    (∃ z : ℍ, E₄ z = 0 ∧ z.im = (Real.sqrt 3 / 2) / (p : ℝ)) ↔
      ∃ I : Ideal (𝓞 K), absNorm I = p := by
  rw [exists_E₄_zero_im_eq_prime_iff hp, exists_ideal_absNorm_eq_prime_iff_eisenstein K hp]

end Eisenstein

/-- **`E*(ρ, s) = 6 (√3/2)^s ζ_{ℚ(ρ)}(s)`** for real `s > 1`. -/
theorem realEisenstein_ρ_eq_dedekindZeta {s : ℝ} (hs : 1 < s) :
    (realEisenstein s ρ : ℂ) =
      (((Real.sqrt 3 / 2) ^ s : ℝ) : ℂ) * (6 * dedekindZeta (CyclotomicField 3 ℚ) s) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  rw [realEisenstein_ρ_eq hs, dedekindZeta_eisenstein _ (by simpa using hs)]

end TauTrack
