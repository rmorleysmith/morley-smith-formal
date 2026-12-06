module

public import TauTrack.Dedekind.Cyclotomic
public import TauTrack.Dedekind.BellHom
public import TauTrack.Zeros.IdealCount
import Mathlib.Tactic

/-!
# The Dedekind zeta function of `ℚ(ζ₁₂) = ℚ(i, √−3)` as a convolution of four characters

Let `K` be the twelfth cyclotomic field. Its ring of integers contains both `ℤ[i]` and `ℤ[ρ]`.

* `chiTwelve`: the character `χ₁₂ = χ₋₄ χ₋₃` modulo `12`.
* `twelveAF = ζ * χ₋₄ * χ₋₃ * χ₁₂`, a Dirichlet convolution of four characters.
* `bellSeries_normCoeff_one_twelve`: at every prime `p` the local factors agree,
  `(1 − X^f)^{−g} = (1 − X)⁻¹(1 − χ₋₄(p)X)⁻¹(1 − χ₋₃(p)X)⁻¹(1 − χ₁₂(p)X)⁻¹`.
* `normCoeff_one_twelve`, `dedekindZetaCoeff_twelve`: **the number of ideals of `𝓞 K` of norm `n`
  is `(ζ * χ₋₄ * χ₋₃ * χ₁₂)(n)`.**
* `dedekindZeta_twelve`: **`ζ_K(s) = ζ(s) L(s, χ₋₄) L(s, χ₋₃) L(s, χ₁₂)`** for `Re s > 1`.

## The local factors

`(f, g)` = (residue degree, number of primes above `p`), from TauCeti's cyclotomic splitting law.

| `p` | `f` | `g` | `χ₋₄(p)` | `χ₋₃(p)` | `χ₁₂(p)` |
|---|---|---|---|---|---|
| `≡ 1 (mod 12)` | 1 | 4 | 1 | 1 | 1 |
| `≡ 5` | 2 | 2 | 1 | −1 | −1 |
| `≡ 7` | 2 | 2 | −1 | 1 | −1 |
| `≡ 11` | 2 | 2 | −1 | −1 | 1 |
| `2` (ramified) | 2 | 1 | 0 | −1 | 0 |
| `3` (ramified) | 2 | 1 | −1 | 0 | 0 |

The quadratic cases `ζ_{ℚ(i)} = ζ·L(χ₋₄)` and `ζ_{ℚ(ρ)} = ζ·L(χ₋₃)` used in
`dedekindZeta_twelve_eq_gaussian_mul` and `dedekindZeta_twelve_eq_eisenstein_mul` are those of
`Zeros/IdealCount.lean`.

Batch S24(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries NumberField Ideal
open TauCeti TauCeti.IdealArithmeticFunction TauCeti.NumberField

namespace TauTrack

/-! ## The characters at a prime -/

theorem chiThree_natCast (n : ℕ) :
    chiThree (n : ZMod 3) = ((quadraticChar (ZMod 3) (n : ZMod 3) : ℤ) : ℂ) := rfl

theorem chiFour_of_mod_four_eq_one {p : ℕ} (h : p % 4 = 1) : chiFour (p : ZMod 4) = 1 := by
  rw [chiFour_natCast, ZMod.χ₄_nat_one_mod_four h]
  simp

theorem chiFour_of_mod_four_eq_three {p : ℕ} (h : p % 4 = 3) : chiFour (p : ZMod 4) = -1 := by
  rw [chiFour_natCast, ZMod.χ₄_nat_three_mod_four h]
  simp

theorem chiFour_of_even {p : ℕ} (h : p % 2 = 0) : chiFour (p : ZMod 4) = 0 := by
  rw [chiFour_natCast, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left h]
  simp

theorem chiThree_of_mod_three_eq_one {p : ℕ} (h : p % 3 = 1) : chiThree (p : ZMod 3) = 1 := by
  have e : quadraticChar (ZMod 3) ((1 : ℕ) : ZMod 3) = 1 := by decide
  rw [chiThree_natCast, ← ZMod.natCast_mod p 3, h, e]
  simp

theorem chiThree_of_mod_three_eq_two {p : ℕ} (h : p % 3 = 2) : chiThree (p : ZMod 3) = -1 := by
  have e : quadraticChar (ZMod 3) ((2 : ℕ) : ZMod 3) = -1 := by decide
  rw [chiThree_natCast, ← ZMod.natCast_mod p 3, h, e]
  simp

theorem chiThree_of_mod_three_eq_zero {p : ℕ} (h : p % 3 = 0) : chiThree (p : ZMod 3) = 0 := by
  have e : quadraticChar (ZMod 3) ((0 : ℕ) : ZMod 3) = 0 := by decide
  rw [chiThree_natCast, ← ZMod.natCast_mod p 3, h, e]
  simp

/-- The character `χ₁₂ = χ₋₄ χ₋₃` modulo `12`. -/
noncomputable def chiTwelve : DirichletCharacter ℂ 12 :=
  DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) chiFour *
    DirichletCharacter.changeLevel (by norm_num : 3 ∣ 12) chiThree

theorem chiTwelve_of_coprime {p : ℕ} (h : p.Coprime 12) :
    chiTwelve (p : ZMod 12) = chiFour (p : ZMod 4) * chiThree (p : ZMod 3) := by
  have hc : IsCoprime (p : ℤ) ((12 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have h4 := DirichletCharacter.changeLevel_eq_cast_of_dvd' chiFour (by norm_num : 4 ∣ 12) hc
  have h3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' chiThree (by norm_num : 3 ∣ 12) hc
  simp only [Int.cast_natCast] at h4 h3
  rw [chiTwelve, MulChar.mul_apply, h4, h3]

theorem chiTwelve_of_not_coprime {p : ℕ} (h : ¬ p.Coprime 12) : chiTwelve (p : ZMod 12) = 0 :=
  MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])

/-! ## The convolution of the four characters -/

/-- `ζ * χ₋₄ * χ₋₃ * χ₁₂`. -/
noncomputable def twelveAF : ArithmeticFunction ℂ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) * charAF chiFour * charAF chiThree *
    charAF chiTwelve

theorem bellSeries_twelveAF {p : ℕ} (hp : p.Prime) :
    bellSeries p twelveAF = geomSeries 1 * geomSeries (chiFour (p : ZMod 4)) *
      geomSeries (chiThree (p : ZMod 3)) * geomSeries (chiTwelve (p : ZMod 12)) := by
  rw [twelveAF, bellSeries_mul hp, bellSeries_mul hp, bellSeries_mul hp, bellSeries_zeta hp, bellSeries_charAF _ hp,
    bellSeries_charAF _ hp, bellSeries_charAF _ hp]

theorem isMultiplicative_twelveAF : twelveAF.IsMultiplicative :=
  ((ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction chiFour)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction chiThree)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction chiTwelve)

section Field

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {12} ℚ K]

/-- One case of the comparison of local factors. -/
theorem bellSeries_normCoeff_one_twelve_aux {p k m f g : ℕ} [Fact p.Prime] (hn : 12 = p ^ k * m)
    (hm : ¬ p ∣ m) (hord : orderOf (p : ZMod m) = f) (hf : f ≠ 0) (hg : g * f = m.totient)
    {a b c : ℂ} (ha : chiFour (p : ZMod 4) = a) (hb : chiThree (p : ZMod 3) = b)
    (hc : chiTwelve (p : ZMod 12) = c)
    (hpoly : (1 - (PowerSeries.X : PowerSeries ℂ) ^ f) ^ g =
      (1 - PowerSeries.C 1 * PowerSeries.X) * (1 - PowerSeries.C a * PowerSeries.X) *
        (1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C c * PowerSeries.X)) :
    bellSeries p (normCoeff K (1 : IdealArithmeticFunction K)) = bellSeries p twelveAF := by
  rw [bellSeries_normCoeff_one_cyclotomic (K := K) hn hm (g := g) (by rw [hord]; exact hg), hord,
    bellSeries_twelveAF (Fact.out), ha, hb, hc]
  exact stepSeries_pow_eq_geomSeries_mul hf hpoly

/-- **The local factors of `ζ_{ℚ(ζ₁₂)}` and of `ζ L(χ₋₄) L(χ₋₃) L(χ₁₂)` agree at every prime.** -/
theorem bellSeries_normCoeff_one_twelve {p : ℕ} (hp : p.Prime) :
    bellSeries p (normCoeff K (1 : IdealArithmeticFunction K)) = bellSeries p twelveAF := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h2 : p = 2
  · subst h2
    refine bellSeries_normCoeff_one_twelve_aux K (k := 2) (m := 3) (f := 2) (g := 1) (a := 0) (b := -1)
      (c := 0) (by norm_num) (by norm_num) (orderOf_eq_prime (by decide) (by decide))
      (by norm_num) (by decide) (chiFour_of_even (by norm_num))
      (chiThree_of_mod_three_eq_two (by norm_num))
      (chiTwelve_of_not_coprime (by decide)) ?_
    simp only [_root_.map_one, _root_.map_neg, _root_.map_zero]
    ring
  by_cases h3 : p = 3
  · subst h3
    refine bellSeries_normCoeff_one_twelve_aux K (k := 1) (m := 4) (f := 2) (g := 1) (a := -1) (b := 0)
      (c := 0) (by norm_num) (by norm_num) (orderOf_eq_prime (by decide) (by decide))
      (by norm_num) (by decide) (chiFour_of_mod_four_eq_three (by norm_num))
      (chiThree_of_mod_three_eq_zero (by norm_num))
      (chiTwelve_of_not_coprime (by decide)) ?_
    simp only [_root_.map_one, _root_.map_neg, _root_.map_zero]
    ring
  -- `p ≥ 5`
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hp3 : p % 3 ≠ 0 := fun h0 =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hndvd : ¬ p ∣ 12 := by
    intro hd
    have h12' : (12 : ℕ) = 2 * 2 * 3 := by norm_num
    rw [h12'] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h <;>
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have hcop : p.Coprime 12 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd
  have hcast : ∀ r : ℕ, p % 12 = r → ((p : ℕ) : ZMod 12) = ((r : ℕ) : ZMod 12) := fun r hr => by
    rw [← ZMod.natCast_mod p 12, hr]
  have h12 : Nat.totient 12 = 4 := by decide
  have hr : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hr with hr | hr | hr | hr
  · refine bellSeries_normCoeff_one_twelve_aux K (k := 0) (m := 12) (f := 1) (g := 4) (a := 1) (b := 1)
      (c := 1) (by norm_num) hndvd (by rw [hcast 1 hr]; simp) (by norm_num) (by rw [h12])
      (chiFour_of_mod_four_eq_one (by omega)) (chiThree_of_mod_three_eq_one (by omega)) ?_ ?_
    · rw [chiTwelve_of_coprime hcop, chiFour_of_mod_four_eq_one (by omega),
        chiThree_of_mod_three_eq_one (by omega), mul_one]
    · simp only [_root_.map_one]
      ring
  · refine bellSeries_normCoeff_one_twelve_aux K (k := 0) (m := 12) (f := 2) (g := 2) (a := 1) (b := -1)
      (c := -1) (by norm_num) hndvd
      (by rw [hcast 5 hr]; exact orderOf_eq_prime (by decide) (by decide)) (by norm_num)
      (by rw [h12]) (chiFour_of_mod_four_eq_one (by omega))
      (chiThree_of_mod_three_eq_two (by omega)) ?_ ?_
    · rw [chiTwelve_of_coprime hcop, chiFour_of_mod_four_eq_one (by omega),
        chiThree_of_mod_three_eq_two (by omega), one_mul]
    · simp only [_root_.map_one, _root_.map_neg]
      ring
  · refine bellSeries_normCoeff_one_twelve_aux K (k := 0) (m := 12) (f := 2) (g := 2) (a := -1) (b := 1)
      (c := -1) (by norm_num) hndvd
      (by rw [hcast 7 hr]; exact orderOf_eq_prime (by decide) (by decide)) (by norm_num)
      (by rw [h12]) (chiFour_of_mod_four_eq_three (by omega))
      (chiThree_of_mod_three_eq_one (by omega)) ?_ ?_
    · rw [chiTwelve_of_coprime hcop, chiFour_of_mod_four_eq_three (by omega),
        chiThree_of_mod_three_eq_one (by omega), mul_one]
    · simp only [_root_.map_one, _root_.map_neg]
      ring
  · refine bellSeries_normCoeff_one_twelve_aux K (k := 0) (m := 12) (f := 2) (g := 2) (a := -1)
      (b := -1) (c := 1) (by norm_num) hndvd
      (by rw [hcast 11 hr]; exact orderOf_eq_prime (by decide) (by decide)) (by norm_num)
      (by rw [h12]) (chiFour_of_mod_four_eq_three (by omega))
      (chiThree_of_mod_three_eq_two (by omega)) ?_ ?_
    · rw [chiTwelve_of_coprime hcop, chiFour_of_mod_four_eq_three (by omega),
        chiThree_of_mod_three_eq_two (by omega)]
      norm_num
    · simp only [_root_.map_one, _root_.map_neg]
      ring

/-- **The ideal-counting function of `ℚ(ζ₁₂)` is `ζ * χ₋₄ * χ₋₃ * χ₁₂`.** -/
theorem normCoeff_one_twelve : normCoeff K (1 : IdealArithmeticFunction K) = twelveAF := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    isMultiplicative_one.normCoeff _ isMultiplicative_twelveAF).mpr fun p k hp => ?_
  have h := congrArg (PowerSeries.coeff k) (bellSeries_normCoeff_one_twelve K hp)
  simpa only [coeff_bellSeries] using h

/-- **The number of ideals of `𝓞 K` of norm `n`, `K = ℚ(ζ₁₂)`, is `(ζ * χ₋₄ * χ₋₃ * χ₁₂)(n)`.** -/
theorem dedekindZetaCoeff_twelve {n : ℕ} (hn : n ≠ 0) :
    (dedekindZetaCoeff K n : ℂ) = twelveAF n := by
  rw [← normCoeff_one_twelve K, normCoeff_one_apply, ite_eq_right hn]

/-- **`ζ_{ℚ(ζ₁₂)}(s) = ζ(s) L(s, χ₋₄) L(s, χ₋₃) L(s, χ₁₂)`** for `Re s > 1`. -/
theorem dedekindZeta_twelve {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s * chiFour.LFunction s * chiThree.LFunction s * chiTwelve.LFunction s := by
  have h1 := LSeriesSummable_zetaC hs
  have h4 := LSeriesSummable_charAF chiFour hs
  have h3 := LSeriesSummable_charAF chiThree hs
  have h12 := LSeriesSummable_charAF chiTwelve hs
  have h14 := ArithmeticFunction.LSeriesSummable_mul h1 h4
  have h143 := ArithmeticFunction.LSeriesSummable_mul h14 h3
  rw [dedekindZeta_eq_LSeries_normCoeff_one, normCoeff_one_twelve K, twelveAF,
    ArithmeticFunction.LSeries_mul' h143 h12, ArithmeticFunction.LSeries_mul' h14 h3,
    ArithmeticFunction.LSeries_mul' h1 h4, LSeries_zetaC hs, LSeries_charAF chiFour hs,
    LSeries_charAF chiThree hs, LSeries_charAF chiTwelve hs]

/-- **`ζ_{ℚ(ζ₁₂)} = ζ_{ℚ(i)} · L(χ₋₃) · L(χ₁₂)`**: over `ℚ(i)` only two factors are added. -/
theorem dedekindZeta_twelve_eq_gaussian_mul {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = dedekindZeta (CyclotomicField 4 ℚ) s *
      (chiThree.LFunction s * chiTwelve.LFunction s) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [dedekindZeta_twelve K hs, dedekindZeta_gaussian _ hs]
  ring

/-- **`ζ_{ℚ(ζ₁₂)} = ζ_{ℚ(ρ)} · L(χ₋₄) · L(χ₁₂)`.** -/
theorem dedekindZeta_twelve_eq_eisenstein_mul {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = dedekindZeta (CyclotomicField 3 ℚ) s *
      (chiFour.LFunction s * chiTwelve.LFunction s) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  rw [dedekindZeta_twelve K hs, dedekindZeta_eisenstein _ hs]
  ring

end Field

/-! ## Ideals of prime norm -/

/-- The value of the convolution at a prime: `1 + χ₋₄(p) + χ₋₃(p) + χ₁₂(p)`. -/
theorem twelveAF_prime {p : ℕ} (hp : p.Prime) :
    twelveAF p = 1 + chiFour (p : ZMod 4) + chiThree (p : ZMod 3) + chiTwelve (p : ZMod 12) := by
  have h := congrArg (PowerSeries.coeff 1) (bellSeries_twelveAF hp)
  rw [coeff_bellSeries, pow_one] at h
  rw [h]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, geomSeries]
  ring

/-- `(ζ * χ₋₄ * χ₋₃ * χ₁₂)(p)` is `4` for `p ≡ 1 (mod 12)` and `0` for every other prime. -/
theorem twelveAF_prime_eq {p : ℕ} (hp : p.Prime) :
    twelveAF p = if p % 12 = 1 then 4 else 0 := by
  rw [twelveAF_prime hp]
  by_cases h2 : p = 2
  · subst h2
    rw [chiFour_of_even (by norm_num), chiThree_of_mod_three_eq_two (by norm_num),
      chiTwelve_of_not_coprime (by decide)]
    norm_num
  by_cases h3 : p = 3
  · subst h3
    rw [chiFour_of_mod_four_eq_three (by norm_num), chiThree_of_mod_three_eq_zero (by norm_num),
      chiTwelve_of_not_coprime (by decide)]
    norm_num
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hp3 : p % 3 ≠ 0 := fun h0 =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hcop : p.Coprime 12 := by
    have h12' : (12 : ℕ) = 2 * 2 * 3 := by norm_num
    rw [h12']
    have c2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr h2
    have c3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr h3
    exact (c2.mul_right c2).mul_right c3
  rw [chiTwelve_of_coprime hcop]
  have hr : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hr with hr | hr | hr | hr
  · rw [chiFour_of_mod_four_eq_one (by omega), chiThree_of_mod_three_eq_one (by omega),
      ite_eq_left hr]
    norm_num
  · rw [chiFour_of_mod_four_eq_one (by omega), chiThree_of_mod_three_eq_two (by omega),
      ite_eq_right (by omega)]
    norm_num
  · rw [chiFour_of_mod_four_eq_three (by omega), chiThree_of_mod_three_eq_one (by omega),
      ite_eq_right (by omega)]
    norm_num
  · rw [chiFour_of_mod_four_eq_three (by omega), chiThree_of_mod_three_eq_two (by omega),
      ite_eq_right (by omega)]
    norm_num

/-- **`ℤ[ζ₁₂]` has four ideals of prime norm `p` if `p ≡ 1 (mod 12)`, and none otherwise.** -/
theorem dedekindZetaCoeff_twelve_prime (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {12} ℚ K] {p : ℕ} (hp : p.Prime) :
    dedekindZetaCoeff K p = if p % 12 = 1 then 4 else 0 := by
  have h := dedekindZetaCoeff_twelve K hp.ne_zero
  rw [twelveAF_prime_eq hp] at h
  split_ifs with h1
  · rw [ite_eq_left h1] at h
    exact_mod_cast h
  · rw [ite_eq_right h1] at h
    exact_mod_cast h

end TauTrack
