module

public import TauTrack.Zeros.Eisenstein
public import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Primes and the rows of zeros of `E₆` and `E₄`

The zeros of `E₆` lie at the heights `1/(c² + d²)` and those of `E₄` at the heights
`(√3/2)/(c² − c d + d²)`, with `c, d` coprime (`Zeros/Eisenstein.lean`).

* `exists_E₆_zero_im_eq_inv_prime_iff`: for a prime `p`, **`E₆` has a zero at height `1/p` if and
  only if `p ≢ 3 (mod 4)`**, that is, if and only if `p` is not a prime of the Gaussian integers
  (`p = 2` or `p ≡ 1 mod 4`). The existence is Fermat's two-square theorem (Mathlib,
  `Nat.Prime.sq_add_sq`).
* `mod_three_of_E₄_zero_im`: if `E₄` has a zero at height `(√3/2)/p` for a prime `p`, then
  `p ≢ 2 (mod 3)`.

The converse for `E₄` (every prime `p = 3` or `p ≡ 1 mod 3` is `c² − c d + d²`, the analogue of
Fermat's theorem for the Eisenstein integers) is in `EisensteinPrimes.lean`.

Batch S24(a), part (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups

namespace TauTrack

theorem sq_add_sq_emod_four (c d : ℤ) : (c ^ 2 + d ^ 2) % 4 ≠ 3 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' c <;> obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' d <;>
    ring_nf <;> omega

theorem sq_sub_mul_add_sq_emod_three (c d : ℤ) : (c ^ 2 - c * d + d ^ 2) % 3 ≠ 2 := by
  have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hd : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  have key : (c ^ 2 - c * d + d ^ 2) % 3 = ((c % 3) ^ 2 - (c % 3) * (d % 3) + (d % 3) ^ 2) % 3 := by
    simp [Int.add_emod, Int.sub_emod, Int.mul_emod, pow_two]
  rw [key]
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;> rw [h, h'] <;> decide

/-- **`E₆` has a zero at height `1/p` if and only if `p ≢ 3 (mod 4)`.** -/
theorem exists_E₆_zero_im_eq_inv_prime_iff {p : ℕ} (hp : p.Prime) :
    (∃ z : ℍ, E₆ z = 0 ∧ z.im = 1 / (p : ℝ)) ↔ p % 4 ≠ 3 := by
  rw [exists_E₆_zero_im_iff]
  constructor
  · rintro ⟨c, d, -, h⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h1 : (p : ℝ) = (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
      have := congrArg (fun x : ℝ => x⁻¹) h
      simpa using this
    have h2 : (p : ℤ) = c ^ 2 + d ^ 2 := by exact_mod_cast h1
    have h3 := sq_add_sq_emod_four c d
    rw [← h2] at h3
    omega
  · intro h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h
    have hcop : Nat.Coprime a b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg : Nat.gcd a b * Nat.gcd a b ∣ p := by
        rw [← hab, pow_two, pow_two]
        exact dvd_add (mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a b))
          (mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right a b))
      exact Nat.isUnit_iff.mp (hp.prime.squarefree _ hg)
    refine ⟨(a : ℤ), (b : ℤ), Nat.isCoprime_iff_coprime.mpr hcop, ?_⟩
    have : (p : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hab.symm
    push_cast
    rw [this]

/-- If `E₄` has a zero at height `(√3/2)/p`, then `p ≢ 2 (mod 3)`. -/
theorem mod_three_of_E₄_zero_im {p : ℕ} (hp : p.Prime)
    (h : ∃ z : ℍ, E₄ z = 0 ∧ z.im = (Real.sqrt 3 / 2) / (p : ℝ)) : p % 3 ≠ 2 := by
  rw [exists_E₄_zero_im_iff] at h
  obtain ⟨c, d, -, h⟩ := h
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hN : (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    exact (div_ne_zero hs hp0) h
  have h1 : (p : ℝ) = (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 := by
    rw [div_eq_div_iff hp0 hN] at h
    exact (mul_left_cancel₀ hs h).symm
  have h2 : (p : ℤ) = c ^ 2 - c * d + d ^ 2 := by exact_mod_cast h1
  have h3 := sq_sub_mul_add_sq_emod_three c d
  rw [← h2] at h3
  omega

end TauTrack
