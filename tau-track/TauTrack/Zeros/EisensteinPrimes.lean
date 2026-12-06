module

public import TauTrack.Zeros.Primes
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Primes of the form `c² − c d + d²`, and the rows of zeros of `E₄`

* `exists_sq_add_self_add_one_eq_zero`: for a prime `p ≡ 1 (mod 3)` there is `x` modulo `p` with
  `x² + x + 1 = 0` (a primitive cube root of unity).
* `prime_eq_sq_sub_mul_add_sq`: **every prime `p ≡ 1 (mod 3)` is `c² − c d + d²`** for integers
  `c, d`. This is the analogue, for the Eisenstein integers `ℤ[ρ]`, of Fermat's two-square
  theorem: `c² − c d + d²` is the norm of `c ρ + d`.
* `exists_E₄_zero_im_eq_prime_iff`: for a prime `p`, **`E₄` has a zero at height `(√3/2)/p` if
  and only if `p ≢ 2 (mod 3)`**, that is, if and only if `p` is not a prime of the Eisenstein
  integers (`p = 3` or `p ≡ 1 mod 3`).

## Proof of the representation (Thue's argument)

Let `x² + x + 1 ≡ 0 (mod p)` and `k = ⌊√p⌋`. There are `(k + 1)² > p` pairs `(a, b)` with
`0 ≤ a, b ≤ k`, so two of them have the same value of `a − x b` modulo `p`. Their difference
`(a, b) ≠ (0, 0)` has `|a|, |b| ≤ k` and `a ≡ x b`, hence
`a² + a b + b² ≡ b² (x² + x + 1) ≡ 0 (mod p)`. Also `0 < a² + a b + b² ≤ 3 k² < 3 p`, so
`a² + a b + b²` is `p` or `2p`. It is not `2p`: `a² + a b + b²` is even only when `a`, `b` are both
even, and then it is divisible by `4`. Take `c = a`, `d = −b`.

Batch S24(a) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups

namespace TauTrack

/-- For a prime `p ≡ 1 (mod 3)` there is a primitive cube root of unity modulo `p`. -/
theorem exists_sq_add_self_add_one_eq_zero {p : ℕ} [Fact p.Prime] (h : p % 3 = 1) :
    ∃ x : ZMod p, x ^ 2 + x + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hu3 : u ^ 3 = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hu
    omega
  refine ⟨(u : ZMod p), ?_⟩
  have h3' : ((u : ZMod p)) ^ 3 = 1 := by
    have := congrArg Units.val hu3
    simpa using this
  have h1 : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h3'
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact absurd (Units.ext (by simpa using sub_eq_zero.mp h0)) hu1
  · exact h0

/-- If `a² + a b + b² = 2 q` then `q` is even. -/
theorem even_of_sq_add_mul_add_sq_eq_two_mul {a b q : ℤ} (h : a ^ 2 + a * b + b ^ 2 = 2 * q) :
    2 ∣ q := by
  obtain ⟨a', rfl | rfl⟩ := Int.even_or_odd' a <;> obtain ⟨b', rfl | rfl⟩ := Int.even_or_odd' b
  · exact ⟨a' ^ 2 + a' * b' + b' ^ 2, by linarith⟩
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t = 1 := ⟨q - 2 * a' ^ 2 - 2 * a' * b' - a' - 2 * b' ^ 2 - 2 * b',
      by linarith⟩
    omega
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t = 1 := ⟨q - 2 * a' ^ 2 - 2 * a' * b' - 2 * a' - 2 * b' ^ 2 - b',
      by linarith⟩
    omega
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t = 1 :=
      ⟨q - 2 * a' ^ 2 - 2 * a' * b' - 3 * a' - 2 * b' ^ 2 - 3 * b' - 1, by linarith⟩
    omega

/-- **Every prime `p ≡ 1 (mod 3)` is of the form `c² − c d + d²`.** -/
theorem prime_eq_sq_sub_mul_add_sq {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) :
    ∃ c d : ℤ, c ^ 2 - c * d + d ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_sq_add_self_add_one_eq_zero h
  set k := Nat.sqrt p with hk
  have hk1 : k * k ≤ p := Nat.sqrt_le p
  have hk2 : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  have hk3 : k * k ≠ p := by
    intro e
    rcases hp.eq_one_or_self_of_dvd k ⟨k, e.symm⟩ with h1 | h1
    · rw [h1] at e
      have := hp.one_lt
      omega
    · rw [h1] at e
      have := hp.one_lt
      nlinarith
  have hkp : (k : ℤ) * k < p := by exact_mod_cast lt_of_le_of_ne hk1 hk3
  -- pigeonhole
  let s : Finset (ℕ × ℕ) := Finset.range (k + 1) ×ˢ Finset.range (k + 1)
  let f : ℕ × ℕ → ZMod p := fun ab => (ab.1 : ZMod p) - x * (ab.2 : ZMod p)
  have hcard : (Finset.univ : Finset (ZMod p)).card < s.card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    exact hk2
  obtain ⟨u, hu, v, hv, huv, hfuv⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ (f a)))
  have hu' : u.1 < k + 1 ∧ u.2 < k + 1 := by
    simpa [s, Finset.mem_product] using hu
  have hv' : v.1 < k + 1 ∧ v.2 < k + 1 := by
    simpa [s, Finset.mem_product] using hv
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (u.1 : ℤ) - (v.1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (u.2 : ℤ) - (v.2 : ℤ) := ⟨_, rfl⟩
  have ha1 : -(k : ℤ) ≤ a ∧ a ≤ k := by omega
  have hb1 : -(k : ℤ) ≤ b ∧ b ≤ k := by omega
  have hab : (a : ZMod p) = x * (b : ZMod p) := by
    rw [ha, hb]
    push_cast
    have : (u.1 : ZMod p) - x * (u.2 : ZMod p) = (v.1 : ZMod p) - x * (v.2 : ZMod p) := hfuv
    linear_combination this
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply huv
    ext <;> omega
  have hNmod : ((a ^ 2 + a * b + b ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hab]
    linear_combination (b : ZMod p) ^ 2 * hx
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hNmod
  have hNpos : 0 < a ^ 2 + a * b + b ^ 2 := by
    rcases hne with h0 | h0
    · nlinarith [sq_nonneg (a + 2 * b), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (2 * a + b), sq_pos_of_ne_zero h0]
  have hNlt : a ^ 2 + a * b + b ^ 2 < 3 * (p : ℤ) := by
    have h1 : a ^ 2 ≤ (k : ℤ) * k := by nlinarith
    have h2 : b ^ 2 ≤ (k : ℤ) * k := by nlinarith
    have h3 : a * b ≤ (k : ℤ) * k := by nlinarith
    linarith
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hm1 : m = 1 ∨ m = 2 := by
    have h1 : 0 < m := by
      by_contra hcon
      have hcon' := not_lt.mp hcon
      nlinarith
    have h2 : m < 3 := by
      by_contra hcon
      have hcon' := not_lt.mp hcon
      nlinarith
    omega
  rcases hm1 with rfl | rfl
  · exact ⟨a, -b, by linarith⟩
  · exfalso
    have h2 : (2 : ℤ) ∣ p := even_of_sq_add_mul_add_sq_eq_two_mul (a := a) (b := b) (by linarith)
    have h2' : 2 ∣ p := by exact_mod_cast h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2'
    omega

/-- **`E₄` has a zero at height `(√3/2)/p` if and only if `p ≢ 2 (mod 3)`.** -/
theorem exists_E₄_zero_im_eq_prime_iff {p : ℕ} (hp : p.Prime) :
    (∃ z : ℍ, E₄ z = 0 ∧ z.im = (Real.sqrt 3 / 2) / (p : ℝ)) ↔ p % 3 ≠ 2 := by
  refine ⟨mod_three_of_E₄_zero_im hp, fun h => ?_⟩
  rw [exists_E₄_zero_im_iff]
  -- a representation `p = c² − c d + d²`
  obtain ⟨c, d, hcd⟩ : ∃ c d : ℤ, c ^ 2 - c * d + d ^ 2 = p := by
    have h3 : p % 3 = 0 ∨ p % 3 = 1 := by omega
    rcases h3 with h0 | h1
    · have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
      exact ⟨1, -1, by rw [← this]; norm_num⟩
    · exact prime_eq_sq_sub_mul_add_sq hp h1
  have hcop : IsCoprime c d := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg : ((Int.gcd c d : ℤ)) * (Int.gcd c d : ℤ) ∣ (p : ℤ) := by
      rw [← hcd, pow_two, pow_two]
      exact dvd_add (dvd_sub (mul_dvd_mul (Int.gcd_dvd_left c d) (Int.gcd_dvd_left c d))
        (mul_dvd_mul (Int.gcd_dvd_left c d) (Int.gcd_dvd_right c d)))
        (mul_dvd_mul (Int.gcd_dvd_right c d) (Int.gcd_dvd_right c d))
    have hg' : Int.gcd c d * Int.gcd c d ∣ p := by exact_mod_cast hg
    exact Nat.isUnit_iff.mp (hp.prime.squarefree _ hg')
  refine ⟨c, d, hcop, ?_⟩
  have : (p : ℝ) = (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 := by exact_mod_cast hcd.symm
  rw [this]

end TauTrack
