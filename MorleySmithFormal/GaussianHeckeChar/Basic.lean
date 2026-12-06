module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The Hecke Grössencharakter of `ℚ(i)` behind `η(4z)⁶` and harmonic lattice multipoles

Proofs of the seven statements in `GaussianHeckeChar.Challenge`.
-/

@[expose] public section

namespace MorleySmithFormal.GaussianHeckeChar

def gaussMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

noncomputable def psi (x : ℤ × ℤ) : ℂ :=
  if (2 : ℤ) ∣ x.1 + x.2 then 0
  else (if (2 : ℤ) ∣ x.2 then (1 : ℂ) else -1) * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) ^ 2

theorem psi_one : psi (1, 0) = 1 := by
  simp [psi]

private theorem dvd_two_iff_emod (m : ℤ) : (2 : ℤ) ∣ m ↔ m % 2 = 0 :=
  Int.dvd_iff_emod_eq_zero

theorem psi_mul_I (x : ℤ × ℤ) : psi (gaussMul (0, 1) x) = psi x := by
  rcases x with ⟨a, b⟩
  dsimp [psi, gaussMul]
  have h01 : (0 : ℤ) * a - 1 * b = -b := by ring
  have h02 : (0 : ℤ) * b + 1 * a = a := by ring
  rw [h01, h02]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h1 : (2 : ℤ) ∣ -b + a := by rw [dvd_two_iff_emod]; omega
    have h2 : (2 : ℤ) ∣ a + b := by rw [dvd_two_iff_emod]; omega
    simp [h1, h2]
  · have h1 : ¬ (2 : ℤ) ∣ -b + a := by rw [dvd_two_iff_emod]; omega
    have h2 : ¬ (2 : ℤ) ∣ a + b := by rw [dvd_two_iff_emod]; omega
    have h3 : (2 : ℤ) ∣ a := by rw [dvd_two_iff_emod]; omega
    have h4 : ¬ (2 : ℤ) ∣ b := by rw [dvd_two_iff_emod]; omega
    simp only [h1, h2, h3, h4, ↓reduceIte, Int.cast_neg, one_mul, neg_one_mul]
    apply Complex.ext <;> simp [sq]
  · have h1 : ¬ (2 : ℤ) ∣ -b + a := by rw [dvd_two_iff_emod]; omega
    have h2 : ¬ (2 : ℤ) ∣ a + b := by rw [dvd_two_iff_emod]; omega
    have h3 : ¬ (2 : ℤ) ∣ a := by rw [dvd_two_iff_emod]; omega
    have h4 : (2 : ℤ) ∣ b := by rw [dvd_two_iff_emod]; omega
    simp only [h1, h2, h3, h4, ↓reduceIte, Int.cast_neg, one_mul, neg_one_mul]
    apply Complex.ext <;> simp [sq]
  · have h1 : (2 : ℤ) ∣ -b + a := by rw [dvd_two_iff_emod]; omega
    have h2 : (2 : ℤ) ∣ a + b := by rw [dvd_two_iff_emod]; omega
    simp [h1, h2]

theorem psi_mul_neg_one (x : ℤ × ℤ) : psi (gaussMul (-1, 0) x) = psi x := by
  rcases x with ⟨a, b⟩
  dsimp [psi, gaussMul]
  have h1 : (-1 : ℤ) * a - 0 * b = -a := by ring
  have h2 : (-1 : ℤ) * b + 0 * a = -b := by ring
  rw [h1, h2]
  have hsum : (2 : ℤ) ∣ -a + -b ↔ (2 : ℤ) ∣ a + b := by
    rw [dvd_two_iff_emod, dvd_two_iff_emod]
    omega
  have hb : (2 : ℤ) ∣ -b ↔ (2 : ℤ) ∣ b := by
    rw [dvd_two_iff_emod, dvd_two_iff_emod]
    omega
  simp only [hsum, hb]
  split_ifs <;> apply Complex.ext <;> simp [sq]

private theorem mul_mod_two (u v : ℤ) (hu : u % 2 = 0 ∨ u % 2 = 1) (hv : v % 2 = 0 ∨ v % 2 = 1) :
    (u * v) % 2 = u % 2 * (v % 2) := by
  rw [Int.mul_emod]
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2 <;> simp [h1, h2]

theorem psi_mul (x y : ℤ × ℤ) : psi (gaussMul x y) = psi x * psi y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  dsimp [psi, gaussMul]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  have hsum_mod : (a * c - b * d + (a * d + b * c)) % 2 =
      ((a % 2 * (c % 2) - b % 2 * (d % 2)) % 2 + (a % 2 * (d % 2) + b % 2 * (c % 2)) % 2) % 2 := by
    rw [Int.add_emod, Int.sub_emod, Int.add_emod (a * d),
      mul_mod_two a c ha hc, mul_mod_two b d hb hd,
      mul_mod_two a d ha hd, mul_mod_two b c hb hc]
  have him_mod : (a * d + b * c) % 2 = (a % 2 * (d % 2) + b % 2 * (c % 2)) % 2 := by
    rw [Int.add_emod, mul_mod_two a d ha hd, mul_mod_two b c hb hc]
  have hs1 : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have hs2 : (c + d) % 2 = (c % 2 + d % 2) % 2 := Int.add_emod c d 2
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals
    simp only [dvd_two_iff_emod]
    rw [hsum_mod, him_mod, hs1, hs2, ha, hb, hc, hd]
    norm_num
    try (apply Complex.ext <;> simp [sq] <;> ring)

theorem psi_add_conj (a b : ℤ) (hodd : ¬ (2 : ℤ) ∣ a + b) :
    psi (a, b) + psi (a, -b) =
      (if (2 : ℤ) ∣ b then (2 : ℂ) else -2) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
  dsimp [psi]
  have h1 : ¬ (2 : ℤ) ∣ a + -b := by
    rw [dvd_two_iff_emod] at hodd ⊢
    omega
  have hb : (2 : ℤ) ∣ -b ↔ (2 : ℤ) ∣ b := by
    rw [dvd_two_iff_emod, dvd_two_iff_emod]
    omega
  simp only [hodd, h1, hb, ↓reduceIte, Int.cast_neg]
  split_ifs <;> apply Complex.ext <;> simp [sq] <;> ring

theorem split_prime_trace_bound (a b : ℝ) :
    |2 * (a ^ 2 - b ^ 2)| ≤ 2 * (a ^ 2 + b ^ 2) := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem hexadecapole_eq_re_pow_four (x y : ℝ) :
    x ^ 4 + y ^ 4 - 3 / 4 * (x ^ 2 + y ^ 2) ^ 2 =
      (((x : ℂ) + (y : ℂ) * Complex.I) ^ 4).re / 4 := by
  have hz : ((x : ℂ) + (y : ℂ) * Complex.I) = ⟨x, y⟩ := by apply Complex.ext <;> simp
  rw [hz]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  ring

end MorleySmithFormal.GaussianHeckeChar
