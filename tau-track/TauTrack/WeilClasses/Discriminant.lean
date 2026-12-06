module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The discriminant of a Weil sixfold, and the first open case

A sixfold of Weil type for `K = ℚ(i)` carries a hermitian form `h` on `K⁶` of signature `(3, 3)`. Markman's
discriminant is `det h` in `ℚ^× / Nm K^×` (arXiv:2502.03415, §1.1); the variety is of **split** Weil type iff the
discriminant is the class of `(−1)³ = −1` (Markman's ICM survey §11.5, citing Deligne–Milne Cor. 4.2), and Markman's
Thm 1.5.1 makes the Weil classes algebraic in that case. Norms from `ℚ(i)` are the sums of two rational squares, so
`h` is split iff `−det h` is a sum of two rational squares (`IsSplitSixfold`).

In the coordinates of S47 stage 5(a) (`lefschetz_hodge.py`), the polarisation `E_w = ∑ w_k e_k^* ∧ e_{6+k}^*` with
`K` acting by `(i, i, i, −i, −i, −i)` is the hermitian form `diag(w₀, w₁, w₂, −w₃, −w₄, −w₅)`
(`frontier_atlas.py`, B). Stage 5(a)'s test-bed has `w = 1`; this file proves:

* `exists_int_of_rat`: a rational solution of `x² + D y² = d` clears to an integer solution of
  `a² + D b² = d c²` with `c ≠ 0`.
* `int_sum_two_sq_eq_prime_mul_sq`, `not_sum_two_rat_sq_of_prime`: **a prime `p ≡ 3 mod 4` is not a sum of two
  rational squares** (descent: `a² + b² ≡ 0 mod p` forces `p ∣ a, b`, since `−1` is not a square mod `p`, then
  `p ∣ c`).
* `not_isSplitSixfold_of_prime`, `not_isSplitSixfold_three`: so `det h = −p` is **non-split** for every such `p`; in
  particular `h = diag(1, 1, 3, −1, −1, −1)` (`det_weilThree`). `isSplitSixfold_one`, `isSplitSixfold_two`: the
  controls `w = (1,…,1)` (stage 5(a)) and `w = (2, 1, …, 1)` are split (`1 = 1² + 0²`, `2 = 1² + 1²`).
* `not_norm_sqrtNegThree_two`: **`2` is not a norm from `ℚ(√−3)`** (`x² + 3y² = 2` has no rational solution;
  descent mod 3), so the first non-split class for `ℚ(√−3)` is `[−2]`.
* `det_conjTranspose_mul_mul`: `det(P* H P) = N(det P) · det H` over any commutative `*`-ring, so the
  discriminant is a class modulo norms.

The Hodge side does not see any of this: `WeilClasses/Family.lean` proves that the Weil classes are Hodge on every member
of the family iff the signature is `(p, p)`, with no reference to `h` beyond its signature. The discriminant is a
rational invariant (Landherr: rank, signature and discriminant classify hermitian forms over `K/ℚ`, `[memory]`).
The first open case, `K = ℚ(i)` with discriminant `[−3]`, is stage 5(a)'s Weil sixfold with one polarisation weight
changed from `1` to `3`. Open in the refereed literature (Mostaed, arXiv:2603.20268); claimed in the preprint
2610.00477, unrefereed as of November 2026.

S47 stage 8(a) (`docs/batches/S47-progress.md`).
-/

@[expose] public section

namespace TauTrack.WeilClasses

open Matrix

/-- A rational solution of `x² + D y² = d` clears denominators. -/
theorem exists_int_of_rat {D d : ℤ} {x y : ℚ} (h : x ^ 2 + D * y ^ 2 = d) :
    ∃ a b c : ℤ, c ≠ 0 ∧ a ^ 2 + D * b ^ 2 = d * c ^ 2 := by
  refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, by positivity, ?_⟩
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have key : ((x.num * y.den : ℤ) : ℚ) ^ 2 + D * ((y.num * x.den : ℤ) : ℚ) ^ 2 =
      d * ((x.den * y.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [hx, hy]
    linear_combination ((x.den : ℚ) * y.den) ^ 2 * h
  exact_mod_cast key

/-- Descent: if `p ≡ 3 mod 4` is prime, `a² + b² = p c²` forces `c = 0`. -/
theorem int_sum_two_sq_eq_prime_mul_sq {p : ℕ} [hp : Fact p.Prime] (h4 : p % 4 = 3) :
    ∀ (n : ℕ) (a b c : ℤ), c.natAbs = n → a ^ 2 + b ^ 2 = p * c ^ 2 → c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn h
  by_contra hc
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hm : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) h
    push_cast at this
    rw [hp0, zero_mul] at this
    linear_combination this
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb hm h4
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hm
    simpa using hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc2 : c ^ 2 = p * (a' ^ 2 + b' ^ 2) := by
    apply mul_left_cancel₀ hpz
    linear_combination -h
  have hpc : (p : ℤ) ∣ c := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).dvd_of_dvd_pow
    ⟨_, hc2⟩
  obtain ⟨c', rfl⟩ := hpc
  have hc' : c' ≠ 0 := by rintro rfl; simp at hc
  have hlt : c'.natAbs < n := by
    rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := Int.natAbs_pos.mpr hc'
    have h2 := hp.out.two_le
    nlinarith
  have h' : a' ^ 2 + b' ^ 2 = p * c' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hpz)
    linear_combination h
  exact hc' (ih _ hlt a' b' c' rfl h')

/-- **A prime `p ≡ 3 mod 4` is not a sum of two rational squares.** -/
theorem not_sum_two_rat_sq_of_prime {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) :
    ¬ ∃ x y : ℚ, x ^ 2 + y ^ 2 = p := by
  rintro ⟨x, y, h⟩
  obtain ⟨a, b, c, hc, h'⟩ := exists_int_of_rat (D := 1) (d := p) (by simpa using h)
  exact hc (int_sum_two_sq_eq_prime_mul_sq h4 _ a b c rfl (by simpa using h'))

/-- Split Weil type for `K = ℚ(i)` in dimension 6: `det h ≡ (−1)³` modulo norms, i.e. `−det h` is a sum of two
rational squares. -/
def IsSplitSixfold (dt : ℚ) : Prop := ∃ x y : ℚ, -dt = x ^ 2 + y ^ 2

theorem isSplitSixfold_one : IsSplitSixfold (-1) := ⟨1, 0, by norm_num⟩

theorem isSplitSixfold_two : IsSplitSixfold (-2) := ⟨1, 1, by norm_num⟩

theorem not_isSplitSixfold_of_prime {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) : ¬ IsSplitSixfold (-p) := by
  rintro ⟨x, y, h⟩
  exact not_sum_two_rat_sq_of_prime h4 ⟨x, y, by linarith⟩

/-- **The first open case is non-split.** -/
theorem not_isSplitSixfold_three : ¬ IsSplitSixfold (-3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact_mod_cast not_isSplitSixfold_of_prime (p := 3) (by norm_num)

/-- The hermitian forms of `frontier_atlas.py` in stage 5(a)'s coordinates: `w = (1,1,1,1,1,1)`, `(2,1,1,1,1,1)`,
`(1,1,3,1,1,1)`. -/
theorem det_weilOne : (diagonal ![(1 : ℚ), 1, 1, -1, -1, -1]).det = -1 := by
  simp [det_diagonal, Fin.prod_univ_succ]

theorem det_weilTwo : (diagonal ![(2 : ℚ), 1, 1, -1, -1, -1]).det = -2 := by
  simp [det_diagonal, Fin.prod_univ_succ]

theorem det_weilThree : (diagonal ![(1 : ℚ), 1, 3, -1, -1, -1]).det = -3 := by
  simp [det_diagonal, Fin.prod_univ_succ]

/-- **Stage 5(a)'s Weil sixfold is split; with one weight `3` it is not.** -/
theorem weilSixfold_split_nonsplit :
    IsSplitSixfold (diagonal ![(1 : ℚ), 1, 1, -1, -1, -1]).det ∧
      IsSplitSixfold (diagonal ![(2 : ℚ), 1, 1, -1, -1, -1]).det ∧
      ¬ IsSplitSixfold (diagonal ![(1 : ℚ), 1, 3, -1, -1, -1]).det := by
  rw [det_weilOne, det_weilTwo, det_weilThree]
  exact ⟨isSplitSixfold_one, isSplitSixfold_two, not_isSplitSixfold_three⟩

/-- Descent mod 3: `a² + 3b² = 2c²` forces `c = 0`. -/
theorem int_sq_add_three_sq_eq_two_mul_sq :
    ∀ (n : ℕ) (a b c : ℤ), c.natAbs = n → a ^ 2 + 3 * b ^ 2 = 2 * c ^ 2 → c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn h
  by_contra hc
  have h30 : (3 : ZMod 3) = 0 := by decide
  have hres : ∀ u v : ZMod 3, u ^ 2 = 2 * v ^ 2 → u = 0 ∧ v = 0 := by decide
  have hm : (a : ZMod 3) ^ 2 = 2 * (c : ZMod 3) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ZMod 3)) h
    push_cast at this
    rw [h30, zero_mul, add_zero] at this
    exact this
  obtain ⟨ha, hc3⟩ := hres _ _ hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hc3
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨c', rfl⟩ := hc3
  have hb2 : b ^ 2 = 3 * (2 * c' ^ 2 - a' ^ 2) := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    push_cast at h
    linear_combination h
  have hb3 : (3 : ℤ) ∣ b := Int.prime_three.dvd_of_dvd_pow ⟨_, hb2⟩
  obtain ⟨b', rfl⟩ := hb3
  have hc' : c' ≠ 0 := by rintro rfl; simp at hc
  have hlt : c'.natAbs < n := by
    rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
    have := Int.natAbs_pos.mpr hc'
    omega
  have h' : a' ^ 2 + 3 * b' ^ 2 = 2 * c' ^ 2 := by
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
    push_cast at h
    linear_combination h
  exact hc' (ih _ hlt a' b' c' rfl h')

/-- **`2` is not a norm from `ℚ(√−3)`**: `x² + 3y² = 2` has no rational solution. So `[−2]` is non-split for
`K = ℚ(√−3)`, the class of the preprint 2610.00246 (a claim, unrefereed as of November 2026). -/
theorem not_norm_sqrtNegThree_two : ¬ ∃ x y : ℚ, x ^ 2 + 3 * y ^ 2 = 2 := by
  rintro ⟨x, y, h⟩
  obtain ⟨a, b, c, hc, h'⟩ := exists_int_of_rat (D := 3) (d := 2) (by exact_mod_cast h)
  exact hc (int_sq_add_three_sq_eq_two_mul_sq _ a b c rfl h')

/-- **The discriminant is a class modulo norms**: `det(P* H P) = N(det P) · det H`, with `N(z) = z̄ z`. -/
theorem det_conjTranspose_mul_mul {R : Type*} [CommRing R] [StarRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P H : Matrix ι ι R) : (Pᴴ * H * P).det = (star P.det * P.det) * H.det := by
  rw [det_mul, det_mul, det_conjTranspose]
  ring

end TauTrack.WeilClasses
