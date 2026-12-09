module

public import TauTrack.ParityDescent.Rank27

/-!
# `y² = x³ − 9x` has rank 0: complete 2-descent over `ℚ³`

`E : y² = x³ − 9x` is the quadratic twist of `y² = x³ − x` by `χ₋₃` (`−3y² = x³ − x`, scaled),
of conductor `288 = 2⁵·3²`. Here
`f = X(X − 3)(X + 3)` splits over `ℚ`, so `E(ℚ)[2] = {O, (0, 0), (3, 0), (−3, 0)}` and the 2-descent
algebra `A = ℚ[T]⧸(f)` is `ℚ³`, by evaluation at `0`, `3`, `−3` (`ev288`, `eq_of_ev288`; the
inverse is `elt288`, built from the idempotents `1 − T²/9`, `(T² ± 3T)/18`). The descent map
sends a point to the square classes of `(x, x − 3, x + 3)`.

* `exists_int_model_288`: a rational point is `x = m/e²` with `m(m − 3e²)(m + 3e²)` a square.
* `exists_sq_class_288`: each of the three factors is `d·s²` with `d ∈ {±1, ±2, ±3, ±6}`, since
  their pairwise ideals contain 6.
* `classify_288`: of the 32 sign-compatible classes `(d₁, d₂)` only the four images of
  `E(ℚ)[2]` survive; the other 28 force `m` and `e` to be even modulo 8 (a descent at 2).
* `classes_288`, `μ₀_mem_classes288`: **the image of the descent map is the four classes**
  `(1, 1, 1)`, `(−1, −3, 3)`, `(3, 2, 6)`, `(−3, −6, 2)`.
* `card_range_μ_curve288Model_le`, `four_le_card_ker_two_288`: `#E(ℚ)/2E(ℚ) ≤ 4 ≤ #E(ℚ)[2]`.
* `finrank_point_curve288`: **`rank E(ℚ) = 0`**.

The descent is the classical complete 2-descent for a curve with full rational 2-torsion (as in
Silverman, *The Arithmetic of Elliptic Curves*, X.1, Proposition 1.4). Rank 0 here is equivalent
(classically, with the torsion; the equivalence is not formalised here) to the statement that 3 is not a congruent number, since `y² = x³ − 9x` is the
congruent number curve for `n = 3`. The integral
reduction, the factor lemma and the modulo-8 table are elementary and written out here; the
group-theoretic input is TauCeti's descent map `μ`, `card_range_μ` and the Mordell–Weil theorem
`fg_point_of_numberField`. ZETA12 BSD lead, the `χ₋₃` twist of the conductor-32 curve.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Module

namespace TauTrack.Zeta12

/-! ### Arithmetic: square classes of `m`, `m − 3e²`, `m + 3e²` -/

/-- The squares modulo 8. -/
theorem sq_mem_mod_eight_288 (z : ZMod 8) : z ^ 2 ∈ ([0, 1, 4] : List (ZMod 8)) := by
  revert z
  decide

theorem two_dvd_of_four_mul_eq_zero_288 {a : ℤ} (h : (4 : ZMod 8) * (a : ZMod 8) = 0) :
    2 ∣ a := by
  have h4 : ((4 * a : ℤ) : ZMod 8) = 0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * a) 8).mp h4
  push_cast at hk
  exact ⟨k, by omega⟩

/-- **The descent at 2**, first form: a solution of `d₁M² − d₂N² = 3e²`,
`d₁d₂(d₁M² + 3e²) = t²` with no solution modulo 8 in which `d₁M²` or `e` is odd. -/
theorem even_of_mod_eight_288 (d₁ d₂ : ℤ)
    (H : ∀ a ∈ ([0, 1, 4] : List (ZMod 8)), ∀ b ∈ ([0, 1, 4] : List (ZMod 8)),
      ∀ f ∈ ([0, 1, 4] : List (ZMod 8)), ∀ s ∈ ([0, 1, 4] : List (ZMod 8)),
      (d₁ : ZMod 8) * a - d₂ * b = 3 * f → (d₁ : ZMod 8) * d₂ * (d₁ * a + 3 * f) = s →
      4 * ((d₁ : ZMod 8) * a) = 0 ∧ 4 * f = 0)
    {M N e t : ℤ} (h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = 3 * e ^ 2)
    (h2 : d₁ * d₂ * (d₁ * M ^ 2 + 3 * e ^ 2) = t ^ 2) : 2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e := by
  have e1 := congrArg (Int.cast : ℤ → ZMod 8) h1
  have e2 := congrArg (Int.cast : ℤ → ZMod 8) h2
  push_cast at e1 e2
  obtain ⟨hM, he⟩ := H _ (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) _
    (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) e1 e2
  refine ⟨two_dvd_of_four_mul_eq_zero_288 (by push_cast; exact hM), ?_⟩
  exact Int.prime_two.dvd_of_dvd_pow (two_dvd_of_four_mul_eq_zero_288 (a := e ^ 2)
    (by push_cast; exact he))

/-- **The descent at 2**, second form, when `d₁d₂ = 6k` and `kd₃ = 6`: then `6 ∣ t`, the third
factor is `d₃L²`, and the system `d₁M² − d₂N² = 3e²`, `d₃L² − d₁M² = 3e²` is read modulo 8. -/
theorem even_of_mod_eight_288' (d₁ d₂ d₃ k : ℤ) (hk : k * d₃ = 6) (hdk : d₁ * d₂ = 6 * k)
    (H : ∀ a ∈ ([0, 1, 4] : List (ZMod 8)), ∀ b ∈ ([0, 1, 4] : List (ZMod 8)),
      ∀ f ∈ ([0, 1, 4] : List (ZMod 8)), ∀ l ∈ ([0, 1, 4] : List (ZMod 8)),
      (d₁ : ZMod 8) * a - d₂ * b = 3 * f → (d₃ : ZMod 8) * l - d₁ * a = 3 * f →
      4 * ((d₁ : ZMod 8) * a) = 0 ∧ 4 * f = 0)
    {M N e t : ℤ} (h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = 3 * e ^ 2)
    (h2 : d₁ * d₂ * (d₁ * M ^ 2 + 3 * e ^ 2) = t ^ 2) : 2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e := by
  set c := d₁ * M ^ 2 + 3 * e ^ 2 with hc
  rw [hdk] at h2
  have h2t : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow ⟨3 * k * c, by rw [← h2]; ring⟩
  have h3t : (3 : ℤ) ∣ t := Int.prime_three.dvd_of_dvd_pow ⟨2 * k * c, by rw [← h2]; ring⟩
  obtain ⟨L, hL⟩ : (6 : ℤ) ∣ t := by
    have := IsCoprime.mul_dvd (by norm_num : IsCoprime (2 : ℤ) 3) h2t h3t
    simpa using this
  have hkc : k * c = 6 * L ^ 2 := by
    rw [hL] at h2
    linarith
  have h6 : 6 * c = 6 * (d₃ * L ^ 2) := by linear_combination -c * hk + d₃ * hkc
  have hcL : c = d₃ * L ^ 2 := mul_left_cancel₀ (by norm_num) h6
  have e1 := congrArg (Int.cast : ℤ → ZMod 8) h1
  have e2 := congrArg (Int.cast : ℤ → ZMod 8) (show d₃ * L ^ 2 - d₁ * M ^ 2 = 3 * e ^ 2 by
    rw [← hcL, hc]; ring)
  push_cast at e1 e2
  obtain ⟨hM, he⟩ := H _ (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) _
    (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) e1 e2
  refine ⟨two_dvd_of_four_mul_eq_zero_288 (by push_cast; exact hM), ?_⟩
  exact Int.prime_two.dvd_of_dvd_pow (two_dvd_of_four_mul_eq_zero_288 (a := e ^ 2)
    (by push_cast; exact he))

/-- If `D·K² = n²` with `K ≠ 0`, then `D` is a square. -/
theorem exists_eq_sq_of_mul_sq_288 {D K n : ℤ} (hK : K ≠ 0) (h : D * K ^ 2 = n ^ 2) :
    ∃ t : ℤ, D = t ^ 2 := by
  obtain ⟨t, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp (⟨D, by rw [← h]; ring⟩ : K ^ 2 ∣ n ^ 2)
  refine ⟨t, mul_right_cancel₀ (pow_ne_zero 2 hK) ?_⟩
  rw [h]
  ring

/-- **The square class of a factor.** If `a·(b·c) = n²`, `a ≠ 0`, and `6` lies in the ideals
`(a, b)` and `(a, c)`, then `a = d·s²` with `d ∈ {±1, ±2, ±3, ±6}`: the part of `|a|` prime to 6
is prime to `bc`, hence a square. -/
theorem exists_sq_class_288 {a b c n : ℤ} (ha : a ≠ 0) (hb : ∃ α β : ℤ, α * a + β * b = 6)
    (hc : ∃ α β : ℤ, α * a + β * c = 6) (h : a * (b * c) = n ^ 2) :
    ∃ d s : ℤ, (d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 6 ∨ d = -6) ∧
      a = d * s ^ 2 := by
  obtain ⟨α₁, β₁, h₁⟩ := hb
  obtain ⟨α₂, β₂, h₂⟩ := hc
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q : ℤ, P * a + Q * (b * c) = 36 :=
    ⟨α₁ * α₂ * a + α₁ * β₂ * c + β₁ * α₂ * b, β₁ * β₂, by
      linear_combination (α₂ * a + β₂ * c) * h₁ + 6 * h₂⟩
  have hk : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  obtain ⟨i, k₁, h2k, hk₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk 2 (by norm_num)
  have hk₁0 : k₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk₁
    exact hk hk₁
  obtain ⟨j, k₀, h3k, hk₀⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk₁0 3 (by norm_num)
  have hk₀0 : k₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk₀
    exact hk₁0 hk₀
  have h2k₀ : ¬ 2 ∣ k₀ := fun hd ↦ h2k (hk₀ ▸ Dvd.dvd.mul_left hd _)
  have hcop6 : Nat.Coprime k₀ 6 := by
    have h2 : Nat.Coprime k₀ 2 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2k₀)
    have h3 : Nat.Coprime k₀ 3 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3k)
    exact Nat.Coprime.mul_right h2 h3
  have hcop36 : IsCoprime (k₀ : ℤ) 36 := by
    rw [show (36 : ℤ) = ((6 ^ 2 : ℕ) : ℤ) by norm_num, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow_right 2 hcop6
  have habs : (a.natAbs : ℤ) = 2 ^ i * 3 ^ j * k₀ := by
    rw [hk₁, hk₀]
    push_cast
    ring
  obtain ⟨σ, hσ, haσ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ a = σ * (2 ^ i * 3 ^ j * k₀) := by
    rcases Int.natAbs_eq a with h' | h'
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← habs]; exact h'⟩
    · exact ⟨-1, Or.inr rfl, by rw [← habs]; linarith⟩
  have hcbc : IsCoprime (k₀ : ℤ) (b * c) := by
    obtain ⟨u, v, huv⟩ := hcop36
    exact ⟨u + v * P * σ * 2 ^ i * 3 ^ j, v * Q, by
      linear_combination huv + v * hPQ - v * P * haσ⟩
  have h2 : IsCoprime (k₀ : ℤ) 2 := by
    have : IsCoprime (k₀ : ℤ) (2 * 18) := by norm_num; exact hcop36
    exact this.of_mul_right_left
  have h3 : IsCoprime (k₀ : ℤ) 3 := by
    have : IsCoprime (k₀ : ℤ) (3 * 12) := by norm_num; exact hcop36
    exact this.of_mul_right_left
  have hσc : IsCoprime (k₀ : ℤ) σ := by
    rcases hσ with rfl | rfl
    · exact isCoprime_one_right
    · exact isCoprime_one_right.neg_right
  have hall : IsCoprime (k₀ : ℤ) (σ * 2 ^ i * 3 ^ j * (b * c)) :=
    ((hσc.mul_right (h2.pow_right)).mul_right h3.pow_right).mul_right hcbc
  have hprod : (k₀ : ℤ) * (σ * 2 ^ i * 3 ^ j * (b * c)) = n ^ 2 := by
    rw [← h, haσ]
    ring
  obtain ⟨t, ht⟩ := Int.sq_of_isCoprime hall hprod
  have hk₀t : (k₀ : ℤ) = t ^ 2 := by
    rcases ht with ht | ht
    · exact ht
    · have : (0 : ℤ) < k₀ := by exact_mod_cast Nat.pos_of_ne_zero hk₀0
      nlinarith [sq_nonneg t]
  have hpow2 : (2 : ℤ) ^ i = 2 ^ (i % 2) * (2 ^ (i / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hpow3 : (3 : ℤ) ^ j = 3 ^ (j % 2) * (3 ^ (j / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  refine ⟨σ * 2 ^ (i % 2) * 3 ^ (j % 2), 2 ^ (i / 2) * 3 ^ (j / 2) * t, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [hi, hj]
  · rw [haσ, hpow2, hpow3, hk₀t]
    ring

/-- **Integral model of a rational point.** If `y² = x³ − 9x`, then `x = m/e²` with `e > 0`,
`m` prime to `e`, and `m(m − 3e²)(m + 3e²)` a square. -/
theorem exists_int_model_288 (x y : ℚ) (h : y ^ 2 = x ^ 3 - 9 * x) :
    ∃ m e n : ℤ, 0 < e ∧ IsCoprime m e ∧ x = m / e ^ 2 ∧
      m * (m - 3 * e ^ 2) * (m + 3 * e ^ 2) = n ^ 2 := by
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hx : x = p / q := by rw [hqdef]; push_cast; exact (Rat.num_div_den x).symm
  have hpq : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [p, q, Int.gcd] using x.reduced
  set r : ℚ := y * q ^ 2
  have hr : r ^ 2 = ((q * (p * (p - 3 * q) * (p + 3 * q)) : ℤ) : ℚ) := by
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    simp only [r]
    rw [mul_pow, h, hx]
    push_cast
    field_simp
    ring
  have hden : r.den = 1 := by
    have h1 : (r ^ 2).den = 1 := by rw [hr]; exact Rat.den_intCast _
    rw [Rat.den_pow] at h1
    exact (Nat.pow_eq_one.mp h1).resolve_right (by norm_num)
  have hrn : (r.num : ℚ) = r := (Rat.den_eq_one_iff r).mp hden
  have hK : q * (p * (p - 3 * q) * (p + 3 * q)) = r.num ^ 2 := by
    have h1 : ((r.num ^ 2 : ℤ) : ℚ) = r ^ 2 := by push_cast; rw [hrn]
    exact_mod_cast hr.symm.trans h1.symm
  have hqc : IsCoprime q (p * (p - 3 * q) * (p + 3 * q)) := by
    have hqp : IsCoprime q p := hpq.symm
    have h1 : IsCoprime q (p - 3 * q) := by
      have := hqp.add_mul_left_right (-3)
      rwa [show p + q * -3 = p - 3 * q by ring] at this
    have h2 : IsCoprime q (p + 3 * q) := by
      have := hqp.add_mul_left_right 3
      rwa [show p + q * 3 = p + 3 * q by ring] at this
    exact (hqp.mul_right h1).mul_right h2
  obtain ⟨e₀, he₀⟩ := Int.sq_of_isCoprime hqc hK
  have hqe : q = e₀ ^ 2 := by
    rcases he₀ with he | he
    · exact he
    · nlinarith [sq_nonneg e₀]
  obtain ⟨e, he_def⟩ : ∃ e, e = |e₀| := ⟨_, rfl⟩
  have hqe' : q = e ^ 2 := by rw [hqe, he_def, sq_abs]
  have he0 : e₀ ≠ 0 := by
    rintro rfl
    rw [hqe] at hq
    norm_num at hq
  have he : 0 < e := by rw [he_def]; exact abs_pos.mpr he0
  obtain ⟨n, hn⟩ : e ∣ r.num := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hK, ← hqe']
    exact dvd_mul_right _ _
  refine ⟨p, e, n, he, ?_, ?_, ?_⟩
  · have : IsCoprime p (e * e) := by rw [← sq, ← hqe']; exact hpq
    exact this.of_mul_right_left
  · rw [hx, hqe']
    push_cast
    rfl
  · rw [hn, hqe'] at hK
    have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he.ne'
    apply mul_left_cancel₀ he2
    linear_combination hK

/-- **The 28 impossible classes.** Of the 32 sign-compatible pairs `(d₁, d₂)`, only the four
images of `E(ℚ)[2]` survive the descent at 2. -/
theorem classify_288 {d₁ d₂ : ℤ}
    (hd₁ : d₁ = 1 ∨ d₁ = -1 ∨ d₁ = 2 ∨ d₁ = -2 ∨ d₁ = 3 ∨ d₁ = -3 ∨ d₁ = 6 ∨ d₁ = -6)
    (hd₂ : d₂ = 1 ∨ d₂ = -1 ∨ d₂ = 2 ∨ d₂ = -2 ∨ d₂ = 3 ∨ d₂ = -3 ∨ d₂ = 6 ∨ d₂ = -6)
    (hs : 0 < d₁ * d₂) {M N e t : ℤ} (h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = 3 * e ^ 2)
    (h2 : d₁ * d₂ * (d₁ * M ^ 2 + 3 * e ^ 2) = t ^ 2) (hprim : ¬ (2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e)) :
    (d₁ = 1 ∧ d₂ = 1) ∨ (d₁ = -1 ∧ d₂ = -3) ∨ (d₁ = 3 ∧ d₂ = 2) ∨ (d₁ = -3 ∧ d₂ = -6) := by
  rcases hd₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (norm_num at hs; done)
  | decide
  | exact absurd (even_of_mod_eight_288 _ _ (by decide) h1 h2) hprim
  | exact absurd (even_of_mod_eight_288' _ _ 6 1 (by norm_num) (by norm_num) (by decide) h1 h2)
      hprim
  | exact absurd (even_of_mod_eight_288' _ _ 2 3 (by norm_num) (by norm_num) (by decide) h1 h2)
      hprim

/-- **The square classes of a point of infinite order or of order > 2.** If `y² = x³ − 9x` and
`y ≠ 0`, then `(x, x − 3, x + 3)` lies in one of the four square classes `(1, 1, 1)`,
`(−1, −3, 3)`, `(3, 2, 6)`, `(−3, −6, 2)` of `(ℚˣ)³`. -/
theorem classes_288 (x y : ℚ) (h : y ^ 2 = x ^ 3 - 9 * x) (hy : y ≠ 0) :
    ∃ a b c : ℚ, (x = 1 * a ^ 2 ∧ x - 3 = 1 * b ^ 2 ∧ x + 3 = 1 * c ^ 2) ∨
      (x = -1 * a ^ 2 ∧ x - 3 = -3 * b ^ 2 ∧ x + 3 = 3 * c ^ 2) ∨
      (x = 3 * a ^ 2 ∧ x - 3 = 2 * b ^ 2 ∧ x + 3 = 6 * c ^ 2) ∨
      (x = -3 * a ^ 2 ∧ x - 3 = -6 * b ^ 2 ∧ x + 3 = 2 * c ^ 2) := by
  obtain ⟨m, e, n, he, hme, hx, hn⟩ := exists_int_model_288 x y h
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hfx : x ^ 3 - 9 * x ≠ 0 := by rw [← h]; exact pow_ne_zero 2 hy
  have hxm : x - 3 = ((m : ℚ) - 3 * e ^ 2) / e ^ 2 := by rw [hx]; field_simp
  have hxp : x + 3 = ((m : ℚ) + 3 * e ^ 2) / e ^ 2 := by rw [hx]; field_simp
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hfx
    rw [hx]
    simp
  have hb0 : m - 3 * e ^ 2 ≠ 0 := by
    intro h0
    apply hfx
    have h3 : x - 3 = 0 := by rw [hxm]; exact_mod_cast (by simp [h0] : ((m - 3 * e ^ 2 : ℤ) : ℚ) / e ^ 2 = 0)
    have : x = 3 := by linarith
    rw [this]
    norm_num
  have hc0 : m + 3 * e ^ 2 ≠ 0 := by
    intro h0
    apply hfx
    have h3 : x + 3 = 0 := by rw [hxp]; exact_mod_cast (by simp [h0] : ((m + 3 * e ^ 2 : ℤ) : ℚ) / e ^ 2 = 0)
    have : x = -3 := by linarith
    rw [this]
    norm_num
  obtain ⟨u, v, huv⟩ := hme
  obtain ⟨d₁, M, hd₁, hM⟩ := exists_sq_class_288 (a := m) (b := m - 3 * e ^ 2)
    (c := m + 3 * e ^ 2) (n := n) hm0
    ⟨2 * (3 * u ^ 2 * m + 6 * u * v * e + v ^ 2), -2 * v ^ 2, by
      linear_combination (6 * (u * m + v * e + 1)) * huv⟩
    ⟨2 * (3 * u ^ 2 * m + 6 * u * v * e - v ^ 2), 2 * v ^ 2, by
      linear_combination (6 * (u * m + v * e + 1)) * huv⟩
    (by linear_combination hn)
  obtain ⟨d₂, N, hd₂, hN⟩ := exists_sq_class_288 (a := m - 3 * e ^ 2) (b := m)
    (c := m + 3 * e ^ 2) (n := n) hb0
    ⟨-2 * v ^ 2, 2 * (3 * u ^ 2 * m + 6 * u * v * e + v ^ 2), by
      linear_combination (6 * (u * m + v * e + 1)) * huv⟩
    ⟨3 * u ^ 2 * m + 6 * u * v * e - v ^ 2, 3 * u ^ 2 * m + 6 * u * v * e + v ^ 2, by
      linear_combination (6 * (u * m + v * e + 1)) * huv⟩
    (by linear_combination hn)
  have hM0 : M ≠ 0 := by
    rintro rfl
    apply hm0
    rw [hM]
    ring
  have hN0 : N ≠ 0 := by
    rintro rfl
    apply hb0
    rw [hN]
    ring
  obtain ⟨t, ht⟩ := exists_eq_sq_of_mul_sq_288 (D := d₁ * d₂ * (m + 3 * e ^ 2)) (K := M * N)
    (n := n) (mul_ne_zero hM0 hN0)
    (by linear_combination hn - (m + 3 * e ^ 2) * d₂ * N ^ 2 * hM - (m + 3 * e ^ 2) * m * hN)
  have hpos : 0 < m * (m - 3 * e ^ 2) := by
    have hprod : m * (m - 3 * e ^ 2) * (m + 3 * e ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hm0 hb0) hc0
    have hn2 : 0 < m * (m - 3 * e ^ 2) * (m + 3 * e ^ 2) := by
      rw [hn]
      exact lt_of_le_of_ne (sq_nonneg n) (by rw [← hn]; exact hprod.symm)
    by_contra hle
    rw [not_lt] at hle
    have hc : m + 3 * e ^ 2 < 0 := by
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd hn2 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hle hc'))
    have he2 : 0 ≤ e ^ 2 := sq_nonneg e
    have h1 : m < 0 := by linarith
    have h2 : m - 3 * e ^ 2 < 0 := by linarith
    exact absurd hle (not_le.mpr (mul_pos_of_neg_of_neg h1 h2))
  have hs : 0 < d₁ * d₂ := by
    by_contra hle
    rw [not_lt] at hle
    have hmn : m * (m - 3 * e ^ 2) = d₁ * d₂ * (M * N) ^ 2 := by rw [hN, hM]; ring
    exact absurd hpos (not_lt.mpr (hmn ▸ mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)))
  have hprim : ¬ (2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e) := by
    rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    have : (2 : ℤ) ∣ 1 := ⟨u * k1 + v * k2, by linear_combination -huv + u * hM + u * hk1 + v * hk2⟩
    norm_num at this
  have h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = 3 * e ^ 2 := by linear_combination -hM + hN
  have h2 : d₁ * d₂ * (d₁ * M ^ 2 + 3 * e ^ 2) = t ^ 2 := by rw [← hM]; exact ht
  have hMq : (m : ℚ) = d₁ * M ^ 2 := by exact_mod_cast hM
  have hNq : (m : ℚ) - 3 * e ^ 2 = d₂ * N ^ 2 := by exact_mod_cast hN
  have htq : (d₁ * d₂ : ℚ) * (m + 3 * e ^ 2) = t ^ 2 := by exact_mod_cast ht
  have hxa : x = d₁ * (M / e) ^ 2 := by rw [hx, hMq]; ring
  have hxb : x - 3 = d₂ * (N / e) ^ 2 := by rw [hxm, hNq]; ring
  rcases classify_288 hd₁ hd₂ hs h1 h2 hprim with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨M / e, N / e, t / e, Or.inl ⟨by simpa using hxa, by simpa using hxb, ?_⟩⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp
  · refine ⟨M / e, N / e, t / (3 * e), Or.inr (Or.inl ⟨by simpa using hxa, by simpa using hxb, ?_⟩)⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp
  · refine ⟨M / e, N / e, t / (6 * e), Or.inr (Or.inr (Or.inl ⟨by simpa using hxa,
      by simpa using hxb, ?_⟩))⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp
    ring
  · refine ⟨M / e, N / e, t / (6 * e), Or.inr (Or.inr (Or.inr ⟨by simpa using hxa,
      by simpa using hxb, ?_⟩))⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp
    ring

/-! ### The curve and its descent algebra `ℚ[T]⧸(T³ − 9T) ≅ ℚ³` -/

/-- The curve `y² = x³ − 9x`, of conductor 288: the twist of `y² = x³ − x` by `χ₋₃`. -/
abbrev curve288 : WeierstrassCurve ℤ := ⟨0, 0, 0, -9, 0⟩

/-- The same curve over `ℚ`. -/
abbrev curve288Model : WeierstrassCurve ℚ := ⟨0, 0, 0, -9, 0⟩

instance : curve288Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve288Model : curve288Model.Δ = 46656 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve288Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve288Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem baseChange_curve288 : curve288.baseChange ℚ = curve288Model := by
  ext <;> simp [curve288]

theorem f_curve288Model : curve288Model.toAffine.f = X ^ 3 + C (-9) * X := by
  simp only [Affine.f, map_zero, zero_mul, add_zero]

theorem eval_f_curve288Model (x : ℚ) : curve288Model.toAffine.f.eval x = x ^ 3 - 9 * x := by
  rw [f_curve288Model]
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  ring

local notation "𝐀" => curve288Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve288Model.toAffine.f

/-- Evaluation `A → ℚ` at a root `r` of `f = X³ − 9X`. -/
noncomputable def ev288 (r : ℚ) (hr : r ^ 3 - 9 * r = 0) : 𝐀 →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) r (by
    rw [← eval, eval_f_curve288Model]
    exact hr)

theorem ev288_root (r : ℚ) (hr : r ^ 3 - 9 * r = 0) : ev288 r hr 𝐓 = r :=
  AdjoinRoot.lift_root _

theorem ev288_algebraMap (r : ℚ) (hr : r ^ 3 - 9 * r = 0) (q : ℚ) :
    ev288 r hr (algebraMap ℚ 𝐀 q) = q := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _

theorem ev288_mk (r : ℚ) (hr : r ^ 3 - 9 * r = 0) (p : ℚ[X]) :
    ev288 r hr (AdjoinRoot.mk curve288Model.toAffine.f p) = p.eval r :=
  AdjoinRoot.lift_mk _ _

/-- **The three evaluations separate `A`**: `A → ℚ³` is injective. -/
theorem eq_of_ev288 {z w : 𝐀} (h₀ : ev288 0 (by norm_num) z = ev288 0 (by norm_num) w)
    (h₃ : ev288 3 (by norm_num) z = ev288 3 (by norm_num) w)
    (h₃' : ev288 (-3) (by norm_num) z = ev288 (-3) (by norm_num) w) : z = w := by
  rw [← sub_eq_zero]
  rw [← sub_eq_zero, ← map_sub] at h₀ h₃ h₃'
  have hmonic := curve288Model.toAffine.monic_f
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (z - w)
  rw [← hp] at h₀ h₃ h₃' ⊢
  have hs : AdjoinRoot.mk curve288Model.toAffine.f (p %ₘ curve288Model.toAffine.f) =
      AdjoinRoot.mk curve288Model.toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk curve288Model.toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ curve288Model.toAffine.f).degree ≤ 2 := by
    have h1 : curve288Model.toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f curve288Model.toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ curve288Model.toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : ℚ,
      p %ₘ curve288Model.toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  rw [← hs, ev288_mk, hq] at h₀ h₃ h₃'
  rw [← hs, hq]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h₀ h₃ h₃'
  have e0 : c0 = 0 := by linarith
  have e1 : c1 = 0 := by linarith
  have e2 : c2 = 0 := by linarith
  simp [e0, e1, e2]

/-- The element of `A` with coordinates `(c₀, c₃, c₋₃)` under `A ≅ ℚ³`. -/
noncomputable def elt288 (c₀ c₁ c₂ : ℚ) : 𝐀 :=
  algebraMap ℚ 𝐀 c₀ + algebraMap ℚ 𝐀 ((c₁ - c₂) / 6) * 𝐓 +
    algebraMap ℚ 𝐀 ((c₁ + c₂ - 2 * c₀) / 18) * 𝐓 ^ 2

theorem ev288_zero_elt288 (c₀ c₁ c₂ : ℚ) : ev288 0 (by norm_num) (elt288 c₀ c₁ c₂) = c₀ := by
  simp only [elt288, map_add, map_mul, map_pow, ev288_algebraMap, ev288_root]
  ring

theorem ev288_three_elt288 (c₀ c₁ c₂ : ℚ) : ev288 3 (by norm_num) (elt288 c₀ c₁ c₂) = c₁ := by
  simp only [elt288, map_add, map_mul, map_pow, ev288_algebraMap, ev288_root]
  ring

theorem ev288_neg_three_elt288 (c₀ c₁ c₂ : ℚ) :
    ev288 (-3) (by norm_num) (elt288 c₀ c₁ c₂) = c₂ := by
  simp only [elt288, map_add, map_mul, map_pow, ev288_algebraMap, ev288_root]
  ring

/-- The unit of `A` with nonzero coordinates `(c₀, c₃, c₋₃)`. -/
noncomputable def eltUnit288 (c₀ c₁ c₂ : ℚ) (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) : 𝐀ˣ where
  val := elt288 c₀ c₁ c₂
  inv := elt288 c₀⁻¹ c₁⁻¹ c₂⁻¹
  val_inv := eq_of_ev288 (by simp [ev288_zero_elt288, h₀]) (by simp [ev288_three_elt288, h₁])
    (by simp [ev288_neg_three_elt288, h₂])
  inv_val := eq_of_ev288 (by simp [ev288_zero_elt288, h₀]) (by simp [ev288_three_elt288, h₁])
    (by simp [ev288_neg_three_elt288, h₂])

/-- **Square classes by coordinates.** A unit whose coordinates are `(d₀s₀², d₃s₃², d₋₃s₋₃²)`
has the square class of `(d₀, d₃, d₋₃)`. -/
theorem mk_eq_eltUnit288 (U : 𝐀ˣ) {d₀ d₁ d₂ s₀ s₁ s₂ : ℚ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₀ : ev288 0 (by norm_num) U = d₀ * s₀ ^ 2) (h₃ : ev288 3 (by norm_num) U = d₁ * s₁ ^ 2)
    (h₃' : ev288 (-3) (by norm_num) U = d₂ * s₂ ^ 2) :
    (U : curve288Model.toAffine.M) = (eltUnit288 d₀ d₁ d₂ hd₀ hd₁ hd₂ : curve288Model.toAffine.M) := by
  set W := eltUnit288 s₀ s₁ s₂ hs₀ hs₁ hs₂
  have hU : U = eltUnit288 d₀ d₁ d₂ hd₀ hd₁ hd₂ * W ^ 2 := by
    ext
    refine eq_of_ev288 ?_ ?_ ?_ <;>
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, W, eltUnit288,
        ev288_zero_elt288, ev288_three_elt288, ev288_neg_three_elt288, h₀, h₃, h₃']
  rw [QuotientGroup.eq]
  refine ⟨W⁻¹, ?_⟩
  rw [hU, powMonoidHom_apply]
  group

/-! ### The image of the descent map -/

/-- The four square classes `(1, 1, 1)`, `(−1, −3, 3)`, `(3, 2, 6)`, `(−3, −6, 2)`: the images of
`O`, `(0, 0)`, `(3, 0)`, `(−3, 0)`. -/
noncomputable def classes288 : Finset curve288Model.toAffine.M := by
  classical
  exact {((eltUnit288 1 1 1 one_ne_zero one_ne_zero one_ne_zero : 𝐀ˣ) : curve288Model.toAffine.M),
    ((eltUnit288 (-1) (-3) 3 (by norm_num) (by norm_num) (by norm_num) : 𝐀ˣ) :
      curve288Model.toAffine.M),
    ((eltUnit288 3 2 6 (by norm_num) (by norm_num) (by norm_num) : 𝐀ˣ) :
      curve288Model.toAffine.M),
    ((eltUnit288 (-3) (-6) 2 (by norm_num) (by norm_num) (by norm_num) : 𝐀ˣ) :
      curve288Model.toAffine.M)}

theorem card_classes288_le : classes288.card ≤ 4 := by
  classical
  unfold classes288
  convert Finset.card_le_four

/-- The representative `x − T + fCofactor x` at a root `x` of `f`, at the root `r`. -/
theorem ev288_rep_root (r : ℚ) (hr : r ^ 3 - 9 * r = 0) {x : ℚ}
    (hf : curve288Model.toAffine.f.eval x = 0) :
    ev288 r hr ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hf).unit : 𝐀) =
      x - r + (r ^ 2 + x * r + (x ^ 2 - 9)) := by
  rw [IsUnit.unit_spec, ev288_mk]
  simp [fCofactor]
  ring

/-- The representative `x − T` at a non-root `x` of `f`, at the root `r`. -/
theorem ev288_rep (r : ℚ) (hr : r ^ 3 - 9 * r = 0) {x : ℚ}
    (hf : curve288Model.toAffine.f.eval x ≠ 0) :
    ev288 r hr ((isUnit_mk_sub_X_of_eval_f_ne_zero hf).unit : 𝐀) = x - r := by
  rw [IsUnit.unit_spec, ev288_mk]
  simp

/-- The class of `x − T` from the square classes of `x`, `x − 3`, `x + 3`. -/
theorem mk_rep_eq_eltUnit288 {x : ℚ} (hf : curve288Model.toAffine.f.eval x ≠ 0)
    {d₀ d₁ d₂ a b c : ℚ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (h₀ : x = d₀ * a ^ 2)
    (h₃ : x - 3 = d₁ * b ^ 2) (h₃' : x + 3 = d₂ * c ^ 2) :
    ((isUnit_mk_sub_X_of_eval_f_ne_zero hf).unit : curve288Model.toAffine.M) =
      (eltUnit288 d₀ d₁ d₂ hd₀ hd₁ hd₂ : curve288Model.toAffine.M) := by
  have hf' := hf
  rw [eval_f_curve288Model] at hf'
  have ha : a ≠ 0 := by
    rintro rfl
    apply hf'
    rw [show x = 0 by rw [h₀]; ring]
    ring
  have hb : b ≠ 0 := by
    rintro rfl
    apply hf'
    rw [show x = 3 by linear_combination h₃]
    ring
  have hc : c ≠ 0 := by
    rintro rfl
    apply hf'
    rw [show x = -3 by linear_combination h₃']
    ring
  refine mk_eq_eltUnit288 _ hd₀ hd₁ hd₂ ha hb hc ?_ ?_ ?_
  · rw [ev288_rep _ _ hf, sub_zero, h₀]
  · rw [ev288_rep _ _ hf, h₃]
  · rw [ev288_rep _ _ hf, sub_neg_eq_add, h₃']

/-- **Every point has one of the four classes.** -/
theorem μ₀_mem_classes288 [DecidableEq ℚ] (P : curve288Model.toAffine.Point) :
    curve288Model.toAffine.μ₀ P ∈ classes288 := by
  classical
  unfold classes288
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases P with _ | ⟨x, y, hxy⟩
  · -- the origin
    left
    rw [show curve288Model.toAffine.μ₀ .zero = 1 from by rw [← Point.zero_def, μ₀_zero], ← QuotientGroup.mk_one]
    exact mk_eq_eltUnit288 1 _ _ _ one_ne_zero one_ne_zero one_ne_zero (by simp) (by simp)
      (by simp)
  rw [μ₀_some]
  by_cases hf : curve288Model.toAffine.f.eval x = 0
  · -- the points of order 2
    rw [μX_of_eval_f_eq_zero hf]
    have h3 : x * (x - 3) * (x + 3) = 0 := by
      rw [eval_f_curve288Model] at hf
      linear_combination hf
    rcases mul_eq_zero.mp h3 with h3 | h3
    · rcases mul_eq_zero.mp h3 with rfl | h3
      · right; left
        exact mk_eq_eltUnit288 _ _ _ _ (s₀ := 3) (s₁ := 1) (s₂ := 1) (by norm_num) (by norm_num)
          (by norm_num) (by rw [ev288_rep_root _ _ hf]; norm_num) (by rw [ev288_rep_root _ _ hf]; norm_num)
          (by rw [ev288_rep_root _ _ hf]; norm_num)
      · obtain rfl : x = 3 := by linarith
        right; right; left
        exact mk_eq_eltUnit288 _ _ _ _ (s₀ := 1) (s₁ := 3) (s₂ := 1) (by norm_num) (by norm_num)
          (by norm_num) (by rw [ev288_rep_root _ _ hf]; norm_num) (by rw [ev288_rep_root _ _ hf]; norm_num)
          (by rw [ev288_rep_root _ _ hf]; norm_num)
    · obtain rfl : x = -3 := by linarith
      right; right; right
      exact mk_eq_eltUnit288 _ _ _ _ (s₀ := 1) (s₁ := 1) (s₂ := 3) (by norm_num) (by norm_num)
        (by norm_num) (by rw [ev288_rep_root _ _ hf]; norm_num) (by rw [ev288_rep_root _ _ hf]; norm_num)
        (by rw [ev288_rep_root _ _ hf]; norm_num)
  · -- the other points
    rw [μX_of_eval_f_ne_zero hf]
    have heq := (curve288Model.toAffine.equation_iff_eval_f_eq_sq x y).mp hxy.1
    have hy : y ≠ 0 := by
      rintro rfl
      exact hf (by rw [heq]; ring)
    rw [eval_f_curve288Model] at heq
    obtain ⟨a, b, c, h | h | h | h⟩ := classes_288 x y heq.symm hy
    · left
      exact mk_rep_eq_eltUnit288 hf _ _ _ h.1 h.2.1 h.2.2
    · right; left
      exact mk_rep_eq_eltUnit288 hf _ _ _ h.1 h.2.1 h.2.2
    · right; right; left
      exact mk_rep_eq_eltUnit288 hf _ _ _ h.1 h.2.1 h.2.2
    · right; right; right
      exact mk_rep_eq_eltUnit288 hf _ _ _ h.1 h.2.1 h.2.2

/-! ### The rank -/

/-- **The image of the descent map lies in the four classes.** -/
theorem range_μ_subset_classes288 [DecidableEq ℚ] :
    ((μ (W := curve288Model.toAffine)).range : Set curve288Model.toAffine.M) ⊆
      (classes288 : Set curve288Model.toAffine.M) := by
  rintro _ ⟨P, rfl⟩
  rw [Finset.mem_coe]
  have h := μ_apply (W := curve288Model.toAffine) (Multiplicative.toAdd P)
  rw [ofAdd_toAdd] at h
  rw [h]
  exact μ₀_mem_classes288 _

/-- **`#(E(ℚ)/2E(ℚ)) ≤ 4`.** -/
theorem card_range_μ_curve288Model_le [DecidableEq ℚ] :
    Nat.card (μ (W := curve288Model.toAffine)).range ≤ 4 := by
  have h := Set.ncard_le_ncard range_μ_subset_classes288 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at h
  exact h.trans card_classes288_le

/-- The image of the descent map is not empty. -/
theorem card_range_μ_curve288Model_pos [DecidableEq ℚ] :
    0 < Nat.card (μ (W := curve288Model.toAffine)).range := by
  have hfin : Finite (μ (W := curve288Model.toAffine)).range :=
    (Set.Finite.subset (Finset.finite_toSet _) range_μ_subset_classes288).to_subtype
  exact Nat.card_pos

/-- The point `(x, 0)` at a root of `f` has order 2. -/
theorem mem_ker_two_288 [DecidableEq ℚ] {x : ℚ} (h : curve288Model.toAffine.Nonsingular x 0) :
    Point.some x 0 h ∈ (nsmulAddMonoidHom (α := curve288Model.toAffine.Point) 2).ker := by
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
  exact Point.add_self_of_Y_eq (by simp [negY])

/-- **`#E(ℚ)[2] ≥ 4`**: `O`, `(0, 0)`, `(3, 0)`, `(−3, 0)`. -/
theorem four_le_card_ker_two_288 [DecidableEq ℚ]
    [Finite (nsmulAddMonoidHom (α := curve288Model.toAffine.Point) 2).ker] :
    4 ≤ Nat.card (nsmulAddMonoidHom (α := curve288Model.toAffine.Point) 2).ker := by
  have hroot : ∀ x : ℚ, x ^ 3 - 9 * x = 0 → curve288Model.toAffine.f.eval x = 0 := fun x hx ↦ by
    rw [eval_f_curve288Model]
    exact hx
  have h₀ := curve288Model.toAffine.nonsingular_of_eval_f_eq_zero (hroot 0 (by norm_num))
  have h₃ := curve288Model.toAffine.nonsingular_of_eval_f_eq_zero (hroot 3 (by norm_num))
  have h₃' := curve288Model.toAffine.nonsingular_of_eval_f_eq_zero (hroot (-3) (by norm_num))
  let g : Fin 4 → (nsmulAddMonoidHom (α := curve288Model.toAffine.Point) 2).ker :=
    ![0, ⟨_, mem_ker_two_288 h₀⟩, ⟨_, mem_ker_two_288 h₃⟩, ⟨_, mem_ker_two_288 h₃'⟩]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;>
      first
      | exact absurd (congrArg Subtype.val hij).symm (Point.some_ne_zero _)
      | norm_num at hij
  simpa using Nat.card_le_card_of_injective g hg

/-- **The rank of the model is 0**, whichever decidable equality the group law uses. -/
theorem finrank_point_curve288Model [inst : DecidableEq ℚ] :
    finrank ℤ curve288Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve288Model.toAffine.Point :=
    fg_point_of_numberField (W := curve288Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve288Model.toAffine.card_range_μ
  have hle := @card_range_μ_curve288Model_le fun a b ↦ Classical.propDecidable (a = b)
  have hpos := @card_range_μ_curve288Model_pos fun a b ↦ Classical.propDecidable (a = b)
  rw [h] at hle hpos
  have hk := @four_le_card_ker_two_288 (fun a b ↦ Classical.propDecidable (a = b))
    (Nat.finite_of_card_ne_zero (Nat.pos_of_mul_pos_left hpos).ne')
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  have h5 := Nat.mul_le_mul h4 hk
  omega

/-- **The rank of `y² = x³ − 9x` over `ℚ` is 0.** -/
theorem finrank_point_curve288 :
    finrank ℤ (curve288.baseChange ℚ).toAffine.Point = 0 := by
  rw [baseChange_curve288]
  exact finrank_point_curve288Model

end TauTrack.Zeta12
