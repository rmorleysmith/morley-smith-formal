module

public import TauTrack.Zeta12.Rank288

/-!
# `y² = x³ − x` has rank 0: complete 2-descent over `ℚ³`

`E : y² = x³ − x` is Cremona's 32a2, the curve of `j = 1728` with complex multiplication by
`ℤ[i]`, of conductor `32 = 2⁵`. Here `f = X(X − 1)(X + 1)` splits over `ℚ`, so
`E(ℚ)[2] = {O, (0, 0), (1, 0), (−1, 0)}` and the 2-descent algebra `A = ℚ[T]⧸(f)` is `ℚ³`, by
evaluation at `0`, `1`, `−1` (`ev32a`, `eq_of_ev32a`; the inverse is `elt32a`). The descent map
sends a point to the square classes of `(x, x − 1, x + 1)`. The proof is `Rank288.lean` with
`3e²` replaced by `e²`, and reuses its factor lemma `exists_sq_class_288`.

* `exists_int_model_32a`: a rational point is `x = m/e²` with `m(m − e²)(m + e²)` a square.
* `classify_32a`: of the 32 sign-compatible classes `(d₁, d₂)`, `dᵢ ∈ {±1, ±2, ±3, ±6}`, only the
  four images of `E(ℚ)[2]` survive; the other 28 force `m` and `e` to be even modulo 8 (a descent
  at 2; for `(1, 6)` and `(3, 2)` after showing that the third factor is `6L²`).
* `classes_32a`, `μ₀_mem_classes32a`: **the image of the descent map is the four classes**
  `(1, 1, 1)`, `(−1, −1, 1)`, `(1, 2, 2)`, `(−1, −2, 2)`, the images of `O`, `(0, 0)`, `(1, 0)`,
  `(−1, 0)`.
* `card_range_μ_curve32aModel_le`, `four_le_card_ker_two_32a`: `#E(ℚ)/2E(ℚ) ≤ 4 ≤ #E(ℚ)[2]`.
* `finrank_point_curve32a`: **`rank E(ℚ) = 0`**.

The descent is the classical complete 2-descent for a curve with full rational 2-torsion
(Silverman, *The Arithmetic of Elliptic Curves*, X.1, Proposition 1.4). `y² = x³ − x` is the
congruent number curve for `n = 1`, and rank 0 here is equivalent (classically, with the torsion;
the equivalence is not formalised here) to Fermat's theorem that 1 is not a congruent number (no right triangle with rational sides has square area), proved by
Fermat's infinite descent. The route here is the descent itself, not Mathlib's
`not_fermat_42`. The group-theoretic input is TauCeti's descent map `μ`, `card_range_μ` and the
Mordell–Weil theorem `fg_point_of_numberField`. ZETA12 BSD lead, the base curve of the `χ₋₃`
twist in `Rank288.lean`.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Module

namespace TauTrack.Zeta12

/-! ### Arithmetic: square classes of `m`, `m − e²`, `m + e²` -/

/-- **The descent at 2**, first form: a solution of `d₁M² − d₂N² = e²`,
`d₁d₂(d₁M² + e²) = t²` with no solution modulo 8 in which `d₁M²` or `e` is odd. -/
theorem even_of_mod_eight_32a (d₁ d₂ : ℤ)
    (H : ∀ a ∈ ([0, 1, 4] : List (ZMod 8)), ∀ b ∈ ([0, 1, 4] : List (ZMod 8)),
      ∀ f ∈ ([0, 1, 4] : List (ZMod 8)), ∀ s ∈ ([0, 1, 4] : List (ZMod 8)),
      (d₁ : ZMod 8) * a - d₂ * b = f → (d₁ : ZMod 8) * d₂ * (d₁ * a + f) = s →
      4 * ((d₁ : ZMod 8) * a) = 0 ∧ 4 * f = 0)
    {M N e t : ℤ} (h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = e ^ 2)
    (h2 : d₁ * d₂ * (d₁ * M ^ 2 + e ^ 2) = t ^ 2) : 2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e := by
  have e1 := congrArg (Int.cast : ℤ → ZMod 8) h1
  have e2 := congrArg (Int.cast : ℤ → ZMod 8) h2
  push_cast at e1 e2
  obtain ⟨hM, he⟩ := H _ (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) _
    (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) e1 e2
  refine ⟨two_dvd_of_four_mul_eq_zero_288 (by push_cast; exact hM), ?_⟩
  exact Int.prime_two.dvd_of_dvd_pow (two_dvd_of_four_mul_eq_zero_288 (a := e ^ 2)
    (by push_cast; exact he))

/-- **The descent at 2**, second form, when `d₁d₂ = 6k` and `kd₃ = 6`: then `6 ∣ t`, the third
factor is `d₃L²`, and the system `d₁M² − d₂N² = e²`, `d₃L² − d₁M² = e²` is read modulo 8. -/
theorem even_of_mod_eight_32a' (d₁ d₂ d₃ k : ℤ) (hk : k * d₃ = 6) (hdk : d₁ * d₂ = 6 * k)
    (H : ∀ a ∈ ([0, 1, 4] : List (ZMod 8)), ∀ b ∈ ([0, 1, 4] : List (ZMod 8)),
      ∀ f ∈ ([0, 1, 4] : List (ZMod 8)), ∀ l ∈ ([0, 1, 4] : List (ZMod 8)),
      (d₁ : ZMod 8) * a - d₂ * b = f → (d₃ : ZMod 8) * l - d₁ * a = f →
      4 * ((d₁ : ZMod 8) * a) = 0 ∧ 4 * f = 0)
    {M N e t : ℤ} (h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = e ^ 2)
    (h2 : d₁ * d₂ * (d₁ * M ^ 2 + e ^ 2) = t ^ 2) : 2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e := by
  set c := d₁ * M ^ 2 + e ^ 2 with hc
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
  have e2 := congrArg (Int.cast : ℤ → ZMod 8) (show d₃ * L ^ 2 - d₁ * M ^ 2 = e ^ 2 by
    rw [← hcL, hc]; ring)
  push_cast at e1 e2
  obtain ⟨hM, he⟩ := H _ (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) _
    (sq_mem_mod_eight_288 _) _ (sq_mem_mod_eight_288 _) e1 e2
  refine ⟨two_dvd_of_four_mul_eq_zero_288 (by push_cast; exact hM), ?_⟩
  exact Int.prime_two.dvd_of_dvd_pow (two_dvd_of_four_mul_eq_zero_288 (a := e ^ 2)
    (by push_cast; exact he))

/-- **Integral model of a rational point.** If `y² = x³ − x`, then `x = m/e²` with `e > 0`,
`m` prime to `e`, and `m(m − e²)(m + e²)` a square. -/
theorem exists_int_model_32a (x y : ℚ) (h : y ^ 2 = x ^ 3 - x) :
    ∃ m e n : ℤ, 0 < e ∧ IsCoprime m e ∧ x = m / e ^ 2 ∧
      m * (m - e ^ 2) * (m + e ^ 2) = n ^ 2 := by
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hx : x = p / q := by rw [hqdef]; push_cast; exact (Rat.num_div_den x).symm
  have hpq : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [p, q, Int.gcd] using x.reduced
  set r : ℚ := y * q ^ 2
  have hr : r ^ 2 = ((q * (p * (p - q) * (p + q)) : ℤ) : ℚ) := by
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
  have hK : q * (p * (p - q) * (p + q)) = r.num ^ 2 := by
    have h1 : ((r.num ^ 2 : ℤ) : ℚ) = r ^ 2 := by push_cast; rw [hrn]
    exact_mod_cast hr.symm.trans h1.symm
  have hqc : IsCoprime q (p * (p - q) * (p + q)) := by
    have hqp : IsCoprime q p := hpq.symm
    have h1 : IsCoprime q (p - q) := by
      have := hqp.add_mul_left_right (-1)
      rwa [show p + q * -1 = p - q by ring] at this
    have h2 : IsCoprime q (p + q) := by
      have := hqp.add_mul_left_right 1
      rwa [show p + q * 1 = p + q by ring] at this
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
theorem classify_32a {d₁ d₂ : ℤ}
    (hd₁ : d₁ = 1 ∨ d₁ = -1 ∨ d₁ = 2 ∨ d₁ = -2 ∨ d₁ = 3 ∨ d₁ = -3 ∨ d₁ = 6 ∨ d₁ = -6)
    (hd₂ : d₂ = 1 ∨ d₂ = -1 ∨ d₂ = 2 ∨ d₂ = -2 ∨ d₂ = 3 ∨ d₂ = -3 ∨ d₂ = 6 ∨ d₂ = -6)
    (hs : 0 < d₁ * d₂) {M N e t : ℤ} (h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = e ^ 2)
    (h2 : d₁ * d₂ * (d₁ * M ^ 2 + e ^ 2) = t ^ 2) (hprim : ¬ (2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e)) :
    (d₁ = 1 ∧ d₂ = 1) ∨ (d₁ = -1 ∧ d₂ = -1) ∨ (d₁ = 1 ∧ d₂ = 2) ∨ (d₁ = -1 ∧ d₂ = -2) := by
  rcases hd₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (norm_num at hs; done)
  | decide
  | exact absurd (even_of_mod_eight_32a _ _ (by decide) h1 h2) hprim
  | exact absurd (even_of_mod_eight_32a' _ _ 6 1 (by norm_num) (by norm_num) (by decide) h1 h2)
      hprim

/-- **The square classes of a point not of order 2.** If `y² = x³ − x` and `y ≠ 0`, then
`(x, x − 1, x + 1)` lies in one of the four square classes `(1, 1, 1)`, `(−1, −1, 1)`,
`(1, 2, 2)`, `(−1, −2, 2)` of `(ℚˣ)³`. -/
theorem classes_32a (x y : ℚ) (h : y ^ 2 = x ^ 3 - x) (hy : y ≠ 0) :
    ∃ a b c : ℚ, (x = 1 * a ^ 2 ∧ x - 1 = 1 * b ^ 2 ∧ x + 1 = 1 * c ^ 2) ∨
      (x = -1 * a ^ 2 ∧ x - 1 = -1 * b ^ 2 ∧ x + 1 = 1 * c ^ 2) ∨
      (x = 1 * a ^ 2 ∧ x - 1 = 2 * b ^ 2 ∧ x + 1 = 2 * c ^ 2) ∨
      (x = -1 * a ^ 2 ∧ x - 1 = -2 * b ^ 2 ∧ x + 1 = 2 * c ^ 2) := by
  obtain ⟨m, e, n, he, hme, hx, hn⟩ := exists_int_model_32a x y h
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hfx : x ^ 3 - x ≠ 0 := by rw [← h]; exact pow_ne_zero 2 hy
  have hxm : x - 1 = ((m : ℚ) - e ^ 2) / e ^ 2 := by rw [hx]; field_simp
  have hxp : x + 1 = ((m : ℚ) + e ^ 2) / e ^ 2 := by rw [hx]; field_simp
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hfx
    rw [hx]
    simp
  have hb0 : m - e ^ 2 ≠ 0 := by
    intro h0
    apply hfx
    have h3 : x - 1 = 0 := by
      rw [hxm]; exact_mod_cast (by simp [h0] : ((m - e ^ 2 : ℤ) : ℚ) / e ^ 2 = 0)
    have : x = 1 := by linarith
    rw [this]
    norm_num
  have hc0 : m + e ^ 2 ≠ 0 := by
    intro h0
    apply hfx
    have h3 : x + 1 = 0 := by
      rw [hxp]; exact_mod_cast (by simp [h0] : ((m + e ^ 2 : ℤ) : ℚ) / e ^ 2 = 0)
    have : x = -1 := by linarith
    rw [this]
    norm_num
  obtain ⟨u, v, huv⟩ := hme
  obtain ⟨d₁, M, hd₁, hM⟩ := exists_sq_class_288 (a := m) (b := m - e ^ 2)
    (c := m + e ^ 2) (n := n) hm0
    ⟨6 * (u ^ 2 * m + 2 * u * v * e + v ^ 2), -6 * v ^ 2, by
      linear_combination (6 * (u * m + v * e + 1)) * huv⟩
    ⟨6 * (u ^ 2 * m + 2 * u * v * e - v ^ 2), 6 * v ^ 2, by
      linear_combination (6 * (u * m + v * e + 1)) * huv⟩
    (by linear_combination hn)
  obtain ⟨d₂, N, hd₂, hN⟩ := exists_sq_class_288 (a := m - e ^ 2) (b := m)
    (c := m + e ^ 2) (n := n) hb0
    ⟨-6 * v ^ 2, 6 * (u ^ 2 * m + 2 * u * v * e + v ^ 2), by
      linear_combination (6 * (u * m + v * e + 1)) * huv⟩
    ⟨3 * (u ^ 2 * m + 2 * u * v * e - v ^ 2), 3 * (u ^ 2 * m + 2 * u * v * e + v ^ 2), by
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
  obtain ⟨t, ht⟩ := exists_eq_sq_of_mul_sq_288 (D := d₁ * d₂ * (m + e ^ 2)) (K := M * N)
    (n := n) (mul_ne_zero hM0 hN0)
    (by linear_combination hn - (m + e ^ 2) * d₂ * N ^ 2 * hM - (m + e ^ 2) * m * hN)
  have hpos : 0 < m * (m - e ^ 2) := by
    have hprod : m * (m - e ^ 2) * (m + e ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hm0 hb0) hc0
    have hn2 : 0 < m * (m - e ^ 2) * (m + e ^ 2) := by
      rw [hn]
      exact lt_of_le_of_ne (sq_nonneg n) (by rw [← hn]; exact hprod.symm)
    by_contra hle
    rw [not_lt] at hle
    have hc : m + e ^ 2 < 0 := by
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd hn2 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hle hc'))
    have he2 : 0 ≤ e ^ 2 := sq_nonneg e
    have h1 : m < 0 := by linarith
    have h2 : m - e ^ 2 < 0 := by linarith
    exact absurd hle (not_le.mpr (mul_pos_of_neg_of_neg h1 h2))
  have hs : 0 < d₁ * d₂ := by
    by_contra hle
    rw [not_lt] at hle
    have hmn : m * (m - e ^ 2) = d₁ * d₂ * (M * N) ^ 2 := by rw [hN, hM]; ring
    exact absurd hpos (not_lt.mpr (hmn ▸ mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)))
  have hprim : ¬ (2 ∣ d₁ * M ^ 2 ∧ 2 ∣ e) := by
    rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    have : (2 : ℤ) ∣ 1 :=
      ⟨u * k1 + v * k2, by linear_combination -huv + u * hM + u * hk1 + v * hk2⟩
    norm_num at this
  have h1 : d₁ * M ^ 2 - d₂ * N ^ 2 = e ^ 2 := by linear_combination -hM + hN
  have h2 : d₁ * d₂ * (d₁ * M ^ 2 + e ^ 2) = t ^ 2 := by rw [← hM]; exact ht
  have hMq : (m : ℚ) = d₁ * M ^ 2 := by exact_mod_cast hM
  have hNq : (m : ℚ) - e ^ 2 = d₂ * N ^ 2 := by exact_mod_cast hN
  have htq : (d₁ * d₂ : ℚ) * (m + e ^ 2) = t ^ 2 := by exact_mod_cast ht
  have hxa : x = d₁ * (M / e) ^ 2 := by rw [hx, hMq]; ring
  have hxb : x - 1 = d₂ * (N / e) ^ 2 := by rw [hxm, hNq]; ring
  rcases classify_32a hd₁ hd₂ hs h1 h2 hprim with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine ⟨M / e, N / e, t / e, Or.inl ⟨by simpa using hxa, by simpa using hxb, ?_⟩⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp
  · refine ⟨M / e, N / e, t / e, Or.inr (Or.inl ⟨by simpa using hxa, by simpa using hxb, ?_⟩)⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp
  · refine ⟨M / e, N / e, t / (2 * e), Or.inr (Or.inr (Or.inl ⟨by simpa using hxa,
      by simpa using hxb, ?_⟩))⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp
  · refine ⟨M / e, N / e, t / (2 * e), Or.inr (Or.inr (Or.inr ⟨by simpa using hxa,
      by simpa using hxb, ?_⟩))⟩
    rw [hxp, div_pow, ← htq]
    push_cast
    field_simp

/-! ### The curve and its descent algebra `ℚ[T]⧸(T³ − T) ≅ ℚ³` -/

/-- The curve `y² = x³ − x`, Cremona's 32a, as an integral Weierstrass model. -/
abbrev curve32a : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

/-- The same curve over `ℚ`. -/
abbrev curve32aModel : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

instance : curve32aModel.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve32aModel : curve32aModel.Δ = 64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve32aModel.IsElliptic := by
  rw [isElliptic_iff, Δ_curve32aModel]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem baseChange_curve32a : curve32a.baseChange ℚ = curve32aModel := by
  ext <;> simp [curve32a]

theorem f_curve32aModel : curve32aModel.toAffine.f = X ^ 3 + C (-1) * X := by
  simp only [Affine.f, map_zero, zero_mul, add_zero]

theorem eval_f_curve32aModel (x : ℚ) : curve32aModel.toAffine.f.eval x = x ^ 3 - x := by
  rw [f_curve32aModel]
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  ring

local notation "𝐀" => curve32aModel.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve32aModel.toAffine.f

/-- Evaluation `A → ℚ` at a root `r` of `f = X³ − X`. -/
noncomputable def ev32a (r : ℚ) (hr : r ^ 3 - r = 0) : 𝐀 →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) r (by
    rw [← eval, eval_f_curve32aModel]
    exact hr)

theorem ev32a_root (r : ℚ) (hr : r ^ 3 - r = 0) : ev32a r hr 𝐓 = r :=
  AdjoinRoot.lift_root _

theorem ev32a_algebraMap (r : ℚ) (hr : r ^ 3 - r = 0) (q : ℚ) :
    ev32a r hr (algebraMap ℚ 𝐀 q) = q := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _

theorem ev32a_mk (r : ℚ) (hr : r ^ 3 - r = 0) (p : ℚ[X]) :
    ev32a r hr (AdjoinRoot.mk curve32aModel.toAffine.f p) = p.eval r :=
  AdjoinRoot.lift_mk _ _

/-- **The three evaluations separate `A`**: `A → ℚ³` is injective. -/
theorem eq_of_ev32a {z w : 𝐀} (h₀ : ev32a 0 (by norm_num) z = ev32a 0 (by norm_num) w)
    (h₁ : ev32a 1 (by norm_num) z = ev32a 1 (by norm_num) w)
    (h₁' : ev32a (-1) (by norm_num) z = ev32a (-1) (by norm_num) w) : z = w := by
  rw [← sub_eq_zero]
  rw [← sub_eq_zero, ← map_sub] at h₀ h₁ h₁'
  have hmonic := curve32aModel.toAffine.monic_f
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (z - w)
  rw [← hp] at h₀ h₁ h₁' ⊢
  have hs : AdjoinRoot.mk curve32aModel.toAffine.f (p %ₘ curve32aModel.toAffine.f) =
      AdjoinRoot.mk curve32aModel.toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk curve32aModel.toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ curve32aModel.toAffine.f).degree ≤ 2 := by
    have h1 : curve32aModel.toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f curve32aModel.toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ curve32aModel.toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : ℚ,
      p %ₘ curve32aModel.toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  rw [← hs, ev32a_mk, hq] at h₀ h₁ h₁'
  rw [← hs, hq]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h₀ h₁ h₁'
  have e0 : c0 = 0 := by linarith
  have e1 : c1 = 0 := by linarith
  have e2 : c2 = 0 := by linarith
  simp [e0, e1, e2]

/-- The element of `A` with coordinates `(c₀, c₁, c₋₁)` under `A ≅ ℚ³`. -/
noncomputable def elt32a (c₀ c₁ c₂ : ℚ) : 𝐀 :=
  algebraMap ℚ 𝐀 c₀ + algebraMap ℚ 𝐀 ((c₁ - c₂) / 2) * 𝐓 +
    algebraMap ℚ 𝐀 ((c₁ + c₂ - 2 * c₀) / 2) * 𝐓 ^ 2

theorem ev32a_zero_elt32a (c₀ c₁ c₂ : ℚ) : ev32a 0 (by norm_num) (elt32a c₀ c₁ c₂) = c₀ := by
  simp only [elt32a, map_add, map_mul, map_pow, ev32a_algebraMap, ev32a_root]
  ring

theorem ev32a_one_elt32a (c₀ c₁ c₂ : ℚ) : ev32a 1 (by norm_num) (elt32a c₀ c₁ c₂) = c₁ := by
  simp only [elt32a, map_add, map_mul, map_pow, ev32a_algebraMap, ev32a_root]
  ring

theorem ev32a_neg_one_elt32a (c₀ c₁ c₂ : ℚ) :
    ev32a (-1) (by norm_num) (elt32a c₀ c₁ c₂) = c₂ := by
  simp only [elt32a, map_add, map_mul, map_pow, ev32a_algebraMap, ev32a_root]
  ring

/-- The unit of `A` with nonzero coordinates `(c₀, c₁, c₋₁)`. -/
noncomputable def eltUnit32a (c₀ c₁ c₂ : ℚ) (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) : 𝐀ˣ where
  val := elt32a c₀ c₁ c₂
  inv := elt32a c₀⁻¹ c₁⁻¹ c₂⁻¹
  val_inv := eq_of_ev32a (by simp [ev32a_zero_elt32a, h₀]) (by simp [ev32a_one_elt32a, h₁])
    (by simp [ev32a_neg_one_elt32a, h₂])
  inv_val := eq_of_ev32a (by simp [ev32a_zero_elt32a, h₀]) (by simp [ev32a_one_elt32a, h₁])
    (by simp [ev32a_neg_one_elt32a, h₂])

/-- **Square classes by coordinates.** A unit whose coordinates are `(d₀s₀², d₁s₁², d₋₁s₋₁²)`
has the square class of `(d₀, d₁, d₋₁)`. -/
theorem mk_eq_eltUnit32a (U : 𝐀ˣ) {d₀ d₁ d₂ s₀ s₁ s₂ : ℚ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₀ : ev32a 0 (by norm_num) U = d₀ * s₀ ^ 2) (h₁ : ev32a 1 (by norm_num) U = d₁ * s₁ ^ 2)
    (h₁' : ev32a (-1) (by norm_num) U = d₂ * s₂ ^ 2) :
    (U : curve32aModel.toAffine.M) =
      (eltUnit32a d₀ d₁ d₂ hd₀ hd₁ hd₂ : curve32aModel.toAffine.M) := by
  set W := eltUnit32a s₀ s₁ s₂ hs₀ hs₁ hs₂
  have hU : U = eltUnit32a d₀ d₁ d₂ hd₀ hd₁ hd₂ * W ^ 2 := by
    ext
    refine eq_of_ev32a ?_ ?_ ?_ <;>
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, W, eltUnit32a,
        ev32a_zero_elt32a, ev32a_one_elt32a, ev32a_neg_one_elt32a, h₀, h₁, h₁']
  rw [QuotientGroup.eq]
  refine ⟨W⁻¹, ?_⟩
  rw [hU, powMonoidHom_apply]
  group

/-! ### The image of the descent map -/

/-- The four square classes `(1, 1, 1)`, `(−1, −1, 1)`, `(1, 2, 2)`, `(−1, −2, 2)`: the images of
`O`, `(0, 0)`, `(1, 0)`, `(−1, 0)`. -/
noncomputable def classes32a : Finset curve32aModel.toAffine.M := by
  classical
  exact {((eltUnit32a 1 1 1 one_ne_zero one_ne_zero one_ne_zero : 𝐀ˣ) : curve32aModel.toAffine.M),
    ((eltUnit32a (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) : 𝐀ˣ) :
      curve32aModel.toAffine.M),
    ((eltUnit32a 1 2 2 (by norm_num) (by norm_num) (by norm_num) : 𝐀ˣ) :
      curve32aModel.toAffine.M),
    ((eltUnit32a (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num) : 𝐀ˣ) :
      curve32aModel.toAffine.M)}

theorem card_classes32a_le : classes32a.card ≤ 4 := by
  classical
  unfold classes32a
  convert Finset.card_le_four

/-- The representative `x − T + fCofactor x` at a root `x` of `f`, at the root `r`. -/
theorem ev32a_rep_root (r : ℚ) (hr : r ^ 3 - r = 0) {x : ℚ}
    (hf : curve32aModel.toAffine.f.eval x = 0) :
    ev32a r hr ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hf).unit : 𝐀) =
      x - r + (r ^ 2 + x * r + (x ^ 2 - 1)) := by
  rw [IsUnit.unit_spec, ev32a_mk]
  simp [fCofactor]
  ring

/-- The representative `x − T` at a non-root `x` of `f`, at the root `r`. -/
theorem ev32a_rep (r : ℚ) (hr : r ^ 3 - r = 0) {x : ℚ}
    (hf : curve32aModel.toAffine.f.eval x ≠ 0) :
    ev32a r hr ((isUnit_mk_sub_X_of_eval_f_ne_zero hf).unit : 𝐀) = x - r := by
  rw [IsUnit.unit_spec, ev32a_mk]
  simp

/-- The class of `x − T` from the square classes of `x`, `x − 1`, `x + 1`. -/
theorem mk_rep_eq_eltUnit32a {x : ℚ} (hf : curve32aModel.toAffine.f.eval x ≠ 0)
    {d₀ d₁ d₂ a b c : ℚ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (h₀ : x = d₀ * a ^ 2)
    (h₁ : x - 1 = d₁ * b ^ 2) (h₁' : x + 1 = d₂ * c ^ 2) :
    ((isUnit_mk_sub_X_of_eval_f_ne_zero hf).unit : curve32aModel.toAffine.M) =
      (eltUnit32a d₀ d₁ d₂ hd₀ hd₁ hd₂ : curve32aModel.toAffine.M) := by
  have hf' := hf
  rw [eval_f_curve32aModel] at hf'
  have ha : a ≠ 0 := by
    rintro rfl
    apply hf'
    rw [show x = 0 by rw [h₀]; ring]
    ring
  have hb : b ≠ 0 := by
    rintro rfl
    apply hf'
    rw [show x = 1 by linear_combination h₁]
    ring
  have hc : c ≠ 0 := by
    rintro rfl
    apply hf'
    rw [show x = -1 by linear_combination h₁']
    ring
  refine mk_eq_eltUnit32a _ hd₀ hd₁ hd₂ ha hb hc ?_ ?_ ?_
  · rw [ev32a_rep _ _ hf, sub_zero, h₀]
  · rw [ev32a_rep _ _ hf, h₁]
  · rw [ev32a_rep _ _ hf, sub_neg_eq_add, h₁']

/-- **Every point has one of the four classes.** -/
theorem μ₀_mem_classes32a [DecidableEq ℚ] (P : curve32aModel.toAffine.Point) :
    curve32aModel.toAffine.μ₀ P ∈ classes32a := by
  classical
  unfold classes32a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases P with _ | ⟨x, y, hxy⟩
  · -- the origin
    left
    rw [show curve32aModel.toAffine.μ₀ .zero = 1 from by rw [← Point.zero_def, μ₀_zero], ← QuotientGroup.mk_one]
    exact mk_eq_eltUnit32a 1 _ _ _ one_ne_zero one_ne_zero one_ne_zero (by simp) (by simp)
      (by simp)
  rw [μ₀_some]
  by_cases hf : curve32aModel.toAffine.f.eval x = 0
  · -- the points of order 2
    rw [μX_of_eval_f_eq_zero hf]
    have h3 : x * (x - 1) * (x + 1) = 0 := by
      rw [eval_f_curve32aModel] at hf
      linear_combination hf
    rcases mul_eq_zero.mp h3 with h3 | h3
    · rcases mul_eq_zero.mp h3 with rfl | h3
      · right; left
        exact mk_eq_eltUnit32a _ _ _ _ (s₀ := 1) (s₁ := 1) (s₂ := 1) (by norm_num) (by norm_num)
          (by norm_num) (by rw [ev32a_rep_root _ _ hf]; norm_num)
          (by rw [ev32a_rep_root _ _ hf]; norm_num) (by rw [ev32a_rep_root _ _ hf]; norm_num)
      · obtain rfl : x = 1 := by linarith
        right; right; left
        exact mk_eq_eltUnit32a _ _ _ _ (s₀ := 1) (s₁ := 1) (s₂ := 1) (by norm_num) (by norm_num)
          (by norm_num) (by rw [ev32a_rep_root _ _ hf]; norm_num)
          (by rw [ev32a_rep_root _ _ hf]; norm_num) (by rw [ev32a_rep_root _ _ hf]; norm_num)
    · obtain rfl : x = -1 := by linarith
      right; right; right
      exact mk_eq_eltUnit32a _ _ _ _ (s₀ := 1) (s₁ := 1) (s₂ := 1) (by norm_num) (by norm_num)
        (by norm_num) (by rw [ev32a_rep_root _ _ hf]; norm_num)
        (by rw [ev32a_rep_root _ _ hf]; norm_num) (by rw [ev32a_rep_root _ _ hf]; norm_num)
  · -- the other points
    rw [μX_of_eval_f_ne_zero hf]
    have heq := (curve32aModel.toAffine.equation_iff_eval_f_eq_sq x y).mp hxy.1
    have hy : y ≠ 0 := by
      rintro rfl
      exact hf (by rw [heq]; ring)
    rw [eval_f_curve32aModel] at heq
    obtain ⟨a, b, c, h | h | h | h⟩ := classes_32a x y heq.symm hy
    · left
      exact mk_rep_eq_eltUnit32a hf _ _ _ h.1 h.2.1 h.2.2
    · right; left
      exact mk_rep_eq_eltUnit32a hf _ _ _ h.1 h.2.1 h.2.2
    · right; right; left
      exact mk_rep_eq_eltUnit32a hf _ _ _ h.1 h.2.1 h.2.2
    · right; right; right
      exact mk_rep_eq_eltUnit32a hf _ _ _ h.1 h.2.1 h.2.2

/-! ### The rank -/

/-- **The image of the descent map lies in the four classes.** -/
theorem range_μ_subset_classes32a [DecidableEq ℚ] :
    ((μ (W := curve32aModel.toAffine)).range : Set curve32aModel.toAffine.M) ⊆
      (classes32a : Set curve32aModel.toAffine.M) := by
  rintro _ ⟨P, rfl⟩
  rw [Finset.mem_coe]
  have h := μ_apply (W := curve32aModel.toAffine) (Multiplicative.toAdd P)
  rw [ofAdd_toAdd] at h
  rw [h]
  exact μ₀_mem_classes32a _

/-- **`#(E(ℚ)/2E(ℚ)) ≤ 4`.** -/
theorem card_range_μ_curve32aModel_le [DecidableEq ℚ] :
    Nat.card (μ (W := curve32aModel.toAffine)).range ≤ 4 := by
  have h := Set.ncard_le_ncard range_μ_subset_classes32a (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at h
  exact h.trans card_classes32a_le

/-- The image of the descent map is not empty. -/
theorem card_range_μ_curve32aModel_pos [DecidableEq ℚ] :
    0 < Nat.card (μ (W := curve32aModel.toAffine)).range := by
  have hfin : Finite (μ (W := curve32aModel.toAffine)).range :=
    (Set.Finite.subset (Finset.finite_toSet _) range_μ_subset_classes32a).to_subtype
  exact Nat.card_pos

/-- The point `(x, 0)` at a root of `f` has order 2. -/
theorem mem_ker_two_32a [DecidableEq ℚ] {x : ℚ} (h : curve32aModel.toAffine.Nonsingular x 0) :
    Point.some x 0 h ∈ (nsmulAddMonoidHom (α := curve32aModel.toAffine.Point) 2).ker := by
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
  exact Point.add_self_of_Y_eq (by simp [negY])

/-- **`#E(ℚ)[2] ≥ 4`**: `O`, `(0, 0)`, `(1, 0)`, `(−1, 0)`. -/
theorem four_le_card_ker_two_32a [DecidableEq ℚ]
    [Finite (nsmulAddMonoidHom (α := curve32aModel.toAffine.Point) 2).ker] :
    4 ≤ Nat.card (nsmulAddMonoidHom (α := curve32aModel.toAffine.Point) 2).ker := by
  have hroot : ∀ x : ℚ, x ^ 3 - x = 0 → curve32aModel.toAffine.f.eval x = 0 := fun x hx ↦ by
    rw [eval_f_curve32aModel]
    exact hx
  have h₀ := curve32aModel.toAffine.nonsingular_of_eval_f_eq_zero (hroot 0 (by norm_num))
  have h₁ := curve32aModel.toAffine.nonsingular_of_eval_f_eq_zero (hroot 1 (by norm_num))
  have h₁' := curve32aModel.toAffine.nonsingular_of_eval_f_eq_zero (hroot (-1) (by norm_num))
  let g : Fin 4 → (nsmulAddMonoidHom (α := curve32aModel.toAffine.Point) 2).ker :=
    ![0, ⟨_, mem_ker_two_32a h₀⟩, ⟨_, mem_ker_two_32a h₁⟩, ⟨_, mem_ker_two_32a h₁'⟩]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;>
      first
      | exact absurd (congrArg Subtype.val hij).symm (Point.some_ne_zero _)
      | norm_num at hij
  simpa using Nat.card_le_card_of_injective g hg

/-- **The rank of the model is 0**, whichever decidable equality the group law uses. -/
theorem finrank_point_curve32aModel [inst : DecidableEq ℚ] :
    finrank ℤ curve32aModel.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve32aModel.toAffine.Point :=
    fg_point_of_numberField (W := curve32aModel.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve32aModel.toAffine.card_range_μ
  have hle := @card_range_μ_curve32aModel_le fun a b ↦ Classical.propDecidable (a = b)
  have hpos := @card_range_μ_curve32aModel_pos fun a b ↦ Classical.propDecidable (a = b)
  rw [h] at hle hpos
  have hk := @four_le_card_ker_two_32a (fun a b ↦ Classical.propDecidable (a = b))
    (Nat.finite_of_card_ne_zero (Nat.pos_of_mul_pos_left hpos).ne')
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  have h5 := Nat.mul_le_mul h4 hk
  omega

/-- **The rank of `y² = x³ − x` (32a) over `ℚ` is 0.** -/
theorem finrank_point_curve32a :
    finrank ℤ (curve32a.baseChange ℚ).toAffine.Point = 0 := by
  rw [baseChange_curve32a]
  exact finrank_point_curve32aModel

end TauTrack.Zeta12
