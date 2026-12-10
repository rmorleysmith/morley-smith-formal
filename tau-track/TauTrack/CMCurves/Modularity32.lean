module

public import TauTrack.CMCurves.Eta32Series
public import TauTrack.CMCurves.Gauss32

/-!
# `y² = x³ − x` and `η(4z)²η(8z)²` have the same coefficients at every prime

**`a_p(E_i) = c(p)`** for every prime `p`, where `E_i : y² = x³ − x` and `c(n)` is the `n`-th
coefficient of `η(4z)²η(8z)² = q∏(1 − q^{4n})²(1 − q^{8n})²` (`frobeniusTrace_curve32_eq_coeff`).

No modularity theorem is used. The two sides meet at the Gaussian integers:
* the curve side (`CMCurves/Gauss32.lean`): `a_p = −2m₀` with `p = m₀² + 4k²`, `m₀ ≡ 2k − 1 (mod 4)`, from the
  Jacobi sum of a quartic character;
* the eta side (`CMCurves/Eta32Series.lean`): `c(p) = Σ (−1)^{m+m'} m'` over `4m² + (2m' + 1)² = p`, from
  Jacobi's triple product.
A prime has one representation `p = A² + 4B²` up to signs (`two_squares_unique`), so the sum has
four terms, and they add up to `−2m₀`.

* `coeff_eta32Series_of_mod_four`: `c(n) = 0` unless `n ≡ 1 (mod 4)`.
* `coeff_eta32Series_prime`: `c(p) = −2m₀` for a prime `p = m₀² + 4k²`, `m₀ ≡ 2k − 1 (mod 4)`.
* `frobeniusTrace_curve32_eq_coeff`: **`a_p(E_i) = c(p)` for every prime `p`**.

This closes the CM triangle at level 32: curve, Hecke character of `ℚ(i)`, eta quotient
(S54 strand C, stage 4; CS-C4-32 in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves

open Triple

/-- A prime has one representation `A² + 4B²`, up to signs. -/
theorem two_squares_unique {p : ℕ} (hp : p.Prime) {m k m' k' : ℤ}
    (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2) (h' : (p : ℤ) = m' ^ 2 + 4 * k' ^ 2) :
    (m' = m ∨ m' = -m) ∧ (k' = k ∨ k' = -k) := by
  have hprod : (m * k' - m' * k) * (m * k' + m' * k) = (p : ℤ) * (k' ^ 2 - k ^ 2) := by
    linear_combination (k' ^ 2) * h.symm - (k ^ 2) * h'.symm
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpm : m' = m ∨ m' = -m := by
    rcases hpz.dvd_or_dvd (Dvd.intro _ hprod.symm) with hd | hd
    · exact gauss32_unique_aux hp h h' hd
    · refine gauss32_unique_aux hp h (k' := -k') (by rw [h']; ring) ?_
      have : m * -k' - m' * k = -(m * k' + m' * k) := by ring
      rw [this]
      exact (dvd_neg).mpr hd
  refine ⟨hpm, ?_⟩
  have hk : k' ^ 2 = k ^ 2 := by rcases hpm with e | e <;> rw [e] at h' <;> nlinarith
  exact eq_or_eq_neg_of_sq_eq_sq _ _ hk

/-- `c(n) = 0` unless `n ≡ 1 (mod 4)`. -/
theorem coeff_eta32Series_of_mod_four {n : ℕ} (h : n % 4 ≠ 1) : coeff n eta32Series = 0 := by
  rcases n with _ | N
  · rw [eta32Series, mul_assoc, coeff_zero_X_mul]
  · rw [coeff_eta32Series N N le_rfl]
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun j' _ ↦ ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    omega

theorem sum_ite_or {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (g : α → ℤ) :
    ∑ j ∈ s, (if j = a ∨ j = b then g j else 0) = g a + g b := by
  have : ∀ j, (if j = a ∨ j = b then g j else 0) =
      (if j = a then g j else 0) + (if j = b then g j else 0) := by
    intro j
    by_cases h1 : j = a
    · have : j ≠ b := fun h2 ↦ hab (h1.symm.trans h2)
      simp [h1, hab]
    · simp [h1]
  simp_rw [this]
  rw [sum_add_distrib, sum_ite_eq' s a g, sum_ite_eq' s b g]
  simp [ha, hb]

/-- **The eta side at a prime**: if `p = m₀² + 4k²` with `m₀ ≡ 2k − 1 (mod 4)`, then
`c(p) = −2m₀`. -/
theorem coeff_eta32Series_prime {p : ℕ} (hp : p.Prime) {m₀ k : ℤ}
    (hmk : (p : ℤ) = m₀ ^ 2 + 4 * k ^ 2) (hm : (4 : ℤ) ∣ m₀ + 1 - 2 * k) :
    coeff p eta32Series = -(2 * m₀) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨w, hw⟩ := hm
  -- `m₀ = 2μ + 1`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤ, m₀ = 2 * μ + 1 := ⟨k + 2 * w - 1, by linarith⟩
  -- sizes
  have hk2 : k ^ 2 ≤ p := by nlinarith [sq_nonneg m₀]
  have hm2 : m₀ ^ 2 ≤ p := by nlinarith [sq_nonneg k]
  have hkb : -(p : ℤ) ≤ k ∧ k ≤ p := by constructor <;> nlinarith
  have hmb : -(p : ℤ) ≤ m₀ ∧ m₀ ≤ p := by constructor <;> nlinarith
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk] at hmk
    have hirr := (Nat.prime_iff_prime_int.mp hp).irreducible
    exact hirr.not_isSquare ⟨m₀, by rw [hmk]; ring⟩
  -- the four points
  obtain ⟨j₁, hj₁⟩ : ∃ j : ℕ, (j : ℤ) = p + 1 + k := ⟨(p + 1 + k).toNat, by omega⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j : ℕ, (j : ℤ) = p + 1 - k := ⟨(p + 1 - k).toNat, by omega⟩
  obtain ⟨i₁, hi₁⟩ : ∃ j : ℕ, (j : ℤ) = p + 1 + μ := ⟨(p + 1 + μ).toNat, by omega⟩
  obtain ⟨i₂, hi₂⟩ : ∃ j : ℕ, (j : ℤ) = p + 1 - μ - 1 := ⟨(p + 1 - μ - 1).toNat, by omega⟩
  have hmem : ∀ j : ℕ, (j : ℤ) ≤ 2 * (p + 1) → j ∈ range (2 * (p + 1) + 1) := fun j hj ↦ by
    rw [mem_range]; omega
  -- the condition, in integers
  have hC : ∀ j j' : ℕ, (p - 1 = 4 * (sqDist p j + obDist p j')) ↔
      (p : ℤ) = (2 * ((j' : ℤ) - (p + 1)) + 1) ^ 2 + 4 * ((j : ℤ) - (p + 1)) ^ 2 := by
    intro j j'
    have h0 : (0 : ℤ) ≤ ((j' : ℤ) - (p + 1)) * ((j' : ℤ) - (p + 1) + 1) := by
      rcases le_or_gt 0 ((j' : ℤ) - (p + 1)) with h | h <;> nlinarith
    unfold sqDist obDist
    zify [hp1]
    rw [sq_abs, abs_of_nonneg h0]
    constructor <;> intro h <;> linarith
  have hD : ∀ j j' : ℕ, (p - 1 = 4 * (sqDist p j + obDist p j')) ↔
      ((j = j₁ ∨ j = j₂) ∧ (j' = i₁ ∨ j' = i₂)) := by
    intro j j'
    rw [hC]
    constructor
    · intro h
      obtain ⟨hA, hB⟩ := two_squares_unique hp hmk h
      constructor
      · rcases hB with e | e
        · left; omega
        · right; omega
      · rcases hA with e | e
        · left; omega
        · right; omega
    · rintro ⟨hj, hj'⟩
      have e1 : ((j : ℤ) - (p + 1)) ^ 2 = k ^ 2 := by
        rcases hj with e | e <;> subst e
        · rw [hj₁]; ring
        · rw [hj₂]; ring
      have e2 : (2 * ((j' : ℤ) - (p + 1)) + 1) ^ 2 = m₀ ^ 2 := by
        rcases hj' with e | e <;> subst e
        · rw [hi₁, hμ]; ring
        · rw [hi₂, hμ]; ring
      rw [e1, e2, hmk]
  -- the sum has four terms
  have hcoeff := coeff_eta32Series p (p - 1) (Nat.sub_le p 1)
  rw [Nat.sub_add_cancel hp1] at hcoeff
  rw [hcoeff]
  simp_rw [hD]
  have hj12 : j₁ ≠ j₂ := fun e ↦ hk0 (by
    have : (j₁ : ℤ) = j₂ := by rw [e]
    omega)
  have hi12 : i₁ ≠ i₂ := fun e ↦ by
    have : (i₁ : ℤ) = i₂ := by rw [e]
    omega
  have hinner : ∀ j : ℕ, (∑ j' ∈ range (2 * (p + 1) + 1),
      if (j = j₁ ∨ j = j₂) ∧ (j' = i₁ ∨ j' = i₂) then (-1) ^ (j + j') * ((j' : ℤ) - (p + 1))
      else 0) =
      if j = j₁ ∨ j = j₂ then
        ((-1) ^ (j + i₁) * ((i₁ : ℤ) - (p + 1)) + (-1) ^ (j + i₂) * ((i₂ : ℤ) - (p + 1)))
      else 0 := by
    intro j
    by_cases hj : j = j₁ ∨ j = j₂
    · simp only [hj, true_and, ite_true]
      exact sum_ite_or _ i₁ i₂ hi12 (hmem _ (by omega)) (hmem _ (by omega)) _
    · simp [hj]
  simp_rw [hinner]
  rw [sum_ite_or _ j₁ j₂ hj12 (hmem _ (by omega)) (hmem _ (by omega))]
  -- the signs
  have o11 : Odd (j₁ + i₁) := Nat.odd_iff.mpr (by omega)
  have o21 : Odd (j₂ + i₁) := Nat.odd_iff.mpr (by omega)
  have e12 : Even (j₁ + i₂) := Nat.even_iff.mpr (by omega)
  have e22 : Even (j₂ + i₂) := Nat.even_iff.mpr (by omega)
  rw [o11.neg_one_pow, o21.neg_one_pow, e12.neg_one_pow, e22.neg_one_pow, hi₁, hi₂, hμ]
  ring

theorem card_curve32_two : #{q : ZMod 2 × ZMod 2 | q.2 ^ 2 = q.1 ^ 3 - q.1} = 2 := by decide

/-- **The closing edge at level 32.** For every prime `p`, the trace of Frobenius of
`y² = x³ − x` over `𝔽_p` is the `p`-th coefficient of `η(4z)²η(8z)²`. -/
theorem frobeniusTrace_curve32_eq_coeff (p : ℕ) [hp : Fact p.Prime] :
    (curve32 (ZMod p)).frobeniusTrace = coeff p eta32Series := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rcases Nat.lt_or_ge (p % 4) 2 with h1 | h3
  · have hp1 : p % 4 = 1 := by
      rcases hp.out.eq_two_or_odd with h2 | hodd
      · exfalso; omega
      · omega
    -- split case
    obtain ⟨m₀, k, ha, hq, hm⟩ := gauss32 (F := ZMod p) (by rw [hcard]; omega)
    rw [hcard] at hq
    rw [ha, coeff_eta32Series_prime hp.out hq hm]
  · -- `p = 2` or `p ≡ 3 (mod 4)`: both sides vanish
    rw [coeff_eta32Series_of_mod_four (by omega)]
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · subst h2
      have h : #{q : ZMod 2 × ZMod 2 | q.2 ^ 2 = q.1 ^ 3 - q.1} = 2 := card_curve32_two
      rw [WeierstrassCurve.frobeniusTrace_def, pointCount_curve32, Nat.card_eq_fintype_card, h,
        ZMod.card]
      norm_num
    · have hp3 : p % 4 = 3 := by omega
      refine WeierstrassCurve.frobeniusTrace_eq_zero_of_b₂_eq_zero_of_b₆_eq_zero _ ?_
        (by simp [curve32, WeierstrassCurve.b₂]) (by simp [curve32, WeierstrassCurve.b₆])
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      omega

end TauTrack.CMCurves
