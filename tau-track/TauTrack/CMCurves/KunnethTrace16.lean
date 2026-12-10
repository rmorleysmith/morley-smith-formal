module

public import TauTrack.CMCurves.Eta16Series
public import TauTrack.CMCurves.Modularity32
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Frobenius on `H²(E_i × E_i)` and the eta power `η(4z)⁶`

For `E_i : y² = x³ − x` and every odd prime `p`,

**`2p + a_p(E_i)² = 3p + χ₋₄(p)·p + c_p(η(4z)⁶)`** (`kunnethTrace_eq_eta`).

The left side is the trace of Frobenius on `H²(E_i × E_i)` (Künneth). On the right: `3p` for the
three Hodge classes defined over `ℚ` (`E × 0`, `0 × E`, the diagonal), `χ₋₄(p)·p` for the fourth
(the graph of multiplication by `i`, defined over `ℚ(i)`), and the `p`-th coefficient of the eta
power `η(4z)⁶ = q∏(1 − q^{4n})⁶` for the transcendental part.

So the Frobenius traces of the transcendental lattice of `E_i × E_i` (rank 2, Hodge type
`(2,0) + (0,2)`) at the primes are the coefficients of the eta power `η(4z)⁶`, a cusp form of weight 3 and
level 16, as those of the curve `E_i` are the coefficients of the eta quotient `η(4z)²η(8z)²`
(`CMCurves/Modularity32.lean`). The Lean statement is the identity of integers above; the reading on
`H²` is Künneth, by hand.

* `coeff_eta16Series_of_mod_four`: `c(n) = 0` unless `n ≡ 1 (mod 4)`.
* `coeff_eta16Series_prime`: `c(p) = 2(m₀² − 4k²)` for a prime `p = m₀² + 4k²`, i.e. `π² + π̄²` for
  `π = m₀ + 2ki`.
* `kunnethTrace_eq_eta`: the identity above.

The eta side is Jacobi's identity squared (`CMCurves/Eta16Series.lean`). S54 strand C, stage 6.
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves

open Triple

theorem even_obDist (M j : ℕ) : Even (obDist M j) := by
  unfold obDist
  rw [Int.natAbs_even]
  exact Int.even_mul_succ_self _

/-- `c(n) = 0` unless `n ≡ 1 (mod 4)`. -/
theorem coeff_eta16Series_of_mod_four {n : ℕ} (h : n % 4 ≠ 1) : coeff n eta16Series = 0 := by
  rcases n with _ | N
  · rw [eta16Series, coeff_zero_X_mul]
  · rw [coeff_eta16Series N N le_rfl]
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun j' _ ↦ ?_
    rw [ite_eq_right_iff]
    intro h'
    exfalso
    obtain ⟨r, hr⟩ := even_obDist N j
    obtain ⟨r', hr'⟩ := even_obDist N j'
    omega

theorem sum_ite_box (s : Finset ℕ) (a b c d : ℕ) (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (v : ℕ → ℕ → ℤ) :
    ∑ j ∈ s, ∑ j' ∈ s, (if (j = a ∨ j = b) ∧ (j' = c ∨ j' = d) then v j j' else 0) =
      v a c + v a d + v b c + v b d := by
  have hinner : ∀ j, (∑ j' ∈ s, if (j = a ∨ j = b) ∧ (j' = c ∨ j' = d) then v j j' else 0) =
      if j = a ∨ j = b then (v j c + v j d) else 0 := by
    intro j
    by_cases hj : j = a ∨ j = b
    · simp only [hj, true_and, ite_true]
      exact sum_ite_or s c d hcd hc hd _
    · simp [hj]
  simp_rw [hinner]
  rw [sum_ite_or s a b hab ha hb]
  ring

/-- **The eta side at a prime**: if `p = m₀² + 4k²` with `m₀` odd, the `p`-th coefficient of
`η(4z)⁶` is `2(m₀² − 4k²) = π² + π̄²`, `π = m₀ + 2ki`. -/
theorem coeff_eta16Series_prime {p : ℕ} (hp : p.Prime) {m₀ k : ℤ}
    (hmk : (p : ℤ) = m₀ ^ 2 + 4 * k ^ 2) (hodd : Odd m₀) :
    coeff p eta16Series = 2 * (m₀ ^ 2 - 4 * k ^ 2) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨μ, hμ⟩ := hodd
  have hk2 : k ^ 2 ≤ p := by nlinarith [sq_nonneg m₀]
  have hm2 : m₀ ^ 2 ≤ p := by nlinarith [sq_nonneg k]
  have hkb : -(p : ℤ) ≤ k ∧ k ≤ p := by constructor <;> nlinarith
  have hmb : -(p : ℤ) ≤ m₀ ∧ m₀ ≤ p := by constructor <;> nlinarith
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk] at hmk
    have hirr := (Nat.prime_iff_prime_int.mp hp).irreducible
    exact hirr.not_isSquare ⟨m₀, by rw [hmk]; ring⟩
  have hM : ((2 * p : ℕ) : ℤ) = 2 * (p : ℤ) := by push_cast; ring
  -- the points
  obtain ⟨a₁, ha₁⟩ : ∃ j : ℕ, (j : ℤ) = 2 * p + 1 + μ + k := ⟨(2 * p + 1 + μ + k).toNat, by omega⟩
  obtain ⟨a₂, ha₂⟩ : ∃ j : ℕ, (j : ℤ) = 2 * p + 1 - μ - k - 1 :=
    ⟨(2 * p + 1 - μ - k - 1).toNat, by omega⟩
  obtain ⟨b₁, hb₁⟩ : ∃ j : ℕ, (j : ℤ) = 2 * p + 1 + μ - k := ⟨(2 * p + 1 + μ - k).toNat, by omega⟩
  obtain ⟨b₂, hb₂⟩ : ∃ j : ℕ, (j : ℤ) = 2 * p + 1 - μ + k - 1 :=
    ⟨(2 * p + 1 - μ + k - 1).toNat, by omega⟩
  have hmem : ∀ j : ℕ, (j : ℤ) ≤ 2 * (2 * p + 1) → j ∈ range (2 * (2 * p + 1) + 1) :=
    fun j hj ↦ by rw [mem_range]; omega
  -- the condition, in integers
  have hC : ∀ j j' : ℕ, (p - 1 = 2 * (obDist (2 * p) j + obDist (2 * p) j')) ↔
      2 * (p : ℤ) = (2 * ((j : ℤ) - (2 * p + 1)) + 1) ^ 2 +
        (2 * ((j' : ℤ) - (2 * p + 1)) + 1) ^ 2 := by
    intro j j'
    have h0 : ∀ t : ℤ, (0 : ℤ) ≤ t * (t + 1) := fun t ↦ by
      rcases le_or_gt 0 t with h | h <;> nlinarith
    unfold obDist
    zify [hp1]
    rw [abs_of_nonneg (h0 _), abs_of_nonneg (h0 _)]
    constructor <;> intro h <;> linarith
  have hD : ∀ j j' : ℕ, (p - 1 = 2 * (obDist (2 * p) j + obDist (2 * p) j')) ↔
      (((j = a₁ ∨ j = a₂) ∧ (j' = b₁ ∨ j' = b₂)) ∨ ((j = b₁ ∨ j = b₂) ∧ (j' = a₁ ∨ j' = a₂))) := by
    intro j j'
    rw [hC]
    constructor
    · intro h
      have hsum : (p : ℤ) = ((j : ℤ) + j' - 2 * (2 * p + 1) + 1) ^ 2 + ((j : ℤ) - j') ^ 2 := by
        linarith
      rcases Int.even_or_odd' ((j : ℤ) - j') with ⟨v', hv | hv⟩
      · have h1 : (p : ℤ) = ((j : ℤ) + j' - 2 * (2 * p + 1) + 1) ^ 2 + 4 * v' ^ 2 := by
          rw [show (4 : ℤ) * v' ^ 2 = (2 * v') ^ 2 by ring, ← hv]; exact hsum
        obtain ⟨hu | hu, hv' | hv'⟩ := two_squares_unique hp hmk h1
        · left; constructor <;> omega
        · right; constructor <;> omega
        · right; constructor <;> omega
        · left; constructor <;> omega
      · have h1 : (p : ℤ) = ((j : ℤ) - j') ^ 2 + 4 * ((j' : ℤ) + v' - (2 * p + 1) + 1) ^ 2 := by
          have : (j : ℤ) + j' - 2 * (2 * p + 1) + 1 = 2 * ((j' : ℤ) + v' - (2 * p + 1) + 1) := by
            linarith
          rw [show (4 : ℤ) * ((j' : ℤ) + v' - (2 * p + 1) + 1) ^ 2 =
            (2 * ((j' : ℤ) + v' - (2 * p + 1) + 1)) ^ 2 by ring, ← this]
          linarith [hsum]
        obtain ⟨hu | hu, hv' | hv'⟩ := two_squares_unique hp hmk h1
        · left; constructor <;> omega
        · right; constructor <;> omega
        · right; constructor <;> omega
        · left; constructor <;> omega
    · rintro (⟨hj, hj'⟩ | ⟨hj, hj'⟩)
      · have e1 : (2 * ((j : ℤ) - (2 * p + 1)) + 1) ^ 2 = (m₀ + 2 * k) ^ 2 := by
          rcases hj with e | e <;> subst e
          · rw [ha₁, hμ]; ring
          · rw [ha₂, hμ]; ring
        have e2 : (2 * ((j' : ℤ) - (2 * p + 1)) + 1) ^ 2 = (m₀ - 2 * k) ^ 2 := by
          rcases hj' with e | e <;> subst e
          · rw [hb₁, hμ]; ring
          · rw [hb₂, hμ]; ring
        rw [e1, e2, hmk]; ring
      · have e1 : (2 * ((j : ℤ) - (2 * p + 1)) + 1) ^ 2 = (m₀ - 2 * k) ^ 2 := by
          rcases hj with e | e <;> subst e
          · rw [hb₁, hμ]; ring
          · rw [hb₂, hμ]; ring
        have e2 : (2 * ((j' : ℤ) - (2 * p + 1)) + 1) ^ 2 = (m₀ + 2 * k) ^ 2 := by
          rcases hj' with e | e <;> subst e
          · rw [ha₁, hμ]; ring
          · rw [ha₂, hμ]; ring
        rw [e1, e2, hmk]; ring
  -- the two boxes are disjoint
  have hdis : ∀ j : ℕ, (j = a₁ ∨ j = a₂) → ¬(j = b₁ ∨ j = b₂) := by
    intro j h h'
    omega
  have hcoeff := coeff_eta16Series (2 * p) (p - 1) (by omega)
  rw [Nat.sub_add_cancel hp1] at hcoeff
  rw [hcoeff]
  simp_rw [hD]
  have hsplit : ∀ (j j' : ℕ) (v : ℤ),
      (if ((j = a₁ ∨ j = a₂) ∧ (j' = b₁ ∨ j' = b₂)) ∨ ((j = b₁ ∨ j = b₂) ∧ (j' = a₁ ∨ j' = a₂))
        then v else 0) =
      (if (j = a₁ ∨ j = a₂) ∧ (j' = b₁ ∨ j' = b₂) then v else 0) +
        (if (j = b₁ ∨ j = b₂) ∧ (j' = a₁ ∨ j' = a₂) then v else 0) := by
    intro j j' v
    by_cases h1 : (j = a₁ ∨ j = a₂) ∧ (j' = b₁ ∨ j' = b₂)
    · have h2 : ¬((j = b₁ ∨ j = b₂) ∧ (j' = a₁ ∨ j' = a₂)) := fun h2 ↦ hdis j h1.1 h2.1
      simp [h1, h2]
    · simp [h1]
  simp_rw [hsplit, sum_add_distrib]
  have ha12 : a₁ ≠ a₂ := fun e ↦ by
    have : (a₁ : ℤ) = a₂ := by rw [e]
    omega
  have hb12 : b₁ ≠ b₂ := fun e ↦ by
    have : (b₁ : ℤ) = b₂ := by rw [e]
    omega
  have ma₁ := hmem a₁ (by omega)
  have ma₂ := hmem a₂ (by omega)
  have mb₁ := hmem b₁ (by omega)
  have mb₂ := hmem b₂ (by omega)
  rw [sum_ite_box _ a₁ a₂ b₁ b₂ ha12 hb12 ma₁ ma₂ mb₁ mb₂,
    sum_ite_box _ b₁ b₂ a₁ a₂ hb12 ha12 mb₁ mb₂ ma₁ ma₂]
  -- the signs
  have e11 : Even (a₁ + b₁) := Nat.even_iff.mpr (by omega)
  have o12 : Odd (a₁ + b₂) := Nat.odd_iff.mpr (by omega)
  have o21 : Odd (a₂ + b₁) := Nat.odd_iff.mpr (by omega)
  have e22 : Even (a₂ + b₂) := Nat.even_iff.mpr (by omega)
  rw [add_comm b₁ a₁, add_comm b₁ a₂, add_comm b₂ a₁, add_comm b₂ a₂, e11.neg_one_pow,
    o12.neg_one_pow, o21.neg_one_pow, e22.neg_one_pow, hM, ha₁, ha₂, hb₁, hb₂, hμ]
  ring

/-- **Frobenius on `H²(E_i × E_i)` and `η(4z)⁶`.** For every odd prime `p`:
`2p + a_p² = 3p + χ₋₄(p)·p + c_p(η(4z)⁶)`. -/
theorem kunnethTrace_eq_eta (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    2 * (p : ℤ) + (curve32 (ZMod p)).frobeniusTrace ^ 2 =
      3 * (p : ℤ) + ZMod.χ₄ (p : ZMod 4) * p + coeff p eta16Series := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h2 | h
    · exact absurd h2 hp2
    · exact h
  rcases Nat.lt_or_ge (p % 4) 2 with h1 | h3
  · have hp1 : p % 4 = 1 := by omega
    obtain ⟨m₀, k, ha, hq, ⟨w, hw⟩⟩ := gauss32 (F := ZMod p) (by rw [hcard]; omega)
    rw [hcard] at hq
    have hm₀ : Odd m₀ := ⟨k + 2 * w - 1, by linarith⟩
    rw [ha, coeff_eta16Series_prime hp.out hq hm₀, ZMod.χ₄_nat_one_mod_four hp1, hq]
    ring
  · have hp3 : p % 4 = 3 := by omega
    have h0 : (curve32 (ZMod p)).frobeniusTrace = 0 := by
      refine WeierstrassCurve.frobeniusTrace_eq_zero_of_b₂_eq_zero_of_b₆_eq_zero _ ?_
        (by simp [curve32, WeierstrassCurve.b₂]) (by simp [curve32, WeierstrassCurve.b₆])
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      omega
    rw [h0, coeff_eta16Series_of_mod_four (by omega), ZMod.χ₄_nat_three_mod_four hp3]
    ring

end TauTrack.CMCurves
