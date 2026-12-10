module

public import TauTrack.PsiRankinSelberg.Eta26Series
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval

/-!
# `η(2z)³η(6z)³` as a sum over the lattice `ℤ[√−3]`

S69 stage 1(c), part C2 (`docs/S69-RANKIN-SELBERG-P.md`). For odd `n`,

  **`2·c_n(η(2z)³η(6z)³) = Σ_{a² + 3b² = n} (a² − 3b²)`**   (`two_mul_coeff_eta26_sq`).

So `c_n = ½ Σ_{a²+3b²=n} Re (a + b√−3)²`: the Hecke theta series of `β ↦ β²` on the generators
`β ≡ 1 mod 2` of the ideals of `ℤ[ω]`. This is the Eisenstein factor `Φ₂` of the Hecke character of
`P` (`HeckeSplit`, `ThetaCoeffs`).

**The route.** `coeff_eta26Series` writes `c_n` as a sum over the pairs `(m, m')` with
`m(m+1) + 3m'(m'+1) = n − 1` of `(−1)^{m+m'} m m'`, that is over the lattice points
`(x + y√−3)/2` of norm `n` with `x = 2m + 1`, `y = 2m' + 1` odd. Each ideal of norm `n` has six
generators: two lie in `ℤ[√−3]` (`±β`) and four have `x`, `y` odd (`±ωβ`, `±ω²β`). Accordingly:
* the pairs with `m + m'` odd are `ωβ`: `(x, y) = (−a − 3b, a − b)` (`toAB1`, `ofAB1`);
* the pairs with `m + m'` even are `ω²β`: `(x, y) = (3b − a, −a − b)` (`toAB2`, `ofAB2`).

Each is a bijection onto `{a² + 3b² = n}`. The sign `(−1)^{m+m'}` is `−1` on the first and `+1` on
the second. The two weights add up to `h(a, b) = (a(a + 1) − 3b(b + 1))/2` (`weight_sum`), and the
linear terms cancel under `β ↦ −β` (`sum_linear_eq_zero`).

The identity `η(2z)³η(6z)³ = ½ Σ_{a,b} (a² − 3b²) q^{a²+3b²}` (odd exponents) is classical; it is
the CM form of conductor `(2)` in `ℚ(√−3)`. The proof here is the corpus's: Jacobi's identity
(S54's `TripleSpecial`) and one lattice read in two ways, as for `η(4z)⁶` and `η(4z)²η(8z)²` in S54.
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.PsiRankinSelberg

open TauTrack.CMCurves TauTrack.CMCurves.Triple

/-! ### The lattice `ℤ[√−3]` at norm `n` -/

theorem le_sq_int (a : ℤ) : a ≤ a ^ 2 ∧ -a ≤ a ^ 2 := by
  rcases le_or_gt a 0 with h | h <;> constructor <;> nlinarith

/-- The points `a + b√−3` of norm `n`. -/
def normBox3 (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(n : ℤ)) n) ×ˢ (Icc (-(n : ℤ)) n)).filter fun v ↦ v.1 ^ 2 + 3 * v.2 ^ 2 = n

theorem mem_normBox3 {n : ℕ} {v : ℤ × ℤ} : v ∈ normBox3 n ↔ v.1 ^ 2 + 3 * v.2 ^ 2 = n := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    have h1 := le_sq_int v.1
    have h2 := le_sq_int v.2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩, h⟩ <;>
      nlinarith [sq_nonneg v.1, sq_nonneg v.2]

theorem parity_sq (a b : ℤ) : (a ^ 2 + 3 * b ^ 2) % 2 = (a + b) % 2 := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb]

/-! ### The pairs `(m, m')` -/

theorem obDist_cast (M j : ℕ) :
    (obDist M j : ℤ) = ((j : ℤ) - (M + 1)) * ((j : ℤ) - (M + 1) + 1) := by
  unfold obDist
  have h0 : (0 : ℤ) ≤ ((j : ℤ) - (M + 1)) * ((j : ℤ) - (M + 1) + 1) := by
    rcases le_or_gt 0 ((j : ℤ) - (M + 1)) with h | h <;> nlinarith
  rw [Int.natAbs_of_nonneg h0]

theorem mul_succ_nonneg (m : ℤ) : 0 ≤ m * (m + 1) := by
  rcases le_or_gt 0 m with h | h <;> nlinarith

/-- The pairs `(j, j')` of `coeff_eta26Series` at `M = N`. -/
def pairs26 (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2 * (N + 1) + 1)) ×ˢ (range (2 * (N + 1) + 1))).filter
    fun p ↦ N = obDist N p.1 + 3 * obDist N p.2

theorem mem_pairs26 {N : ℕ} {p : ℕ × ℕ} : p ∈ pairs26 N ↔
    p.1 < 2 * (N + 1) + 1 ∧ p.2 < 2 * (N + 1) + 1 ∧
      (N : ℤ) = ((p.1 : ℤ) - (N + 1)) * ((p.1 : ℤ) - (N + 1) + 1) +
        3 * (((p.2 : ℤ) - (N + 1)) * ((p.2 : ℤ) - (N + 1) + 1)) := by
  simp only [pairs26, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [← obDist_cast, ← obDist_cast]
    exact_mod_cast h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [← obDist_cast, ← obDist_cast] at h3
    exact_mod_cast h3

/-- The weight of a pair. -/
def w26 (N : ℕ) (p : ℕ × ℕ) : ℤ :=
  (-1) ^ (p.1 + p.2) * (((p.1 : ℤ) - (N + 1)) * ((p.2 : ℤ) - (N + 1)))

theorem coeff_eta26_pairs (N : ℕ) :
    coeff (N + 1) eta26Series = ∑ p ∈ pairs26 N, w26 N p := by
  rw [coeff_eta26Series N N le_rfl, pairs26, sum_filter, sum_product]
  rfl

/-! ### The two bijections -/

/-- `ωβ ↦ β`: from `(m, m')` with `m + m'` odd to `(a, b)`, `4a = 3y − x`, `4b = −(x + y)`. -/
def toAB1 (N : ℕ) (p : ℕ × ℕ) : ℤ × ℤ :=
  let m := (p.1 : ℤ) - (N + 1)
  let m' := (p.2 : ℤ) - (N + 1)
  ((6 * m' - 2 * m + 2) / 4, (-2 * m - 2 * m' - 2) / 4)

/-- `β ↦ ωβ`: `x = −a − 3b`, `y = a − b`. -/
def ofAB1 (N : ℕ) (v : ℤ × ℤ) : ℕ × ℕ :=
  (((-v.1 - 3 * v.2 - 1) / 2 + (N + 1)).toNat, ((v.1 - v.2 - 1) / 2 + (N + 1)).toNat)

/-- `ω²β ↦ β`: from `(m, m')` with `m + m'` even, `4a = −(x + 3y)`, `4b = x − y`. -/
def toAB2 (N : ℕ) (p : ℕ × ℕ) : ℤ × ℤ :=
  let m := (p.1 : ℤ) - (N + 1)
  let m' := (p.2 : ℤ) - (N + 1)
  ((-2 * m - 6 * m' - 4) / 4, (2 * m - 2 * m') / 4)

/-- `β ↦ ω²β`: `x = 3b − a`, `y = −a − b`. -/
def ofAB2 (N : ℕ) (v : ℤ × ℤ) : ℕ × ℕ :=
  (((3 * v.2 - v.1 - 1) / 2 + (N + 1)).toNat, ((-v.1 - v.2 - 1) / 2 + (N + 1)).toNat)

/-- The bound `|m| ≤ N + 1` from `m(m + 1) ≤ N`. -/
theorem bound_of_le {N : ℕ} {m : ℤ} (h : m * (m + 1) ≤ N) : -(N + 1 : ℤ) ≤ m ∧ m ≤ N := by
  constructor <;> nlinarith

theorem sum_odd_part (N : ℕ) (hN : N % 2 = 0) :
    ∑ p ∈ (pairs26 N).filter (fun p ↦ (p.1 + p.2) % 2 = 1), w26 N p =
      ∑ v ∈ normBox3 (N + 1), -(((-v.1 - 3 * v.2 - 1) / 2) * ((v.1 - v.2 - 1) / 2)) := by
  refine sum_nbij' (toAB1 N) (ofAB1 N) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hodd⟩ := mem_filter.mp hp
    obtain ⟨-, -, hc⟩ := mem_pairs26.mp hp
    rw [mem_normBox3]
    simp only [toAB1]
    set m := (p.1 : ℤ) - (N + 1)
    set m' := (p.2 : ℤ) - (N + 1)
    have hpar : (m + m') % 2 = 1 := by simp only [m, m']; omega
    have ha : 4 * ((6 * m' - 2 * m + 2) / 4) = 6 * m' - 2 * m + 2 := by omega
    have hb : 4 * ((-2 * m - 2 * m' - 2) / 4) = -2 * m - 2 * m' - 2 := by omega
    have key : 16 * (((6 * m' - 2 * m + 2) / 4) ^ 2 + 3 * ((-2 * m - 2 * m' - 2) / 4) ^ 2) =
        16 * ((N : ℤ) + 1) := by
      have e : 16 * (((6 * m' - 2 * m + 2) / 4) ^ 2 + 3 * ((-2 * m - 2 * m' - 2) / 4) ^ 2) =
          (4 * ((6 * m' - 2 * m + 2) / 4)) ^ 2 + 3 * (4 * ((-2 * m - 2 * m' - 2) / 4)) ^ 2 := by
        ring
      rw [e, ha, hb, hc]
      ring
    push_cast
    linarith
  · intro v hv
    rw [mem_normBox3] at hv
    have hpar : (v.1 + v.2) % 2 = 1 := by
      rw [← parity_sq, hv]
      push_cast
      omega
    rw [mem_filter, mem_pairs26]
    simp only [ofAB1]
    set m := (-v.1 - 3 * v.2 - 1) / 2
    set m' := (v.1 - v.2 - 1) / 2
    have h2m : 2 * m = -v.1 - 3 * v.2 - 1 := by simp only [m]; omega
    have h2m' : 2 * m' = v.1 - v.2 - 1 := by simp only [m']; omega
    have hc : (N : ℤ) = m * (m + 1) + 3 * (m' * (m' + 1)) := by
      have : 4 * (v.1 ^ 2 + 3 * v.2 ^ 2) = 4 * (m * (m + 1) + 3 * (m' * (m' + 1)) + 1) := by
        linear_combination (-(2 * m + (-v.1 - 3 * v.2 - 1) + 2)) * h2m -
          3 * (2 * m' + (v.1 - v.2 - 1) + 2) * h2m'
      push_cast at hv
      linarith
    have hb1 := bound_of_le (m := m) (N := N) (by nlinarith [mul_succ_nonneg m'])
    have hb2 := bound_of_le (m := m') (N := N) (by nlinarith [mul_succ_nonneg m])
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    have e1 : ((((m + (N + 1)).toNat : ℕ) : ℤ) - (N + 1)) = m := by omega
    have e2 : ((((m' + (N + 1)).toNat : ℕ) : ℤ) - (N + 1)) = m' := by omega
    rw [e1, e2]
    exact hc
  · intro p hp
    obtain ⟨hp, hodd⟩ := mem_filter.mp hp
    obtain ⟨h1, h2, -⟩ := mem_pairs26.mp hp
    simp only [toAB1, ofAB1]
    ext <;> simp only <;> omega
  · intro v hv
    rw [mem_normBox3] at hv
    have hpar : (v.1 + v.2) % 2 = 1 := by
      rw [← parity_sq, hv]
      push_cast
      omega
    set m := (-v.1 - 3 * v.2 - 1) / 2 with hm
    set m' := (v.1 - v.2 - 1) / 2 with hm'
    have h2m : 2 * m = -v.1 - 3 * v.2 - 1 := by simp only [m]; omega
    have h2m' : 2 * m' = v.1 - v.2 - 1 := by simp only [m']; omega
    have hc : (N : ℤ) = m * (m + 1) + 3 * (m' * (m' + 1)) := by
      have : 4 * (v.1 ^ 2 + 3 * v.2 ^ 2) = 4 * (m * (m + 1) + 3 * (m' * (m' + 1)) + 1) := by
        linear_combination (-(2 * m + (-v.1 - 3 * v.2 - 1) + 2)) * h2m -
          3 * (2 * m' + (v.1 - v.2 - 1) + 2) * h2m'
      push_cast at hv
      linarith
    have hb1 := bound_of_le (m := m) (N := N) (by nlinarith [mul_succ_nonneg m'])
    have hb2 := bound_of_le (m := m') (N := N) (by nlinarith [mul_succ_nonneg m])
    simp only [toAB1, ofAB1]
    ext <;> simp only <;> omega
  · intro p hp
    obtain ⟨hp, hodd⟩ := mem_filter.mp hp
    simp only [w26, toAB1]
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
    have e1 : (-((6 * ((p.2 : ℤ) - (N + 1)) - 2 * ((p.1 : ℤ) - (N + 1)) + 2) / 4) -
        3 * ((-2 * ((p.1 : ℤ) - (N + 1)) - 2 * ((p.2 : ℤ) - (N + 1)) - 2) / 4) - 1) / 2 =
        (p.1 : ℤ) - (N + 1) := by omega
    have e2 : ((6 * ((p.2 : ℤ) - (N + 1)) - 2 * ((p.1 : ℤ) - (N + 1)) + 2) / 4 -
        (-2 * ((p.1 : ℤ) - (N + 1)) - 2 * ((p.2 : ℤ) - (N + 1)) - 2) / 4 - 1) / 2 =
        (p.2 : ℤ) - (N + 1) := by omega
    rw [e1, e2]
    ring

theorem sum_even_part (N : ℕ) (hN : N % 2 = 0) :
    ∑ p ∈ (pairs26 N).filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 1), w26 N p =
      ∑ v ∈ normBox3 (N + 1), ((3 * v.2 - v.1 - 1) / 2) * ((-v.1 - v.2 - 1) / 2) := by
  refine sum_nbij' (toAB2 N) (ofAB2 N) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, heven⟩ := mem_filter.mp hp
    obtain ⟨-, -, hc⟩ := mem_pairs26.mp hp
    rw [mem_normBox3]
    simp only [toAB2]
    set m := (p.1 : ℤ) - (N + 1)
    set m' := (p.2 : ℤ) - (N + 1)
    have hpar : (m + m') % 2 = 0 := by simp only [m, m']; omega
    have ha : 4 * ((-2 * m - 6 * m' - 4) / 4) = -2 * m - 6 * m' - 4 := by omega
    have hb : 4 * ((2 * m - 2 * m') / 4) = 2 * m - 2 * m' := by omega
    have key : 16 * (((-2 * m - 6 * m' - 4) / 4) ^ 2 + 3 * ((2 * m - 2 * m') / 4) ^ 2) =
        16 * ((N : ℤ) + 1) := by
      have e : 16 * (((-2 * m - 6 * m' - 4) / 4) ^ 2 + 3 * ((2 * m - 2 * m') / 4) ^ 2) =
          (4 * ((-2 * m - 6 * m' - 4) / 4)) ^ 2 + 3 * (4 * ((2 * m - 2 * m') / 4)) ^ 2 := by
        ring
      rw [e, ha, hb, hc]
      ring
    push_cast
    linarith
  · intro v hv
    rw [mem_normBox3] at hv
    have hpar : (v.1 + v.2) % 2 = 1 := by
      rw [← parity_sq, hv]
      push_cast
      omega
    rw [mem_filter, mem_pairs26]
    simp only [ofAB2]
    set m := (3 * v.2 - v.1 - 1) / 2
    set m' := (-v.1 - v.2 - 1) / 2
    have h2m : 2 * m = 3 * v.2 - v.1 - 1 := by simp only [m]; omega
    have h2m' : 2 * m' = -v.1 - v.2 - 1 := by simp only [m']; omega
    have hc : (N : ℤ) = m * (m + 1) + 3 * (m' * (m' + 1)) := by
      have : 4 * (v.1 ^ 2 + 3 * v.2 ^ 2) = 4 * (m * (m + 1) + 3 * (m' * (m' + 1)) + 1) := by
        linear_combination (-(2 * m + (3 * v.2 - v.1 - 1) + 2)) * h2m -
          3 * (2 * m' + (-v.1 - v.2 - 1) + 2) * h2m'
      push_cast at hv
      linarith
    have hb1 := bound_of_le (m := m) (N := N) (by nlinarith [mul_succ_nonneg m'])
    have hb2 := bound_of_le (m := m') (N := N) (by nlinarith [mul_succ_nonneg m])
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    have e1 : ((((m + (N + 1)).toNat : ℕ) : ℤ) - (N + 1)) = m := by omega
    have e2 : ((((m' + (N + 1)).toNat : ℕ) : ℤ) - (N + 1)) = m' := by omega
    rw [e1, e2]
    exact hc
  · intro p hp
    obtain ⟨hp, heven⟩ := mem_filter.mp hp
    obtain ⟨h1, h2, -⟩ := mem_pairs26.mp hp
    simp only [toAB2, ofAB2]
    ext <;> simp only <;> omega
  · intro v hv
    rw [mem_normBox3] at hv
    have hpar : (v.1 + v.2) % 2 = 1 := by
      rw [← parity_sq, hv]
      push_cast
      omega
    set m := (3 * v.2 - v.1 - 1) / 2 with hm
    set m' := (-v.1 - v.2 - 1) / 2 with hm'
    have h2m : 2 * m = 3 * v.2 - v.1 - 1 := by simp only [m]; omega
    have h2m' : 2 * m' = -v.1 - v.2 - 1 := by simp only [m']; omega
    have hc : (N : ℤ) = m * (m + 1) + 3 * (m' * (m' + 1)) := by
      have : 4 * (v.1 ^ 2 + 3 * v.2 ^ 2) = 4 * (m * (m + 1) + 3 * (m' * (m' + 1)) + 1) := by
        linear_combination (-(2 * m + (3 * v.2 - v.1 - 1) + 2)) * h2m -
          3 * (2 * m' + (-v.1 - v.2 - 1) + 2) * h2m'
      push_cast at hv
      linarith
    have hb1 := bound_of_le (m := m) (N := N) (by nlinarith [mul_succ_nonneg m'])
    have hb2 := bound_of_le (m := m') (N := N) (by nlinarith [mul_succ_nonneg m])
    simp only [toAB2, ofAB2]
    ext <;> simp only <;> omega
  · intro p hp
    obtain ⟨hp, heven⟩ := mem_filter.mp hp
    simp only [w26, toAB2]
    rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
    have e1 : (3 * ((2 * ((p.1 : ℤ) - (N + 1)) - 2 * ((p.2 : ℤ) - (N + 1))) / 4) -
        (-2 * ((p.1 : ℤ) - (N + 1)) - 6 * ((p.2 : ℤ) - (N + 1)) - 4) / 4 - 1) / 2 =
        (p.1 : ℤ) - (N + 1) := by omega
    have e2 : (-((-2 * ((p.1 : ℤ) - (N + 1)) - 6 * ((p.2 : ℤ) - (N + 1)) - 4) / 4) -
        (2 * ((p.1 : ℤ) - (N + 1)) - 2 * ((p.2 : ℤ) - (N + 1))) / 4 - 1) / 2 =
        (p.2 : ℤ) - (N + 1) := by omega
    rw [e1, e2]
    ring

/-- The two weights of `β` add up to `h(a, b)`: `2(−m₁m₁' + m₂m₂') = a(a + 1) − 3b(b + 1)`. -/
theorem weight_sum (a b : ℤ) (h : (a + b) % 2 = 1) :
    2 * (-(((-a - 3 * b - 1) / 2) * ((a - b - 1) / 2)) +
        ((3 * b - a - 1) / 2) * ((-a - b - 1) / 2)) = a * (a + 1) - 3 * (b * (b + 1)) := by
  have h1 : 2 * ((-a - 3 * b - 1) / 2) = -a - 3 * b - 1 := by omega
  have h2 : 2 * ((a - b - 1) / 2) = a - b - 1 := by omega
  have h3 : 2 * ((3 * b - a - 1) / 2) = 3 * b - a - 1 := by omega
  have h4 : 2 * ((-a - b - 1) / 2) = -a - b - 1 := by omega
  have : 4 * (2 * (-(((-a - 3 * b - 1) / 2) * ((a - b - 1) / 2)) +
      ((3 * b - a - 1) / 2) * ((-a - b - 1) / 2))) =
      4 * (a * (a + 1) - 3 * (b * (b + 1))) := by
    have e : 4 * (2 * (-(((-a - 3 * b - 1) / 2) * ((a - b - 1) / 2)) +
        ((3 * b - a - 1) / 2) * ((-a - b - 1) / 2))) =
        2 * (-((2 * ((-a - 3 * b - 1) / 2)) * (2 * ((a - b - 1) / 2))) +
          (2 * ((3 * b - a - 1) / 2)) * (2 * ((-a - b - 1) / 2))) := by ring
    rw [e, h1, h2, h3, h4]
    ring
  linarith

/-- **`2·c_n = Σ_{a² + 3b² = n} (a(a + 1) − 3b(b + 1))`** for odd `n = N + 1`. -/
theorem two_mul_coeff_eta26 (N : ℕ) (hN : N % 2 = 0) :
    2 * coeff (N + 1) eta26Series =
      ∑ v ∈ normBox3 (N + 1), (v.1 * (v.1 + 1) - 3 * (v.2 * (v.2 + 1))) := by
  rw [coeff_eta26_pairs, ← sum_filter_add_sum_filter_not (pairs26 N)
    (fun p ↦ (p.1 + p.2) % 2 = 1), sum_odd_part N hN, sum_even_part N hN, ← sum_add_distrib,
    mul_sum]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [mem_normBox3] at hv
  have hpar : (v.1 + v.2) % 2 = 1 := by
    rw [← parity_sq, hv]
    push_cast
    omega
  exact weight_sum v.1 v.2 hpar

/-- The linear terms cancel under `β ↦ −β`. -/
theorem sum_linear_eq_zero (n : ℕ) : ∑ v ∈ normBox3 n, (v.1 - 3 * v.2) = 0 := by
  have h : ∑ v ∈ normBox3 n, (v.1 - 3 * v.2) = ∑ v ∈ normBox3 n, -(v.1 - 3 * v.2) := by
    refine sum_nbij' (fun v ↦ -v) (fun v ↦ -v) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_normBox3] at hv ⊢
      simpa using hv
    · intro v hv
      rw [mem_normBox3] at hv ⊢
      simpa using hv
    · intro v _
      simp
    · intro v _
      simp
    · intro v _
      simp only [Prod.fst_neg, Prod.snd_neg]
      ring
  rw [sum_neg_distrib] at h
  linarith

/-- **`η(2z)³η(6z)³` on the lattice `ℤ[√−3]`**: `2·c_n = Σ_{a² + 3b² = n} (a² − 3b²)` for odd
`n`. -/
theorem two_mul_coeff_eta26_sq (N : ℕ) (hN : N % 2 = 0) :
    2 * coeff (N + 1) eta26Series = ∑ v ∈ normBox3 (N + 1), (v.1 ^ 2 - 3 * v.2 ^ 2) := by
  rw [two_mul_coeff_eta26 N hN]
  have h := sum_linear_eq_zero (N + 1)
  have e : ∑ v ∈ normBox3 (N + 1), (v.1 * (v.1 + 1) - 3 * (v.2 * (v.2 + 1))) =
      ∑ v ∈ normBox3 (N + 1), (v.1 ^ 2 - 3 * v.2 ^ 2) + ∑ v ∈ normBox3 (N + 1), (v.1 - 3 * v.2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    ring
  rw [e, h, add_zero]

end TauTrack.PsiRankinSelberg
