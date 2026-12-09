module

public import TauTrack.LatticeCounts.HexagonalCount

/-!
# The Lambert series of `χ₋₃` and the count of the hexagonal lattice

With `L = Σ_{N ≥ 1} (Σ_{d ∣ N} χ₋₃(d)) x^N = Σ_{n ≥ 1} χ₋₃(n) xⁿ/(1 − xⁿ)` (`lamHex`):

* `pent_mul_lamHex`: **`P·L = −Σ_k (−1)^k k x^{k(3k−1)/2}`**. This is the logarithmic derivative in
  `z`, at `z = 1`, of Euler's product with a marker,
  `∏ (1 − z x^{3n−2})(1 − z⁻¹ x^{3n−1})(1 − x^{3n}) = Σ (−1)^k z^k x^{k(3k−1)/2}`.
  It is taken on this library's finite triple product `Q_M` (`CMCurves/JacobiTripleFinite.lean`), a polynomial in
  `z`: the product rule gives the truncated Lambert series (`logDeriv_Q`, `lambert_finite`), the
  closed form of the coefficients gives the two series (`coeff_mul_E`), and `M → ∞` coefficient by
  coefficient.
* `thetaHex_eq`: **`Θ_hex = 1 + 6L`**, from `pent_mul_thetaHex` (`LatticeCounts/HexagonalCount.lean`).
* `coeff_thetaHex_eq_six_mul`: **the number of points of norm `N ≥ 1` of the hexagonal lattice is
  `6·Σ_{d ∣ N} χ₋₃(d)`**; `card_hex`: as a count of pairs `X² + 3Y² = 4N`.

No modular form, no Sturm bound and no arithmetic of `ℤ[ω]` is used: the count of the lattice is
compared with the divisor sum through the pentagonal numbers.

S56 direction 4 (the unpublished plan of S56), 27 Nov 2026.

Batch S54 (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeCounts.Lattice

open TauTrack.CMCurves.Lattice TauTrack.CMCurves

open Triple

/-! ### The logarithmic derivative of the finite triple product -/

/-- **The product rule on `Q_M`.** If `z·f_k′(z) = f_k(z)·(1 + λ_k)` for each factor
`f_k = (1 + y^{2k+1}z)(z + y^{2k+1})`, then `z·Q_M′(z) = Q_M(z)·Σ_{k < M} (1 + λ_k)`. -/
theorem logDeriv_Q {R : Type*} [CommRing R] (y z : R) (lam : ℕ → R) (M : ℕ)
    (h : ∀ k < M, z * (2 * y ^ (2 * k + 1) * z + 1 + (y ^ (2 * k + 1)) ^ 2) =
      (1 + y ^ (2 * k + 1) * z) * (z + y ^ (2 * k + 1)) * (1 + lam k)) :
    z * (Polynomial.derivative (Q y M)).eval z =
      (Q y M).eval z * ∑ k ∈ range M, (1 + lam k) := by
  induction M with
  | zero => simp [Q_zero]
  | succ M ih =>
    have ih' := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have hM := h M (Nat.lt_succ_self M)
    rw [Q_succ, factor_eq, sum_range_succ]
    generalize y ^ (2 * M + 1) = c at hM ⊢
    have hF : (Polynomial.derivative (Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C (1 + c ^ 2) * Polynomial.X + Polynomial.C c)).eval z =
        2 * c * z + 1 + c ^ 2 := by
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
      push_cast
      ring
    have hE : (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C (1 + c ^ 2) * Polynomial.X +
        Polynomial.C c).eval z = c * z ^ 2 + (1 + c ^ 2) * z + c := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_mul, hF, hE]
    linear_combination (c * z ^ 2 + (1 + c ^ 2) * z + c) * ih' + (Q y M).eval z * hM

/-! ### Geometric series -/

/-- `xⁿ/(1 − xⁿ) = Σ_{m ≥ 1} x^{mn}`. -/
noncomputable def geo (n : ℕ) : ℤ⟦X⟧ := mk fun i ↦ if n ∣ i ∧ i ≠ 0 then 1 else 0

theorem coeff_geo (n i : ℕ) : coeff i (geo n) = if n ∣ i ∧ i ≠ 0 then 1 else 0 := coeff_mk _ _

theorem one_sub_mul_geo {n : ℕ} (hn : 0 < n) : (1 - X ^ n) * geo n = (X : ℤ⟦X⟧) ^ n := by
  ext i
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow, coeff_geo]
  by_cases hle : n ≤ i
  · rw [if_pos hle, coeff_geo]
    have hd : n ∣ i - n ↔ n ∣ i := by
      constructor
      · intro h
        have := dvd_add h (dvd_refl n)
        rwa [Nat.sub_add_cancel hle] at this
      · intro h
        exact Nat.dvd_sub h (dvd_refl n)
    by_cases hdi : n ∣ i
    · have h0 : i ≠ 0 := by omega
      by_cases hin : i = n
      · have : ¬ (n ∣ i - n ∧ i - n ≠ 0) := by rintro ⟨-, h⟩; omega
        rw [if_pos ⟨hdi, h0⟩, if_neg this, if_pos hin, sub_zero]
      · have : n ∣ i - n ∧ i - n ≠ 0 := ⟨hd.mpr hdi, by omega⟩
        rw [if_pos ⟨hdi, h0⟩, if_pos this, if_neg hin, sub_self]
    · have hin : i ≠ n := by rintro rfl; exact hdi (dvd_refl _)
      have h1 : ¬ (n ∣ i ∧ i ≠ 0) := fun h ↦ hdi h.1
      have h2 : ¬ (n ∣ i - n ∧ i - n ≠ 0) := fun h ↦ hdi (hd.mp h.1)
      rw [if_neg h1, if_neg h2, if_neg hin, sub_zero]
  · rw [if_neg hle]
    have hdi : ¬ (n ∣ i ∧ i ≠ 0) := by
      rintro ⟨h, h0⟩
      exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
    have hin : i ≠ n := by omega
    rw [if_neg hdi, if_neg hin, sub_zero]

/-- The truncated Lambert series, in the variable `X = x^{1/2}`. -/
noncomputable def lamFin (M : ℕ) : ℤ⟦X⟧ :=
  ∑ k ∈ range (M + 1), (geo (6 * k + 2) - geo (6 * k + 4))

/-! ### The exponent -/

/-- `m(3m + 1)` for `m = j − M′`, as a natural number. -/
def pd (M j : ℕ) : ℕ := (((j : ℤ) - (M + 1)) * (3 * ((j : ℤ) - (M + 1)) + 1)).toNat

theorem pd_cast (M j : ℕ) :
    (pd M j : ℤ) = ((j : ℤ) - (M + 1)) * (3 * ((j : ℤ) - (M + 1)) + 1) := by
  unfold pd
  refine Int.toNat_of_nonneg ?_
  rcases le_or_gt 0 ((j : ℤ) - (M + 1)) with h | h <;> nlinarith

theorem three_sqDist_add (M j : ℕ) : 3 * sqDist M j + j = (M + 1) + pd M j := by
  have h := pd_cast M j
  unfold sqDist
  zify
  rw [h, sq_abs]
  ring

/-- **The finite Lambert identity**: `Σ_j (j − M′)·t_j = Λ_M·Σ_j t_j` for the terms
`t_j = (−1)^j X^{m(3m+1)} U_j` of the finite triple product at `y = X³`, `z = −X`. -/
theorem lambert_finite (M : ℕ) :
    ∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j)) =
      lamFin M * ∑ j ∈ range (2 * (M + 1) + 1),
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j)) := by
  have hy : ((X : ℤ⟦X⟧) ^ 3) ≠ 0 := pow_ne_zero 3 X_ne_zero
  have h0 := eval_eq_sum_coeff (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have h1 := mul_eval_derivative (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have h2 := logDeriv_Q ((X : ℤ⟦X⟧) ^ 3) (-X) (fun k ↦ geo (6 * k + 2) - geo (6 * k + 4)) (M + 1)
    (fun k _ ↦ by
      have g2 := one_sub_mul_geo (n := 6 * k + 2) (by omega)
      have g4 := one_sub_mul_geo (n := 6 * k + 4) (by omega)
      linear_combination (X * (1 - X ^ (6 * k + 4))) * g2 - (X * (1 - X ^ (6 * k + 2))) * g4)
  have hlam : ∑ k ∈ range (M + 1), (1 + (geo (6 * k + 2) - geo (6 * k + 4))) =
      ((M + 1 : ℕ) : ℤ⟦X⟧) + lamFin M := by
    rw [sum_add_distrib, lamFin]; simp
  rw [hlam] at h2
  have hterm : ∀ j ∈ range (2 * (M + 1) + 1),
      (X : ℤ⟦X⟧) ^ (M + 1) * ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j)) =
        E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
          ((Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).coeff j * (-X) ^ j) := by
    intro j hj
    have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hc := coeff_mul_E ((X : ℤ⟦X⟧) ^ 3) hy M j hj'
    have e : (X : ℤ⟦X⟧) ^ (3 * sqDist M j) * X ^ j = X ^ (M + 1) * X ^ pd M j := by
      rw [← pow_add, ← pow_add, three_sqDist_add]
    have hneg : (-X : ℤ⟦X⟧) ^ j = (-1) ^ j * X ^ j := by rw [neg_pow]
    have hpow : ((X : ℤ⟦X⟧) ^ 3) ^ sqDist M j = X ^ (3 * sqDist M j) := by rw [← pow_mul]
    rw [hneg]
    rw [hpow] at hc
    linear_combination (-((-1) ^ j * X ^ j)) * hc - ((-1) ^ j * U ((X : ℤ⟦X⟧) ^ 3) M j) * e
  apply mul_left_cancel₀ (pow_ne_zero (M + 1) (X_ne_zero (R := ℤ)))
  calc (X : ℤ⟦X⟧) ^ (M + 1) * ∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
          ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))
      = ∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
          (E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
            ((Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).coeff j * (-X) ^ j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [← hterm j hj]; ring
    _ = E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
          (-X * (Polynomial.derivative (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1))).eval (-X) -
            ((M + 1 : ℕ) : ℤ⟦X⟧) * (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).eval (-X)) := by
        rw [h1, h0, mul_sum, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
    _ = lamFin M * ∑ j ∈ range (2 * (M + 1) + 1), E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
          ((Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).coeff j * (-X) ^ j) := by
        rw [h2, ← mul_sum, ← h0]; ring
    _ = (X : ℤ⟦X⟧) ^ (M + 1) * (lamFin M * ∑ j ∈ range (2 * (M + 1) + 1),
          ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))) := by
        have hsum : ∑ j ∈ range (2 * (M + 1) + 1), E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
            ((Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).coeff j * (-X) ^ j) =
            (X : ℤ⟦X⟧) ^ (M + 1) * ∑ j ∈ range (2 * (M + 1) + 1),
              ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j)) := by
          rw [mul_sum]
          exact sum_congr rfl fun j hj ↦ (hterm j hj).symm
        rw [hsum]; ring

/-! ### Coefficients below `M` -/

theorem coeff_term (M j d : ℕ) (hj : j ≤ 2 * (M + 1)) (hd : d ≤ M) :
    coeff d ((X : ℤ⟦X⟧) ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j) = if pd M j = d then 1 else 0 := by
  obtain ⟨c, hc⟩ := dvd_U_sub_one ((X : ℤ⟦X⟧) ^ 3) M j
  have hsplit : (X : ℤ⟦X⟧) ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j =
      X ^ pd M j + X ^ (pd M j + 6 * (min j (2 * (M + 1) - j) + 1)) * c := by
    rw [pow_add]
    linear_combination (X : ℤ⟦X⟧) ^ pd M j * hc
  have hbig : ¬ pd M j + 6 * (min j (2 * (M + 1) - j) + 1) ≤ d := by
    intro hle
    have hp := pd_cast M j
    rcases Nat.le_total j (M + 1) with h | h
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, M + 1 = j + t := ⟨M + 1 - j, by omega⟩
      have hm : min j (2 * (M + 1) - j) = j := by omega
      rw [hm] at hle
      have h2 : (M : ℤ) + 1 = j + t := by exact_mod_cast ht
      have hp' : (pd M j : ℤ) = (t : ℤ) * (3 * t - 1) := by
        rw [hp, show (j : ℤ) - (M + 1) = -t by linarith]; ring
      have h1 : (pd M j : ℤ) + 6 * ((j : ℤ) + 1) ≤ M := by exact_mod_cast hle.trans hd
      nlinarith [sq_nonneg ((t : ℤ) - 1), Int.natCast_nonneg t, Int.natCast_nonneg j]
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, j = M + 1 + t := ⟨j - (M + 1), by omega⟩
      have hm : min j (2 * (M + 1) - j) = 2 * (M + 1) - j := by omega
      rw [hm] at hle
      have h2 : (j : ℤ) = M + 1 + t := by exact_mod_cast ht
      have hp' : (pd M j : ℤ) = (t : ℤ) * (3 * t + 1) := by
        rw [hp, show (j : ℤ) - (M + 1) = t by linarith]
      have h1 : (pd M j : ℤ) + 6 * ((M : ℤ) + 1 - t + 1) ≤ M := by
        have : pd M j + 6 * (M + 1 - t + 1) ≤ M := by
          have : 2 * (M + 1) - j = M + 1 - t := by omega
          rw [this] at hle; exact hle.trans hd
        have ht' : t ≤ M + 1 := by omega
        zify [ht'] at this
        linarith
      nlinarith [sq_nonneg ((t : ℤ) - 1), Int.natCast_nonneg t, Int.natCast_nonneg M]
  rw [hsplit, map_add, coeff_X_pow, coeff_X_pow_mul', if_neg hbig, add_zero]
  by_cases h : pd M j = d
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' ↦ h h'.symm), if_neg h]

/-- The finite sums over `j` are fibre sums over `k = M′ − j`, up to the sign `(−1)^{M′}`. -/
theorem pd_fibre (M d : ℕ) (hd : d ≤ M) (w : ℤ → ℤ) :
    (∑ j ∈ range (2 * (M + 1) + 1),
      if pd M j = d then w ((j : ℤ) - (M + 1)) * (-1) ^ j else 0) =
      (-1) ^ (M + 1) * ∑ᶠ k ∈ {k : ℤ | 2 * pen k = d}, sg k * w (-k) := by
  have hfin : {k : ℤ | 2 * pen k = d}.Finite := by
    refine (finFib_pen (d / 2 : ℕ)).subset fun a ha ↦ ?_
    simp only [Set.mem_ofPred_eq] at ha ⊢
    omega
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← sum_filter, mul_sum]
  refine sum_nbij' (fun j ↦ (M + 1 : ℤ) - j) (fun k ↦ ((M + 1 : ℤ) - k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [two_mul_pen, ← hj.2, pd_cast]
    ring
  · intro k hk
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    simp only [mem_filter, mem_range]
    rw [two_mul_pen] at hk
    have hb1 : k ≤ M + 1 := by nlinarith
    have hb2 : -(M + 1 : ℤ) ≤ k := by nlinarith
    have hj : (((M + 1 : ℤ) - k).toNat : ℤ) = M + 1 - k := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_⟩
    have : (pd M ((M + 1 : ℤ) - k).toNat : ℤ) = d := by
      rw [pd_cast, hj, ← hk]; ring
    exact_mod_cast this
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp
  · intro k hk
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    rw [two_mul_pen] at hk
    have hb1 : k ≤ M + 1 := by nlinarith
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  · intro j hj
    have hs : sg ((M + 1 : ℤ) - j) = (-1) ^ (M + 1) * (-1) ^ j := by
      rw [sg_sub, show ((M : ℤ) + 1) = ((M + 1 : ℕ) : ℤ) by push_cast; ring, sg_natCast,
        sg_natCast]
    have hw : w (-((M + 1 : ℤ) - j)) = w ((j : ℤ) - (M + 1)) := by congr 1; ring
    rw [hs, hw]
    have h1 : ((-1 : ℤ) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← mul_pow]; simp
    linear_combination (-(w ((j : ℤ) - (M + 1)) * (-1) ^ j)) * h1

/-- `χ₋₃` on the natural numbers. -/
def chi3 (d : ℕ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

/-- The Lambert series `L = Σ_{N ≥ 1} (Σ_{d ∣ N} χ₋₃(d)) x^N`. -/
noncomputable def lamHex : ℤ⟦X⟧ := mk fun N ↦ ∑ d ∈ N.divisors, chi3 d

theorem sum_divisors_mod_three {N M r : ℕ} (hr : r = 1 ∨ r = 2) (hN : N ≠ 0) (hNM : N ≤ M) :
    (∑ k ∈ range (M + 1), if (3 * k + r) ∣ N then (1 : ℤ) else 0) =
      ∑ d ∈ N.divisors, if d % 3 = r then (1 : ℤ) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun k ↦ 3 * k + r) (fun d ↦ (d - r) / 3) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hk.2, hN⟩, by omega⟩
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    simp only [mem_filter, mem_range]
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd.1.1
    have : 3 * ((d - r) / 3) + r = d := by omega
    exact ⟨by omega, by rw [this]; exact hd.1.1⟩
  · intro k _
    show (3 * k + r - r) / 3 = k
    omega
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    show 3 * ((d - r) / 3) + r = d
    omega

/-- Below `M`, the truncated Lambert series is `L(X²)`. -/
theorem coeff_lamFin (M i : ℕ) (hi : i ≤ M) :
    coeff i (lamFin M) = coeff i (expand 2 two_ne_zero lamHex) := by
  rw [lamFin, map_sum, coeff_expand]
  simp only [map_sub, coeff_geo]
  by_cases h2 : 2 ∣ i
  · obtain ⟨N, rfl⟩ := h2
    rw [if_pos (Dvd.intro N rfl), Nat.mul_div_cancel_left N two_pos, lamHex, coeff_mk]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hd1 : ∀ k : ℕ, (6 * k + 2 ∣ 2 * N ∧ 2 * N ≠ 0) ↔ (3 * k + 1) ∣ N := fun k ↦ by
        rw [show 6 * k + 2 = 2 * (3 * k + 1) by ring, Nat.mul_dvd_mul_iff_left two_pos]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
      have hd2 : ∀ k : ℕ, (6 * k + 4 ∣ 2 * N ∧ 2 * N ≠ 0) ↔ (3 * k + 2) ∣ N := fun k ↦ by
        rw [show 6 * k + 4 = 2 * (3 * k + 2) by ring, Nat.mul_dvd_mul_iff_left two_pos]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
      simp only [hd1, hd2]
      rw [sum_sub_distrib, sum_divisors_mod_three (Or.inl rfl) hN.ne' (by omega),
        sum_divisors_mod_three (Or.inr rfl) hN.ne' (by omega), ← sum_sub_distrib]
      refine sum_congr rfl fun d _ ↦ ?_
      unfold chi3
      split_ifs <;> first | rfl | omega
  · rw [if_neg h2]
    refine sum_eq_zero fun k _ ↦ ?_
    have h1 : ¬ (6 * k + 2 ∣ i ∧ i ≠ 0) := fun h ↦ h2 (Dvd.dvd.trans ⟨3 * k + 1, by ring⟩ h.1)
    have h3 : ¬ (6 * k + 4 ∣ i ∧ i ≠ 0) := fun h ↦ h2 (Dvd.dvd.trans ⟨3 * k + 2, by ring⟩ h.1)
    rw [if_neg h1, if_neg h3, sub_zero]

/-- **`P·L = −Σ_k (−1)^k k x^{k(3k−1)/2}`.** -/
theorem pent_mul_lamHex : pentagonalSeries ℤ * lamHex = -pentD := by
  have hc : ∀ v : ℤ, ((v : ℤ) : ℤ⟦X⟧) = C v := fun v ↦ (eq_intCast (C : ℤ →+* ℤ⟦X⟧) _).symm
  have hm : ∀ j : ℕ, ((-1 : ℤ⟦X⟧) ^ j) = C ((-1 : ℤ) ^ j) := fun j ↦ by simp
  -- coefficients of the two sums of `lambert_finite`, below `M`
  have hS : ∀ M d : ℕ, d ≤ M →
      coeff d (∑ j ∈ range (2 * (M + 1) + 1),
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))) =
      (-1) ^ (M + 1) * coeff d (expand 2 two_ne_zero (pentagonalSeries ℤ)) := by
    intro M d hd
    rw [map_sum, pentagonalSeries_eq_ser, expand_ser 2 two_ne_zero _ _ pen_nonneg, coeff_ser]
    simp only [Nat.cast_ofNat]
    have := pd_fibre M d hd (fun _ ↦ 1)
    simp only [mul_one, one_mul] at this
    rw [← this]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hm, coeff_C_mul, coeff_term M j d (Nat.lt_succ_iff.mp (mem_range.mp hj)) hd]
    split_ifs <;> simp
  have hW : ∀ M d : ℕ, d ≤ M →
      coeff d (∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))) =
      -((-1) ^ (M + 1) * coeff d (expand 2 two_ne_zero pentD)) := by
    intro M d hd
    rw [map_sum, pentD, expand_ser 2 two_ne_zero _ _ pen_nonneg, coeff_ser]
    simp only [Nat.cast_ofNat]
    have := pd_fibre M d hd (fun m ↦ m)
    have hneg : ∑ᶠ k ∈ {k : ℤ | 2 * pen k = d}, sg k * -k =
        -∑ᶠ k ∈ {k : ℤ | 2 * pen k = d}, sg k * k := by
      rw [← neg_one_mul, mul_finsum_mem]
      exact finsum_mem_congr rfl fun k _ ↦ by ring
    rw [hneg] at this
    rw [← mul_neg, ← this]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hc, hm, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_term M j d (Nat.lt_succ_iff.mp (mem_range.mp hj)) hd]
    split_ifs <;> simp
  -- the identity in the variable `X`, coefficient by coefficient
  have key : expand 2 two_ne_zero (lamHex * pentagonalSeries ℤ) = -expand 2 two_ne_zero pentD := by
    ext d
    have h := congrArg (coeff d) (lambert_finite d)
    rw [hW d d le_rfl, coeff_mul] at h
    have h' : ∑ p ∈ antidiagonal d, coeff p.1 (lamFin d) *
        coeff p.2 (∑ j ∈ range (2 * (d + 1) + 1),
          ((-1) ^ j * (X ^ pd d j * U ((X : ℤ⟦X⟧) ^ 3) d j))) =
        (-1) ^ (d + 1) * coeff d (expand 2 two_ne_zero lamHex *
          expand 2 two_ne_zero (pentagonalSeries ℤ)) := by
      rw [coeff_mul, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      have hp' := mem_antidiagonal.mp hp
      rw [coeff_lamFin d p.1 (by omega), hS d p.2 (by omega)]
      ring
    rw [h'] at h
    rw [map_mul, map_neg]
    have h1 : ((-1 : ℤ) ^ (d + 1)) * (-1) ^ (d + 1) = 1 := by rw [← mul_pow]; simp
    have := congrArg (fun t ↦ (-1 : ℤ) ^ (d + 1) * t) h
    beta_reduce at this
    linear_combination -this - (coeff d (expand 2 two_ne_zero pentD) +
      coeff d (expand 2 two_ne_zero lamHex * expand 2 two_ne_zero (pentagonalSeries ℤ))) * h1
  ext n
  have := congrArg (coeff (2 * n)) key
  rw [map_neg, coeff_expand_mul, coeff_expand_mul] at this
  rw [mul_comm, this, map_neg]

/-- **`Θ_hex = 1 + 6L`.** -/
theorem thetaHex_eq : thetaHex = 1 + C 6 * lamHex := by
  have h := pent_mul_thetaHex
  have h2 := pent_mul_lamHex
  have : pentagonalSeries ℤ * (thetaHex - (1 + C 6 * lamHex)) = 0 := by
    linear_combination h - C 6 * h2
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 pentagonalSeries_ne_zero
  · exact sub_eq_zero.mp h3

/-- **The hexagonal lattice has `6·Σ_{d ∣ N} χ₋₃(d)` points of norm `N ≥ 1`.** -/
theorem coeff_thetaHex_eq_six_mul {N : ℕ} (hN : N ≠ 0) :
    coeff N thetaHex = 6 * ∑ d ∈ N.divisors, chi3 d := by
  rw [thetaHex_eq, map_add, coeff_C_mul, lamHex, coeff_mk, coeff_one, if_neg hN, zero_add]

/-- The same as a count: the number of pairs `(X, Y)` with `X² + 3Y² = 4N`. -/
theorem card_hex {N : ℕ} (hN : N ≠ 0) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * N}, (1 : ℤ) =
      6 * ∑ d ∈ N.divisors, chi3 d := by
  rw [← coeff_thetaHex, coeff_thetaHex_eq_six_mul hN]

end TauTrack.LatticeCounts.Lattice
