module

public import TauTrack.LatticeLadder.EulerSigma

/-!
# The square of the Lambert series of `χ₋₃`, and `a² = 1 + 12·θ log(P(x³)/P(x))`

`L = Σ χ₋₃(n) xⁿ/(1 − xⁿ)` (`lamHex`), `a = Θ_hex = 1 + 6L` (`thetaHex_eq`).

* `logDeriv2_Q`: the second logarithmic derivative in `z` of the finite triple product `Q_M`:
  `(z·d/dz)² Q = Q·((Σ(1 + λ_k))² + Σ μ_k)`.
* `lambert2_finite`: `Σ_j (j − M′)²·t_j = (Λ_M² − Γ_M)·Σ_j t_j` on the terms of `Q_M` at
  `y = X³`, `z = −X`, where `Γ_M = Σ_k [x^{6k+2}/(1 − x^{6k+2})² + x^{6k+4}/(1 − x^{6k+4})²]`.
* `pent_mul_lamSq`: **`P·(L² − Σ_{3 ∤ n} xⁿ/(1 − xⁿ)²) = Σ_k (−1)^k k² x^{k(3k−1)/2}`** (`M → ∞`).
* `three_mul_pentD2`: `3k² = 2·k(3k−1)/2 + k`, so the right side is `(2θP + D)/3` (the heat
  equation of the theta series: two derivatives in `z` are one in `x`).
* `lamTwo_eq`: `Σ_{3 ∤ n} xⁿ/(1 − xⁿ)² = Σσ(N)x^N − Σσ(N)x^{3N}`.
* `pent_hex_sq`: **`P·P₃·a² = P·P₃ + 12(P·θP₃ − P₃·θP)`**, `P₃ = P(x³)`: with Euler's
  `θP = −P·Σσ(N)x^N` (`thetaD_pent`), the weight-2 Eisenstein series of level 3 is the
  logarithmic derivative of `η(3z)/η(z)`.

Used for the fourth rung of the ladder at `ρ` (`LatticeLadder/AtRhoRungFour.lean`).

Batch S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.CMCurves.Triple

/-! ### `z·d/dz` on polynomials -/

section Poly

variable {R : Type*} [CommRing R]

/-- `z·d/dz`. -/
noncomputable def polyD (p : Polynomial R) : Polynomial R :=
  Polynomial.X * Polynomial.derivative p

theorem polyD_mul (p q : Polynomial R) : polyD (p * q) = polyD p * q + p * polyD q := by
  unfold polyD
  rw [Polynomial.derivative_mul]
  ring

theorem polyD_add (p q : Polynomial R) : polyD (p + q) = polyD p + polyD q := by
  unfold polyD
  rw [Polynomial.derivative_add]
  ring

theorem eval_polyD (p : Polynomial R) (z : R) :
    (polyD p).eval z = z * (Polynomial.derivative p).eval z := by
  unfold polyD
  rw [Polynomial.eval_mul, Polynomial.eval_X]

theorem coeff_polyD (p : Polynomial R) (i : ℕ) : (polyD p).coeff i = i * p.coeff i := by
  unfold polyD
  rcases i with _ | i
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

theorem natDegree_polyD_le (p : Polynomial R) : (polyD p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_polyD, Polynomial.coeff_eq_zero_of_natDegree_lt hN, mul_zero]

theorem eval_polyD_polyD (p : Polynomial R) (z : R) {n : ℕ} (hn : p.natDegree < n) :
    (polyD (polyD p)).eval z = ∑ i ∈ range n, (i : R) ^ 2 * p.coeff i * z ^ i := by
  rw [eval_polyD, mul_eval_derivative (polyD p) z (lt_of_le_of_lt (natDegree_polyD_le p) hn)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_polyD]
  ring

/-- **The second logarithmic derivative of `Q_M`.** -/
theorem logDeriv2_Q (y z : R) (lam mu : ℕ → R) (M : ℕ)
    (h : ∀ k < M, z * (2 * y ^ (2 * k + 1) * z + 1 + (y ^ (2 * k + 1)) ^ 2) =
      (1 + y ^ (2 * k + 1) * z) * (z + y ^ (2 * k + 1)) * (1 + lam k))
    (h2 : ∀ k < M, z * (4 * y ^ (2 * k + 1) * z + 1 + (y ^ (2 * k + 1)) ^ 2) =
      (1 + y ^ (2 * k + 1) * z) * (z + y ^ (2 * k + 1)) * ((1 + lam k) ^ 2 + mu k)) :
    (polyD (polyD (Q y M))).eval z =
      (Q y M).eval z * ((∑ k ∈ range M, (1 + lam k)) ^ 2 + ∑ k ∈ range M, mu k) := by
  induction M with
  | zero => simp [Q_zero, polyD]
  | succ M ih =>
    have ih' := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ h2 k (Nat.lt_succ_of_lt hk))
    have ih1 := logDeriv_Q y z lam M fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    rw [← eval_polyD] at ih1
    have hM := h M (Nat.lt_succ_self M)
    have hM2 := h2 M (Nat.lt_succ_self M)
    rw [Q_succ, factor_eq, sum_range_succ, sum_range_succ]
    generalize y ^ (2 * M + 1) = c at hM hM2 ⊢
    have hE : (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C (1 + c ^ 2) * Polynomial.X +
        Polynomial.C c).eval z = c * z ^ 2 + (1 + c ^ 2) * z + c := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
    have hF : (polyD (Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C (1 + c ^ 2) * Polynomial.X + Polynomial.C c)).eval z =
        z * (2 * c * z + 1 + c ^ 2) := by
      unfold polyD
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
      push_cast
      ring
    have hF2 : (polyD (polyD (Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C (1 + c ^ 2) * Polynomial.X + Polynomial.C c))).eval z =
        z * (4 * c * z + 1 + c ^ 2) := by
      unfold polyD
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C,
        Polynomial.derivative_one, Polynomial.derivative_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
      push_cast
      ring
    rw [polyD_mul, polyD_add, polyD_mul, polyD_mul, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_mul, hF, hF2, hE]
    linear_combination (c * z ^ 2 + (1 + c ^ 2) * z + c) * ih' +
      (2 * (z * (2 * c * z + 1 + c ^ 2))) * ih1 +
      (2 * (Q y M).eval z * ∑ k ∈ range M, (1 + lam k)) * hM + (Q y M).eval z * hM2

end Poly

/-! ### `xⁿ/(1 − xⁿ)²` -/

/-- `xⁿ/(1 − xⁿ)² = Σ_{m ≥ 1} m·x^{mn}`. -/
noncomputable def geo2 (n : ℕ) : ℤ⟦X⟧ :=
  mk fun i ↦ if n ∣ i ∧ i ≠ 0 then ((i / n : ℕ) : ℤ) else 0

theorem coeff_geo2 (n i : ℕ) :
    coeff i (geo2 n) = if n ∣ i ∧ i ≠ 0 then ((i / n : ℕ) : ℤ) else 0 := coeff_mk _ _

theorem one_sub_mul_geo2 {n : ℕ} (hn : 0 < n) : (1 - X ^ n) * geo2 n = geo n := by
  ext i
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_geo2, coeff_geo]
  by_cases hdi : n ∣ i
  · obtain ⟨m, rfl⟩ := hdi
    rcases m with _ | m
    · simp [hn.ne']
    · have h0 : n * (m + 1) ≠ 0 := Nat.mul_ne_zero hn.ne' (Nat.succ_ne_zero m)
      have hle : n ≤ n * (m + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos m)
      have hsub : n * (m + 1) - n = n * m := by rw [Nat.mul_succ]; omega
      rw [if_pos ⟨Dvd.intro _ rfl, h0⟩, if_pos hle, if_pos ⟨Dvd.intro _ rfl, h0⟩, hsub, coeff_geo2,
        Nat.mul_div_cancel_left _ hn]
      rcases m with _ | m
      · simp
      · rw [if_pos ⟨Dvd.intro _ rfl, Nat.mul_ne_zero hn.ne' (Nat.succ_ne_zero m)⟩,
          Nat.mul_div_cancel_left _ hn]
        push_cast
        ring
  · have h1 : ¬ (n ∣ i ∧ i ≠ 0) := fun h ↦ hdi h.1
    rw [if_neg h1, if_neg h1]
    split_ifs with hle
    · have h2 : ¬ (n ∣ i - n ∧ i - n ≠ 0) := by
        rintro ⟨h, -⟩
        have := dvd_add h (dvd_refl n)
        rw [Nat.sub_add_cancel hle] at this
        exact hdi this
      rw [coeff_geo2, if_neg h2, sub_zero]
    · rw [sub_zero]

/-- The truncated series `Γ_M`, in the variable `X = x^{1/2}`. -/
noncomputable def gamFin (M : ℕ) : ℤ⟦X⟧ :=
  ∑ k ∈ range (M + 1), (geo2 (6 * k + 2) + geo2 (6 * k + 4))

theorem one_sub_X_pow_ne_zero {n : ℕ} (hn : 0 < n) : (1 - (X : ℤ⟦X⟧) ^ n) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  rw [map_sub, coeff_zero_one, coeff_X_pow, if_neg (by omega), map_zero, sub_zero] at this
  exact one_ne_zero this

/-- **The second finite Lambert identity**: `Σ_j (j − M′)²·t_j = (Λ_M² − Γ_M)·Σ_j t_j`. -/
theorem lambert2_finite (M : ℕ) :
    ∑ j ∈ range (2 * (M + 1) + 1), (((((j : ℤ) - (M + 1)) ^ 2 : ℤ)) : ℤ⟦X⟧) *
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j)) =
      (lamFin M ^ 2 - gamFin M) * ∑ j ∈ range (2 * (M + 1) + 1),
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j)) := by
  have hy : ((X : ℤ⟦X⟧) ^ 3) ≠ 0 := pow_ne_zero 3 X_ne_zero
  have h0 := eval_eq_sum_coeff (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have h1 := mul_eval_derivative (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have h1' := eval_polyD_polyD (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have hfirst : ∀ k < M + 1, (-X : ℤ⟦X⟧) * (2 * (X ^ 3) ^ (2 * k + 1) * (-X) + 1 +
      ((X ^ 3) ^ (2 * k + 1)) ^ 2) = (1 + (X ^ 3) ^ (2 * k + 1) * (-X)) *
        (-X + (X ^ 3) ^ (2 * k + 1)) * (1 + (geo (6 * k + 2) - geo (6 * k + 4))) := fun k _ ↦ by
    have g2 := one_sub_mul_geo (n := 6 * k + 2) (by omega)
    have g4 := one_sub_mul_geo (n := 6 * k + 4) (by omega)
    linear_combination (X * (1 - X ^ (6 * k + 4))) * g2 - (X * (1 - X ^ (6 * k + 2))) * g4
  have h2 := logDeriv_Q ((X : ℤ⟦X⟧) ^ 3) (-X) (fun k ↦ geo (6 * k + 2) - geo (6 * k + 4)) (M + 1)
    hfirst
  have h3 := logDeriv2_Q ((X : ℤ⟦X⟧) ^ 3) (-X) (fun k ↦ geo (6 * k + 2) - geo (6 * k + 4))
    (fun k ↦ -(geo2 (6 * k + 2) + geo2 (6 * k + 4))) (M + 1) hfirst (fun k _ ↦ by
      have hu := one_sub_mul_geo (n := 6 * k + 2) (by omega)
      have hv := one_sub_mul_geo (n := 6 * k + 4) (by omega)
      have hU := one_sub_mul_geo2 (n := 6 * k + 2) (by omega)
      have hV := one_sub_mul_geo2 (n := 6 * k + 4) (by omega)
      have hK : (1 - (X : ℤ⟦X⟧) ^ (6 * k + 2)) * (1 - X ^ (6 * k + 4)) ≠ 0 :=
        mul_ne_zero (one_sub_X_pow_ne_zero (by omega)) (one_sub_X_pow_ne_zero (by omega))
      apply mul_left_cancel₀ hK
      generalize geo (6 * k + 2) = u at hu hU ⊢
      generalize geo (6 * k + 4) = v at hv hV ⊢
      generalize geo2 (6 * k + 2) = u2 at hU ⊢
      generalize geo2 (6 * k + 4) = v2 at hV ⊢
      linear_combination
        (X * ((1 - X ^ (6 * k + 4)) * ((1 - X ^ (6 * k + 2)) * (1 - X ^ (6 * k + 4)) * (1 + u - v) +
            (1 - 2 * X ^ (6 * k + 4) + X ^ (6 * k + 2) * X ^ (6 * k + 4))) -
          (1 - X ^ (6 * k + 4)) ^ 2)) * hu +
        (X * (-(1 - X ^ (6 * k + 2)) * ((1 - X ^ (6 * k + 2)) * (1 - X ^ (6 * k + 4)) *
            (1 + u - v) + (1 - 2 * X ^ (6 * k + 4) + X ^ (6 * k + 2) * X ^ (6 * k + 4))) -
          (1 - X ^ (6 * k + 2)) ^ 2)) * hv -
        (X * (1 - X ^ (6 * k + 4)) ^ 2 * (1 - X ^ (6 * k + 2))) * hU -
        (X * (1 - X ^ (6 * k + 2)) ^ 2 * (1 - X ^ (6 * k + 4))) * hV)
  have hlam : ∑ k ∈ range (M + 1), (1 + (geo (6 * k + 2) - geo (6 * k + 4))) =
      ((M + 1 : ℕ) : ℤ⟦X⟧) + lamFin M := by
    rw [sum_add_distrib, lamFin]; simp
  have hgam : ∑ k ∈ range (M + 1), -(geo2 (6 * k + 2) + geo2 (6 * k + 4)) = -gamFin M := by
    rw [gamFin, sum_neg_distrib]
  rw [hlam] at h2
  rw [hlam, hgam] at h3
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
  have hsum : ∑ j ∈ range (2 * (M + 1) + 1), E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
      ((Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).coeff j * (-X) ^ j) =
      (X : ℤ⟦X⟧) ^ (M + 1) * ∑ j ∈ range (2 * (M + 1) + 1),
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj ↦ (hterm j hj).symm
  apply mul_left_cancel₀ (pow_ne_zero (M + 1) (X_ne_zero (R := ℤ)))
  calc (X : ℤ⟦X⟧) ^ (M + 1) * ∑ j ∈ range (2 * (M + 1) + 1),
          (((((j : ℤ) - (M + 1)) ^ 2 : ℤ)) : ℤ⟦X⟧) *
          ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))
      = ∑ j ∈ range (2 * (M + 1) + 1), (((((j : ℤ) - (M + 1)) ^ 2 : ℤ)) : ℤ⟦X⟧) *
          (E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
            ((Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).coeff j * (-X) ^ j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [← hterm j hj]; ring
    _ = E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
            (polyD (polyD (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)))).eval (-X) -
          2 * ((M + 1 : ℕ) : ℤ⟦X⟧) * (E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
            (-X * (Polynomial.derivative (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1))).eval (-X))) +
          ((M + 1 : ℕ) : ℤ⟦X⟧) ^ 2 * (E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
            (Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).eval (-X)) := by
        rw [h1', h1, h0, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum,
          ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
    _ = (lamFin M ^ 2 - gamFin M) * ∑ j ∈ range (2 * (M + 1) + 1),
          E ((X : ℤ⟦X⟧) ^ 3) (2 * (M + 1)) *
            ((Q ((X : ℤ⟦X⟧) ^ 3) (M + 1)).coeff j * (-X) ^ j) := by
        rw [h3, h2, ← mul_sum, ← h0]; ring
    _ = (X : ℤ⟦X⟧) ^ (M + 1) * ((lamFin M ^ 2 - gamFin M) *
          ∑ j ∈ range (2 * (M + 1) + 1),
            ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))) := by
        rw [hsum]; ring

/-! ### The limit `M → ∞` -/

/-- `Σ_{3 ∤ n} xⁿ/(1 − xⁿ)²`: the coefficient of `x^N` is `Σ_{d ∣ N, 3 ∤ d} N/d`. -/
noncomputable def lamTwo : ℤ⟦X⟧ :=
  mk fun N ↦ ∑ d ∈ N.divisors, if d % 3 = 0 then 0 else ((N / d : ℕ) : ℤ)

theorem sum_divisors_mod_three' (f : ℕ → ℤ) {N M r : ℕ} (hr : r = 1 ∨ r = 2) (hN : N ≠ 0)
    (hNM : N ≤ M) :
    (∑ k ∈ range (M + 1), if (3 * k + r) ∣ N then f (3 * k + r) else 0) =
      ∑ d ∈ N.divisors, if d % 3 = r then f d else 0 := by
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

/-- Below `M`, the truncated series `Γ_M` is `lamTwo(X²)`. -/
theorem coeff_gamFin (M i : ℕ) (hi : i ≤ M) :
    coeff i (gamFin M) = coeff i (expand 2 two_ne_zero lamTwo) := by
  rw [gamFin, map_sum, coeff_expand]
  simp only [map_add, coeff_geo2]
  by_cases h2 : 2 ∣ i
  · obtain ⟨N, rfl⟩ := h2
    rw [if_pos (Dvd.intro N rfl), Nat.mul_div_cancel_left N two_pos, lamTwo, coeff_mk]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hd1 : ∀ k : ℕ,
          (if 6 * k + 2 ∣ 2 * N ∧ 2 * N ≠ 0 then ((2 * N / (6 * k + 2) : ℕ) : ℤ) else 0) =
            if (3 * k + 1) ∣ N then ((N / (3 * k + 1) : ℕ) : ℤ) else 0 := fun k ↦ by
        have e : 6 * k + 2 = 2 * (3 * k + 1) := by ring
        have hiff : 2 * (3 * k + 1) ∣ 2 * N ↔ (3 * k + 1) ∣ N :=
          Nat.mul_dvd_mul_iff_left two_pos
        rw [e, Nat.mul_div_mul_left _ _ two_pos]
        by_cases h : (3 * k + 1) ∣ N
        · rw [if_pos ⟨hiff.mpr h, by omega⟩, if_pos h]
        · rw [if_neg (fun h' ↦ h (hiff.mp h'.1)), if_neg h]
      have hd2 : ∀ k : ℕ,
          (if 6 * k + 4 ∣ 2 * N ∧ 2 * N ≠ 0 then ((2 * N / (6 * k + 4) : ℕ) : ℤ) else 0) =
            if (3 * k + 2) ∣ N then ((N / (3 * k + 2) : ℕ) : ℤ) else 0 := fun k ↦ by
        have e : 6 * k + 4 = 2 * (3 * k + 2) := by ring
        have hiff : 2 * (3 * k + 2) ∣ 2 * N ↔ (3 * k + 2) ∣ N :=
          Nat.mul_dvd_mul_iff_left two_pos
        rw [e, Nat.mul_div_mul_left _ _ two_pos]
        by_cases h : (3 * k + 2) ∣ N
        · rw [if_pos ⟨hiff.mpr h, by omega⟩, if_pos h]
        · rw [if_neg (fun h' ↦ h (hiff.mp h'.1)), if_neg h]
      simp only [hd1, hd2]
      rw [sum_add_distrib,
        sum_divisors_mod_three' (fun d ↦ ((N / d : ℕ) : ℤ)) (Or.inl rfl) hN.ne' (by omega),
        sum_divisors_mod_three' (fun d ↦ ((N / d : ℕ) : ℤ)) (Or.inr rfl) hN.ne' (by omega),
        ← sum_add_distrib]
      refine sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> first | (exfalso; omega) | simp
  · rw [if_neg h2]
    refine sum_eq_zero fun k _ ↦ ?_
    have h1 : ¬ (6 * k + 2 ∣ i ∧ i ≠ 0) := fun h ↦ h2 (Dvd.dvd.trans ⟨3 * k + 1, by ring⟩ h.1)
    have h3 : ¬ (6 * k + 4 ∣ i ∧ i ≠ 0) := fun h ↦ h2 (Dvd.dvd.trans ⟨3 * k + 2, by ring⟩ h.1)
    rw [if_neg h1, if_neg h3, add_zero]

/-- `Σ_k (−1)^k k² x^{k(3k−1)/2}`. -/
noncomputable def pentD2 : ℤ⟦X⟧ := ser pen fun k ↦ sg k * k ^ 2

/-- The coefficients of a product below `d` depend on the coefficients of the factors below `d`. -/
theorem coeff_mul_congr {f f' g g' : ℤ⟦X⟧} {d : ℕ} (hf : ∀ i ≤ d, coeff i f = coeff i f')
    (hg : ∀ i ≤ d, coeff i g = coeff i g') : ∀ i ≤ d, coeff i (f * g) = coeff i (f' * g') := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  have := mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-- **`P·(L² − Σ_{3 ∤ n} xⁿ/(1 − xⁿ)²) = Σ_k (−1)^k k² x^{k(3k−1)/2}`.** -/
theorem pent_mul_lamSq : pentagonalSeries ℤ * (lamHex ^ 2 - lamTwo) = pentD2 := by
  have hc : ∀ v : ℤ, ((v : ℤ) : ℤ⟦X⟧) = C v := fun v ↦ (eq_intCast (C : ℤ →+* ℤ⟦X⟧) _).symm
  have hm : ∀ j : ℕ, ((-1 : ℤ⟦X⟧) ^ j) = C ((-1 : ℤ) ^ j) := fun j ↦ by simp
  have hS : ∀ M d : ℕ, d ≤ M →
      coeff d (∑ j ∈ range (2 * (M + 1) + 1),
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))) =
      coeff d (C ((-1 : ℤ) ^ (M + 1)) * expand 2 two_ne_zero (pentagonalSeries ℤ)) := by
    intro M d hd
    rw [coeff_C_mul, map_sum, pentagonalSeries_eq_ser, expand_ser 2 two_ne_zero _ _ pen_nonneg,
      coeff_ser]
    simp only [Nat.cast_ofNat]
    have := pd_fibre M d hd (fun _ ↦ 1)
    simp only [mul_one, one_mul] at this
    rw [← this]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hm, coeff_C_mul, coeff_term M j d (Nat.lt_succ_iff.mp (mem_range.mp hj)) hd]
    split_ifs <;> simp
  have hW : ∀ M d : ℕ, d ≤ M →
      coeff d (∑ j ∈ range (2 * (M + 1) + 1), (((((j : ℤ) - (M + 1)) ^ 2 : ℤ)) : ℤ⟦X⟧) *
        ((-1) ^ j * (X ^ pd M j * U ((X : ℤ⟦X⟧) ^ 3) M j))) =
      coeff d (C ((-1 : ℤ) ^ (M + 1)) * expand 2 two_ne_zero pentD2) := by
    intro M d hd
    rw [coeff_C_mul, map_sum, pentD2, expand_ser 2 two_ne_zero _ _ pen_nonneg, coeff_ser]
    simp only [Nat.cast_ofNat]
    have := pd_fibre M d hd (fun m ↦ m ^ 2)
    have hneg : ∑ᶠ k ∈ {k : ℤ | 2 * pen k = d}, sg k * (-k) ^ 2 =
        ∑ᶠ k ∈ {k : ℤ | 2 * pen k = d}, sg k * k ^ 2 :=
      finsum_mem_congr rfl fun k _ ↦ by ring
    rw [hneg] at this
    rw [← this]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hc, hm, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_term M j d (Nat.lt_succ_iff.mp (mem_range.mp hj)) hd]
    split_ifs <;> simp
  have key : expand 2 two_ne_zero ((lamHex ^ 2 - lamTwo) * pentagonalSeries ℤ) =
      expand 2 two_ne_zero pentD2 := by
    ext d
    have h := congrArg (coeff d) (lambert2_finite d)
    have hl : ∀ i ≤ d, coeff i (lamFin d ^ 2 - gamFin d) =
        coeff i ((expand 2 two_ne_zero lamHex) ^ 2 - expand 2 two_ne_zero lamTwo) := by
      intro i hi
      rw [map_sub, map_sub, pow_two, pow_two,
        coeff_mul_congr (fun j hj ↦ coeff_lamFin d j hj) (fun j hj ↦ coeff_lamFin d j hj) i hi,
        coeff_gamFin d i hi]
    have hr := coeff_mul_congr hl (fun i hi ↦ hS d i hi) d le_rfl
    rw [hW d d le_rfl, hr, mul_left_comm, coeff_C_mul, coeff_C_mul] at h
    rw [map_mul, map_sub, map_pow]
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h).symm
  ext n
  have := congrArg (coeff (2 * n)) key
  rw [coeff_expand_mul, coeff_expand_mul] at this
  rw [mul_comm, this]

/-! ### `a² = 1 + 12·θ log(P₃/P)` -/

local notation "P" => pentagonalSeries ℤ

/-- `3k² = 2·k(3k−1)/2 + k`: two derivatives in `z` are one in `x`. -/
theorem three_mul_pentD2 : C 3 * pentD2 = C 2 * thetaD P + pentD := by
  rw [pentagonalSeries_eq_ser, thetaD_ser, pentD2, pentD]
  ext N
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_ser, coeff_ser, coeff_ser, mul_finsum_mem,
    mul_finsum_mem, ← finsum_mem_add_distrib (finFib_pen _)]
  refine finsum_mem_congr rfl fun k _ ↦ ?_
  linear_combination (-sg k) * two_mul_pen k

theorem sum_div_three (K : ℕ) (hK : K ≠ 0) :
    (∑ d ∈ (3 * K).divisors, if d % 3 = 0 then ((3 * K / d : ℕ) : ℤ) else 0) =
      ∑ e ∈ K.divisors, (e : ℤ) := by
  rw [← sum_filter, ← Nat.sum_div_divisors K (fun e ↦ (e : ℤ))]
  refine sum_nbij' (fun d ↦ d / 3) (fun e ↦ 3 * e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨e, rfl⟩ : ∃ e, d = 3 * e := ⟨d / 3, by omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (by norm_num)).mp hd.1.1, hK⟩
  · intro e he
    have he' := Nat.mem_divisors.mp he
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_dvd_mul_left 3 he'.1, by omega⟩, by omega⟩
  · intro d hd
    simp only [mem_filter] at hd
    show 3 * (d / 3) = d
    omega
  · intro e _
    show 3 * e / 3 = e
    omega
  · intro d hd
    simp only [mem_filter] at hd
    obtain ⟨e, rfl⟩ : ∃ e, d = 3 * e := ⟨d / 3, by omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_mul_left _ _ (by norm_num)]

/-- `Σ_{3 ∤ n} xⁿ/(1 − xⁿ)² = Σσ(N)x^N − Σσ(N)x^{3N}`. -/
theorem lamTwo_eq : lamTwo = sigmaS - expand 3 (by norm_num) sigmaS := by
  ext N
  rw [map_sub, lamTwo, coeff_mk, coeff_sigmaS, coeff_expand]
  have hsplit : (∑ d ∈ N.divisors, if d % 3 = 0 then (0 : ℤ) else ((N / d : ℕ) : ℤ)) =
      ∑ d ∈ N.divisors, (d : ℤ) -
        ∑ d ∈ N.divisors, if d % 3 = 0 then ((N / d : ℕ) : ℤ) else 0 := by
    rw [← Nat.sum_div_divisors N (fun e ↦ (e : ℤ)), ← sum_sub_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit]
  congr 1
  by_cases h3 : 3 ∣ N
  · obtain ⟨K, rfl⟩ := h3
    rw [if_pos (Dvd.intro K rfl), Nat.mul_div_cancel_left K (by norm_num), coeff_sigmaS]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · exact sum_div_three K hK.ne'
  · rw [if_neg h3]
    refine sum_eq_zero fun d hd ↦ ?_
    have hd' := (Nat.mem_divisors.mp hd).1
    rw [if_neg]
    intro h
    exact h3 (Dvd.dvd.trans (Nat.dvd_of_mod_eq_zero h) hd')

theorem thetaD_pent_three :
    thetaD (expand 3 (by norm_num) P) =
      -(C 3 * (expand 3 (by norm_num) P * expand 3 (by norm_num) sigmaS)) := by
  rw [thetaD_expand, thetaD_pent, map_neg, map_mul]
  simp only [Nat.cast_ofNat, mul_neg]

/-- **`P·P₃·a² = P·P₃ + 12(P·θP₃ − P₃·θP)`**: `a² = 1 + 12·θ log(P(x³)/P(x))`. -/
theorem pent_hex_sq :
    P * expand 3 (by norm_num) P * thetaHex ^ 2 =
      P * expand 3 (by norm_num) P +
        C 12 * (P * thetaD (expand 3 (by norm_num) P) - expand 3 (by norm_num) P * thetaD P) := by
  have e1 := pent_mul_lamSq
  have e2 := three_mul_pentD2
  have e3 := pent_mul_lamHex
  have e4 := thetaD_pent
  have e7 := thetaD_pent_three
  rw [lamTwo_eq] at e1
  rw [thetaHex_eq]
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  have c6 : (C 6 : ℤ⟦X⟧) = 6 := by simp
  have c12 : (C 12 : ℤ⟦X⟧) = 12 := by simp
  rw [c2, c3] at e2
  rw [c3] at e7
  rw [c6, c12]
  linear_combination (36 * expand 3 (by norm_num) P) * e1 + (12 * expand 3 (by norm_num) P) * e2 +
    (12 * expand 3 (by norm_num) P) * e3 + (36 * expand 3 (by norm_num) P) * e4 - (12 * P) * e7

end TauTrack.LatticeLadder
