module

public import TauTrack.CMCurves.Modularity32

/-!
# Gauss's identity as a power series identity: `η(τ)²/η(2τ)` is the signed theta series of `ℤ`

With `P(x) = ∏(1 − xⁿ)` (Mathlib's `pentagonalSeries`):

**`P(x)² = P(x²)·Σ_{m ∈ ℤ} (−1)^m x^{m²}`** (`pent_sq_eq`).

The series `thetaSigned = 1 − 2x + 2x⁴ − 2x⁹ + …` is the theta series of the lattice `ℤ` with the
sign `(−1)^m`, that is, the theta series of `ℤ` at `τ + 1`. The left side over `P(x²)` is the eta
quotient `η(τ)²/η(2τ)`. So the theta series of the one-dimensional lattice is an eta quotient: the
object fed to a Siegel theta series of a lattice built from copies of `ℤ` is a product of eta
quotients (`Siegel/Theta.lean`, `siegelTheta_orthSum`).

The proof takes the limit `M → ∞` in `gauss_finite` (`CMCurves/JacobiTripleSpecial.lean`) with `x = X`.

S54, the Siegel–eta sheet (`docs/batches/S54-progress.md`), first piece.
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves

open Triple

/-- The signed theta series of `ℤ`: `Σ_{m ∈ ℤ} (−1)^m x^{m²} = 1 − 2x + 2x⁴ − 2x⁹ + …`. -/
noncomputable def thetaSigned : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else if IsSquare n then 2 * (-1) ^ Nat.sqrt n else 0

theorem E_X (n : ℕ) : E (X : ℤ⟦X⟧) n = ∏ k ∈ range n, (1 - X ^ (2 * (k + 1)) : ℤ⟦X⟧) := rfl

theorem E_mul_O_X (n : ℕ) :
    E (X : ℤ⟦X⟧) n * O (X : ℤ⟦X⟧) n = ∏ k ∈ range (2 * n), (1 - X ^ (k + 1) : ℤ⟦X⟧) := by
  rw [prod_range_two_mul, mul_comm, O, E, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]

/-- The theta side of Gauss's identity for `x = X`, truncated. -/
noncomputable def gaussSum1 (M : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ range (2 * (M + 1) + 1), C ((-1 : ℤ) ^ (j + (M + 1))) * X ^ sqDist M j

theorem gauss_cong1 (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      E (X : ℤ⟦X⟧) (2 * (M + 1)) * O (X : ℤ⟦X⟧) (M + 1) ^ 2 - gaussSum1 M := by
  rw [gauss_finite (X : ℤ⟦X⟧) X_ne_zero M, gaussSum1, ← sum_sub_distrib]
  refine dvd_sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  obtain ⟨c, hc⟩ := dvd_U_sub_one (X : ℤ⟦X⟧) M j
  have h1 := natAbs_le_of_le hj'
  have hC : (C ((-1 : ℤ) ^ (j + (M + 1))) : ℤ⟦X⟧) = (-1) ^ (j + (M + 1)) := by
    rw [map_pow, map_neg, map_one]
  have : (-1 : ℤ⟦X⟧) ^ (j + (M + 1)) * (X ^ sqDist M j * U X M j) -
      C ((-1 : ℤ) ^ (j + (M + 1))) * X ^ sqDist M j =
      X ^ (sqDist M j + 2 * (min j (2 * (M + 1) - j) + 1)) * ((-1) ^ (j + (M + 1)) * c) := by
    rw [hC, pow_add]
    linear_combination ((-1 : ℤ⟦X⟧) ^ (j + (M + 1)) * X ^ sqDist M j) * hc
  rw [this]
  refine Dvd.dvd.mul_right (pow_dvd_pow _ ?_) _
  unfold sqDist
  nlinarith [sq_nonneg ((((j : ℤ) - (M + 1)).natAbs : ℤ) - 1),
    Nat.zero_le ((j : ℤ) - (M + 1)).natAbs]

/-- `P² ≡ P(X²)·(theta sum) (mod X^{M+1})`. -/
theorem pent_sq_cong (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      pentagonalSeries ℤ ^ 2 - expand 2 two_ne_zero (pentagonalSeries ℤ) * gaussSum1 M := by
  set I : Ideal ℤ⟦X⟧ := Ideal.span {(X : ℤ⟦X⟧) ^ (M + 1)} with hI
  set π := Ideal.Quotient.mk I with hπ
  have key : ∀ {a b : ℤ⟦X⟧} {n : ℕ}, M + 1 ≤ n → (X : ℤ⟦X⟧) ^ n ∣ a - b → π a = π b := by
    intro a b n hn h
    rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ hn).trans h
  have h2 : ∀ n : ℕ, (X : ℤ⟦X⟧) ^ (n + 1) ∣
      expand 2 two_ne_zero (pentagonalSeries ℤ) - E (X : ℤ⟦X⟧) n := fun n ↦ by
    rw [E_X]; exact expand_pent_trunc 2 two_ne_zero n
  have h1 : (X : ℤ⟦X⟧) ^ (2 * (M + 1) + 1) ∣
      pentagonalSeries ℤ - E (X : ℤ⟦X⟧) (M + 1) * O (X : ℤ⟦X⟧) (M + 1) := by
    rw [E_mul_O_X]; exact pent_trunc (2 * (M + 1))
  have ha : π (expand 2 two_ne_zero (pentagonalSeries ℤ)) = π (E X (2 * (M + 1))) :=
    key (by omega) (h2 _)
  have hb : π (expand 2 two_ne_zero (pentagonalSeries ℤ)) = π (E X (M + 1)) :=
    key (by omega) (h2 _)
  have hP : π (pentagonalSeries ℤ) = π (E X (M + 1)) * π (O X (M + 1)) := by
    rw [← map_mul]; exact key (by omega) h1
  have hG : π (E X (2 * (M + 1)) * O X (M + 1) ^ 2) = π (gaussSum1 M) :=
    key le_rfl (gauss_cong1 M)
  have goal : π (pentagonalSeries ℤ ^ 2) =
      π (expand 2 two_ne_zero (pentagonalSeries ℤ) * gaussSum1 M) := by
    rw [map_mul, ← hG]
    simp only [map_mul, map_pow, hP, ← ha, ← hb]
    ring
  rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at goal
  exact goal

theorem sqDist_eq_iff (M j r : ℕ) (hr : r ≤ M + 1) :
    r * r = sqDist M j ↔ (j = M + 1 + r ∨ j = M + 1 - r) := by
  unfold sqDist
  rw [← pow_two, eq_comm]
  constructor
  · intro h
    have := Nat.pow_left_injective (n := 2) (by norm_num) h
    omega
  · intro h
    congr 1
    omega

/-- The coefficients of the truncated theta sum are those of `thetaSigned`, up to degree `M`. -/
theorem coeff_gaussSum1 (M d : ℕ) (hd : d ≤ M) :
    coeff d (gaussSum1 M) = coeff d thetaSigned := by
  rw [gaussSum1, map_sum, thetaSigned, coeff_mk]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hsq : IsSquare d
  · obtain ⟨r, rfl⟩ := hsq
    have hr : r ≤ M + 1 := by nlinarith
    simp_rw [sqDist_eq_iff M _ r hr]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [add_zero, Nat.sub_zero, or_self, mul_zero, ↓reduceIte]
      rw [sum_ite_eq' _ (M + 1)]
      simp
    · have hne : M + 1 + r ≠ M + 1 - r := by omega
      rw [sum_ite_or _ _ _ hne (mem_range.mpr (by omega)) (mem_range.mpr (by omega))]
      have hnz : r * r ≠ 0 := by positivity
      have hsq' : IsSquare (r * r) := ⟨r, rfl⟩
      simp only [hnz, hsq', ↓reduceIte, Nat.sqrt_eq]
      have e1 : (-1 : ℤ) ^ (M + 1 + r + (M + 1)) = (-1) ^ r := by
        rw [show M + 1 + r + (M + 1) = 2 * (M + 1) + r by ring, pow_add, pow_mul]; simp
      have e2 : (-1 : ℤ) ^ (M + 1 - r + (M + 1)) = (-1) ^ r := by
        rcases Nat.even_or_odd r with h | h
        · rw [h.neg_one_pow, (Nat.even_iff.mpr (by have := Nat.even_iff.mp h; omega) :
            Even (M + 1 - r + (M + 1))).neg_one_pow]
        · rw [h.neg_one_pow, (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp h; omega) :
            Odd (M + 1 - r + (M + 1))).neg_one_pow]
      rw [e1, e2]
      ring
  · have hne : d ≠ 0 := fun h ↦ hsq ⟨0, by simp [h]⟩
    simp only [hne, hsq, ↓reduceIte]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨((j : ℤ) - (M + 1)).natAbs, by rw [h, sqDist, pow_two]⟩ hsq

/-- **Gauss's identity**: `P(x)² = P(x²)·Σ_{m ∈ ℤ} (−1)^m x^{m²}`. In terms of eta:
`η(τ)²/η(2τ)` is the signed theta series of the lattice `ℤ`. -/
theorem pent_sq_eq :
    pentagonalSeries ℤ ^ 2 = expand 2 two_ne_zero (pentagonalSeries ℤ) * thetaSigned := by
  ext d
  have h1 := (X_pow_dvd_iff.mp (pent_sq_cong d)) d (Nat.lt_succ_self d)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, coeff_mul, coeff_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  have hq2 : q.2 ≤ d := by
    have := (Finset.mem_antidiagonal.mp hq)
    omega
  rw [coeff_gaussSum1 d q.2 hq2]

end TauTrack.CMCurves

namespace TauTrack.CMCurves

open PowerSeries

/-- **The form of `y² = x³ − x` as a product of two theta series of `ℤ`**:
`η(4z)²η(8z)² = [q·P(q⁸)³]·θ(q⁴)`, where `q·P(q⁸)³ = η(8z)³` is the theta series of `ℤ` with a
linear weight (Jacobi) and `θ` is the signed theta series of `ℤ` (Gauss). It is a theta series of
the orthogonal sum `ℤ ⊕ ℤ`, weighted on one summand. -/
theorem eta32Series_eq_theta :
    eta32Series = X * (expand 8 (by norm_num) (pentagonalSeries ℤ)) ^ 3 *
      expand 4 (by norm_num) thetaSigned := by
  have h8 : expand 4 (by norm_num) (expand 2 two_ne_zero (pentagonalSeries ℤ)) =
      expand 8 (by norm_num) (pentagonalSeries ℤ) :=
    (expand_mul 4 (by norm_num) 2 two_ne_zero (pentagonalSeries ℤ)).symm
  rw [eta32Series, ← map_pow (expand 4 _), pent_sq_eq, map_mul, h8]
  ring

end TauTrack.CMCurves
