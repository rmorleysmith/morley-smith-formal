module

public import TauTrack.LatticeLadder.AtI
public import TauTrack.ExteriorBridge.TypePP

/-!
# The traces on `Λᵏ(H¹(E)^{⊕n})` in the rungs, against the Hodge counts

If an operator on a plane has eigenvalues `u`, `v` (`u + v = A`, `u·v = N`), then on the sum of `n`
copies of the plane each eigenvalue occurs `n` times, and its traces on the exterior powers are the
coefficients of `(1 + ut)ⁿ(1 + vt)ⁿ = (1 + A·t + N·t²)ⁿ`.

**What is defined here is this polynomial**, `planePowerPoly n A N`, and its coefficients
`planePowerCoeff n k A N`. Nothing in this file is étale cohomology. The reading "`planePowerCoeff n k a_p p`
is the trace of Frobenius on `Hᵏ(Eⁿ)`" is Künneth's formula `Hᵏ(Eⁿ) = Λᵏ(H¹(E)^{⊕n})`, by hand.

* `planePowerCoeff_even`, `planePowerCoeff_odd`: **`[t^{2q}] = C(n,q)²·N^q + Σ_{d=1}^{q} C(n,q−d)·C(n,q+d)·
  N^{q−d}·t_{2d}(A, N)`**, and the same with odd indices, where `t_m = uᵐ + vᵐ` is the integer
  recurrence `tr` of `LatticeLadder/AtRho.lean`. The first term is the part on which the operator is `N^q`;
  its multiplicity is `C(n,q)²`.
* `planePowerCoeff_four_*`: `n = 4` written out: `[t²] = 16N + 6t₂`, `[t⁴] = 36N² + 16N·t₂ + t₄`.
* `planePowerCoeff_rank`: at `(A, N) = (2, 1)` the coefficient is `C(2n, k)`, the rank of `Λᵏ`.
* `planePowerCoeff_inert_even`, `planePowerCoeff_inert_odd`: at `A = 0`, `[t^{2q}] = C(n,q)·N^q`, odd ones `0`.
* `sum_planePowerCoeff`: `Σ (−1)ᵏ [tᵏ] = (1 − A + N)ⁿ`; `sum_planePowerCoeff_curve32`, `_curve27`: with
  `A = a_p`, `N = p` this is `#E(𝔽_p)ⁿ`.
* `planePowerCoeff_four_two_hodge`, `planePowerCoeff_four_four_hodge`: **the multiplicities 16 and 36 are the
  dimensions of the rational classes of type `(1,1)` and `(2,2)` of `E_i⁴`**
  (`finrank_rationalHodge_Ei_four_one`, `_two`, S52).
* `rungI_eq_two_tr`, `rung_eq_two_tr`: at a split prime, `rung k p = 2·t_k(a_p, p)` with `a_p` the
  trace of Frobenius of the curve; `two_planePowerCoeff_even_split32`, `_split27`: **`2·[t^{2q}]` at
  `(a_p, p)` is `2·C(n,q)²·p^q` plus the rungs `2d`, `d = 1, …, q`, with multiplicities**;
  `n = 4`: `2·[t²] = 32p + 6·rung 2 p`, `2·[t⁴] = 72p² + 16p·rung 2 p + rung 4 p`.
* `frobeniusTrace_curve32_inert`, `frobeniusTrace_curve27_inert`: `a_p = 0` off `p ≡ 1` (from the
  first rung and S54's `a_p = c_p`); `planePowerCoeff_curve32_inert`, `_curve27_inert`:
  `[t^{2q}] = C(n,q)·p^q` there.
* `inert_multiplicities_four`: the arithmetic of the two eigenvalues `±p^q` at `A = 0`, `n = 4`:
  `16 + 12 = C(8,2)`, `16 − 12 = C(4,1)`; `38 + 32 = C(8,4)`, `38 − 32 = C(4,2)`.
* `hodge_four_one_eq`, `hodge_four_two_eq`: the two counts of S52 side by side:
  `16 = 10 + 6` and `36 = (20 + 1) + 15`, where 10 and 20 are the dimensions of the classes of `E⁴`
  killed by `sl₂` (`finrank_hodge_E_four_two`, `_four`: `E` without CM).

By hand, checked by `scripts/numerics/s56_kunneth.py` (K4), not in Lean: an inert Frobenius acts on
`H¹` as `√(−p)·R` with `R` a reflection anticommuting with `J`; on the 16 classes of `H²(E_i⁴)` it
is `+p` on 10 (the classes killed by `sl₂`, those defined over `ℚ`) and `−p` on 6; on the 36
classes of `H⁴` it is `+p²` on 21 and `−p²` on 15, and the 20 classes killed by `sl₂` lie in the 21.

S56 stage 3 (the unpublished plan of S56).
-/

@[expose] public section

open Polynomial Finset

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.HodgeOnPowers TauTrack.ExteriorBridge TauTrack.HodgeOnPowers.CodimTwo Module

/-! ### The generating polynomial -/

/-- `(1 + A·t + N·t²)ⁿ`: the characteristic polynomial of `n` copies of a plane on which the
operator has trace `A` and determinant `N`, read as the generating polynomial of the traces on the
exterior powers. -/
noncomputable def planePowerPoly (n : ℕ) (A N : ℤ) : ℤ[X] := (1 + C A * X + C N * X ^ 2) ^ n

/-- The coefficient of `tᵏ` in `(1 + A·t + N·t²)ⁿ`. -/
noncomputable def planePowerCoeff (n k : ℕ) (A N : ℤ) : ℤ := (planePowerPoly n A N).coeff k

section Ring

variable {R : Type*} [CommRing R]

theorem coeff_one_add_C_mul_X_pow (u : R) (n i : ℕ) :
    ((1 + C u * X) ^ n).coeff i = (n.choose i : R) * u ^ i := by
  have h : (1 + C u * X) ^ n = ((1 + X) ^ n).comp (C u * X) := by simp
  rw [h, comp_C_mul_X_coeff, coeff_one_add_X_pow]

theorem kunneth_factor (u v : R) (n : ℕ) :
    (1 + C (u + v) * X + C (u * v) * X ^ 2) ^ n = (1 + C u * X) ^ n * (1 + C v * X) ^ n := by
  rw [← mul_pow]
  congr 1
  simp only [C_add, C_mul]
  ring

/-- `[tᵏ](1 + ut)ⁿ(1 + vt)ⁿ = Σ_{i+j=k} C(n,i)·C(n,j)·uⁱ·vʲ`. -/
theorem coeff_kunneth_factor (u v : R) (n k : ℕ) :
    ((1 + C (u + v) * X + C (u * v) * X ^ 2) ^ n).coeff k =
      ∑ x ∈ antidiagonal k, (n.choose x.1 : R) * (n.choose x.2 : R) * (u ^ x.1 * v ^ x.2) := by
  rw [kunneth_factor, coeff_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]
  ring

end Ring

/-! ### Sorting the antidiagonal around its middle -/

theorem sum_antidiagonal_even {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) (q : ℕ) :
    ∑ x ∈ antidiagonal (2 * q), g x =
      g (q, q) + ∑ d ∈ range q, (g (q - (d + 1), q + (d + 1)) + g (q + (d + 1), q - (d + 1))) := by
  have h1 : ∑ x ∈ range q, g (x, 2 * q - x) = ∑ d ∈ range q, g (q - (d + 1), q + (d + 1)) := by
    rw [← sum_range_reflect (fun x ↦ g (x, 2 * q - x)) q]
    refine sum_congr rfl fun d hd ↦ ?_
    have := mem_range.mp hd
    rw [show q - 1 - d = q - (d + 1) by omega, show 2 * q - (q - (d + 1)) = q + (d + 1) by omega]
  have h2 : ∑ x ∈ range q, g (q + 1 + x, 2 * q - (q + 1 + x)) =
      ∑ d ∈ range q, g (q + (d + 1), q - (d + 1)) := by
    refine sum_congr rfl fun d hd ↦ ?_
    have := mem_range.mp hd
    rw [show q + 1 + d = q + (d + 1) by omega, show 2 * q - (q + (d + 1)) = q - (d + 1) by omega]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (2 * q).succ = (q + 1) + q by omega,
    sum_range_add, sum_range_succ, show 2 * q - q = q by omega, h1, h2, sum_add_distrib]
  abel

theorem sum_antidiagonal_odd {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) (q : ℕ) :
    ∑ x ∈ antidiagonal (2 * q + 1), g x =
      ∑ d ∈ range (q + 1), (g (q - d, q + 1 + d) + g (q + 1 + d, q - d)) := by
  have h1 : ∑ x ∈ range (q + 1), g (x, 2 * q + 1 - x) =
      ∑ d ∈ range (q + 1), g (q - d, q + 1 + d) := by
    rw [← sum_range_reflect (fun x ↦ g (x, 2 * q + 1 - x)) (q + 1)]
    refine sum_congr rfl fun d hd ↦ ?_
    have := mem_range.mp hd
    rw [show q + 1 - 1 - d = q - d by omega, show 2 * q + 1 - (q - d) = q + 1 + d by omega]
  have h2 : ∑ x ∈ range (q + 1), g (q + 1 + x, 2 * q + 1 - (q + 1 + x)) =
      ∑ d ∈ range (q + 1), g (q + 1 + d, q - d) := by
    refine sum_congr rfl fun d hd ↦ ?_
    have := mem_range.mp hd
    rw [show 2 * q + 1 - (q + 1 + d) = q - d by omega]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (2 * q + 1).succ = (q + 1) + (q + 1) by omega, sum_range_add, h1, h2, sum_add_distrib]

/-! ### The coefficients in the rungs -/

/-- Two complex numbers with given integer sum and product. -/
theorem exists_roots (A N : ℤ) : ∃ u v : ℂ, (A : ℂ) = u + v ∧ (N : ℂ) = u * v := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((A : ℂ) ^ 2 - 4 * N) (n := 2) (by norm_num)
  refine ⟨((A : ℂ) + s) / 2, ((A : ℂ) - s) / 2, by ring, ?_⟩
  linear_combination (1 / 4 : ℂ) * hs

theorem planePowerCoeff_cast (n k : ℕ) (A N : ℤ) (u v : ℂ) (hA : (A : ℂ) = u + v)
    (hN : (N : ℂ) = u * v) :
    (planePowerCoeff n k A N : ℂ) =
      ∑ x ∈ antidiagonal k, (n.choose x.1 : ℂ) * (n.choose x.2 : ℂ) * (u ^ x.1 * v ^ x.2) := by
  have h : (planePowerCoeff n k A N : ℂ) =
      ((planePowerPoly n A N).map (Int.castRingHom ℂ)).coeff k := by
    rw [coeff_map]; rfl
  rw [h, planePowerPoly]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X]
  rw [eq_intCast (Int.castRingHom ℂ) A, eq_intCast (Int.castRingHom ℂ) N, hA, hN,
    coeff_kunneth_factor]

/-- **The even coefficients in the rungs**:
`[t^{2q}](1 + At + Nt²)ⁿ = C(n,q)²·N^q + Σ_{d=1}^{q} C(n,q−d)·C(n,q+d)·N^{q−d}·t_{2d}(A, N)`. -/
theorem planePowerCoeff_even (n q : ℕ) (A N : ℤ) :
    planePowerCoeff n (2 * q) A N = (n.choose q : ℤ) ^ 2 * N ^ q +
      ∑ d ∈ range q, (n.choose (q - (d + 1)) : ℤ) * (n.choose (q + (d + 1)) : ℤ) *
        N ^ (q - (d + 1)) * tr (2 * (d + 1)) A N := by
  obtain ⟨u, v, hA, hN⟩ := exists_roots A N
  have hinj : Function.Injective ((↑) : ℤ → ℂ) := Int.cast_injective
  apply hinj
  rw [planePowerCoeff_cast n (2 * q) A N u v hA hN, sum_antidiagonal_even]
  push_cast
  rw [hN]
  congr 1
  · ring
  · refine sum_congr rfl fun d hd ↦ ?_
    have hdq := mem_range.mp hd
    rw [tr_eq_pow u v A N hA hN (2 * (d + 1))]
    have e : q + (d + 1) = (q - (d + 1)) + 2 * (d + 1) := by omega
    have hu : u ^ (q + (d + 1)) = u ^ (q - (d + 1)) * u ^ (2 * (d + 1)) := by rw [← pow_add, ← e]
    have hv : v ^ (q + (d + 1)) = v ^ (q - (d + 1)) * v ^ (2 * (d + 1)) := by rw [← pow_add, ← e]
    rw [hu, hv]
    ring

/-- **The odd coefficients in the rungs**:
`[t^{2q+1}](1 + At + Nt²)ⁿ = Σ_{d=0}^{q} C(n,q−d)·C(n,q+1+d)·N^{q−d}·t_{2d+1}(A, N)`. -/
theorem planePowerCoeff_odd (n q : ℕ) (A N : ℤ) :
    planePowerCoeff n (2 * q + 1) A N =
      ∑ d ∈ range (q + 1), (n.choose (q - d) : ℤ) * (n.choose (q + 1 + d) : ℤ) *
        N ^ (q - d) * tr (2 * d + 1) A N := by
  obtain ⟨u, v, hA, hN⟩ := exists_roots A N
  have hinj : Function.Injective ((↑) : ℤ → ℂ) := Int.cast_injective
  apply hinj
  rw [planePowerCoeff_cast n (2 * q + 1) A N u v hA hN, sum_antidiagonal_odd]
  push_cast
  rw [hN]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdq := mem_range.mp hd
  rw [tr_eq_pow u v A N hA hN (2 * d + 1)]
  have e : q + 1 + d = (q - d) + (2 * d + 1) := by omega
  have hu : u ^ (q + 1 + d) = u ^ (q - d) * u ^ (2 * d + 1) := by rw [← pow_add, ← e]
  have hv : v ^ (q + 1 + d) = v ^ (q - d) * v ^ (2 * d + 1) := by rw [← pow_add, ← e]
  rw [hu, hv]
  ring

/-! ### `n = 4` -/

theorem tr_two (A N : ℤ) : tr 2 A N = A ^ 2 - 2 * N := by
  simp only [tr]; ring

theorem planePowerCoeff_four_one (A N : ℤ) : planePowerCoeff 4 1 A N = 4 * tr 1 A N := by
  have h := planePowerCoeff_odd 4 0 A N
  simpa [Nat.choose] using h

/-- `[t²](1 + At + Nt²)⁴ = 16·N + 6·t₂`. -/
theorem planePowerCoeff_four_two (A N : ℤ) : planePowerCoeff 4 2 A N = 16 * N + 6 * tr 2 A N := by
  have h := planePowerCoeff_even 4 1 A N
  simp only [mul_one, range_one, sum_singleton, zero_add, Nat.sub_self, pow_zero, pow_one] at h
  rw [h]
  norm_num [Nat.choose]

theorem planePowerCoeff_four_three (A N : ℤ) :
    planePowerCoeff 4 3 A N = 24 * N * tr 1 A N + 4 * tr 3 A N := by
  have h := planePowerCoeff_odd 4 1 A N
  simp only [sum_range_succ, range_zero, sum_empty] at h
  rw [h]
  norm_num [Nat.choose]

/-- `[t⁴](1 + At + Nt²)⁴ = 36·N² + 16·N·t₂ + t₄`. -/
theorem planePowerCoeff_four_four (A N : ℤ) :
    planePowerCoeff 4 4 A N = 36 * N ^ 2 + 16 * N * tr 2 A N + tr 4 A N := by
  have h := planePowerCoeff_even 4 2 A N
  simp only [sum_range_succ, range_zero, sum_empty] at h
  rw [h]
  norm_num [Nat.choose]
  ring

/-! ### The rank, the case `A = 0`, the alternating sum -/

/-- At `u = v = 1` the coefficient is the rank of `Λᵏ` of a module of rank `2n`. -/
theorem planePowerCoeff_rank (n k : ℕ) : planePowerCoeff n k 2 1 = ((2 * n).choose k : ℤ) := by
  have h : planePowerPoly n 2 1 = (1 + X) ^ (2 * n) := by
    rw [planePowerPoly, pow_mul]
    congr 1
    simp only [map_one, one_mul]
    rw [show (C (2 : ℤ) : ℤ[X]) = 2 from rfl]
    ring
  rw [planePowerCoeff, h, coeff_one_add_X_pow]

theorem planePowerPoly_zero (n : ℕ) (N : ℤ) :
    planePowerPoly n 0 N = expand ℤ 2 ((1 + C N * X) ^ n) := by
  rw [planePowerPoly]
  simp

/-- At `A = 0`: `[t^{2q}](1 + Nt²)ⁿ = C(n,q)·N^q`. -/
theorem planePowerCoeff_inert_even (n q : ℕ) (N : ℤ) :
    planePowerCoeff n (2 * q) 0 N = (n.choose q : ℤ) * N ^ q := by
  rw [planePowerCoeff, planePowerPoly_zero, mul_comm 2 q, coeff_expand_mul (by norm_num),
    coeff_one_add_C_mul_X_pow]

theorem planePowerCoeff_inert_odd (n q : ℕ) (N : ℤ) : planePowerCoeff n (2 * q + 1) 0 N = 0 := by
  rw [planePowerCoeff, planePowerPoly_zero, coeff_expand (by norm_num)]
  split_ifs with h
  · omega
  · rfl

theorem natDegree_planePowerPoly_lt (n : ℕ) (A N : ℤ) : (planePowerPoly n A N).natDegree < 2 * n + 1 := by
  have h2 : (1 + C A * X + C N * X ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  have := natDegree_pow_le_of_le n h2
  rw [planePowerPoly]
  omega

/-- `Σ_k (−1)ᵏ [tᵏ](1 + At + Nt²)ⁿ = (1 − A + N)ⁿ`. -/
theorem sum_planePowerCoeff (n : ℕ) (A N : ℤ) :
    ∑ k ∈ range (2 * n + 1), (-1) ^ k * planePowerCoeff n k A N = (1 - A + N) ^ n := by
  have h := eval_eq_sum_range' (natDegree_planePowerPoly_lt n A N) (-1)
  have e : (planePowerPoly n A N).eval (-1) = (1 - A + N) ^ n := by
    rw [planePowerPoly]
    simp only [eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
    ring
  rw [← e, h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [planePowerCoeff, mul_comm]

/-- The arithmetic of the two eigenvalues `±p^q` on `Λ^{2q}` at `A = 0`, `n = 4`: multiplicities
`(16, 12)` on `Λ²` and `(38, 32)` on `Λ⁴`. -/
theorem inert_multiplicities_four :
    ((16 : ℤ) + 12 = (Nat.choose (2 * 4) 2 : ℤ) ∧ (16 : ℤ) - 12 = (Nat.choose 4 1 : ℤ)) ∧
      ((38 : ℤ) + 32 = (Nat.choose (2 * 4) 4 : ℤ) ∧ (38 : ℤ) - 32 = (Nat.choose 4 2 : ℤ)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Nat.choose]

/-! ### Against the Hodge counts of `E_i⁴` (S52) -/

/-- **The multiplicity of `N` in `[t²]` is the number of rational classes of type `(1,1)` of
`E_i⁴`.** -/
theorem planePowerCoeff_four_two_hodge (A N : ℤ) :
    planePowerCoeff 4 2 A N =
      (finrank ℚ (rationalHodge (complexJ 4) 1) : ℤ) * N + 6 * tr 2 A N := by
  rw [planePowerCoeff_four_two, finrank_rationalHodge_Ei_four_one]
  norm_num

/-- **The multiplicity of `N²` in `[t⁴]` is the number of rational classes of type `(2,2)` of
`E_i⁴`.** -/
theorem planePowerCoeff_four_four_hodge (A N : ℤ) :
    planePowerCoeff 4 4 A N =
      (finrank ℚ (rationalHodge (complexJ 4) 2) : ℤ) * N ^ 2 + 16 * N * tr 2 A N + tr 4 A N := by
  rw [planePowerCoeff_four_four, finrank_rationalHodge_Ei_four_two]
  norm_num

/-- The counts are `C(4,1)²` and `C(4,2)²`. -/
theorem finrank_rationalHodge_Ei_four_choose :
    finrank ℚ (rationalHodge (complexJ 4) 1) = Nat.choose 4 1 ^ 2 ∧
      finrank ℚ (rationalHodge (complexJ 4) 2) = Nat.choose 4 2 ^ 2 := by
  rw [finrank_rationalHodge_Ei_four_one, finrank_rationalHodge_Ei_four_two]
  constructor <;> norm_num [Nat.choose]

/-- `16 = 10 + 6`: the classes of type `(1,1)` of `E_i⁴` against the classes of `E⁴` killed by
`sl₂` (`E` without CM). -/
theorem hodge_four_one_eq :
    finrank ℚ (rationalHodge (complexJ 4) 1) =
      finrank ℚ ↥(LinearMap.ker (exteriorPower.lieMap 2 (raiseE 4)) ⊓
        LinearMap.ker (exteriorPower.lieMap 2 (lowerF 4))) + 6 := by
  rw [finrank_rationalHodge_Ei_four_one, finrank_hodge_E_four_two]

/-- `36 = (20 + 1) + 15`: the classes of type `(2,2)` of `E_i⁴` against the classes of `E⁴` killed
by `sl₂`. -/
theorem hodge_four_two_eq :
    finrank ℚ (rationalHodge (complexJ 4) 2) =
      (finrank ℚ ↥(LinearMap.ker (exteriorPower.lieMap 4 (raiseE 4)) ⊓
        LinearMap.ker (exteriorPower.lieMap 4 (lowerF 4))) + 1) + 15 := by
  rw [finrank_rationalHodge_Ei_four_two, finrank_hodge_E_four_four]

/-! ### At the primes: the ladder at `i` -/

/-- At a split prime every rung at `i` is `2·t_k(a_p, p)`, `a_p` the trace of Frobenius. -/
theorem rungI_eq_two_tr (p : ℕ) [Fact p.Prime] (h4 : 4 ∣ p - 1) (j : ℕ) :
    rungI j p = 2 * tr j (curve32 (ZMod p)).frobeniusTrace p := by
  obtain ⟨π, hsum, hprod, hr⟩ := rungI_frobenius p h4
  have hinj : Function.Injective ((↑) : ℤ → ℂ) := Int.cast_injective
  apply hinj
  rw [hr j]
  push_cast
  rw [tr_eq_pow π ((starRingEnd ℂ) π) _ p hsum.symm (by rw [hprod]; norm_cast)]

/-- **`2·[t^{2q}]` at a split prime, in the rungs at `i`.** -/
theorem two_planePowerCoeff_even_split32 (n q p : ℕ) [Fact p.Prime] (h4 : 4 ∣ p - 1) :
    2 * planePowerCoeff n (2 * q) (curve32 (ZMod p)).frobeniusTrace p =
      2 * (n.choose q : ℤ) ^ 2 * (p : ℤ) ^ q +
        ∑ d ∈ range q, (n.choose (q - (d + 1)) : ℤ) * (n.choose (q + (d + 1)) : ℤ) *
          (p : ℤ) ^ (q - (d + 1)) * rungI (2 * (d + 1)) p := by
  rw [planePowerCoeff_even, mul_add, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [rungI_eq_two_tr p h4]
    ring

/-- `2·tr(Frob | H²(E_i⁴)) = 32p + 6·rung 2 p` at a split prime (Künneth by hand). -/
theorem two_planePowerCoeff_four_two_split32 (p : ℕ) [Fact p.Prime] (h4 : 4 ∣ p - 1) :
    2 * planePowerCoeff 4 2 (curve32 (ZMod p)).frobeniusTrace p = 32 * (p : ℤ) + 6 * rungI 2 p := by
  rw [planePowerCoeff_four_two, rungI_eq_two_tr p h4]
  ring

/-- `2·tr(Frob | H⁴(E_i⁴)) = 72p² + 16p·rung 2 p + rung 4 p` at a split prime. -/
theorem two_planePowerCoeff_four_four_split32 (p : ℕ) [Fact p.Prime] (h4 : 4 ∣ p - 1) :
    2 * planePowerCoeff 4 4 (curve32 (ZMod p)).frobeniusTrace p =
      72 * (p : ℤ) ^ 2 + 16 * (p : ℤ) * rungI 2 p + rungI 4 p := by
  rw [planePowerCoeff_four_four, rungI_eq_two_tr p h4, rungI_eq_two_tr p h4]
  ring

/-- `a_p(E_i) = 0` unless `p ≡ 1 (mod 4)`: the first rung is empty there. (At `p = 2`, the prime of
bad reduction, this is a statement about the number `p + 1 − #` only.) -/
theorem frobeniusTrace_curve32_inert (p : ℕ) [Fact p.Prime] (h : p % 4 ≠ 1) :
    (curve32 (ZMod p)).frobeniusTrace = 0 := by
  have h1 := rungI_one p
  rw [rungI_of_mod_four 1 h, ← frobeniusTrace_curve32_eq_coeff p] at h1
  omega

/-- At an inert prime the trace on `Λ^{2q}` is `C(n,q)·p^q`. -/
theorem planePowerCoeff_curve32_inert (n q p : ℕ) [Fact p.Prime] (h : p % 4 ≠ 1) :
    planePowerCoeff n (2 * q) (curve32 (ZMod p)).frobeniusTrace p = (n.choose q : ℤ) * (p : ℤ) ^ q := by
  rw [frobeniusTrace_curve32_inert p h, planePowerCoeff_inert_even]

/-! ### At the primes: the ladder at `ρ` -/

/-- At a split prime every rung at `ρ` is `2·t_k(a_p, p)`. -/
theorem rung_eq_two_tr (p : ℕ) [Fact p.Prime] (h3 : 3 ∣ p - 1) (j : ℕ) :
    rung j p = 2 * tr j (curve27 (ZMod p)).frobeniusTrace p := by
  obtain ⟨π, hsum, hprod, hr⟩ := rung_frobenius p h3
  have hinj : Function.Injective ((↑) : ℤ → ℂ) := Int.cast_injective
  apply hinj
  rw [hr j]
  push_cast
  rw [tr_eq_pow π ((starRingEnd ℂ) π) _ p hsum.symm (by rw [hprod]; norm_cast)]

/-- **`2·[t^{2q}]` at a split prime, in the rungs at `ρ`.** -/
theorem two_planePowerCoeff_even_split27 (n q p : ℕ) [Fact p.Prime] (h3 : 3 ∣ p - 1) :
    2 * planePowerCoeff n (2 * q) (curve27 (ZMod p)).frobeniusTrace p =
      2 * (n.choose q : ℤ) ^ 2 * (p : ℤ) ^ q +
        ∑ d ∈ range q, (n.choose (q - (d + 1)) : ℤ) * (n.choose (q + (d + 1)) : ℤ) *
          (p : ℤ) ^ (q - (d + 1)) * rung (2 * (d + 1)) p := by
  rw [planePowerCoeff_even, mul_add, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [rung_eq_two_tr p h3]
    ring

theorem two_planePowerCoeff_four_two_split27 (p : ℕ) [Fact p.Prime] (h3 : 3 ∣ p - 1) :
    2 * planePowerCoeff 4 2 (curve27 (ZMod p)).frobeniusTrace p = 32 * (p : ℤ) + 6 * rung 2 p := by
  rw [planePowerCoeff_four_two, rung_eq_two_tr p h3]
  ring

theorem two_planePowerCoeff_four_four_split27 (p : ℕ) [Fact p.Prime] (h3 : 3 ∣ p - 1) :
    2 * planePowerCoeff 4 4 (curve27 (ZMod p)).frobeniusTrace p =
      72 * (p : ℤ) ^ 2 + 16 * (p : ℤ) * rung 2 p + rung 4 p := by
  rw [planePowerCoeff_four_four, rung_eq_two_tr p h3, rung_eq_two_tr p h3]
  ring

/-- `a_p(E_ρ) = 0` unless `p ≡ 1 (mod 3)`. (At `p = 3`, the prime of bad reduction, this is a
statement about the number `p + 1 − #` only.) -/
theorem frobeniusTrace_curve27_inert (p : ℕ) [Fact p.Prime] (h : p % 3 ≠ 1) :
    (curve27 (ZMod p)).frobeniusTrace = 0 := by
  have h1 := rung_one p
  rw [rung_of_mod_three 1 h, ← frobeniusTrace_curve27_eq_coeff p] at h1
  omega

theorem planePowerCoeff_curve27_inert (n q p : ℕ) [Fact p.Prime] (h : p % 3 ≠ 1) :
    planePowerCoeff n (2 * q) (curve27 (ZMod p)).frobeniusTrace p = (n.choose q : ℤ) * (p : ℤ) ^ q := by
  rw [frobeniusTrace_curve27_inert p h, planePowerCoeff_inert_even]

/-! ### The point count -/

/-- `Σ (−1)ᵏ tr(Frob | Hᵏ(E_iⁿ)) = #E_i(𝔽_p)ⁿ` (Künneth by hand; here: the alternating sum of the
coefficients at `(a_p, p)`). -/
theorem sum_planePowerCoeff_curve32 (n p : ℕ) [Fact p.Prime] :
    ∑ k ∈ range (2 * n + 1), (-1) ^ k * planePowerCoeff n k (curve32 (ZMod p)).frobeniusTrace p =
      ((curve32 (ZMod p)).pointCount : ℤ) ^ n := by
  rw [sum_planePowerCoeff, WeierstrassCurve.frobeniusTrace_def, Nat.card_zmod]
  congr 1
  ring

theorem sum_planePowerCoeff_curve27 (n p : ℕ) [Fact p.Prime] :
    ∑ k ∈ range (2 * n + 1), (-1) ^ k * planePowerCoeff n k (curve27 (ZMod p)).frobeniusTrace p =
      ((curve27 (ZMod p)).pointCount : ℤ) ^ n := by
  rw [sum_planePowerCoeff, WeierstrassCurve.frobeniusTrace_def, Nat.card_zmod]
  congr 1
  ring

end TauTrack.LatticeLadder
