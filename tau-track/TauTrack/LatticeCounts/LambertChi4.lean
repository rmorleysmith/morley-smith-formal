module

public import TauTrack.LatticeCounts.LambertChi3

/-!
# The Lambert series of `χ₋₄`

With `T = Σ_k (−1)^k x^{k(2k−1)}`, `D₄ = Σ_k (−1)^k k x^{k(2k−1)}` and
`L₄ = Σ_{N ≥ 1} (Σ_{d ∣ N} χ₋₄(d)) x^N`:

* `gaussT_mul_lamGauss`: **`T·L₄ = −D₄`**, the logarithmic derivative in `z`, at `z = 1`, of
  `∏ (1 − z x^{4n−3})(1 − z⁻¹ x^{4n−1})(1 − x^{4n}) = Σ (−1)^k z^k x^{k(2k−1)}`, taken on the finite
  triple product `Q_M` at `y = X²`, `z = −X` (as `pent_mul_lamHex` at `y = X³`).
* `gaussT_mul_expand`: **`T·P(x²) = P(x⁴)·P(x)`**, the value of the same finite product at `z = −X`:
  `T = ∏(1 − x^{2n−1})(1 − x^{4n})`.

S56 direction 4 at `i` (the unpublished plan of S56).

Batch S54 (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeCounts.Lattice

open TauTrack.CMCurves.Lattice TauTrack.CMCurves

open Triple

/-- `k(2k − 1)`, the exponents of `T`: the triangular numbers of even index. -/
def pen4 (k : ℤ) : ℤ := k * (2 * k - 1)

theorem pen4_nonneg (k : ℤ) : 0 ≤ pen4 k := by
  unfold pen4; rcases le_or_gt k 0 with h | h <;> nlinarith

theorem finFib_pen4 : FinFib pen4 := finFib_of_bound _ fun k ↦ by
  unfold pen4
  rcases le_or_gt 0 k with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (k - 1)]
  · rw [abs_of_neg h]; nlinarith

/-- `T = Σ_k (−1)^k x^{k(2k−1)}`. -/
noncomputable def gaussT : ℤ⟦X⟧ := ser pen4 sg

/-- `D₄ = Σ_k (−1)^k k x^{k(2k−1)}`. -/
noncomputable def gaussD : ℤ⟦X⟧ := ser pen4 fun k ↦ sg k * k

/-- The truncated Lambert series of `χ₋₄`. -/
noncomputable def lamFin4 (M : ℕ) : ℤ⟦X⟧ :=
  ∑ k ∈ range (M + 1), (geo (4 * k + 1) - geo (4 * k + 3))

/-- `m(2m + 1)` for `m = j − M′`, as a natural number. -/
def pd4 (M j : ℕ) : ℕ := (((j : ℤ) - (M + 1)) * (2 * ((j : ℤ) - (M + 1)) + 1)).toNat

theorem pd4_cast (M j : ℕ) :
    (pd4 M j : ℤ) = ((j : ℤ) - (M + 1)) * (2 * ((j : ℤ) - (M + 1)) + 1) := by
  unfold pd4
  refine Int.toNat_of_nonneg ?_
  rcases le_or_gt 0 ((j : ℤ) - (M + 1)) with h | h <;> nlinarith

theorem two_sqDist_add (M j : ℕ) : 2 * sqDist M j + j = (M + 1) + pd4 M j := by
  have h := pd4_cast M j
  unfold sqDist
  zify
  rw [h, sq_abs]
  ring

theorem term4_eq (M j : ℕ) (hj : j ≤ 2 * (M + 1)) :
    (X : ℤ⟦X⟧) ^ (M + 1) * ((-1) ^ j * (X ^ pd4 M j * U ((X : ℤ⟦X⟧) ^ 2) M j)) =
      E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1)) *
        ((Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)).coeff j * (-X) ^ j) := by
  have hy : ((X : ℤ⟦X⟧) ^ 2) ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hc := coeff_mul_E ((X : ℤ⟦X⟧) ^ 2) hy M j hj
  have e : (X : ℤ⟦X⟧) ^ (2 * sqDist M j) * X ^ j = X ^ (M + 1) * X ^ pd4 M j := by
    rw [← pow_add, ← pow_add, two_sqDist_add]
  have hneg : (-X : ℤ⟦X⟧) ^ j = (-1) ^ j * X ^ j := by rw [neg_pow]
  have hpow : ((X : ℤ⟦X⟧) ^ 2) ^ sqDist M j = X ^ (2 * sqDist M j) := by rw [← pow_mul]
  rw [hneg]
  rw [hpow] at hc
  linear_combination (-((-1) ^ j * X ^ j)) * hc - ((-1) ^ j * U ((X : ℤ⟦X⟧) ^ 2) M j) * e

/-- The sum `S_M = Σ_j (−1)^j X^{m(2m+1)} U_j`. -/
noncomputable def sum4 (M : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ range (2 * (M + 1) + 1), ((-1) ^ j * (X ^ pd4 M j * U ((X : ℤ⟦X⟧) ^ 2) M j))

theorem sum4_eq (M : ℕ) :
    ∑ j ∈ range (2 * (M + 1) + 1), E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1)) *
        ((Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)).coeff j * (-X) ^ j) =
      (X : ℤ⟦X⟧) ^ (M + 1) * sum4 M := by
  rw [sum4, mul_sum]
  exact sum_congr rfl fun j hj ↦ (term4_eq M j (Nat.lt_succ_iff.mp (mem_range.mp hj))).symm

/-- **The finite Lambert identity at `i`.** -/
theorem lambert_finite4 (M : ℕ) :
    ∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
        ((-1) ^ j * (X ^ pd4 M j * U ((X : ℤ⟦X⟧) ^ 2) M j)) = lamFin4 M * sum4 M := by
  have h0 := eval_eq_sum_coeff (Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have h1 := mul_eval_derivative (Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have h2 := logDeriv_Q ((X : ℤ⟦X⟧) ^ 2) (-X) (fun k ↦ geo (4 * k + 1) - geo (4 * k + 3)) (M + 1)
    (fun k _ ↦ by
      have g1 := one_sub_mul_geo (n := 4 * k + 1) (by omega)
      have g3 := one_sub_mul_geo (n := 4 * k + 3) (by omega)
      linear_combination (X * (1 - X ^ (4 * k + 3))) * g1 - (X * (1 - X ^ (4 * k + 1))) * g3)
  have hlam : ∑ k ∈ range (M + 1), (1 + (geo (4 * k + 1) - geo (4 * k + 3))) =
      ((M + 1 : ℕ) : ℤ⟦X⟧) + lamFin4 M := by
    rw [sum_add_distrib, lamFin4]; simp
  rw [hlam] at h2
  apply mul_left_cancel₀ (pow_ne_zero (M + 1) (X_ne_zero (R := ℤ)))
  calc (X : ℤ⟦X⟧) ^ (M + 1) * ∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
          ((-1) ^ j * (X ^ pd4 M j * U ((X : ℤ⟦X⟧) ^ 2) M j))
      = ∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
          (E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1)) *
            ((Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)).coeff j * (-X) ^ j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [← term4_eq M j (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
    _ = E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1)) *
          (-X * (Polynomial.derivative (Q ((X : ℤ⟦X⟧) ^ 2) (M + 1))).eval (-X) -
            ((M + 1 : ℕ) : ℤ⟦X⟧) * (Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)).eval (-X)) := by
        rw [h1, h0, mul_sum, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
    _ = lamFin4 M * ∑ j ∈ range (2 * (M + 1) + 1), E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1)) *
          ((Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)).coeff j * (-X) ^ j) := by
        rw [h2, ← mul_sum, ← h0]; ring
    _ = (X : ℤ⟦X⟧) ^ (M + 1) * (lamFin4 M * sum4 M) := by
        rw [sum4_eq]; ring

/-- The value of the finite product: `S_M = (−1)^{M′}·E·∏_{k < M′} (1 − X^{4k+1})(1 − X^{4k+3})`. -/
theorem sum4_eq_prod (M : ℕ) :
    sum4 M = (-1) ^ (M + 1) * (E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1)) *
      ∏ k ∈ range (M + 1), ((1 - X ^ (4 * k + 1)) * (1 - X ^ (4 * k + 3)))) := by
  have h0 := eval_eq_sum_coeff (Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)) (-X) (natDegree_Q_lt _ M)
  have hQ : (Q ((X : ℤ⟦X⟧) ^ 2) (M + 1)).eval (-X) =
      (-X) ^ (M + 1) * ∏ k ∈ range (M + 1), ((1 - X ^ (4 * k + 1)) * (1 - X ^ (4 * k + 3))) := by
    unfold Q
    rw [Polynomial.eval_prod]
    have hf : ∀ k ∈ range (M + 1), Polynomial.eval (-X)
        ((1 + Polynomial.C (((X : ℤ⟦X⟧) ^ 2) ^ (2 * k + 1)) * Polynomial.X) *
          (Polynomial.X + Polynomial.C (((X : ℤ⟦X⟧) ^ 2) ^ (2 * k + 1)))) =
        (-X) * ((1 - X ^ (4 * k + 1)) * (1 - X ^ (4 * k + 3))) := by
      intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    rw [prod_congr rfl hf, prod_mul_distrib, prod_const, card_range]
  apply mul_left_cancel₀ (pow_ne_zero (M + 1) (X_ne_zero (R := ℤ)))
  rw [← sum4_eq, ← mul_sum, ← h0, hQ, neg_pow]
  ring

/-! ### Coefficients below `M` -/

theorem coeff_term4 (M j d : ℕ) (hj : j ≤ 2 * (M + 1)) (hd : d ≤ M) :
    coeff d ((X : ℤ⟦X⟧) ^ pd4 M j * U ((X : ℤ⟦X⟧) ^ 2) M j) = if pd4 M j = d then 1 else 0 := by
  obtain ⟨c, hc⟩ := dvd_U_sub_one ((X : ℤ⟦X⟧) ^ 2) M j
  have hsplit : (X : ℤ⟦X⟧) ^ pd4 M j * U ((X : ℤ⟦X⟧) ^ 2) M j =
      X ^ pd4 M j + X ^ (pd4 M j + 4 * (min j (2 * (M + 1) - j) + 1)) * c := by
    rw [pow_add]
    linear_combination (X : ℤ⟦X⟧) ^ pd4 M j * hc
  have hbig : ¬ pd4 M j + 4 * (min j (2 * (M + 1) - j) + 1) ≤ d := by
    intro hle
    have hp := pd4_cast M j
    rcases Nat.le_total j (M + 1) with h | h
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, M + 1 = j + t := ⟨M + 1 - j, by omega⟩
      have hm : min j (2 * (M + 1) - j) = j := by omega
      rw [hm] at hle
      have h2 : (M : ℤ) + 1 = j + t := by exact_mod_cast ht
      have hp' : (pd4 M j : ℤ) = (t : ℤ) * (2 * t - 1) := by
        rw [hp, show (j : ℤ) - (M + 1) = -t by linarith]; ring
      have h1 : (pd4 M j : ℤ) + 4 * ((j : ℤ) + 1) ≤ M := by exact_mod_cast hle.trans hd
      nlinarith [sq_nonneg ((t : ℤ) - 1), Int.natCast_nonneg t, Int.natCast_nonneg j]
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, j = M + 1 + t := ⟨j - (M + 1), by omega⟩
      have hm : min j (2 * (M + 1) - j) = 2 * (M + 1) - j := by omega
      rw [hm] at hle
      have h2 : (j : ℤ) = M + 1 + t := by exact_mod_cast ht
      have hp' : (pd4 M j : ℤ) = (t : ℤ) * (2 * t + 1) := by
        rw [hp, show (j : ℤ) - (M + 1) = t by linarith]
      have h1 : (pd4 M j : ℤ) + 4 * ((M : ℤ) + 1 - t + 1) ≤ M := by
        have : pd4 M j + 4 * (M + 1 - t + 1) ≤ M := by
          have : 2 * (M + 1) - j = M + 1 - t := by omega
          rw [this] at hle; exact hle.trans hd
        have ht' : t ≤ M + 1 := by omega
        zify [ht'] at this
        linarith
      nlinarith [sq_nonneg ((t : ℤ) - 1), Int.natCast_nonneg t, Int.natCast_nonneg M]
  rw [hsplit, map_add, coeff_X_pow, coeff_X_pow_mul', if_neg hbig, add_zero]
  by_cases h : pd4 M j = d
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' ↦ h h'.symm), if_neg h]

theorem pd4_fibre (M d : ℕ) (hd : d ≤ M) (w : ℤ → ℤ) :
    (∑ j ∈ range (2 * (M + 1) + 1),
      if pd4 M j = d then w ((j : ℤ) - (M + 1)) * (-1) ^ j else 0) =
      (-1) ^ (M + 1) * ∑ᶠ k ∈ {k : ℤ | pen4 k = d}, sg k * w (-k) := by
  have hfin : {k : ℤ | pen4 k = d}.Finite := finFib_pen4 d
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← sum_filter, mul_sum]
  refine sum_nbij' (fun j ↦ (M + 1 : ℤ) - j) (fun k ↦ ((M + 1 : ℤ) - k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    unfold pen4
    rw [← hj.2, pd4_cast]
    ring
  · intro k hk
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    simp only [mem_filter, mem_range]
    unfold pen4 at hk
    have hb1 : k ≤ M + 1 := by nlinarith
    have hb2 : -(M + 1 : ℤ) ≤ k := by nlinarith
    have hj : (((M + 1 : ℤ) - k).toNat : ℤ) = M + 1 - k := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_⟩
    have : (pd4 M ((M + 1 : ℤ) - k).toNat : ℤ) = d := by
      rw [pd4_cast, hj, ← hk]; ring
    exact_mod_cast this
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp
  · intro k hk
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    unfold pen4 at hk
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

/-- `χ₋₄` on the natural numbers. -/
def chi4 (d : ℕ) : ℤ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

/-- The Lambert series `L₄ = Σ_{N ≥ 1} (Σ_{d ∣ N} χ₋₄(d)) x^N`. -/
noncomputable def lamGauss : ℤ⟦X⟧ := mk fun N ↦ ∑ d ∈ N.divisors, chi4 d

theorem sum_divisors_mod_four {N M r : ℕ} (hr : r = 1 ∨ r = 3) (hN : N ≠ 0) (hNM : N ≤ M) :
    (∑ k ∈ range (M + 1), if (4 * k + r) ∣ N then (1 : ℤ) else 0) =
      ∑ d ∈ N.divisors, if d % 4 = r then (1 : ℤ) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun k ↦ 4 * k + r) (fun d ↦ (d - r) / 4) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hk.2, hN⟩, by omega⟩
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    simp only [mem_filter, mem_range]
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd.1.1
    have : 4 * ((d - r) / 4) + r = d := by omega
    exact ⟨by omega, by rw [this]; exact hd.1.1⟩
  · intro k _
    show (4 * k + r - r) / 4 = k
    omega
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    show 4 * ((d - r) / 4) + r = d
    omega

theorem coeff_lamFin4 (M i : ℕ) (hi : i ≤ M) : coeff i (lamFin4 M) = coeff i lamGauss := by
  rw [lamFin4, map_sum, lamGauss, coeff_mk]
  simp only [map_sub, coeff_geo]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have h1 : ∀ k : ℕ, (4 * k + 1 ∣ i ∧ i ≠ 0) ↔ (4 * k + 1) ∣ i :=
      fun k ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    have h3 : ∀ k : ℕ, (4 * k + 3 ∣ i ∧ i ≠ 0) ↔ (4 * k + 3) ∣ i :=
      fun k ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    simp only [h1, h3]
    rw [sum_sub_distrib, sum_divisors_mod_four (Or.inl rfl) hi0.ne' hi,
      sum_divisors_mod_four (Or.inr rfl) hi0.ne' hi, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    unfold chi4
    split_ifs <;> first | rfl | omega

/-- Below `M`, the sum `S_M` is `(−1)^{M′}·T`. -/
theorem coeff_sum4 (M d : ℕ) (hd : d ≤ M) :
    coeff d (sum4 M) = (-1) ^ (M + 1) * coeff d gaussT := by
  have hm : ∀ j : ℕ, ((-1 : ℤ⟦X⟧) ^ j) = C ((-1 : ℤ) ^ j) := fun j ↦ by simp
  rw [sum4, map_sum, gaussT, coeff_ser]
  have := pd4_fibre M d hd (fun _ ↦ 1)
  simp only [mul_one, one_mul] at this
  rw [← this]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [hm, coeff_C_mul, coeff_term4 M j d (Nat.lt_succ_iff.mp (mem_range.mp hj)) hd]
  split_ifs <;> simp

/-- **`T·L₄ = −D₄`.** -/
theorem gaussT_mul_lamGauss : gaussT * lamGauss = -gaussD := by
  have hc : ∀ v : ℤ, ((v : ℤ) : ℤ⟦X⟧) = C v := fun v ↦ (eq_intCast (C : ℤ →+* ℤ⟦X⟧) _).symm
  have hm : ∀ j : ℕ, ((-1 : ℤ⟦X⟧) ^ j) = C ((-1 : ℤ) ^ j) := fun j ↦ by simp
  have hW : ∀ M d : ℕ, d ≤ M →
      coeff d (∑ j ∈ range (2 * (M + 1) + 1), (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) *
        ((-1) ^ j * (X ^ pd4 M j * U ((X : ℤ⟦X⟧) ^ 2) M j))) =
      -((-1) ^ (M + 1) * coeff d gaussD) := by
    intro M d hd
    rw [map_sum, gaussD, coeff_ser]
    have := pd4_fibre M d hd (fun m ↦ m)
    have hneg : ∑ᶠ k ∈ {k : ℤ | pen4 k = d}, sg k * -k =
        -∑ᶠ k ∈ {k : ℤ | pen4 k = d}, sg k * k := by
      rw [← neg_one_mul, mul_finsum_mem]
      exact finsum_mem_congr rfl fun k _ ↦ by ring
    rw [hneg] at this
    rw [← mul_neg, ← this]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hc, hm, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_term4 M j d (Nat.lt_succ_iff.mp (mem_range.mp hj)) hd]
    split_ifs <;> simp
  ext d
  have h := congrArg (coeff d) (lambert_finite4 d)
  rw [hW d d le_rfl, coeff_mul] at h
  have h' : ∑ p ∈ antidiagonal d, coeff p.1 (lamFin4 d) * coeff p.2 (sum4 d) =
      (-1) ^ (d + 1) * coeff d (lamGauss * gaussT) := by
    rw [coeff_mul, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp' := mem_antidiagonal.mp hp
    rw [coeff_lamFin4 d p.1 (by omega), coeff_sum4 d p.2 (by omega)]
    ring
  rw [h'] at h
  have h1 : ((-1 : ℤ) ^ (d + 1)) * (-1) ^ (d + 1) = 1 := by rw [← mul_pow]; simp
  have := congrArg (fun t ↦ (-1 : ℤ) ^ (d + 1) * t) h
  beta_reduce at this
  rw [mul_comm, map_neg]
  linear_combination -this - (coeff d gaussD + coeff d (lamGauss * gaussT)) * h1

/-- **`T·P(x²) = P(x⁴)·P(x)`**: `T = ∏(1 − x^{2n−1})(1 − x^{4n})`. -/
theorem gaussT_mul_expand :
    gaussT * expand 2 two_ne_zero (pentagonalSeries ℤ) =
      expand 4 (by norm_num) (pentagonalSeries ℤ) * pentagonalSeries ℤ := by
  rw [← sub_eq_zero]
  ext d
  rw [map_zero]
  refine (X_pow_dvd_iff.mp ?_) d (Nat.lt_succ_self d)
  set M := d
  set I : Ideal ℤ⟦X⟧ := Ideal.span {(X : ℤ⟦X⟧) ^ (M + 1)} with hI
  set π := Ideal.Quotient.mk I with hπ
  have key : ∀ {a b : ℤ⟦X⟧} {n : ℕ}, M + 1 ≤ n → (X : ℤ⟦X⟧) ^ n ∣ a - b → π a = π b := by
    intro a b n hn h
    rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ hn).trans h
  -- the three truncations
  have hE4 : (E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1))) =
      ∏ k ∈ range (2 * (M + 1)), (1 - X ^ (4 * (k + 1)) : ℤ⟦X⟧) := by
    unfold E
    refine prod_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]; congr 2; ring
  have hodd : (∏ k ∈ range (M + 1), ((1 - X ^ (4 * k + 1)) * (1 - X ^ (4 * k + 3)) : ℤ⟦X⟧)) *
      ∏ k ∈ range (2 * (M + 1)), (1 - X ^ (2 * (k + 1)) : ℤ⟦X⟧) =
      ∏ k ∈ range (2 * (2 * (M + 1))), (1 - X ^ (k + 1) : ℤ⟦X⟧) := by
    have hA : ∏ k ∈ range (2 * (M + 1)), (1 - X ^ (2 * k + 1) : ℤ⟦X⟧) =
        ∏ k ∈ range (M + 1), ((1 - X ^ (4 * k + 1)) * (1 - X ^ (4 * k + 3)) : ℤ⟦X⟧) := by
      rw [prod_range_two_mul (fun k ↦ (1 - X ^ (2 * k + 1) : ℤ⟦X⟧)) (M + 1)]
      refine prod_congr rfl fun k _ ↦ ?_
      congr 3 <;> ring
    rw [prod_range_two_mul (fun k ↦ (1 - X ^ (k + 1) : ℤ⟦X⟧)) (2 * (M + 1)), ← hA,
      ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  have a4 : π (expand 4 (by norm_num) (pentagonalSeries ℤ)) =
      π (E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1))) := by
    rw [hE4]; exact key (by omega) (expand_pent_trunc 4 (by norm_num) (2 * (M + 1)))
  have a2 : π (expand 2 two_ne_zero (pentagonalSeries ℤ)) =
      π (∏ k ∈ range (2 * (M + 1)), (1 - X ^ (2 * (k + 1)) : ℤ⟦X⟧)) :=
    key (by omega) (expand_pent_trunc 2 two_ne_zero (2 * (M + 1)))
  have a1 : π (pentagonalSeries ℤ) =
      π (∏ k ∈ range (2 * (2 * (M + 1))), (1 - X ^ (k + 1) : ℤ⟦X⟧)) :=
    key (by omega) (pent_trunc (2 * (2 * (M + 1))))
  have aT : π gaussT = π (C ((-1 : ℤ) ^ (M + 1)) * sum4 M) := by
    refine key le_rfl ?_
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_C_mul, coeff_sum4 M m (by omega), ← mul_assoc, ← mul_pow]
    simp
  have hgoal : π (gaussT * expand 2 two_ne_zero (pentagonalSeries ℤ)) =
      π (expand 4 (by norm_num) (pentagonalSeries ℤ) * pentagonalSeries ℤ) := by
    rw [map_mul, map_mul, aT, a2, a4, a1, ← hodd, sum4_eq_prod, ← map_mul, ← map_mul]
    congr 1
    have h1 : (C ((-1 : ℤ) ^ (M + 1)) : ℤ⟦X⟧) * (-1) ^ (M + 1) = 1 := by
      rw [map_pow, map_neg, map_one, ← mul_pow]; simp
    linear_combination (E ((X : ℤ⟦X⟧) ^ 2) (2 * (M + 1)) *
      (∏ k ∈ range (M + 1), ((1 - X ^ (4 * k + 1)) * (1 - X ^ (4 * k + 3)) : ℤ⟦X⟧)) *
      ∏ k ∈ range (2 * (M + 1)), (1 - X ^ (2 * (k + 1)) : ℤ⟦X⟧)) * h1
  rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at hgoal
  exact hgoal

end TauTrack.LatticeCounts.Lattice
