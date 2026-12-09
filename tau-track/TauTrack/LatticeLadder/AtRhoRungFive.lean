module

public import TauTrack.LatticeLadder.AtRhoRungFour

/-!
# The fifth rung at `ρ` on the two planes of the curve, and `b = a(x³) − c(x³)`

Towards `Σ_{α ∈ 1 + 3ℤ[ω]} α⁵·q^{N(α)} = η(3z)²η(9z)²·(9E₄(9z) − E₄(3z))/8` (checked by
`scripts/numerics/s56_rung_56.py`; not proved here). What is proved:

* `hecke_planes`: any sum over the points `α = (A + B√−27)/2` of norm `N` is a sum over two planes,
  `A, B` even and `A, B` odd: the planes of `η(3z)²η(9z)² = A₁(x)φ(x⁹) − ½x²A₂(x)ψ(x⁹)`, `x = q³`.
* `rung_five_planes`: the quintic weight. `α⁵ + ᾱ⁵ = A(A⁴ − 270A²B² + 3645B⁴)/16`
  (`sixteen_mul_tr_five`) is linear on the first axis times a polynomial of degree 2 in the two
  exponents: the second bracket of the two series whose product is the first rung.
* `coeff_quinticSeries`: **`rung 5 (3n + 1) = [xⁿ] quinticSeries`**, where `quinticSeries` is that
  bracket, written with `θ = x·d/dx` on `A₁`, `A₂`, `φ(x⁹)`, `ψ(x⁹)`.
* `pent_cube_dissect`: **`P³ = P(x³)·a(x³) − 3x·P(x⁹)³`**, that is `b(x) = a(x³) − c(x³)` for the
  Borweins' `a = Θ_hex`, `b = P³/P₃`, `c = 3x^{1/3}P₃³/P`: Jacobi's series `Σ(−1)^k k x^{k(k−1)/2}`
  sorted by `k mod 3`.

S56 stage 1(c), `k = 5` (the unpublished plan of S56), 28 Nov 2026.
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### The two planes of the lattice `1 + 3ℤ[ω]` -/

/-- **A sum over the points of norm `N` is a sum over two planes.** -/
theorem hecke_planes (N : ℕ) (f : ℤ × ℤ → ℤ) :
    ∑ᶠ v ∈ heckeFibre N, f v =
      ∑ᶠ v ∈ {v : ℤ × ℤ | (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2 = N},
          f (2 * (3 * v.1 + 1), 2 * v.2) +
        ∑ᶠ v ∈ {v : ℤ × ℤ | (6 * v.1 + 1) ^ 2 + 27 * (2 * v.2 + 1) ^ 2 = 4 * N},
          f (-(6 * v.1 + 1), 2 * v.2 + 1) := by
  have hHf := heckeFibre_finite (N : ℤ)
  have b1 : ∑ᶠ v ∈ heckeFibre N ∩ {v | v.1 % 2 = 0}, f v =
      ∑ᶠ v ∈ {v : ℤ × ℤ | (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2 = N},
        f (2 * (3 * v.1 + 1), 2 * v.2) := by
    symm
    refine finsum_mem_bij (fun v ↦ (2 * (3 * v.1 + 1), 2 * v.2))
      (fun v ↦ ((v.1 / 2 - 1) / 3, v.2 / 2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨n, t⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨n, rfl⟩ : ∃ n, A = 2 * (3 * n + 1) := ⟨(A / 2 - 1) / 3, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, B = 2 * t := ⟨B / 2, by omega⟩
      rw [show (2 * (3 * n + 1) / 2 - 1) / 3 = n by omega, show 2 * t / 2 = t by omega]
      linarith
    · rintro ⟨n, t⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨hv, h3⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      simp only [Prod.mk.injEq]; omega
  have b2 : ∑ᶠ v ∈ heckeFibre N ∩ {v | v.1 % 2 = 1}, f v =
      ∑ᶠ v ∈ {v : ℤ × ℤ | (6 * v.1 + 1) ^ 2 + 27 * (2 * v.2 + 1) ^ 2 = 4 * N},
        f (-(6 * v.1 + 1), 2 * v.2 + 1) := by
    symm
    refine finsum_mem_bij (fun v ↦ (-(6 * v.1 + 1), 2 * v.2 + 1))
      (fun v ↦ ((-v.1 - 1) / 6, (v.2 - 1) / 2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨n, w⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨n, rfl⟩ : ∃ n, A = -(6 * n + 1) := ⟨(-A - 1) / 6, by omega⟩
      obtain ⟨w, rfl⟩ : ∃ w, B = 2 * w + 1 := ⟨(B - 1) / 2, by omega⟩
      rw [show (-(-(6 * n + 1)) - 1) / 6 = n by omega, show (2 * w + 1 - 1) / 2 = w by omega]
      linarith
    · rintro ⟨n, w⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨hv, h3⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      simp only [Prod.mk.injEq]; omega
  have s := finsum_mem_split2 hHf (fun v ↦ v.1) f
  beta_reduce at s
  rw [s, b1, b2]

/-! ### The quintic weight -/

/-- `α⁵ + ᾱ⁵ = A(A⁴ − 270A²B² + 3645B⁴)/16` for `α = (A + B√−27)/2`. -/
theorem sixteen_mul_tr_five {A B N : ℤ} (h : A ^ 2 + 27 * B ^ 2 = 4 * N) :
    16 * tr 5 A N = A * (A ^ 4 - 270 * A ^ 2 * B ^ 2 + 3645 * B ^ 4) := by
  simp only [tr]
  linear_combination (-20 * A * N + 15 * A ^ 3 - 135 * A * B ^ 2) * h

/-- **The quintic rung on the two planes of the curve.** -/
theorem rung_five_planes (n : ℕ) :
    rung 5 (3 * n + 1) =
      ∑ᶠ v ∈ {v : ℤ × ℤ | a1e v.1 + 9 * Lattice.sq v.2 = n},
          2 * (3 * v.1 + 1) * (9 * a1e v.1 ^ 2 + 6 * a1e v.1 + 1 -
            90 * a1e v.1 * (9 * Lattice.sq v.2) - 30 * (9 * Lattice.sq v.2) +
            45 * (9 * Lattice.sq v.2) ^ 2) +
        ∑ᶠ v ∈ {v : ℤ × ℤ | 2 + (a2e v.1 + 9 * ob v.2) = n},
          -((6 * v.1 + 1) * (9 * a2e v.1 ^ 2 - 90 * a2e v.1 * (9 * ob v.2) +
            45 * (9 * ob v.2) ^ 2 - 201 * a2e v.1 + 195 * (9 * ob v.2) + 211)) := by
  rw [rung, hecke_planes]
  congr 1
  · refine finsum_mem_congr ?_ ?_
    · ext v
      simp only [Set.mem_ofPred_eq]
      unfold a1e Lattice.sq
      push_cast
      constructor <;> intro h <;> linarith
    · rintro ⟨m, t⟩ hv
      simp only [Set.mem_ofPred_eq] at hv
      have h16 := sixteen_mul_tr_five (A := 2 * (3 * m + 1)) (B := 2 * t)
        (N := ((3 * n + 1 : ℕ) : ℤ)) (by
          unfold a1e Lattice.sq at hv; push_cast; linear_combination 12 * hv)
      apply mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by norm_num)
      rw [h16]
      unfold a1e Lattice.sq
      ring
  · refine finsum_mem_congr ?_ ?_
    · ext v
      simp only [Set.mem_ofPred_eq]
      unfold a2e ob
      push_cast
      constructor <;> intro h <;> linarith
    · rintro ⟨m, u⟩ hv
      simp only [Set.mem_ofPred_eq] at hv
      have h16 := sixteen_mul_tr_five (A := -(6 * m + 1)) (B := 2 * u + 1)
        (N := ((3 * n + 1 : ℕ) : ℤ)) (by
          unfold a2e ob at hv; push_cast; linear_combination 12 * hv)
      apply mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by norm_num)
      rw [h16]
      unfold a2e ob
      ring

/-- The second bracket of the two planes of the curve: with `φ₉ = φ(x⁹)`, `ψ₉ = ψ(x⁹)`,
`2[(3θ + 1)²A₁·φ₉ − 30(3θ + 1)A₁·θφ₉ + 45A₁·θ²φ₉]
  − x²[(9θ² − 201θ + 211)A₂·ψ₉ + (195 − 90θ)A₂·θψ₉ + 45A₂·θ²ψ₉]`. -/
noncomputable def quinticSeries : ℤ⟦X⟧ :=
  C 18 * (thetaD (thetaD A1) * expand 9 (by norm_num) phi) +
    C 12 * (thetaD A1 * expand 9 (by norm_num) phi) +
    C 2 * (A1 * expand 9 (by norm_num) phi) -
    C 180 * (thetaD A1 * thetaD (expand 9 (by norm_num) phi)) -
    C 60 * (A1 * thetaD (expand 9 (by norm_num) phi)) +
    C 90 * (A1 * thetaD (thetaD (expand 9 (by norm_num) phi))) -
    (C 9 * (X ^ 2 * (thetaD (thetaD A2) * expand 9 (by norm_num) psi)) -
      C 201 * (X ^ 2 * (thetaD A2 * expand 9 (by norm_num) psi)) +
      C 211 * (X ^ 2 * (A2 * expand 9 (by norm_num) psi)) -
      C 90 * (X ^ 2 * (thetaD A2 * thetaD (expand 9 (by norm_num) psi))) +
      C 195 * (X ^ 2 * (A2 * thetaD (expand 9 (by norm_num) psi))) +
      C 45 * (X ^ 2 * (A2 * thetaD (thetaD (expand 9 (by norm_num) psi)))))

/-- **The fifth rung is the second bracket of the two planes of the curve.** -/
theorem coeff_quinticSeries (n : ℕ) : coeff n quinticSeries = rung 5 (3 * n + 1) := by
  have h9s : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * Lattice.sq v := fun v ↦
    mul_nonneg (by norm_num) (sq_nonneg' v)
  have h9o : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * ob v := fun v ↦ mul_nonneg (by norm_num) (ob_nonneg v)
  have f9s := finFib_mul 9 (by norm_num) finFib_sq
  have f9o := finFib_mul 9 (by norm_num) finFib_ob
  have hF : {v : ℤ × ℤ | a1e v.1 + 9 * Lattice.sq v.2 = n}.Finite :=
    finFib_prod a1e (fun v ↦ ((9 : ℕ) : ℤ) * Lattice.sq v) a1e_nonneg h9s finFib_a1e f9s n
  have hG : {v : ℤ × ℤ | 2 + (a2e v.1 + 9 * ob v.2) = n}.Finite := by
    refine (finFib_prod a2e (fun v ↦ ((9 : ℕ) : ℤ) * ob v) a2e_nonneg h9o finFib_a2e f9o
      (n - 2)).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    linarith
  rw [rung_five_planes, quinticSeries, A1, A2, phi, psi,
    expand_ser 9 (by norm_num) _ _ sq_nonneg', expand_ser 9 (by norm_num) _ _ ob_nonneg]
  simp only [thetaD_ser]
  repeat rw [ser_mul _ _ _ _ a1e_nonneg h9s finFib_a1e f9s]
  repeat rw [ser_mul _ _ _ _ a2e_nonneg h9o finFib_a2e f9o]
  repeat rw [X_pow_mul_ser 2 _ _ (fun v ↦ add_nonneg (a2e_nonneg _) (h9o _))]
  simp only [map_add, map_sub, coeff_C_mul, coeff_ser, Nat.cast_ofNat]
  simp only [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hG]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun v _ ↦ by ring

/-! ### `b(x) = a(x³) − c(x³)` -/

theorem sg_three_mul (c : ℤ) : sg (3 * c) = sg c := by
  rw [show 3 * c = 2 * c + c by ring, sg_add, sg_two_mul, one_mul]

theorem tri_three_mul (c : ℤ) : tri (3 * c) = 3 * pen c := by
  have h1 := two_mul_tri (3 * c)
  have h2 := two_mul_pen c
  linarith

theorem tri_three_mul_sub_one (j : ℤ) : tri (3 * j - 1) = 1 + 9 * tri j := by
  have h1 := two_mul_tri (3 * j - 1)
  have h2 := two_mul_tri j
  linarith

/-- **`P³ = P(x³)·a(x³) − 3x·P(x⁹)³`**: Jacobi's series sorted by `k mod 3`. -/
theorem pent_cube_dissect :
    P ^ 3 = expand 3 (by norm_num) (P * thetaHex) -
      C 3 * (X ^ 1 * expand 9 (by norm_num) (P ^ 3)) := by
  have h3 : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * pen v := fun v ↦ mul_nonneg (by norm_num) (pen_nonneg v)
  have h9 : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * tri v := fun v ↦ mul_nonneg (by norm_num) (tri_nonneg v)
  have hJ : P ^ 3 = -ser tri (fun a ↦ sg a * a) := by rw [jac_eq, neg_neg]
  rw [pent_mul_thetaHex, hJ, pentD, pentagonalSeries_eq_ser, map_sub, map_mul, expand_C, map_neg,
    expand_ser 3 (by norm_num) _ _ pen_nonneg, expand_ser 3 (by norm_num) _ _ pen_nonneg,
    expand_ser 9 (by norm_num) _ _ tri_nonneg, mul_neg, X_pow_mul_ser 1 _ _ h9]
  ext N
  simp only [map_sub, map_neg, coeff_C_mul, coeff_ser, Nat.cast_ofNat, Nat.cast_one, mul_neg]
  have hT : {a : ℤ | tri a = N}.Finite := finFib_tri N
  have hPf : {c : ℤ | 3 * pen c = N}.Finite := finFib_mul 3 (by norm_num) finFib_pen N
  have hJf : {j : ℤ | 1 + 9 * tri j = N}.Finite := by
    refine (finFib_mul 9 (by norm_num) finFib_tri ((N : ℤ) - 1)).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    linarith
  have s := finsum_mem_split3 hT (fun a ↦ a) (fun a ↦ sg a * a)
  beta_reduce at s
  have b0 : ∑ᶠ a ∈ {a : ℤ | tri a = N} ∩ {a | a % 3 = 0}, sg a * a =
      ∑ᶠ c ∈ {c : ℤ | 3 * pen c = N}, 3 * (sg c * c) := by
    symm
    refine finsum_mem_bij (fun c ↦ 3 * c) (fun a ↦ a / 3) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hc ⊢
      exact ⟨by rw [tri_three_mul]; exact hc, by omega⟩
    · intro a ha
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨c, rfl⟩ : ∃ c, a = 3 * c := ⟨a / 3, by omega⟩
      rw [show 3 * c / 3 = c by omega, ← tri_three_mul]
      exact ha.1
    · intro c _
      show 3 * c / 3 = c
      omega
    · intro a ha
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at ha
      show 3 * (a / 3) = a
      omega
    · intro c _
      show 3 * (sg c * c) = sg (3 * c) * (3 * c)
      rw [sg_three_mul]
      ring
  have b1 : ∑ᶠ a ∈ {a : ℤ | tri a = N} ∩ {a | a % 3 = 1}, sg a * a =
      ∑ᶠ c ∈ {c : ℤ | 3 * pen c = N}, (3 * (sg c * c) - sg c) := by
    symm
    refine finsum_mem_bij (fun c ↦ 1 - 3 * c) (fun a ↦ (1 - a) / 3) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hc ⊢
      exact ⟨by rw [tri_one_sub, tri_three_mul]; exact hc, by omega⟩
    · intro a ha
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨c, rfl⟩ : ∃ c, a = 1 - 3 * c := ⟨(1 - a) / 3, by omega⟩
      rw [show (1 - (1 - 3 * c)) / 3 = c by omega, ← tri_three_mul, ← tri_one_sub]
      exact ha.1
    · intro c _
      show (1 - (1 - 3 * c)) / 3 = c
      omega
    · intro a ha
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at ha
      show 1 - 3 * ((1 - a) / 3) = a
      omega
    · intro c _
      show 3 * (sg c * c) - sg c = sg (1 - 3 * c) * (1 - 3 * c)
      rw [show 1 - 3 * c = -(3 * c) + 1 by ring, sg_add_one, sg_neg, sg_three_mul]
      ring
  have b2 : ∑ᶠ a ∈ {a : ℤ | tri a = N} ∩ {a | a % 3 = 2}, sg a * a =
      ∑ᶠ j ∈ {j : ℤ | 1 + 9 * tri j = N}, (sg j - 3 * (sg j * j)) := by
    symm
    refine finsum_mem_bij (fun j ↦ 3 * j - 1) (fun a ↦ (a + 1) / 3) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hj ⊢
      exact ⟨by rw [tri_three_mul_sub_one]; exact hj, by omega⟩
    · intro a ha
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨j, rfl⟩ : ∃ j, a = 3 * j - 1 := ⟨(a + 1) / 3, by omega⟩
      rw [show (3 * j - 1 + 1) / 3 = j by omega, ← tri_three_mul_sub_one]
      exact ha.1
    · intro j _
      show (3 * j - 1 + 1) / 3 = j
      omega
    · intro a ha
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at ha
      show 3 * ((a + 1) / 3) - 1 = a
      omega
    · intro j _
      show sg j - 3 * (sg j * j) = sg (3 * j - 1) * (3 * j - 1)
      rw [show 3 * j - 1 = -(3 * j) + 1 + 2 * (3 * j - 1) by ring, sg_add, sg_two_mul,
        sg_add_one, sg_neg, sg_three_mul]
      ring
  have z : ∑ᶠ j ∈ {j : ℤ | 1 + 9 * tri j = N}, sg j = 0 := by
    refine finsum_mem_involution hJf (fun j ↦ 1 - j) ?_ ?_ ?_
    · intro j hj
      simp only [Set.mem_ofPred_eq] at hj ⊢
      rw [tri_one_sub]; exact hj
    · intro j _
      show 1 - (1 - j) = j
      ring
    · intro j _
      show sg (1 - j) = -sg j
      rw [show 1 - j = -j + 1 by ring, sg_add_one, sg_neg]
  rw [s, b0, b1, b2]
  simp only [finsum_mem_eq_finite_toFinset_sum _ hPf, finsum_mem_eq_finite_toFinset_sum _ hJf,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at z ⊢
  linarith

end TauTrack.LatticeLadder
