module

public import TauTrack.LatticeLadder.LambertChi3Square

/-!
# The fourth rung at `ρ` is the curve times `a³`

`rung_four`: **`Σ_{α ∈ 1 + 3ℤ[ω]} α⁴·q^{N(α)} = η(3z)²η(9z)²·Θ_hex(3z)³`** (as
`rung 4 N = 2·[q^N] eta27CubeSeries`).

With `x = q³`, `a = Θ_hex(x)`, `P₃ = P(x³)`, and `B(f, g) = f·θg − θf·g`:

* `rung_four_planes`: the quartic weight. For `α = (A + 3B√−3)/2` put `ωα = (X′ + Y′√−3)/2`,
  `X′ = (A + 9B)/2`, `Y′ = (A − 3B)/2`. Then `α⁴ + ᾱ⁴ = −X′Y′(X′² − 3Y′²)` up to a term odd in `B`,
  which cancels on the fibre. The weight is odd in both coordinates of two orthogonal axes: a cube on
  one axis times a linear weight on the other. So the rung is the bracket of the two series of
  linear weight that give the second rung as their product:
  `F₄/q = 2A₂A₂′ + 12·B(A₂, A₂′) + x·(32A₁A₁′ + 48·B(A₁, A₁′))`, `A′ = A(x³)`.
* `hex_harmonic`: `2B(φ, φ₃) + x·(2B(ψ, ψ₃) + ψψ₃) = 0`. The sum of `X² − 3Y²` over the points of
  norm `N` of the hexagonal lattice is `0`, by the rotation by `ω` (`hex_rot`).
* `pent_hex_sq` (`LatticeLadder/LambertChi3Square.lean`): `P·P₃·a² = P·P₃ + 12·B(P, P₃)`.

With `A₂ = P²φ`, `2A₁ = P²ψ` the Leibniz rule gives
`F₄/q = 2P²P₃²·a + 24·P·P₃·B(P, P₃)·a = 2P²P₃²·a³` (`quartic_combination`).

S56 stage 1(c), `k = 4` (the unpublished plan of S56), 28 Nov 2026.
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### The harmonic quadratic weight on the hexagonal lattice -/

theorem hexFibre_finite (N : ℤ) : {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * N}.Finite := by
  refine ((Set.finite_Icc (-(4 * N)) (4 * N)).prod (Set.finite_Icc (-(4 * N)) (4 * N))).subset ?_
  rintro ⟨A, B⟩ hv
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg (B - 1), sq_nonneg (B + 1),
      sq_nonneg A, sq_nonneg B]

/-- **The rotation by `ω`**: the sum of `X² − 3Y²` over the points of norm `N` is `0`. -/
theorem hex_rot (N : ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * N}, (v.1 ^ 2 - 3 * v.2 ^ 2) = 0 := by
  set K := {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * N} with hK
  have hKf : K.Finite := hexFibre_finite N
  have m1 : ∀ v ∈ K, ((-v.1 - 3 * v.2) / 2, (v.1 - v.2) / 2) ∈ K := by
    rintro ⟨X, Y⟩ hv
    simp only [hK, Set.mem_ofPred_eq] at hv ⊢
    have hp := parity_of_norm_three hv
    obtain ⟨j, rfl⟩ : ∃ j, X = Y + 2 * j := ⟨(X - Y) / 2, by omega⟩
    rw [show (-(Y + 2 * j) - 3 * Y) / 2 = -2 * Y - j by omega,
      show (Y + 2 * j - Y) / 2 = j by omega]
    linear_combination hv
  have m2 : ∀ v ∈ K, ((-v.1 + 3 * v.2) / 2, (-v.1 - v.2) / 2) ∈ K := by
    rintro ⟨X, Y⟩ hv
    simp only [hK, Set.mem_ofPred_eq] at hv ⊢
    have hp := parity_of_norm_three hv
    obtain ⟨j, rfl⟩ : ∃ j, X = Y + 2 * j := ⟨(X - Y) / 2, by omega⟩
    rw [show (-(Y + 2 * j) + 3 * Y) / 2 = Y - j by omega,
      show (-(Y + 2 * j) - Y) / 2 = -Y - j by omega]
    linear_combination hv
  have i1 : ∀ v ∈ K, (fun v : ℤ × ℤ ↦ ((-v.1 + 3 * v.2) / 2, (-v.1 - v.2) / 2))
      ((-v.1 - 3 * v.2) / 2, (v.1 - v.2) / 2) = v := by
    rintro ⟨X, Y⟩ hv
    simp only [hK, Set.mem_ofPred_eq] at hv
    have hp := parity_of_norm_three hv
    simp only [Prod.mk.injEq]; omega
  have i2 : ∀ v ∈ K, (fun v : ℤ × ℤ ↦ ((-v.1 - 3 * v.2) / 2, (v.1 - v.2) / 2))
      ((-v.1 + 3 * v.2) / 2, (-v.1 - v.2) / 2) = v := by
    rintro ⟨X, Y⟩ hv
    simp only [hK, Set.mem_ofPred_eq] at hv
    have hp := parity_of_norm_three hv
    simp only [Prod.mk.injEq]; omega
  have r1 : ∑ᶠ v ∈ K, (((-v.1 - 3 * v.2) / 2) ^ 2 - 3 * ((v.1 - v.2) / 2) ^ 2) =
      ∑ᶠ v ∈ K, (v.1 ^ 2 - 3 * v.2 ^ 2) :=
    finsum_mem_bij (fun v ↦ ((-v.1 - 3 * v.2) / 2, (v.1 - v.2) / 2))
      (fun v ↦ ((-v.1 + 3 * v.2) / 2, (-v.1 - v.2) / 2)) m1 m2 i1 i2 fun _ _ ↦ rfl
  have r2 : ∑ᶠ v ∈ K, (((-v.1 + 3 * v.2) / 2) ^ 2 - 3 * ((-v.1 - v.2) / 2) ^ 2) =
      ∑ᶠ v ∈ K, (v.1 ^ 2 - 3 * v.2 ^ 2) :=
    finsum_mem_bij (fun v ↦ ((-v.1 + 3 * v.2) / 2, (-v.1 - v.2) / 2))
      (fun v ↦ ((-v.1 - 3 * v.2) / 2, (v.1 - v.2) / 2)) m2 m1 i2 i1 fun _ _ ↦ rfl
  have hpt : ∀ v ∈ K, (v.1 ^ 2 - 3 * v.2 ^ 2) +
      (((-v.1 - 3 * v.2) / 2) ^ 2 - 3 * ((v.1 - v.2) / 2) ^ 2) +
      (((-v.1 + 3 * v.2) / 2) ^ 2 - 3 * ((-v.1 - v.2) / 2) ^ 2) = 0 := by
    rintro ⟨X, Y⟩ hv
    simp only [hK, Set.mem_ofPred_eq] at hv
    have hp := parity_of_norm_three hv
    obtain ⟨j, rfl⟩ : ∃ j, X = Y + 2 * j := ⟨(X - Y) / 2, by omega⟩
    simp only
    rw [show (-(Y + 2 * j) - 3 * Y) / 2 = -2 * Y - j by omega,
      show (Y + 2 * j - Y) / 2 = j by omega,
      show (-(Y + 2 * j) + 3 * Y) / 2 = Y - j by omega,
      show (-(Y + 2 * j) - Y) / 2 = -Y - j by omega]
    ring
  have h3 := finsum_mem_congr (rfl : K = K) hpt
  rw [finsum_mem_zero, finsum_mem_add_distrib hKf, finsum_mem_add_distrib hKf, r1, r2] at h3
  linarith

/-- The points of norm `N` of the hexagonal lattice, by the parity of the coordinates. -/
theorem hex_split (N : ℕ) (f : ℤ × ℤ → ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * (N : ℤ)}, f v =
      ∑ᶠ v ∈ {v : ℤ × ℤ | Lattice.sq v.1 + 3 * Lattice.sq v.2 = N}, f (2 * v.1, 2 * v.2) +
        ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (ob v.1 + 3 * ob v.2) = N}, f (2 * v.1 + 1, 2 * v.2 + 1) := by
  set K := {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * (N : ℤ)} with hK
  have hKf : K.Finite := hexFibre_finite N
  have s := finsum_mem_split2 hKf (fun v ↦ v.1) f
  beta_reduce at s
  rw [s]
  congr 1
  · symm
    refine finsum_mem_bij (fun v ↦ (2 * v.1, 2 * v.2)) (fun v ↦ (v.1 / 2, v.2 / 2)) ?_ ?_ ?_ ?_
      fun _ _ ↦ rfl
    · rintro ⟨t, s⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold Lattice.sq at hv
      exact ⟨by linarith, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨t, rfl⟩ : ∃ t, A = 2 * t := ⟨A / 2, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, B = 2 * s := ⟨B / 2, by omega⟩
      rw [show 2 * t / 2 = t by omega, show 2 * s / 2 = s by omega]
      unfold Lattice.sq
      linarith
    · rintro ⟨t, s⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      simp only [Prod.mk.injEq]; omega
  · symm
    refine finsum_mem_bij (fun v ↦ (2 * v.1 + 1, 2 * v.2 + 1))
      (fun v ↦ ((v.1 - 1) / 2, (v.2 - 1) / 2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨u, w⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold ob at hv
      exact ⟨by linarith, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨u, rfl⟩ : ∃ u, A = 2 * u + 1 := ⟨(A - 1) / 2, by omega⟩
      obtain ⟨w, rfl⟩ : ∃ w, B = 2 * w + 1 := ⟨(B - 1) / 2, by omega⟩
      rw [show (2 * u + 1 - 1) / 2 = u by omega, show (2 * w + 1 - 1) / 2 = w by omega]
      unfold ob
      linarith
    · rintro ⟨u, w⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      simp only [Prod.mk.injEq]; omega

/-- **`2B(φ, φ₃) + x·(2B(ψ, ψ₃) + ψψ₃) = 0`**: the harmonic quadratic weight sums to zero on the
hexagonal lattice. -/
theorem hex_harmonic :
    C 2 * (phi * thetaD (expand 3 (by norm_num) phi) -
        thetaD phi * expand 3 (by norm_num) phi) +
      X * (C 2 * (psi * thetaD (expand 3 (by norm_num) psi) -
        thetaD psi * expand 3 (by norm_num) psi) + psi * expand 3 (by norm_num) psi) = 0 := by
  have h3s : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * Lattice.sq v := fun v ↦
    mul_nonneg (by norm_num) (sq_nonneg' v)
  have h3o : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * ob v := fun v ↦ mul_nonneg (by norm_num) (ob_nonneg v)
  have hdist : ∀ a b c : ℤ⟦X⟧, X * (C 2 * (a - b) + c) =
      C 2 * (X ^ 1 * a - X ^ 1 * b) + X ^ 1 * c := fun a b c ↦ by ring
  rw [phi, psi, expand_ser 3 (by norm_num) _ _ sq_nonneg',
    expand_ser 3 (by norm_num) _ _ ob_nonneg, thetaD_ser, thetaD_ser, thetaD_ser, thetaD_ser,
    ser_mul _ _ _ _ sq_nonneg' h3s finFib_sq (finFib_mul 3 (by norm_num) finFib_sq),
    ser_mul _ _ _ _ sq_nonneg' h3s finFib_sq (finFib_mul 3 (by norm_num) finFib_sq),
    ser_mul _ _ _ _ ob_nonneg h3o finFib_ob (finFib_mul 3 (by norm_num) finFib_ob),
    ser_mul _ _ _ _ ob_nonneg h3o finFib_ob (finFib_mul 3 (by norm_num) finFib_ob),
    ser_mul _ _ _ _ ob_nonneg h3o finFib_ob (finFib_mul 3 (by norm_num) finFib_ob),
    hdist, X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (ob_nonneg _) (h3o _)),
    X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (ob_nonneg _) (h3o _)),
    X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (ob_nonneg _) (h3o _))]
  ext N
  simp only [map_add, map_sub, coeff_C_mul, coeff_ser, map_zero, Nat.cast_ofNat, Nat.cast_one,
    one_mul, mul_one]
  have hF0 : {v : ℤ × ℤ | Lattice.sq v.1 + 3 * Lattice.sq v.2 = N}.Finite :=
    finFib_prod Lattice.sq (fun v ↦ ((3 : ℕ) : ℤ) * Lattice.sq v) sq_nonneg' h3s finFib_sq
      (finFib_mul 3 (by norm_num) finFib_sq) N
  have hF1 : {v : ℤ × ℤ | 1 + (ob v.1 + 3 * ob v.2) = N}.Finite := by
    refine (finFib_prod ob (fun v ↦ ((3 : ℕ) : ℤ) * ob v) ob_nonneg h3o finFib_ob
      (finFib_mul 3 (by norm_num) finFib_ob) (N - 1)).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    linarith
  have hK := hex_rot N
  rw [hex_split N (fun v ↦ v.1 ^ 2 - 3 * v.2 ^ 2)] at hK
  have e0 : ∑ᶠ v ∈ {v : ℤ × ℤ | Lattice.sq v.1 + 3 * Lattice.sq v.2 = N},
      ((2 * v.1) ^ 2 - 3 * (2 * v.2) ^ 2) =
      4 * ∑ᶠ v ∈ {v : ℤ × ℤ | Lattice.sq v.1 + 3 * Lattice.sq v.2 = N}, Lattice.sq v.1 -
        4 * ∑ᶠ v ∈ {v : ℤ × ℤ | Lattice.sq v.1 + 3 * Lattice.sq v.2 = N},
          3 * Lattice.sq v.2 := by
    rw [mul_finsum_mem, mul_finsum_mem, ← finsum_mem_sub_distrib _ _ hF0]
    exact finsum_mem_congr rfl fun v _ ↦ by unfold Lattice.sq; ring
  have e1 : ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (ob v.1 + 3 * ob v.2) = N},
      ((2 * v.1 + 1) ^ 2 - 3 * (2 * v.2 + 1) ^ 2) =
      4 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (ob v.1 + 3 * ob v.2) = N}, ob v.1 -
        4 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (ob v.1 + 3 * ob v.2) = N}, 3 * ob v.2 -
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (ob v.1 + 3 * ob v.2) = N}, (1 : ℤ) := by
    rw [mul_finsum_mem, mul_finsum_mem, mul_finsum_mem, ← finsum_mem_sub_distrib _ _ hF1,
      ← finsum_mem_sub_distrib _ _ hF1]
    exact finsum_mem_congr rfl fun v _ ↦ by unfold ob; ring
  rw [e0, e1] at hK
  linarith

/-! ### The quartic weight on two planes -/

/-- **The quartic rung on two planes.** -/
theorem rung_four_planes (n : ℕ) :
    rung 4 (3 * n + 1) =
      ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * a2e v.2 = n},
          (6 * v.1 + 1) * (6 * v.2 + 1) * (12 * (3 * a2e v.2) - 12 * a2e v.1 + 2) +
        16 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * a1e v.2) = n},
          (3 * v.1 + 1) * (3 * v.2 + 1) * (3 * (3 * a1e v.2) - 3 * a1e v.1 + 2) := by
  have hHf := heckeFibre_finite ((3 * n + 1 : ℕ) : ℤ)
  have hodd : ∑ᶠ v ∈ heckeFibre ((3 * n + 1 : ℕ) : ℤ),
      v.1 * v.2 * (v.1 ^ 2 - 27 * v.2 ^ 2) = 0 := by
    refine finsum_mem_involution hHf (fun v ↦ (v.1, -v.2)) ?_ ?_ ?_
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linarith [hv.1], hv.2⟩
    · rintro ⟨A, B⟩ _
      simp
    · rintro ⟨A, B⟩ _
      simp only
      ring
  have h16 : 16 * rung 4 (3 * n + 1) = ∑ᶠ v ∈ heckeFibre ((3 * n + 1 : ℕ) : ℤ),
      (v.1 + 9 * v.2) * (v.1 - 3 * v.2) * (3 * (v.1 - 3 * v.2) ^ 2 - (v.1 + 9 * v.2) ^ 2) := by
    have hpt : ∀ v ∈ heckeFibre ((3 * n + 1 : ℕ) : ℤ), 16 * tr 4 v.1 ((3 * n + 1 : ℕ) : ℤ) =
        (v.1 + 9 * v.2) * (v.1 - 3 * v.2) * (3 * (v.1 - 3 * v.2) ^ 2 - (v.1 + 9 * v.2) ^ 2) +
          24 * (v.1 * v.2 * (v.1 ^ 2 - 27 * v.2 ^ 2)) := by
      rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv
      simp only [tr]
      linear_combination (14 * A ^ 2 - 54 * B ^ 2 - 8 * ((3 * n + 1 : ℕ) : ℤ)) * hv.1
    rw [rung, mul_finsum_mem, finsum_mem_congr rfl hpt, finsum_mem_add_distrib hHf,
      ← mul_finsum_mem, hodd, mul_zero, add_zero]
  have s := finsum_mem_split2 hHf (fun v ↦ (v.1 - 3 * v.2) / 2)
    (fun v ↦ (v.1 + 9 * v.2) * (v.1 - 3 * v.2) * (3 * (v.1 - 3 * v.2) ^ 2 - (v.1 + 9 * v.2) ^ 2))
  beta_reduce at s
  have b1 : ∑ᶠ v ∈ heckeFibre ((3 * n + 1 : ℕ) : ℤ) ∩ {v | (v.1 - 3 * v.2) / 2 % 2 = 1},
      (v.1 + 9 * v.2) * (v.1 - 3 * v.2) * (3 * (v.1 - 3 * v.2) ^ 2 - (v.1 + 9 * v.2) ^ 2) =
      16 * ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * a2e v.2 = n},
        (6 * v.1 + 1) * (6 * v.2 + 1) * (12 * (3 * a2e v.2) - 12 * a2e v.1 + 2) := by
    rw [mul_finsum_mem]
    symm
    refine finsum_mem_bij (fun v ↦ (3 * v.1 + 9 * v.2 + 2, v.1 - v.2))
      (fun v ↦ (v.2 + (v.1 - 2 - 3 * v.2) / 12, (v.1 - 2 - 3 * v.2) / 12)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, k⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold a2e at hv
      push_cast
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨k, hk⟩ : ∃ k, A - 2 - 3 * B = 12 * k := ⟨(A - 2 - 3 * B) / 12, by omega⟩
      rw [show (A - 2 - 3 * B) / 12 = k by omega]
      obtain rfl : A = 12 * k + 2 + 3 * B := by omega
      push_cast at hv
      unfold a2e
      linarith
    · rintro ⟨m, k⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, k⟩ _
      simp only
      unfold a2e
      ring
  have b0 : ∑ᶠ v ∈ heckeFibre ((3 * n + 1 : ℕ) : ℤ) ∩ {v | (v.1 - 3 * v.2) / 2 % 2 = 0},
      (v.1 + 9 * v.2) * (v.1 - 3 * v.2) * (3 * (v.1 - 3 * v.2) ^ 2 - (v.1 + 9 * v.2) ^ 2) =
      256 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * a1e v.2) = n},
        (3 * v.1 + 1) * (3 * v.2 + 1) * (3 * (3 * a1e v.2) - 3 * a1e v.1 + 2) := by
    rw [mul_finsum_mem]
    symm
    refine finsum_mem_bij (fun v ↦ (-3 * v.1 - 9 * v.2 - 4, v.2 - v.1))
      (fun v ↦ ((3 * v.2 - v.1 - 4) / 12 - v.2, (3 * v.2 - v.1 - 4) / 12)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, k⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold a1e at hv
      push_cast
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨k, hk⟩ : ∃ k, 3 * B - A - 4 = 12 * k := ⟨(3 * B - A - 4) / 12, by omega⟩
      rw [show (3 * B - A - 4) / 12 = k by omega]
      obtain rfl : A = 3 * B - 4 - 12 * k := by omega
      push_cast at hv
      unfold a1e
      linarith
    · rintro ⟨m, k⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, k⟩ _
      simp only
      unfold a1e
      ring
  rw [s, b0, b1] at h16
  linarith

/-! ### The fourth rung is the curve times `a³` -/

/-- The Leibniz step, on the products themselves. -/
theorem quartic_products :
    C 12 * (P ^ 2 * phi * thetaD (expand 3 (by norm_num) (P ^ 2 * phi)) -
        thetaD (P ^ 2 * phi) * expand 3 (by norm_num) (P ^ 2 * phi)) +
      C 2 * (P ^ 2 * phi * expand 3 (by norm_num) (P ^ 2 * phi)) +
      X * (C 12 * (P ^ 2 * psi * thetaD (expand 3 (by norm_num) (P ^ 2 * psi)) -
        thetaD (P ^ 2 * psi) * expand 3 (by norm_num) (P ^ 2 * psi)) +
        C 8 * (P ^ 2 * psi * expand 3 (by norm_num) (P ^ 2 * psi))) =
      C 2 * (P ^ 2 * expand 3 (by norm_num) P ^ 2 * thetaHex ^ 3) := by
  have hH := hex_harmonic
  have hI := pent_hex_sq
  rw [thetaHex] at hI ⊢
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c8 : (C 8 : ℤ⟦X⟧) = 8 := by simp
  have c12 : (C 12 : ℤ⟦X⟧) = 12 := by simp
  rw [c2] at hH
  rw [c12] at hI
  simp only [map_mul, pow_two, thetaD_mul, c2, c8, c12] at hH hI ⊢
  linear_combination
    (6 * (P * P) * (expand 3 (by norm_num) P * expand 3 (by norm_num) P)) * hH -
      (2 * P * expand 3 (by norm_num) P *
        (phi * expand 3 (by norm_num) phi + X * (psi * expand 3 (by norm_num) psi))) * hI

/-- **`12·B(A₂, A₂′) + 2A₂A₂′ + x·(48·B(A₁, A₁′) + 32A₁A₁′) = 2P²P₃²·a³`.** -/
theorem quartic_combination :
    C 12 * (A2 * thetaD (expand 3 (by norm_num) A2) - thetaD A2 * expand 3 (by norm_num) A2) +
      C 2 * (A2 * expand 3 (by norm_num) A2) +
      X * (C 48 * (A1 * thetaD (expand 3 (by norm_num) A1) -
        thetaD A1 * expand 3 (by norm_num) A1) + C 32 * (A1 * expand 3 (by norm_num) A1)) =
      C 2 * (P ^ 2 * expand 3 (by norm_num) P ^ 2 * thetaHex ^ 3) := by
  have h1 := pent_sq_mul_psi
  have h2 := pent_sq_mul_phi
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have e : expand 3 (by norm_num) (C 2 * A1) = C 2 * expand 3 (by norm_num) A1 := by
    rw [c2, map_mul, map_ofNat]
  have hconv : C 48 * (A1 * thetaD (expand 3 (by norm_num) A1) -
        thetaD A1 * expand 3 (by norm_num) A1) + C 32 * (A1 * expand 3 (by norm_num) A1) =
      C 12 * (C 2 * A1 * thetaD (expand 3 (by norm_num) (C 2 * A1)) -
        thetaD (C 2 * A1) * expand 3 (by norm_num) (C 2 * A1)) +
        C 8 * (C 2 * A1 * expand 3 (by norm_num) (C 2 * A1)) := by
    have c8 : (C 8 : ℤ⟦X⟧) = 8 := by simp
    have c12 : (C 12 : ℤ⟦X⟧) = 12 := by simp
    have c32 : (C 32 : ℤ⟦X⟧) = 32 := by simp
    have c48 : (C 48 : ℤ⟦X⟧) = 48 := by simp
    rw [e, thetaD_const_mul, thetaD_const_mul, c2, c8, c12, c32, c48]
    ring
  rw [hconv, ← h1, ← h2]
  exact quartic_products

/-- The coefficients of the left side of `quartic_combination` are the quartic rung. -/
theorem coeff_quartic_combination (n : ℕ) :
    coeff n (C 12 * (A2 * thetaD (expand 3 (by norm_num) A2) -
        thetaD A2 * expand 3 (by norm_num) A2) + C 2 * (A2 * expand 3 (by norm_num) A2) +
      X * (C 48 * (A1 * thetaD (expand 3 (by norm_num) A1) -
        thetaD A1 * expand 3 (by norm_num) A1) + C 32 * (A1 * expand 3 (by norm_num) A1))) =
      rung 4 (3 * n + 1) := by
  have h3 : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * a2e v := fun v ↦ mul_nonneg (by norm_num) (a2e_nonneg v)
  have k3 : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * a1e v := fun v ↦ mul_nonneg (by norm_num) (a1e_nonneg v)
  have hdist : ∀ a b c : ℤ⟦X⟧, X * (C 48 * (a - b) + C 32 * c) =
      C 48 * (X ^ 1 * a - X ^ 1 * b) + C 32 * (X ^ 1 * c) := fun a b c ↦ by ring
  have hF : {v : ℤ × ℤ | a2e v.1 + 3 * a2e v.2 = n}.Finite :=
    finFib_prod a2e (fun v ↦ ((3 : ℕ) : ℤ) * a2e v) a2e_nonneg h3 finFib_a2e
      (finFib_mul 3 (by norm_num) finFib_a2e) n
  have hG : {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * a1e v.2) = n}.Finite := by
    refine (finFib_prod a1e (fun v ↦ ((3 : ℕ) : ℤ) * a1e v) a1e_nonneg k3 finFib_a1e
      (finFib_mul 3 (by norm_num) finFib_a1e) (n - 1)).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    linarith
  rw [rung_four_planes, A1, A2, expand_ser 3 (by norm_num) _ _ a2e_nonneg,
    expand_ser 3 (by norm_num) _ _ a1e_nonneg, thetaD_ser, thetaD_ser, thetaD_ser, thetaD_ser,
    ser_mul _ _ _ _ a2e_nonneg h3 finFib_a2e (finFib_mul 3 (by norm_num) finFib_a2e),
    ser_mul _ _ _ _ a2e_nonneg h3 finFib_a2e (finFib_mul 3 (by norm_num) finFib_a2e),
    ser_mul _ _ _ _ a2e_nonneg h3 finFib_a2e (finFib_mul 3 (by norm_num) finFib_a2e),
    ser_mul _ _ _ _ a1e_nonneg k3 finFib_a1e (finFib_mul 3 (by norm_num) finFib_a1e),
    ser_mul _ _ _ _ a1e_nonneg k3 finFib_a1e (finFib_mul 3 (by norm_num) finFib_a1e),
    ser_mul _ _ _ _ a1e_nonneg k3 finFib_a1e (finFib_mul 3 (by norm_num) finFib_a1e),
    hdist, X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (a1e_nonneg _) (k3 _)),
    X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (a1e_nonneg _) (k3 _)),
    X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (a1e_nonneg _) (k3 _))]
  simp only [map_add, map_sub, coeff_C_mul, coeff_ser, Nat.cast_ofNat, Nat.cast_one]
  have e1 : ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * a2e v.2 = n},
      (6 * v.1 + 1) * (6 * v.2 + 1) * (12 * (3 * a2e v.2) - 12 * a2e v.1 + 2) =
      12 * (∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * a2e v.2 = n},
          (6 * v.1 + 1) * (3 * a2e v.2 * (6 * v.2 + 1)) -
        ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * a2e v.2 = n},
          a2e v.1 * (6 * v.1 + 1) * (6 * v.2 + 1)) +
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * a2e v.2 = n}, (6 * v.1 + 1) * (6 * v.2 + 1) := by
    rw [← finsum_mem_sub_distrib _ _ hF, mul_finsum_mem, mul_finsum_mem,
      ← finsum_mem_add_distrib hF]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  have e2 : ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * a1e v.2) = n},
      (3 * v.1 + 1) * (3 * v.2 + 1) * (3 * (3 * a1e v.2) - 3 * a1e v.1 + 2) =
      3 * (∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * a1e v.2) = n},
          (3 * v.1 + 1) * (3 * a1e v.2 * (3 * v.2 + 1)) -
        ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * a1e v.2) = n},
          a1e v.1 * (3 * v.1 + 1) * (3 * v.2 + 1)) +
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * a1e v.2) = n},
          (3 * v.1 + 1) * (3 * v.2 + 1) := by
    rw [← finsum_mem_sub_distrib _ _ hG, mul_finsum_mem, mul_finsum_mem,
      ← finsum_mem_add_distrib hG]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  rw [e1, e2]
  ring

/-- The series `η(3z)²η(9z)²·Θ_hex(3z)³`. -/
noncomputable def eta27CubeSeries : ℤ⟦X⟧ := eta27Series * (expand 3 (by norm_num) thetaHex) ^ 3

/-- **The fourth rung is the curve times `a³`**:
`Σ_{α ∈ 1 + 3ℤ[ω]} α⁴·q^{N(α)} = η(3z)²η(9z)²·Θ_hex(3z)³`. -/
theorem rung_four (N : ℕ) : rung 4 N = 2 * coeff N eta27CubeSeries := by
  have e9 : expand 3 (by norm_num) (expand 3 (by norm_num) P) = expand 9 (by norm_num) P :=
    (expand_mul 3 (by norm_num) 3 (by norm_num) P).symm
  have hE : eta27CubeSeries =
      X * expand 3 (by norm_num) (P ^ 2 * expand 3 (by norm_num) P ^ 2 * thetaHex ^ 3) := by
    rw [eta27CubeSeries, eta27Series, map_mul, map_mul, map_pow, map_pow, map_pow, e9]
    ring
  rw [hE]
  rcases N with _ | m
  · rw [rung_of_mod_three 4 (by norm_num), coeff_zero_X_mul, mul_zero]
  · rw [coeff_succ_X_mul, coeff_expand]
    by_cases h : 3 ∣ m
    · obtain ⟨n, rfl⟩ := h
      rw [if_pos (Dvd.intro n rfl), Nat.mul_div_cancel_left n (by norm_num)]
      have h1 := coeff_quartic_combination n
      rw [quartic_combination, coeff_C_mul] at h1
      linarith
    · rw [if_neg h, mul_zero]
      exact rung_of_mod_three 4 (by omega)

end TauTrack.LatticeLadder
