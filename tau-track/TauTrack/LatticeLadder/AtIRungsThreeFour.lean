module

public import TauTrack.LatticeLadder.AtI
public import TauTrack.LatticeLadder.SigmaThree
public import TauTrack.LatticeCounts.LambertChi4

/-!
# The ladder at `i`: rungs 3 and 4

The lattice points are `α = −m + 2k·i`, `m ≡ 2k − 1 (mod 4)`, of norm `N = m² + 4k²`
(`gaussFibre`, `rungI` in `LatticeLadder/AtI.lean`).

* `rungI_three`: **`Σ α³·q^{N(α)} = η(4z)²η(8z)²·𝓔(4z)`**, with
  `𝓔 = 1 + 24·Σ (σ(n) − 2σ(n/2)) xⁿ` (`eisTwo`), the Eisenstein series of weight 2 and level 2.
  The curve is `f·g` with `f = q·P(q⁸)³` (Jacobi) and `g = Σ (−1)^t q^{4t²}` (Gauss); the cubic weight
  `−m(m² − 12k²)` is the first bracket `θ(fg) − 4·f·θg`, and Euler's `θP = −P·Σσ(n)xⁿ`
  (`thetaD_pent`) with Gauss's `P² = P(x²)·g` turns the bracket into `𝓔`.
* `rungI_four_bracket`: **`Σ α⁴·q^{N(α)} = q·(Ψ² + 16·Ψ·θΨ + 96·(θΨ)² − 32·Ψ·θ²Ψ)(q⁴)`**, the second
  bracket of `Ψ = Σ_k x^{k(2k−1)} = Σ_{n ≥ 0} x^{n(n+1)/2}` with itself. The points
  `β = (1 + i)·ᾱ·(unit) = (4k − 1) + (4l − 1)i` are the lattice points, once each.
* `psiT_mul_pent`: `Ψ·P = P(x²)²` (Gauss), and `thetaD_psiT`: `θΨ = Ψ·(S − 4·S(x²))`, `S = Σσ(n)xⁿ`.
* `rungI_four`: under Ramanujan's identity (`RamanujanSigma`),
  **`9·Σ α⁴·q^{N(α)} = q·(Ψ²·(2𝓔² + 8·E₄(x²) − E₄(x)))(q⁴)`**, `E₄ = 1 + 240·Σσ₃(n)xⁿ`.

S56 stage 2 at `i` (the unpublished plan of S56).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### Rung 3 -/

/-- Sorting the plane of the curve, with a weight even in `m`. -/
theorem gauss_sort (N : ℕ) (H : ℤ → ℤ → ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (8 * tri v.1 + 4 * Lattice.sq v.2) = (N : ℤ)},
        sg v.1 * v.1 * sg v.2 * H (8 * tri v.1) v.2 =
      ∑ᶠ v ∈ gaussFibre N, v.1 * H (v.1 ^ 2 - 1) v.2 := by
  have h8 : ∀ v, 0 ≤ ((8 : ℕ) : ℤ) * tri v := fun v ↦ mul_nonneg (by norm_num) (tri_nonneg v)
  have h4 : ∀ v, 0 ≤ ((4 : ℕ) : ℤ) * Lattice.sq v := fun v ↦
    mul_nonneg (by norm_num) (sq_nonneg' v)
  have f8 := finFib_mul 8 (by norm_num) finFib_tri
  have f4 := finFib_mul 4 (by norm_num) finFib_sq
  set S := {v : ℤ × ℤ | 1 + (8 * tri v.1 + 4 * Lattice.sq v.2) = (N : ℤ)} with hS
  have hSf : S.Finite := by
    refine (finFib_prod _ _ h8 h4 f8 f4 ((N : ℤ) - 1)).subset fun v hv ↦ ?_
    simp only [hS, Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    omega
  have hGf := gaussFibre_finite N
  have s := finsum_mem_split2 hSf (fun v ↦ v.1 + v.2)
    (fun v ↦ sg v.1 * v.1 * sg v.2 * H (8 * tri v.1) v.2)
  beta_reduce at s
  have b0 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 0}, sg v.1 * v.1 * sg v.2 * H (8 * tri v.1) v.2 =
      ∑ᶠ v ∈ gaussFibre N, (v.1 + 1) / 2 * H (v.1 ^ 2 - 1) v.2 := by
    refine finsum_mem_bij (fun v ↦ (2 * v.1 - 1, v.2)) (fun v ↦ ((v.1 + 1) / 2, v.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, t⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      unfold Lattice.sq at hv
      exact ⟨by linarith [two_mul_tri a], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a - 1 := ⟨(m + 1) / 2, by omega⟩
      rw [show (2 * a - 1 + 1) / 2 = a by omega]
      refine ⟨?_, by omega⟩
      unfold Lattice.sq
      linarith [two_mul_tri a]
    · rintro ⟨a, t⟩ _
      show ((2 * a - 1 + 1) / 2, t) = (a, t)
      rw [show (2 * a - 1 + 1) / 2 = a by omega]
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      show (2 * ((m + 1) / 2) - 1, k) = (m, k)
      rw [show 2 * ((m + 1) / 2) - 1 = m by omega]
    · rintro ⟨a, t⟩ hv
      obtain ⟨-, hp⟩ := hv
      simp only [Set.mem_ofPred_eq] at hp
      show sg a * a * sg t * H (8 * tri a) t = (2 * a - 1 + 1) / 2 * H ((2 * a - 1) ^ 2 - 1) t
      rw [show (2 * a - 1 + 1) / 2 = a by omega, sg_eq_of_even (by omega : (a - (-t)) % 2 = 0),
        sg_neg, show (2 * a - 1) ^ 2 - 1 = 8 * tri a by linear_combination (-4 : ℤ) * two_mul_tri a]
      linear_combination (a * H (8 * tri a) t) * sg_mul_self t
  have b1 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 1}, sg v.1 * v.1 * sg v.2 * H (8 * tri v.1) v.2 =
      ∑ᶠ v ∈ gaussFibre N, -((1 - v.1) / 2) * H (v.1 ^ 2 - 1) v.2 := by
    refine finsum_mem_bij (fun v ↦ (1 - 2 * v.1, v.2)) (fun v ↦ ((1 - v.1) / 2, v.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, t⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      unfold Lattice.sq at hv
      exact ⟨by linarith [two_mul_tri a], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨a, rfl⟩ : ∃ a, m = 1 - 2 * a := ⟨(1 - m) / 2, by omega⟩
      rw [show (1 - (1 - 2 * a)) / 2 = a by omega]
      refine ⟨?_, by omega⟩
      unfold Lattice.sq
      linarith [two_mul_tri a]
    · rintro ⟨a, t⟩ _
      show ((1 - (1 - 2 * a)) / 2, t) = (a, t)
      rw [show (1 - (1 - 2 * a)) / 2 = a by omega]
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      show (1 - 2 * ((1 - m) / 2), k) = (m, k)
      rw [show 1 - 2 * ((1 - m) / 2) = m by omega]
    · rintro ⟨a, t⟩ hv
      obtain ⟨-, hp⟩ := hv
      simp only [Set.mem_ofPred_eq] at hp
      show sg a * a * sg t * H (8 * tri a) t =
        -((1 - (1 - 2 * a)) / 2) * H ((1 - 2 * a) ^ 2 - 1) t
      rw [show (1 - (1 - 2 * a)) / 2 = a by omega,
        sg_eq_neg_of_odd (by omega : (a - (-t)) % 2 = 1), sg_neg,
        show (1 - 2 * a) ^ 2 - 1 = 8 * tri a by linear_combination (-4 : ℤ) * two_mul_tri a]
      linear_combination (-(a * H (8 * tri a) t)) * sg_mul_self t
  rw [s, b0, b1, ← finsum_mem_add_distrib hGf]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  obtain ⟨m, k⟩ := v
  simp only [gaussFibre, Set.mem_ofPred_eq] at hv
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j - 1 := ⟨(m + 1) / 2, by omega⟩
  show (2 * j - 1 + 1) / 2 * H ((2 * j - 1) ^ 2 - 1) k +
    -((1 - (2 * j - 1)) / 2) * H ((2 * j - 1) ^ 2 - 1) k = (2 * j - 1) * H ((2 * j - 1) ^ 2 - 1) k
  rw [show (2 * j - 1 + 1) / 2 = j by omega, show (1 - (2 * j - 1)) / 2 = 1 - j by omega]
  ring

/-- The exponent of the plane of the curve. -/
def planeE (p : ℤ × ℤ) : ℤ :=
  ((1 : ℕ) : ℤ) + (((8 : ℕ) : ℤ) * tri p.1 + ((4 : ℕ) : ℤ) * Lattice.sq p.2)

theorem eta32_plane :
    eta32Series = -ser planeE (fun p ↦ sg p.1 * p.1 * sg p.2) := by
  have h8 : ∀ v, 0 ≤ ((8 : ℕ) : ℤ) * tri v := fun v ↦ mul_nonneg (by norm_num) (tri_nonneg v)
  have h4 : ∀ v, 0 ≤ ((4 : ℕ) : ℤ) * Lattice.sq v := fun v ↦
    mul_nonneg (by norm_num) (sq_nonneg' v)
  have f8 := finFib_mul 8 (by norm_num) finFib_tri
  have f4 := finFib_mul 4 (by norm_num) finFib_sq
  unfold planeE
  rw [eta32Series_eq_theta, thetaSigned_eq, thetaS, ← map_pow, pentagonalSeries_pow_three,
    map_neg, expand_ser 8 (by norm_num) _ _ tri_nonneg,
    expand_ser 4 (by norm_num) _ _ sq_nonneg', mul_assoc, neg_mul, mul_neg,
    ser_mul _ _ _ _ h8 h4 f8 f4, ← pow_one (X : ℤ⟦X⟧),
    X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (h8 _) (h4 _))]

/-- `q·P(q⁸)³·θ(g(q⁴))`: the plane with the weight `4t²` on the Gauss axis. -/
theorem bracket_plane :
    X * expand 8 (by norm_num) (P ^ 3) * thetaD (expand 4 (by norm_num) thetaS) =
      -ser planeE (fun p ↦ sg p.1 * p.1 * (((4 : ℕ) : ℤ) * Lattice.sq p.2 * sg p.2)) := by
  have h8 : ∀ v, 0 ≤ ((8 : ℕ) : ℤ) * tri v := fun v ↦ mul_nonneg (by norm_num) (tri_nonneg v)
  have h4 : ∀ v, 0 ≤ ((4 : ℕ) : ℤ) * Lattice.sq v := fun v ↦
    mul_nonneg (by norm_num) (sq_nonneg' v)
  have f8 := finFib_mul 8 (by norm_num) finFib_tri
  have f4 := finFib_mul 4 (by norm_num) finFib_sq
  unfold planeE
  rw [thetaS, pentagonalSeries_pow_three,
    map_neg, expand_ser 8 (by norm_num) _ _ tri_nonneg,
    expand_ser 4 (by norm_num) _ _ sq_nonneg', thetaD_ser, mul_assoc, neg_mul, mul_neg,
    ser_mul _ _ _ _ h8 h4 f8 f4, ← pow_one (X : ℤ⟦X⟧),
    X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (h8 _) (h4 _))]

/-- The Eisenstein series of weight 2 and level 2: `𝓔 = 1 + 24·Σ (σ(n) − 2σ(n/2)) xⁿ`. -/
noncomputable def eisTwo : ℤ⟦X⟧ := 1 + C 24 * (sigmaS - C 2 * expand 2 two_ne_zero sigmaS)

theorem thetaD_pent_expand (k : ℕ) (hk : k ≠ 0) :
    thetaD (expand k hk P) = -((k : ℤ⟦X⟧) * (expand k hk P * expand k hk sigmaS)) := by
  rw [thetaD_expand, thetaD_pent, map_neg, map_mul, mul_neg, map_natCast]

theorem expand_eisTwo (k : ℕ) (hk : k ≠ 0) :
    expand k hk eisTwo =
      1 + 24 * (expand k hk sigmaS - 2 * expand k hk (expand 2 two_ne_zero sigmaS)) := by
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c24 : (C 24 : ℤ⟦X⟧) = 24 := by simp
  rw [eisTwo, c2, c24]
  simp only [map_add, map_one, map_mul, map_sub, map_ofNat]

/-- The first bracket of the two factors of the curve is the curve times `𝓔`. -/
theorem bracket_three_eq :
    thetaD eta32Series -
        C 4 * (X * expand 8 (by norm_num) (P ^ 3) * thetaD (expand 4 (by norm_num) thetaS)) =
      eta32Series * expand 4 (by norm_num) eisTwo := by
  have e8 : expand 4 (by norm_num) (expand 2 two_ne_zero P) = expand 8 (by norm_num) P :=
    (expand_mul 4 (by norm_num) 2 two_ne_zero P).symm
  have s8 : expand 4 (by norm_num) (expand 2 two_ne_zero sigmaS) =
      expand 8 (by norm_num) sigmaS :=
    (expand_mul 4 (by norm_num) 2 two_ne_zero sigmaS).symm
  set a := expand 4 (by norm_num) P with ha
  set b := expand 8 (by norm_num) P with hb
  set T := expand 4 (by norm_num) thetaS with hT
  have e1 : a * a = b * T := by
    have h := congrArg (expand 4 (by norm_num)) pent_sq_eq_thetaS
    rw [map_pow, map_mul, e8] at h
    rw [← pow_two]; exact h
  have e2 := congrArg thetaD e1
  rw [thetaD_mul, thetaD_mul] at e2
  have e3 : thetaD a = -((4 : ℤ⟦X⟧) * (a * expand 4 (by norm_num) sigmaS)) := by
    have := thetaD_pent_expand 4 (by norm_num); simpa using this
  have e4 : thetaD b = -((8 : ℤ⟦X⟧) * (b * expand 8 (by norm_num) sigmaS)) := by
    have := thetaD_pent_expand 8 (by norm_num); simpa using this
  have hd : thetaD eta32Series =
      X * a ^ 2 * b ^ 2 + X * (thetaD a * a + a * thetaD a) * b ^ 2 +
        X * a ^ 2 * (thetaD b * b + b * thetaD b) := by
    have : eta32Series = X ^ 1 * (a * a * (b * b)) := by rw [eta32Series]; ring
    rw [this, thetaD_mul, thetaD_mul, thetaD_mul, thetaD_mul, thetaD_X_pow]
    simp only [Nat.cast_one, map_one, one_mul, pow_one]
    ring
  have hb0 : b ≠ 0 := by
    intro h
    apply pentagonalSeries_ne_zero
    ext n
    have := congrArg (coeff (8 * n)) h
    rw [hb, coeff_expand, if_pos (Dvd.intro n rfl), Nat.mul_div_cancel_left n (by norm_num)] at this
    simpa using this
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  refine mul_right_cancel₀ hb0 ?_
  rw [expand_eisTwo, s8, map_pow, ← hb, c4]
  have hE : eta32Series = X * a ^ 2 * b ^ 2 := by rw [eta32Series]
  rw [hE] at hd ⊢
  linear_combination b * hd + (4 * X * b ^ 3) * e2 + (-4 * X * b ^ 2 * thetaD b) * e1 +
    (-6 * X * a * b ^ 3) * e3 + (6 * X * a ^ 2 * b ^ 2) * e4

/-- **The third rung at `i` is the curve times `𝓔`**:
`Σ α³·q^{N(α)} = η(4z)²η(8z)²·𝓔(4z)`, at every `N`. -/
theorem rungI_three (N : ℕ) :
    rungI 3 N = 2 * coeff N (eta32Series * expand 4 (by norm_num) eisTwo) := by
  have h8 : ∀ v, 0 ≤ ((8 : ℕ) : ℤ) * tri v := fun v ↦ mul_nonneg (by norm_num) (tri_nonneg v)
  have h4 : ∀ v, 0 ≤ ((4 : ℕ) : ℤ) * Lattice.sq v := fun v ↦
    mul_nonneg (by norm_num) (sq_nonneg' v)
  have f8 := finFib_mul 8 (by norm_num) finFib_tri
  have f4 := finFib_mul 4 (by norm_num) finFib_sq
  rw [← bracket_three_eq, map_sub, coeff_C_mul, coeff_thetaD, eta32_plane, bracket_plane, map_neg,
    map_neg, coeff_ser, coeff_ser]
  unfold planeE
  simp only [Nat.cast_ofNat, Nat.cast_one]
  set S := {v : ℤ × ℤ | 1 + (8 * tri v.1 + 4 * Lattice.sq v.2) = (N : ℤ)} with hS
  have hSf : S.Finite := by
    refine (finFib_prod _ _ h8 h4 f8 f4 ((N : ℤ) - 1)).subset fun v hv ↦ ?_
    simp only [hS, Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    omega
  have srt := gauss_sort N (fun x t ↦ x + 1 - 12 * t ^ 2)
  beta_reduce at srt
  rw [← hS] at srt
  have hsum : (N : ℤ) * ∑ᶠ v ∈ S, sg v.1 * v.1 * sg v.2 -
      4 * ∑ᶠ v ∈ S, sg v.1 * v.1 * (4 * Lattice.sq v.2 * sg v.2) =
      ∑ᶠ v ∈ S, sg v.1 * v.1 * sg v.2 * (8 * tri v.1 + 1 - 12 * v.2 ^ 2) := by
    rw [mul_finsum_mem, mul_finsum_mem, ← finsum_mem_sub_distrib _ _ hSf]
    refine finsum_mem_congr rfl fun v hv ↦ ?_
    simp only [hS, Set.mem_ofPred_eq] at hv
    rw [← hv]
    unfold Lattice.sq
    ring
  have hG : rungI 3 N = -2 * ∑ᶠ v ∈ gaussFibre N, v.1 * (v.1 ^ 2 - 1 + 1 - 12 * v.2 ^ 2) := by
    rw [rungI, mul_finsum_mem]
    refine finsum_mem_congr rfl fun v hv ↦ ?_
    simp only [gaussFibre, Set.mem_ofPred_eq] at hv
    simp only [tr]
    linear_combination (-6 * v.1) * hv.1
  rw [hG, ← srt, ← hsum]
  ring

/-! ### Rung 4: the second bracket of `Ψ` -/

/-- `Ψ = Σ_{k ∈ ℤ} x^{k(2k−1)} = Σ_{n ≥ 0} x^{n(n+1)/2}`. -/
noncomputable def psiT : ℤ⟦X⟧ := ser pen4 fun _ ↦ 1

/-- The second bracket of `Ψ` with itself: `Ψ² + 16·Ψ·θΨ + 96·(θΨ)² − 32·Ψ·θ²Ψ`. -/
noncomputable def psiBracket : ℤ⟦X⟧ :=
  psiT ^ 2 + C 16 * (psiT * thetaD psiT) + C 96 * thetaD psiT ^ 2 -
    C 32 * (psiT * thetaD (thetaD psiT))

/-- The exponent of the plane of `Ψ²`, at `q⁴`, shifted by one. -/
def planeP (p : ℤ × ℤ) : ℤ := ((1 : ℕ) : ℤ) + ((4 : ℕ) : ℤ) * (pen4 p.1 + pen4 p.2)

theorem psiBracket_plane :
    X * expand 4 (by norm_num) psiBracket = ser planeP (fun p ↦
      1 + 8 * pen4 p.1 + 8 * pen4 p.2 - 16 * pen4 p.1 ^ 2 - 16 * pen4 p.2 ^ 2 +
        96 * (pen4 p.1 * pen4 p.2)) := by
  have hE : ∀ p : ℤ × ℤ, 0 ≤ pen4 p.1 + pen4 p.2 := fun p ↦
    add_nonneg (pen4_nonneg _) (pen4_nonneg _)
  have fF := finFib_prod pen4 pen4 pen4_nonneg pen4_nonneg finFib_pen4 finFib_pen4
  have c16 : (C 16 : ℤ⟦X⟧) = 16 := by simp
  have c96 : (C 96 : ℤ⟦X⟧) = 96 := by simp
  have c32 : (C 32 : ℤ⟦X⟧) = 32 := by simp
  have hB : psiBracket = ser (fun p : ℤ × ℤ ↦ pen4 p.1 + pen4 p.2) (fun p ↦
      1 + 8 * pen4 p.1 + 8 * pen4 p.2 - 16 * pen4 p.1 ^ 2 - 16 * pen4 p.2 ^ 2 +
        96 * (pen4 p.1 * pen4 p.2)) := by
    have hsym : psiBracket = psiT * psiT + 8 * (thetaD psiT * psiT + psiT * thetaD psiT) -
        16 * (thetaD (thetaD psiT) * psiT + psiT * thetaD (thetaD psiT)) +
        96 * (thetaD psiT * thetaD psiT) := by
      rw [psiBracket, c16, c96, c32]; ring
    rw [hsym, psiT, thetaD_ser, thetaD_ser]
    simp only [ser_mul _ _ _ _ pen4_nonneg pen4_nonneg finFib_pen4 finFib_pen4]
    ext n
    have key : ∀ w : ℤ × ℤ → ℤ, ∑ᶠ v ∈ {v : ℤ × ℤ | pen4 v.1 + pen4 v.2 = (n : ℤ)}, w v =
        ∑ v ∈ (fF n).toFinset, w v := fun w ↦ finsum_mem_eq_finite_toFinset_sum _ (fF n)
    have c8 : ((8 : ℤ⟦X⟧)) = C 8 := by simp
    have c16' : ((16 : ℤ⟦X⟧)) = C 16 := by simp
    have c96' : ((96 : ℤ⟦X⟧)) = C 96 := by simp
    rw [c8, c16', c96']
    simp only [map_add, map_sub, coeff_C_mul, coeff_ser, key, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  unfold planeP
  rw [hB, expand_ser 4 (by norm_num) _ _ hE, ← pow_one (X : ℤ⟦X⟧),
    X_pow_mul_ser 1 _ _ (fun v ↦ mul_nonneg (by norm_num) (hE v))]

/-- **The fourth rung at `i` is the second bracket of `Ψ` with itself**:
`Σ α⁴·q^{N(α)} = q·(Ψ² + 16·Ψ·θΨ + 96·(θΨ)² − 32·Ψ·θ²Ψ)(q⁴)`, at every `N`. The points
`(4k − 1) + (4l − 1)i` are `(1 + i)` times the conjugates of the lattice points, once each. -/
theorem rungI_four_bracket (N : ℕ) :
    rungI 4 N = 2 * coeff N (X * expand 4 (by norm_num) psiBracket) := by
  rw [psiBracket_plane, coeff_ser, rungI, mul_finsum_mem]
  symm
  refine finsum_mem_bij (fun v ↦ (2 * v.1 + 2 * v.2 - 1, v.1 - v.2))
    (fun v ↦ ((v.1 + 2 * v.2 + 1) / 4, (v.1 - 2 * v.2 + 1) / 4)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, l⟩ hv
    simp only [planeP, gaussFibre, Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one] at hv ⊢
    refine ⟨?_, by omega⟩
    rw [← hv]; unfold pen4; ring
  · rintro ⟨m, k⟩ hv
    simp only [planeP, gaussFibre, Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one] at hv ⊢
    obtain ⟨hv, h4'⟩ := hv
    obtain ⟨j, rfl⟩ : ∃ j, m = 2 * k - 1 + 4 * j := ⟨(m + 1 - 2 * k) / 4, by omega⟩
    rw [show (2 * k - 1 + 4 * j + 2 * k + 1) / 4 = k + j by omega,
      show (2 * k - 1 + 4 * j - 2 * k + 1) / 4 = j by omega]
    unfold pen4
    linear_combination hv
  · rintro ⟨k, l⟩ _
    simp only [Prod.mk.injEq]; omega
  · rintro ⟨m, k⟩ hv
    simp only [gaussFibre, Set.mem_ofPred_eq] at hv
    simp only [Prod.mk.injEq]; omega
  · rintro ⟨k, l⟩ hv
    simp only [planeP, Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one] at hv
    simp only [tr]
    rw [← hv]; unfold pen4; ring

/-! ### `Ψ·P = P(x²)²` and the logarithmic derivative of `Ψ` -/

theorem sg_pen4 (k : ℤ) : sg (pen4 k) = sg k := by
  have h : pen4 k = k + 2 * (k * (k - 1)) := by unfold pen4; ring
  rw [h, sg_add, sg_two_mul, mul_one]

/-- `Ψ(x) = T(−x)`, with `T = Σ (−1)^k x^{k(2k−1)}` (`gaussT`). -/
theorem rescale_gaussT : rescale (-1 : ℤ) gaussT = psiT := by
  rw [gaussT, rescale_ser, psiT]
  exact ser_congr fun k ↦ by rw [sg_pen4, sg_mul_self]

theorem constantCoeff_pent : constantCoeff (pentagonalSeries ℤ) = 1 := by
  have h := coeff_pentagonalSeries_pentagonal (R := ℤ) 0
  have h0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [h0, coeff_zero_eq_constantCoeff_apply] at h
  rw [h]; simp

theorem constantCoeff_expand_pent (k : ℕ) (hk : k ≠ 0) : constantCoeff (expand k hk P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expand, if_pos (dvd_zero k), Nat.zero_div,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pent]

theorem expand_ne_zero_pent (k : ℕ) (hk : k ≠ 0) : expand k hk P ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [constantCoeff_expand_pent, map_zero] at this
  exact one_ne_zero this

/-- `P(−x)·P(x)·P(x⁴) = P(x²)³`. -/
theorem pent_neg_mul :
    rescale (-1 : ℤ) P * P * expand 4 (by norm_num) P = expand 2 two_ne_zero P ^ 3 := by
  have e4 : expand 4 (by norm_num) P = expand 2 two_ne_zero (expand 2 two_ne_zero P) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero P
  have h0 := pent_sq_eq_thetaS
  have h3 := congrArg (rescale (-1 : ℤ)) pent_sq_eq_thetaS
  rw [map_pow, map_mul, rescale_expand_two, rescale_thetaS] at h3
  have h4 := thetaS_mul_phi
  have h5 := congrArg (expand 2 two_ne_zero) pent_sq_eq_thetaS
  rw [map_pow, map_mul, ← e4] at h5
  have hsq : (rescale (-1 : ℤ) P * P * expand 4 (by norm_num) P) ^ 2 =
      (expand 2 two_ne_zero P ^ 3) ^ 2 := by
    linear_combination (P ^ 2 * expand 4 (by norm_num) P ^ 2) * h3 +
      (expand 2 two_ne_zero P * phi * expand 4 (by norm_num) P ^ 2) * h0 +
      (expand 2 two_ne_zero P ^ 2 * expand 4 (by norm_num) P ^ 2) * h4 -
      (expand 2 two_ne_zero P ^ 2 * (expand 2 two_ne_zero P ^ 2 +
        expand 4 (by norm_num) P * expand 2 two_ne_zero thetaS)) * h5
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hc := congrArg constantCoeff h
    have hm : constantCoeff (rescale (-1 : ℤ) P) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_pent]
    rw [map_mul, map_mul, map_neg, map_pow, hm, constantCoeff_pent, constantCoeff_expand_pent,
      constantCoeff_expand_pent] at hc
    norm_num at hc

/-- **Gauss**: `Ψ·P = P(x²)²`. -/
theorem psiT_mul_pent : psiT * P = expand 2 two_ne_zero P ^ 2 := by
  have h2 := congrArg (rescale (-1 : ℤ)) gaussT_mul_expand
  rw [map_mul, map_mul, rescale_gaussT, rescale_expand_two] at h2
  have e4 : expand 4 (by norm_num) P = expand 2 two_ne_zero (expand 2 two_ne_zero P) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero P
  rw [e4, rescale_expand_two, ← e4] at h2
  have h6 := pent_neg_mul
  have hne : expand 2 two_ne_zero P * expand 4 (by norm_num) P ≠ 0 :=
    mul_ne_zero (expand_ne_zero_pent 2 two_ne_zero) (expand_ne_zero_pent 4 (by norm_num))
  refine mul_right_cancel₀ hne ?_
  linear_combination (P * expand 4 (by norm_num) P) * h2 + expand 4 (by norm_num) P * h6

/-- `θΨ = Ψ·(S − 4·S(x²))`, `S = Σ σ(n)xⁿ`. -/
theorem thetaD_psiT :
    thetaD psiT = psiT * (sigmaS - C 4 * expand 2 two_ne_zero sigmaS) := by
  have h5 := psiT_mul_pent
  have hd := congrArg thetaD h5
  rw [pow_two, thetaD_mul, thetaD_mul] at hd
  have eP := thetaD_pent
  have eP2 := thetaD_pent_expand 2 two_ne_zero
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  rw [c4]
  push_cast at eP2
  refine mul_right_cancel₀ pentagonalSeries_ne_zero ?_
  linear_combination hd - psiT * eP + (2 * expand 2 two_ne_zero P) * eP2 +
    (4 * expand 2 two_ne_zero sigmaS) * h5

/-! ### Rung 4 under Ramanujan's identity -/

/-- `E₄ = 1 + 240·Σ σ₃(n)xⁿ`. -/
noncomputable def eisFour : ℤ⟦X⟧ := 1 + C 240 * sigma3S

/-- Under Ramanujan's identity the second bracket of `Ψ` is `Ψ²` times a form of weight 4:
`9·(Ψ² + 16·Ψ·θΨ + 96·(θΨ)² − 32·Ψ·θ²Ψ) = Ψ²·(2𝓔² + 8·E₄(x²) − E₄)`. -/
theorem nine_psiBracket (hR : RamanujanSigma) :
    C 9 * psiBracket =
      psiT ^ 2 * (C 2 * eisTwo ^ 2 + C 8 * expand 2 two_ne_zero eisFour - eisFour) := by
  have h1 := thetaD_psiT
  have h2 : thetaD (thetaD psiT) =
      thetaD psiT * (sigmaS - C 4 * expand 2 two_ne_zero sigmaS) +
        psiT * (thetaD sigmaS - C 4 * (C 2 * expand 2 two_ne_zero (thetaD sigmaS))) := by
    conv_lhs => rw [h1]
    rw [thetaD_mul, thetaD_sub, thetaD_const_mul, thetaD_expand]
    simp only [Nat.cast_ofNat]
  have hR' : C (6 : ℤ) * thetaD sigmaS = sigmaS - C (12 : ℤ) * sigmaS ^ 2 + C (5 : ℤ) * sigma3S := hR
  have hR2 := congrArg (expand 2 two_ne_zero) hR'
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c5 : (C 5 : ℤ⟦X⟧) = 5 := by simp
  have c6 : (C 6 : ℤ⟦X⟧) = 6 := by simp
  have c8 : (C 8 : ℤ⟦X⟧) = 8 := by simp
  have c9 : (C 9 : ℤ⟦X⟧) = 9 := by simp
  have c12 : (C 12 : ℤ⟦X⟧) = 12 := by simp
  have c16 : (C 16 : ℤ⟦X⟧) = 16 := by simp
  have c24 : (C 24 : ℤ⟦X⟧) = 24 := by simp
  have c32 : (C 32 : ℤ⟦X⟧) = 32 := by simp
  have c96 : (C 96 : ℤ⟦X⟧) = 96 := by simp
  have c240 : (C 240 : ℤ⟦X⟧) = 240 := by simp
  rw [c5, c6, c12] at hR' hR2
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hR2
  rw [c2, c4] at h2
  rw [c4] at h1
  rw [psiBracket, eisTwo, eisFour, h2, h1, c2, c8, c9, c16, c24, c32, c96, c240]
  simp only [map_add, map_one, map_mul, map_ofNat]
  linear_combination (-48 * psiT ^ 2) * hR' + (384 * psiT ^ 2) * hR2

/-- **The fourth rung at `i`, under Ramanujan's identity**:
`9·Σ α⁴·q^{N(α)} = q·(Ψ²·(2𝓔² + 8·E₄(x²) − E₄(x)))(q⁴)`, at every `N`. -/
theorem rungI_four (hR : RamanujanSigma) (N : ℕ) :
    9 * rungI 4 N = 2 * coeff N (X * expand 4 (by norm_num)
      (psiT ^ 2 * (C 2 * eisTwo ^ 2 + C 8 * expand 2 two_ne_zero eisFour - eisFour))) := by
  have c9 : (C 9 : ℤ⟦X⟧) = 9 := by simp
  have h : X * expand 4 (by norm_num) (C 9 * psiBracket) =
      C 9 * (X * expand 4 (by norm_num) psiBracket) := by
    rw [c9, map_mul, map_ofNat]; ring
  rw [← nine_psiBracket hR, h, coeff_C_mul, rungI_four_bracket]
  ring

end TauTrack.LatticeLadder
