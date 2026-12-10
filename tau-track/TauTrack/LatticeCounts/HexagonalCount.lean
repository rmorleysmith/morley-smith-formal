module

public import TauTrack.CMCurves.KunnethTrace27

/-!
# The hexagonal lattice and the pentagonal numbers: `P·Θ_hex = Σ (−1)^k (1 − 6k) x^{k(3k−1)/2}`

`pent_mul_thetaHex`: with `P = ∏(1 − xⁿ)` and `Θ_hex = Σ_{β ∈ ℤ[ω]} x^{N(β)}`,

**`P·Θ_hex = Σ_{k ∈ ℤ} (−1)^k (1 − 6k) x^{k(3k−1)/2}`.**

Proof by lattice points. Multiply by `P`: by `P²φ = A₂` and `P²ψ = 2A₁` (`CMCurves/Level27Series.lean`) the
left side is `A₂·φ(x³) + 2x·A₁·ψ(x³)`, two theta series of the plane with a linear weight, and the
right side is the theta series of the plane with exponent `pen c + pen k` and weight
`(−1)^{c+k}(1 − 6k)`. On a fibre, the part `3(c − k)` of the weight cancels under the exchange
`c ↔ k`, and the points with `c + k` even, resp. odd, are the two planes on the left turned by 45°:
`(m, t) = (−(c + k)/2, (c − k)/2)` and `(m, u) = ((c + k − 1)/2, (c − k − 1)/2)`.

With `LatticeCounts/LambertChi3.lean` (`P·L = −Σ (−1)^k k x^{k(3k−1)/2}` for the Lambert series
`L = Σ_{d ∣ N} χ₋₃(d) x^N`) this gives `Θ_hex = 1 + 6L`: the number of points of norm `N` of the
hexagonal lattice is `6·Σ_{d ∣ N} χ₋₃(d)`.

S56 direction 4 (the unpublished plan of S56), 27 Nov 2026.

Batch S54 (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.LatticeCounts.Lattice

open TauTrack.CMCurves.Lattice TauTrack.CMCurves

/-- The fibre identity behind `P²·Θ_hex = P·Σ (−1)^k (1 − 6k) x^{pen k}`. -/
theorem fibre_hex (N : ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * CMCurves.Lattice.sq v.2 = N}, (6 * v.1 + 1) +
      2 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * ob v.2) = N}, (3 * v.1 + 1) =
    ∑ᶠ v ∈ {v : ℤ × ℤ | pen v.1 + pen v.2 = N}, sg v.1 * (sg v.2 * (1 - 6 * v.2)) := by
  set T := {v : ℤ × ℤ | pen v.1 + pen v.2 = N} with hT
  have hTf : T.Finite := finFib_prod pen pen pen_nonneg pen_nonneg finFib_pen finFib_pen N
  -- the weight is `(−1)^{c+k}(1 − 3(c + k))` plus a part that cancels under `c ↔ k`
  have e1 : ∑ᶠ v ∈ T, sg v.1 * (sg v.2 * (1 - 6 * v.2)) =
      ∑ᶠ v ∈ T, sg (v.1 + v.2) * (1 - 3 * (v.1 + v.2)) +
        ∑ᶠ v ∈ T, sg (v.1 + v.2) * (3 * (v.1 - v.2)) := by
    rw [← finsum_mem_add_distrib hTf]
    exact finsum_mem_congr rfl fun v _ ↦ by rw [sg_add]; ring
  have e2 : ∑ᶠ v ∈ T, sg (v.1 + v.2) * (3 * (v.1 - v.2)) = 0 := by
    refine finsum_mem_involution hTf (fun v ↦ (v.2, v.1)) ?_ ?_ ?_
    · rintro ⟨c, k⟩ hv
      simp only [hT, Set.mem_ofPred_eq] at hv ⊢
      linarith
    · rintro ⟨c, k⟩ _
      rfl
    · rintro ⟨c, k⟩ _
      simp only
      rw [add_comm k c]; ring
  have s := finsum_mem_split2 hTf (fun v ↦ v.1 + v.2)
    (fun v ↦ sg (v.1 + v.2) * (1 - 3 * (v.1 + v.2)))
  beta_reduce at s
  have b0 : ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + 3 * CMCurves.Lattice.sq v.2 = N}, (6 * v.1 + 1) =
      ∑ᶠ v ∈ T ∩ {v | (v.1 + v.2) % 2 = 0}, sg (v.1 + v.2) * (1 - 3 * (v.1 + v.2)) := by
    refine finsum_mem_bij (fun v ↦ (-v.1 + v.2, -v.1 - v.2))
      (fun v ↦ (-((v.1 + v.2) / 2), (v.1 - v.2) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, t⟩ hv
      simp only [hT, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold a2e CMCurves.Lattice.sq at hv
      linarith [two_mul_pen (-m + t), two_mul_pen (-m - t)]
    · rintro ⟨c, k⟩ hv
      simp only [hT, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨s, hs⟩ : ∃ s, c + k = 2 * s := ⟨(c + k) / 2, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, c - k = 2 * d := ⟨(c - k) / 2, by omega⟩
      rw [show (c + k) / 2 = s by omega, show (c - k) / 2 = d by omega]
      obtain rfl : c = s + d := by omega
      obtain rfl : k = s - d := by omega
      unfold a2e CMCurves.Lattice.sq
      linarith [two_mul_pen (s + d), two_mul_pen (s - d)]
    · rintro ⟨m, t⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨c, k⟩ hv
      simp only [hT, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, t⟩ _
      simp only
      rw [sg_eq_of_even (by omega : ((-m + t + (-m - t)) - 0) % 2 = 0), sg_zero]; ring
  have b1 : 2 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (a1e v.1 + 3 * ob v.2) = N}, (3 * v.1 + 1) =
      ∑ᶠ v ∈ T ∩ {v | (v.1 + v.2) % 2 = 1}, sg (v.1 + v.2) * (1 - 3 * (v.1 + v.2)) := by
    rw [mul_finsum_mem]
    refine finsum_mem_bij (fun v ↦ (v.1 + v.2 + 1, v.1 - v.2))
      (fun v ↦ ((v.1 + v.2 - 1) / 2, (v.1 - v.2 - 1) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, u⟩ hv
      simp only [hT, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold a1e ob at hv
      linarith [two_mul_pen (m + u + 1), two_mul_pen (m - u)]
    · rintro ⟨c, k⟩ hv
      simp only [hT, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨s, hs⟩ : ∃ s, c + k = 2 * s + 1 := ⟨(c + k) / 2, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, c - k = 2 * d + 1 := ⟨(c - k) / 2, by omega⟩
      rw [show (c + k - 1) / 2 = s by omega, show (c - k - 1) / 2 = d by omega]
      obtain rfl : c = s + d + 1 := by omega
      obtain rfl : k = s - d := by omega
      unfold a1e ob
      linarith [two_mul_pen (s + d + 1), two_mul_pen (s - d)]
    · rintro ⟨m, u⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨c, k⟩ hv
      simp only [hT, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, u⟩ _
      simp only
      rw [sg_eq_neg_of_odd (by omega : ((m + u + 1 + (m - u)) - 0) % 2 = 1), sg_zero]; ring
  rw [e1, e2, add_zero, s, b0, b1]

/-- `D = Σ_k (−1)^k k x^{k(3k−1)/2}`, the pentagonal series with the linear weight. -/
noncomputable def pentD : ℤ⟦X⟧ := ser pen fun k ↦ sg k * k

/-- **`P·Θ_hex = Σ (−1)^k (1 − 6k) x^{k(3k−1)/2}`**, written `P − 6D`. -/
theorem pent_mul_thetaHex : pentagonalSeries ℤ * thetaHex = pentagonalSeries ℤ - C 6 * pentD := by
  have h3s : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * CMCurves.Lattice.sq v := fun v ↦ mul_nonneg (by norm_num) (sq_nonneg' v)
  have h3o : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * ob v := fun v ↦ mul_nonneg (by norm_num) (ob_nonneg v)
  -- the right side as one lattice series
  have hR : pentagonalSeries ℤ - C 6 * pentD = ser pen fun k ↦ sg k * (1 - 6 * k) := by
    rw [pentagonalSeries_eq_ser, pentD, ← ser_const_mul _ _ _ finFib_pen]
    ext N
    rw [map_sub, coeff_ser, coeff_ser, coeff_ser, ← finsum_mem_sub_distrib _ _ (finFib_pen _)]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  have key : pentagonalSeries ℤ * (pentagonalSeries ℤ * thetaHex) =
      pentagonalSeries ℤ * (ser pen fun k ↦ sg k * (1 - 6 * k)) := by
    have hL : pentagonalSeries ℤ * (pentagonalSeries ℤ * thetaHex) =
        A2 * expand 3 (by norm_num) phi + C 2 * (X ^ 1 * (A1 * expand 3 (by norm_num) psi)) := by
      rw [thetaHex, ← pent_sq_mul_phi]
      linear_combination (X * expand 3 (by norm_num) psi) * pent_sq_mul_psi
    rw [hL]
    conv_rhs => rw [pentagonalSeries_eq_ser]
    rw [A1, A2, phi, psi, expand_ser 3 (by norm_num) _ _ sq_nonneg',
      expand_ser 3 (by norm_num) _ _ ob_nonneg,
      ser_mul _ _ _ _ a2e_nonneg h3s finFib_a2e (finFib_mul 3 (by norm_num) finFib_sq),
      ser_mul _ _ _ _ a1e_nonneg h3o finFib_a1e (finFib_mul 3 (by norm_num) finFib_ob),
      X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (a1e_nonneg _) (h3o _)),
      ser_mul _ _ _ _ pen_nonneg pen_nonneg finFib_pen finFib_pen]
    ext N
    rw [map_add, coeff_C_mul, coeff_ser, coeff_ser, coeff_ser]
    simp only [mul_one, Nat.cast_ofNat, Nat.cast_one]
    exact fibre_hex N
  rw [hR]
  exact mul_left_cancel₀ pentagonalSeries_ne_zero key

end TauTrack.LatticeCounts.Lattice
