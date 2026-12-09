module

public import TauTrack.LatticeCounts.LambertChi4
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Sums of two squares: `r₂(N) = 4·Σ_{d ∣ N} χ₋₄(d)`

`card_two_squares`: **for `N ≥ 1`, the number of pairs `(a, b)` of integers with `a² + b² = N` is
`4·Σ_{d ∣ N} χ₋₄(d)`** (Jacobi's two-square theorem). As series, `phi_sq_eq`: `φ² = 1 + 4L₄`, the
theta series of `ℤ[i]` against the Lambert series of `χ₋₄`, the coefficients of
`ζ(s)·L(s, χ₋₄) = ζ_{ℚ(i)}(s)`.

As at `ρ` (`LatticeCounts/LambertChi3.lean`), the lattice and the divisor sum are each compared with one series,
here `T = Σ (−1)^k x^{k(2k−1)}` with its linear weight `D₄`:

* divisor side, `gaussT_mul_lamGauss`: `T·L₄ = −D₄` (`LatticeCounts/LambertChi4.lean`, the `z`-derivative of the
  finite triple product);
* lattice side, `gaussT_mul_phi_sq`: `T·φ² = P(−x)³ = T − 4D₄`. Here the planes do not match by an
  isometry, and the proof goes through products: `T·P(x²) = P(x⁴)·P(x)` (the same finite product,
  evaluated), Gauss's `P² = P(x²)·θ` (`pent_sq_eq`) at `x` and `−x`, the plane identity
  `θ·φ = θ(x²)²` (`thetaS_mul_phi`: the points `(m, n)` with `m + n` even are the plane turned by
  45°, the others cancel under `m ↔ n`), and Jacobi's `P³` at `−x` (`pent_neg_cube`).

S56 direction 4 at `i` (the unpublished plan of S56), 27 Nov 2026.

Batch S54 (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeCounts.Lattice

open TauTrack.CMCurves.Lattice TauTrack.CMCurves

/-! ### `x ↦ −x` on lattice series -/

theorem rescale_ser {ι : Type*} (e : ι → ℤ) (w : ι → ℤ) :
    rescale (-1 : ℤ) (ser e w) = ser e fun v ↦ sg (e v) * w v := by
  ext N
  rw [coeff_rescale, coeff_ser, coeff_ser, mul_finsum_mem]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv
  rw [hv, sg_natCast]

theorem rescale_expand_two (f : ℤ⟦X⟧) :
    rescale (-1 : ℤ) (expand 2 two_ne_zero f) = expand 2 two_ne_zero f := by
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with h
  · rw [(even_iff_two_dvd.mpr h).neg_one_pow, one_mul]
  · rw [mul_zero]

theorem sg_sq (t : ℤ) : sg (CMCurves.Lattice.sq t) = sg t := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self t
  have h : CMCurves.Lattice.sq t = t + 2 * k := by unfold CMCurves.Lattice.sq; linarith
  rw [h, sg_add, sg_two_mul, mul_one]

/-- The signed theta series of `ℤ`, as a lattice series. -/
noncomputable def thetaS : ℤ⟦X⟧ := ser CMCurves.Lattice.sq sg

theorem rescale_phi : rescale (-1 : ℤ) phi = thetaS := by
  rw [phi, rescale_ser, thetaS]
  exact ser_congr fun t ↦ by rw [sg_sq, mul_one]

theorem rescale_thetaS : rescale (-1 : ℤ) thetaS = phi := by
  rw [thetaS, rescale_ser, phi]
  exact ser_congr fun t ↦ by rw [sg_sq, sg_mul_self]

/-- Gauss's series `thetaSigned` (`CMCurves/GaussIdentity.lean`) is the lattice series `thetaS`. -/
theorem thetaSigned_eq : thetaSigned = thetaS := by
  ext n
  rw [thetaSigned, coeff_mk, thetaS, coeff_ser]
  by_cases h0 : n = 0
  · subst h0
    have : {t : ℤ | CMCurves.Lattice.sq t = ((0 : ℕ) : ℤ)} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, CMCurves.Lattice.sq, Nat.cast_zero]
      exact pow_eq_zero_iff two_ne_zero
    rw [if_pos rfl, this, finsum_mem_singleton, sg_zero]
  · rw [if_neg h0]
    by_cases hsq : IsSquare n
    · obtain ⟨r, rfl⟩ := hsq
      have hr : r ≠ 0 := by rintro rfl; exact h0 rfl
      have hset : {t : ℤ | CMCurves.Lattice.sq t = ((r * r : ℕ) : ℤ)} = {(r : ℤ), -(r : ℤ)} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, CMCurves.Lattice.sq]
        constructor
        · intro h
          exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [h]; push_cast; ring)
        · rintro (rfl | rfl) <;> push_cast <;> ring
      rw [if_pos ⟨r, rfl⟩, hset, finsum_mem_pair (by omega), sg_neg, sg_natCast, Nat.sqrt_eq]
      ring
    · rw [if_neg hsq]
      symm
      refine finsum_mem_of_eqOn_zero fun t ht ↦ ?_
      simp only [Set.mem_ofPred_eq, CMCurves.Lattice.sq] at ht
      exfalso
      apply hsq
      refine ⟨t.natAbs, ?_⟩
      zify
      rw [← ht, ← sq_abs, pow_two]

local notation "P" => pentagonalSeries ℤ

/-- Gauss's identity with the lattice series: `P² = P(x²)·θ`. -/
theorem pent_sq_eq_thetaS : P ^ 2 = expand 2 two_ne_zero P * thetaS := by
  rw [← thetaSigned_eq]; exact pent_sq_eq

/-- `P(−x)`. -/
noncomputable def pentNeg : ℤ⟦X⟧ := rescale (-1 : ℤ) P

/-- `P(−x)² = P(x²)·φ`. -/
theorem pentNeg_sq : pentNeg ^ 2 = expand 2 two_ne_zero P * phi := by
  have h := congrArg (rescale (-1 : ℤ)) pent_sq_eq_thetaS
  rwa [map_pow, map_mul, rescale_expand_two, rescale_thetaS] at h

/-! ### The plane identity `θ·φ = θ(x²)²` -/

theorem fibre_theta_phi (N : ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | CMCurves.Lattice.sq v.1 + CMCurves.Lattice.sq v.2 = N}, sg v.1 =
      ∑ᶠ v ∈ {v : ℤ × ℤ | 2 * CMCurves.Lattice.sq v.1 + 2 * CMCurves.Lattice.sq v.2 = N}, sg v.1 * sg v.2 := by
  set S := {v : ℤ × ℤ | CMCurves.Lattice.sq v.1 + CMCurves.Lattice.sq v.2 = N} with hS
  have hSf : S.Finite := finFib_prod CMCurves.Lattice.sq CMCurves.Lattice.sq sq_nonneg' sq_nonneg' finFib_sq finFib_sq N
  have s := finsum_mem_split2 hSf (fun v ↦ v.1 + v.2) (fun v ↦ sg v.1)
  beta_reduce at s
  have b0 : ∑ᶠ v ∈ {v : ℤ × ℤ | 2 * CMCurves.Lattice.sq v.1 + 2 * CMCurves.Lattice.sq v.2 = N}, sg v.1 * sg v.2 =
      ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 0}, sg v.1 := by
    refine finsum_mem_bij (fun v ↦ (v.1 + v.2, v.1 - v.2))
      (fun v ↦ ((v.1 + v.2) / 2, (v.1 - v.2) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold CMCurves.Lattice.sq at *
      linarith
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨a, ha⟩ : ∃ a, m + n = 2 * a := ⟨(m + n) / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, m - n = 2 * b := ⟨(m - n) / 2, by omega⟩
      rw [show (m + n) / 2 = a by omega, show (m - n) / 2 = b by omega]
      obtain rfl : m = a + b := by omega
      obtain rfl : n = a - b := by omega
      unfold CMCurves.Lattice.sq at *
      linarith
    · rintro ⟨a, b⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ _
      simp only
      rw [sg_add]
  have b1 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 1}, sg v.1 = 0 := by
    refine finsum_mem_involution (hSf.subset Set.inter_subset_left) (fun v ↦ (v.2, v.1)) ?_ ?_ ?_
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linarith [hv.1], by omega⟩
    · rintro ⟨m, n⟩ _
      rfl
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only
      exact sg_eq_neg_of_odd (by omega)
  rw [s, b1, add_zero, b0]

/-- **`θ·φ = θ(x²)²`.** -/
theorem thetaS_mul_phi : thetaS * phi = (expand 2 two_ne_zero thetaS) ^ 2 := by
  have h2 : ∀ v, 0 ≤ ((2 : ℕ) : ℤ) * CMCurves.Lattice.sq v := fun v ↦ mul_nonneg (by norm_num) (sq_nonneg' v)
  have f2 := finFib_mul 2 two_ne_zero finFib_sq
  rw [thetaS, phi, expand_ser 2 two_ne_zero _ _ sq_nonneg',
    pow_two (ser (fun v : ℤ ↦ ((2 : ℕ) : ℤ) * CMCurves.Lattice.sq v) sg),
    ser_mul _ _ _ _ sq_nonneg' sq_nonneg' finFib_sq finFib_sq, ser_mul _ _ _ _ h2 h2 f2 f2]
  ext N
  rw [coeff_ser, coeff_ser]
  simp only [mul_one, Nat.cast_ofNat]
  exact fibre_theta_phi N

/-! ### `P(−x)·P(x)·P(x⁴) = P(x²)³` -/

theorem constantCoeff_pent : constantCoeff P = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = pentagonal 0 from by simp [pentagonal_def],
    coeff_pentagonalSeries_pentagonal]
  simp

theorem constantCoeff_pentNeg : constantCoeff pentNeg = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, pentNeg, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pent]

theorem pentNeg_mul : pentNeg * P * expand 4 (by norm_num) P = (expand 2 two_ne_zero P) ^ 3 := by
  have hb := thetaS_mul_phi
  have g := pent_sq_eq_thetaS
  have hii := pentNeg_sq
  have g2 : (expand 2 two_ne_zero P) ^ 2 =
      expand 4 (by norm_num) P * expand 2 two_ne_zero thetaS := by
    have h := congrArg (expand 2 two_ne_zero) g
    rw [map_pow, map_mul, ← expand_mul] at h
    exact h
  have hNP : (pentNeg * P) ^ 2 =
      (expand 2 two_ne_zero P) ^ 2 * (expand 2 two_ne_zero thetaS) ^ 2 := by
    rw [mul_pow, hii, g]
    linear_combination ((expand 2 two_ne_zero P) ^ 2) * hb
  have hsq : (pentNeg * P * expand 4 (by norm_num) P) ^ 2 =
      ((expand 2 two_ne_zero P) ^ 3) ^ 2 := by
    linear_combination ((expand 4 (by norm_num) P) ^ 2) * hNP -
      ((expand 2 two_ne_zero P) ^ 2 * ((expand 2 two_ne_zero P) ^ 2 +
        expand 4 (by norm_num) P * expand 2 two_ne_zero thetaS)) * g2
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
  · exact h
  · exfalso
    have hc := congrArg constantCoeff h
    simp only [map_mul, map_neg, map_pow, constantCoeff_expand, constantCoeff_pent,
      constantCoeff_pentNeg] at hc
    norm_num at hc

/-! ### Jacobi's identity at `−x` -/

theorem sg_tri_two_mul (k : ℤ) : sg (tri (2 * k)) = sg k := by
  have h : tri (2 * k) = k + 2 * (k * (k - 1)) := by linarith [two_mul_tri (2 * k)]
  rw [h, sg_add, sg_two_mul, mul_one]

theorem fibre_jacobi_neg (N : ℤ) :
    ∑ᶠ a ∈ {a : ℤ | tri a = N}, -(sg (tri a) * (sg a * a)) =
      ∑ᶠ k ∈ {k : ℤ | pen4 k = N}, sg k * (1 - 4 * k) := by
  set S := {a : ℤ | tri a = N} with hS
  set K := {k : ℤ | pen4 k = N} with hK
  have hSf : S.Finite := finFib_tri N
  have hKf : K.Finite := finFib_pen4 N
  have s := finsum_mem_split2 hSf (fun a ↦ a) (fun a ↦ -(sg (tri a) * (sg a * a)))
  beta_reduce at s
  have b0 : ∑ᶠ k ∈ K, -(sg k * (2 * k)) =
      ∑ᶠ a ∈ S ∩ {a | a % 2 = 0}, -(sg (tri a) * (sg a * a)) := by
    refine finsum_mem_bij (fun k ↦ 2 * k) (fun a ↦ a / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [hS, hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨?_, by omega⟩
      unfold pen4 at hk
      linarith [two_mul_tri (2 * k)]
    · intro a ha
      simp only [hS, hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨ha, hp⟩ := ha
      obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
      rw [show 2 * k / 2 = k by omega]
      unfold pen4
      linarith [two_mul_tri (2 * k)]
    · intro k _
      show 2 * k / 2 = k
      omega
    · intro a ha
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at ha
      show 2 * (a / 2) = a
      omega
    · intro k _
      show -(sg k * (2 * k)) = -(sg (tri (2 * k)) * (sg (2 * k) * (2 * k)))
      rw [sg_tri_two_mul, sg_two_mul, one_mul]
  have b1 : ∑ᶠ k ∈ K, sg k * (1 - 2 * k) =
      ∑ᶠ a ∈ S ∩ {a | a % 2 = 1}, -(sg (tri a) * (sg a * a)) := by
    refine finsum_mem_bij (fun k ↦ 1 - 2 * k) (fun a ↦ (1 - a) / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [hS, hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨?_, by omega⟩
      rw [tri_one_sub]
      unfold pen4 at hk
      linarith [two_mul_tri (2 * k)]
    · intro a ha
      simp only [hS, hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨ha, hp⟩ := ha
      obtain ⟨k, rfl⟩ : ∃ k, a = 1 - 2 * k := ⟨(1 - a) / 2, by omega⟩
      rw [show (1 - (1 - 2 * k)) / 2 = k by omega]
      rw [tri_one_sub] at ha
      unfold pen4
      linarith [two_mul_tri (2 * k)]
    · intro k _
      show (1 - (1 - 2 * k)) / 2 = k
      omega
    · intro a ha
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at ha
      show 1 - 2 * ((1 - a) / 2) = a
      omega
    · intro k _
      show sg k * (1 - 2 * k) = -(sg (tri (1 - 2 * k)) * (sg (1 - 2 * k) * (1 - 2 * k)))
      rw [tri_one_sub, sg_tri_two_mul, sg_eq_neg_of_odd (by omega : ((1 - 2 * k) - 0) % 2 = 1),
        sg_zero]
      ring
  rw [s, ← b0, ← b1, ← finsum_mem_add_distrib hKf]
  exact finsum_mem_congr rfl fun k _ ↦ by ring

/-- **Jacobi at `−x`**: `P(−x)³ = Σ_k (−1)^k (1 − 4k) x^{k(2k−1)} = T − 4D₄`. -/
theorem pent_neg_cube : pentNeg ^ 3 = gaussT - C 4 * gaussD := by
  have hR : gaussT - C 4 * gaussD = ser pen4 fun k ↦ sg k * (1 - 4 * k) := by
    rw [gaussT, gaussD, ← ser_const_mul _ _ _ finFib_pen4]
    ext N
    rw [map_sub, coeff_ser, coeff_ser, coeff_ser, ← finsum_mem_sub_distrib _ _ (finFib_pen4 _)]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  rw [hR, pentNeg, ← map_pow, pentagonalSeries_pow_three, map_neg, rescale_ser,
    ← ser_neg _ _ finFib_tri]
  ext N
  rw [coeff_ser, coeff_ser]
  exact fibre_jacobi_neg N

/-! ### The count -/

/-- **`T·φ² = P(−x)³`.** -/
theorem gaussT_mul_phi_sq : gaussT * phi ^ 2 = pentNeg ^ 3 := by
  have hT := gaussT_mul_expand
  have hii := pentNeg_sq
  have hiii := pentNeg_mul
  have hne : (expand 2 two_ne_zero P) ^ 3 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp only [map_pow, constantCoeff_expand, constantCoeff_pent, map_zero] at hc
    norm_num at hc
  apply mul_left_cancel₀ hne
  linear_combination ((expand 2 two_ne_zero P * phi) ^ 2) * hT -
    (expand 4 (by norm_num) P * P * (pentNeg ^ 2 + expand 2 two_ne_zero P * phi)) * hii +
    (pentNeg ^ 3) * hiii

theorem gaussT_ne_zero : gaussT ≠ 0 := by
  intro h
  have hT := gaussT_mul_expand
  rw [h, zero_mul] at hT
  have hc := congrArg constantCoeff hT
  simp only [map_mul, constantCoeff_expand, constantCoeff_pent, map_zero] at hc
  norm_num at hc

/-- **`φ² = 1 + 4L₄`.** -/
theorem phi_sq_eq : phi ^ 2 = 1 + C 4 * lamGauss := by
  have h1 := gaussT_mul_phi_sq
  rw [pent_neg_cube] at h1
  have h2 := gaussT_mul_lamGauss
  have : gaussT * (phi ^ 2 - (1 + C 4 * lamGauss)) = 0 := by
    linear_combination h1 - C 4 * h2
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 gaussT_ne_zero
  · exact sub_eq_zero.mp h3

/-- **Jacobi's two-square theorem**: for `N ≥ 1`, the number of `(a, b) ∈ ℤ²` with
`a² + b² = N` is `4·Σ_{d ∣ N} χ₋₄(d)`. -/
theorem card_two_squares {N : ℕ} (hN : N ≠ 0) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + v.2 ^ 2 = N}, (1 : ℤ) = 4 * ∑ d ∈ N.divisors, chi4 d := by
  have h := congrArg (coeff N) phi_sq_eq
  rw [map_add, coeff_C_mul, lamGauss, coeff_mk, coeff_one, if_neg hN, zero_add, pow_two, phi,
    ser_mul _ _ _ _ sq_nonneg' sq_nonneg' finFib_sq finFib_sq, coeff_ser] at h
  simp only [mul_one, CMCurves.Lattice.sq] at h
  exact h

theorem chi4_eq (d : ℕ) : chi4 d = ZMod.χ₄ d := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  unfold chi4
  split_ifs <;> first | rfl | omega

/-- The same with Mathlib's character `χ₄`. -/
theorem card_two_squares_chi {N : ℕ} (hN : N ≠ 0) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + v.2 ^ 2 = N}, (1 : ℤ) =
      4 * ∑ d ∈ N.divisors, ZMod.χ₄ d := by
  rw [card_two_squares hN]
  simp_rw [chi4_eq]

end TauTrack.LatticeCounts.Lattice
