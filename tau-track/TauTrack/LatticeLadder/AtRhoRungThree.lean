module

public import TauTrack.LatticeLadder.AtRho

/-!
# The third rung at `ρ` is `η(3z)⁸`

`rung_three`: **`Σ_{α ∈ 1 + 3ℤ[ω]} α³·q^{N(α)} = η(3z)⁸ = q·∏(1 − q^{3n})⁸`** (as
`rung 3 N = 2·[q^N] q·P(q³)⁸`).

Two ingredients, with `θ = x·d/dx` (`thetaD`), which multiplies the weight of a lattice point by its
exponent (`thetaD_ser`):

* `wronskian`: **`φ·ψ + 4(φ·θψ − θφ·ψ) = 2P⁶`**, an eta identity: the Wronskian of the two theta
  series of weight `1/2` is `η⁶`. On the plane `(t, u)` the left weight is
  `(2u + 1)² − (2t)² = (2u + 1 − 2t)(2u + 1 + 2t)`, a product of two linear forms in the
  coordinates turned by 45°, and `P⁶ = J²` is the plane `(a, b)` with weight `(−1)^{a+b}ab`
  (Jacobi). The two parity classes of `a + b` are two copies of the plane `(t, u)`.
* `twelve_mul_rung_three`: the cubic weight. `α³` is the same for `α`, `ωα`, `ω²α`, so three times
  the rung is the sum over the points `(X + Y√−3)/2`, `X ≡ 2 (mod 3)`, of
  `X(X² − 9Y²)/4 = α³ + ᾱ³`. In these coordinates the weight is `X³ − 9XY²`: a cube on one axis,
  and a linear weight on one axis times a square on the other. So the rung is
  `θA·φ` and `A·θφ` terms for the two parity classes (`three_mul_rung_three`).

Then `P²ψ = 2A₁`, `P²φ = A₂` and the Leibniz rule reduce the rung to `3P²` times the Wronskian.

S56 stage 1(c), `k = 3` (the unpublished plan of S56), 28 Nov 2026.
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.CMCurves.Lattice

/-! ### `θ = x·d/dx` -/

/-- `θ f = x·f′`: the coefficient of `xⁿ` is multiplied by `n`. -/
noncomputable def thetaD (f : ℤ⟦X⟧) : ℤ⟦X⟧ := mk fun n ↦ (n : ℤ) * coeff n f

theorem coeff_thetaD (n : ℕ) (f : ℤ⟦X⟧) : coeff n (thetaD f) = n * coeff n f := coeff_mk _ _

theorem thetaD_mul (f g : ℤ⟦X⟧) : thetaD (f * g) = thetaD f * g + f * thetaD g := by
  ext n
  rw [coeff_thetaD, map_add, coeff_mul, coeff_mul, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp' := mem_antidiagonal.mp hp
  rw [coeff_thetaD, coeff_thetaD, ← hp']
  push_cast
  ring

theorem thetaD_const_mul (c : ℤ) (f : ℤ⟦X⟧) : thetaD (C c * f) = C c * thetaD f := by
  ext n
  rw [coeff_thetaD, coeff_C_mul, coeff_C_mul, coeff_thetaD]
  ring

/-- `θ` multiplies the weight of a lattice point by its exponent. -/
theorem thetaD_ser {ι : Type*} (e : ι → ℤ) (w : ι → ℤ) :
    thetaD (ser e w) = ser e fun v ↦ e v * w v := by
  ext N
  rw [coeff_thetaD, coeff_ser, coeff_ser, mul_finsum_mem]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv
  rw [hv]

/-! ### The Wronskian of `φ` and `ψ` is `2P⁶` -/

theorem fibre_wronskian (N : ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | Lattice.sq v.1 + ob v.2 = N}, (1 + 4 * ob v.2 - 4 * Lattice.sq v.1) =
      2 * ∑ᶠ v ∈ {v : ℤ × ℤ | tri v.1 + tri v.2 = N}, sg v.1 * v.1 * (sg v.2 * v.2) := by
  set L := {v : ℤ × ℤ | Lattice.sq v.1 + ob v.2 = N} with hL
  set S := {v : ℤ × ℤ | tri v.1 + tri v.2 = N} with hS
  have hLf : L.Finite := finFib_prod Lattice.sq ob sq_nonneg' ob_nonneg finFib_sq finFib_ob N
  have hSf : S.Finite := finFib_prod tri tri tri_nonneg tri_nonneg finFib_tri finFib_tri N
  have e1 : ∑ᶠ v ∈ L, (1 + 4 * ob v.2 - 4 * Lattice.sq v.1) =
      ∑ᶠ v ∈ L, 2 * ((v.1 + v.2 + 1) * (2 * v.2 + 1 - 2 * v.1)) -
        ∑ᶠ v ∈ L, (2 * v.2 + 1 - 2 * v.1) := by
    rw [← finsum_mem_sub_distrib _ _ hLf]
    exact finsum_mem_congr rfl fun v _ ↦ by unfold ob Lattice.sq; ring
  have e2 : ∑ᶠ v ∈ L, (2 * v.2 + 1 - 2 * v.1) = 0 := by
    refine finsum_mem_involution hLf (fun v ↦ (-v.1, -1 - v.2)) ?_ ?_ ?_
    · rintro ⟨t, u⟩ hv
      simp only [hL, Set.mem_ofPred_eq] at hv ⊢
      unfold Lattice.sq ob at *
      linarith
    · rintro ⟨t, u⟩ _
      simp
    · rintro ⟨t, u⟩ _
      simp only
      ring
  have s := finsum_mem_split2 hSf (fun v ↦ v.1 + v.2) (fun v ↦ sg v.1 * v.1 * (sg v.2 * v.2))
  beta_reduce at s
  have b0 : ∑ᶠ v ∈ L, (v.2 + 1 + v.1) * (v.2 + 1 - v.1) =
      ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 0}, sg v.1 * v.1 * (sg v.2 * v.2) := by
    refine finsum_mem_bij (fun v ↦ (v.2 + 1 + v.1, v.2 + 1 - v.1))
      (fun v ↦ ((v.1 - v.2) / 2, (v.1 + v.2 - 2) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨t, u⟩ hv
      simp only [hL, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold Lattice.sq ob at hv
      linarith [two_mul_tri (u + 1 + t), two_mul_tri (u + 1 - t)]
    · rintro ⟨a, b⟩ hv
      simp only [hL, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨t, ht⟩ : ∃ t, a - b = 2 * t := ⟨(a - b) / 2, by omega⟩
      obtain ⟨u, hu⟩ : ∃ u, a + b - 2 = 2 * u := ⟨(a + b - 2) / 2, by omega⟩
      rw [show (a - b) / 2 = t by omega, show (a + b - 2) / 2 = u by omega]
      obtain rfl : a = u + 1 + t := by omega
      obtain rfl : b = u + 1 - t := by omega
      unfold Lattice.sq ob
      linarith [two_mul_tri (u + 1 + t), two_mul_tri (u + 1 - t)]
    · rintro ⟨t, u⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨t, u⟩ _
      simp only
      rw [sg_eq_of_even (by omega : ((u + 1 + t) - (u + 1 - t)) % 2 = 0)]
      linear_combination (-((u + 1 + t) * (u + 1 - t))) * sg_mul_self (u + 1 - t)
  have b1 : ∑ᶠ v ∈ L, -((v.1 + v.2 + 1) * (v.1 - v.2)) =
      ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 1}, sg v.1 * v.1 * (sg v.2 * v.2) := by
    refine finsum_mem_bij (fun v ↦ (v.1 + v.2 + 1, v.1 - v.2))
      (fun v ↦ ((v.1 + v.2 - 1) / 2, (v.1 - v.2 - 1) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨t, u⟩ hv
      simp only [hL, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold Lattice.sq ob at hv
      linarith [two_mul_tri (t + u + 1), two_mul_tri (t - u)]
    · rintro ⟨a, b⟩ hv
      simp only [hL, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨t, ht⟩ : ∃ t, a + b - 1 = 2 * t := ⟨(a + b - 1) / 2, by omega⟩
      obtain ⟨u, hu⟩ : ∃ u, a - b - 1 = 2 * u := ⟨(a - b - 1) / 2, by omega⟩
      rw [show (a + b - 1) / 2 = t by omega, show (a - b - 1) / 2 = u by omega]
      obtain rfl : a = t + u + 1 := by omega
      obtain rfl : b = t - u := by omega
      unfold Lattice.sq ob
      linarith [two_mul_tri (t + u + 1), two_mul_tri (t - u)]
    · rintro ⟨t, u⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨t, u⟩ _
      simp only
      rw [sg_eq_neg_of_odd (by omega : ((t + u + 1) - (t - u)) % 2 = 1)]
      linear_combination ((t + u + 1) * (t - u)) * sg_mul_self (t - u)
  rw [e1, e2, sub_zero, s, ← b0, ← b1, ← finsum_mem_add_distrib hLf, mul_finsum_mem]
  exact finsum_mem_congr rfl fun v _ ↦ by ring

local notation "P" => pentagonalSeries ℤ

/-- **The Wronskian of the two theta series is `2P⁶`**: `φψ + 4(φ·θψ − θφ·ψ) = 2P⁶`. -/
theorem wronskian :
    phi * psi + C 4 * (phi * thetaD psi - thetaD phi * psi) = C 2 * P ^ 6 := by
  have hP6 : P ^ 6 = ser tri (fun a ↦ sg a * a) * ser tri (fun a ↦ sg a * a) := by
    have : P ^ 6 = (P ^ 3) * (P ^ 3) := by ring
    rw [this, pentagonalSeries_pow_three]
    ring
  have hLf : ∀ N : ℤ, {v : ℤ × ℤ | Lattice.sq v.1 + ob v.2 = N}.Finite :=
    finFib_prod Lattice.sq ob sq_nonneg' ob_nonneg finFib_sq finFib_ob
  rw [hP6, phi, psi, thetaD_ser, thetaD_ser,
    ser_mul _ _ _ _ sq_nonneg' ob_nonneg finFib_sq finFib_ob,
    ser_mul _ _ _ _ sq_nonneg' ob_nonneg finFib_sq finFib_ob,
    ser_mul _ _ _ _ sq_nonneg' ob_nonneg finFib_sq finFib_ob,
    ser_mul _ _ _ _ tri_nonneg tri_nonneg finFib_tri finFib_tri]
  ext N
  rw [map_add, coeff_C_mul, map_sub, coeff_C_mul, coeff_ser, coeff_ser, coeff_ser, coeff_ser,
    ← fibre_wronskian N, ← finsum_mem_sub_distrib _ _ (hLf N), mul_finsum_mem,
    ← finsum_mem_add_distrib (hLf N)]
  exact finsum_mem_congr rfl fun v _ ↦ by ring

/-! ### The cubic weight on two planes -/

/-- The points `(X + Y√−3)/2` of norm `N` with `X ≡ 2 (mod 3)`: the three cosets `α`, `ωα`, `ω²α`
of `1 + 3ℤ[ω]`. -/
def cubeFibre (N : ℤ) : Set (ℤ × ℤ) := {v | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * N ∧ v.1 % 3 = 2}

theorem cubeFibre_finite (N : ℤ) : (cubeFibre N).Finite := by
  refine ((Set.finite_Icc (-(4 * N)) (4 * N)).prod (Set.finite_Icc (-(4 * N)) (4 * N))).subset ?_
  rintro ⟨A, B⟩ hv
  simp only [cubeFibre, Set.mem_ofPred_eq] at hv
  obtain ⟨hv, -⟩ := hv
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg (B - 1), sq_nonneg (B + 1),
      sq_nonneg A, sq_nonneg B]

/-- `4(α³ + ᾱ³) = A(A² − 81B²)` on the fibre. -/
theorem four_mul_tr_three {A B N : ℤ} (h : A ^ 2 + 27 * B ^ 2 = 4 * N) :
    4 * tr 3 A N = A * (A ^ 2 - 9 * (3 * B) ^ 2) := by
  simp only [tr]
  linear_combination (3 * A) * h

/-- **Three times the cubic rung is the sum over the three cosets.** -/
theorem twelve_mul_rung_three (N : ℕ) :
    12 * rung 3 N = ∑ᶠ v ∈ cubeFibre N, v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2) := by
  have hKf := cubeFibre_finite N
  have s := finsum_mem_split3 hKf (fun v ↦ v.2) (fun v ↦ v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2))
  beta_reduce at s
  have b0 : ∑ᶠ v ∈ heckeFibre N, 4 * tr 3 v.1 N =
      ∑ᶠ v ∈ cubeFibre N ∩ {v | v.2 % 3 = 0}, v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2) := by
    refine finsum_mem_bij (fun v ↦ (v.1, 3 * v.2)) (fun v ↦ (v.1, v.2 / 3)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨⟨by linarith [hv.1], hv.2⟩, by omega⟩
    · rintro ⟨X, Y⟩ hv
      simp only [heckeFibre, cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3⟩, hY⟩ := hv
      obtain ⟨B, rfl⟩ : ∃ B, Y = 3 * B := ⟨Y / 3, by omega⟩
      rw [show 3 * B / 3 = B by omega]
      exact ⟨by linarith, h3⟩
    · rintro ⟨A, B⟩ _
      show (A, 3 * B / 3) = (A, B)
      rw [show 3 * B / 3 = B by omega]
    · rintro ⟨X, Y⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨-, hY⟩ := hv
      show (X, 3 * (Y / 3)) = (X, Y)
      rw [show 3 * (Y / 3) = Y by omega]
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv
      exact four_mul_tr_three hv.1
  have b1 : ∑ᶠ v ∈ heckeFibre N, 4 * tr 3 v.1 N =
      ∑ᶠ v ∈ cubeFibre N ∩ {v | v.2 % 3 = 1}, v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2) := by
    refine finsum_mem_bij (fun v ↦ ((-v.1 - 9 * v.2) / 2, (v.1 - 3 * v.2) / 2))
      (fun v ↦ ((3 * v.2 - v.1) / 2, -((v.1 + v.2) / 6))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨X, hX⟩ : ∃ X, -A - 9 * B = 2 * X := ⟨(-A - 9 * B) / 2, by omega⟩
      obtain ⟨Y, hY⟩ : ∃ Y, A - 3 * B = 2 * Y := ⟨(A - 3 * B) / 2, by omega⟩
      rw [show (-A - 9 * B) / 2 = X by omega, show (A - 3 * B) / 2 = Y by omega]
      refine ⟨⟨?_, by omega⟩, by omega⟩
      have : 4 * (X ^ 2 + 3 * Y ^ 2) = (2 * X) ^ 2 + 3 * (2 * Y) ^ 2 := by ring
      rw [← hX, ← hY] at this
      linarith
    · rintro ⟨X, Y⟩ hv
      simp only [heckeFibre, cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3⟩, hY⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨A, hA⟩ : ∃ A, 3 * Y - X = 2 * A := ⟨(3 * Y - X) / 2, by omega⟩
      obtain ⟨B, hB⟩ : ∃ B, X + Y = 6 * B := ⟨(X + Y) / 6, by omega⟩
      rw [show (3 * Y - X) / 2 = A by omega, show (X + Y) / 6 = B by omega]
      refine ⟨?_, by omega⟩
      have : 4 * (A ^ 2 + 27 * (-B) ^ 2) = (2 * A) ^ 2 + 3 * (6 * B) ^ 2 := by ring
      rw [← hA, ← hB] at this
      linarith
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm hv.1
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨X, Y⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm_three hv.1.1
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm hv.1
      obtain ⟨X, hX⟩ : ∃ X, -A - 9 * B = 2 * X := ⟨(-A - 9 * B) / 2, by omega⟩
      obtain ⟨Y, hY⟩ : ∃ Y, A - 3 * B = 2 * Y := ⟨(A - 3 * B) / 2, by omega⟩
      simp only
      rw [show (-A - 9 * B) / 2 = X by omega, show (A - 3 * B) / 2 = Y by omega,
        four_mul_tr_three hv.1]
      have : 8 * (X * (X ^ 2 - 9 * Y ^ 2)) = (2 * X) * ((2 * X) ^ 2 - 9 * (2 * Y) ^ 2) := by ring
      rw [← hX, ← hY] at this
      linarith
  have b2 : ∑ᶠ v ∈ heckeFibre N, 4 * tr 3 v.1 N =
      ∑ᶠ v ∈ cubeFibre N ∩ {v | v.2 % 3 = 2}, v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2) := by
    refine finsum_mem_bij (fun v ↦ ((-v.1 + 9 * v.2) / 2, (-v.1 - 3 * v.2) / 2))
      (fun v ↦ (-((v.1 + 3 * v.2) / 2), (v.1 - v.2) / 6)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨X, hX⟩ : ∃ X, -A + 9 * B = 2 * X := ⟨(-A + 9 * B) / 2, by omega⟩
      obtain ⟨Y, hY⟩ : ∃ Y, -A - 3 * B = 2 * Y := ⟨(-A - 3 * B) / 2, by omega⟩
      rw [show (-A + 9 * B) / 2 = X by omega, show (-A - 3 * B) / 2 = Y by omega]
      refine ⟨⟨?_, by omega⟩, by omega⟩
      have : 4 * (X ^ 2 + 3 * Y ^ 2) = (2 * X) ^ 2 + 3 * (2 * Y) ^ 2 := by ring
      rw [← hX, ← hY] at this
      linarith
    · rintro ⟨X, Y⟩ hv
      simp only [heckeFibre, cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3⟩, hY⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨A, hA⟩ : ∃ A, X + 3 * Y = 2 * A := ⟨(X + 3 * Y) / 2, by omega⟩
      obtain ⟨B, hB⟩ : ∃ B, X - Y = 6 * B := ⟨(X - Y) / 6, by omega⟩
      rw [show (X + 3 * Y) / 2 = A by omega, show (X - Y) / 6 = B by omega]
      refine ⟨?_, by omega⟩
      have : 4 * ((-A) ^ 2 + 27 * B ^ 2) = (2 * A) ^ 2 + 3 * (6 * B) ^ 2 := by ring
      rw [← hA, ← hB] at this
      linarith
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm hv.1
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨X, Y⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm_three hv.1.1
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm hv.1
      obtain ⟨X, hX⟩ : ∃ X, -A + 9 * B = 2 * X := ⟨(-A + 9 * B) / 2, by omega⟩
      obtain ⟨Y, hY⟩ : ∃ Y, -A - 3 * B = 2 * Y := ⟨(-A - 3 * B) / 2, by omega⟩
      simp only
      rw [show (-A + 9 * B) / 2 = X by omega, show (-A - 3 * B) / 2 = Y by omega,
        four_mul_tr_three hv.1]
      have : 8 * (X * (X ^ 2 - 9 * Y ^ 2)) = (2 * X) * ((2 * X) ^ 2 - 9 * (2 * Y) ^ 2) := by ring
      rw [← hX, ← hY] at this
      linarith
  rw [s, ← b0, ← b1, ← b2, rung, ← mul_finsum_mem]
  ring

/-- **The cubic rung on two planes.** -/
theorem three_mul_rung_three (n : ℕ) :
    3 * rung 3 (3 * n + 1) =
      2 * ∑ᶠ v ∈ {v : ℤ × ℤ | a1e v.1 + Lattice.sq v.2 = n},
          (3 * v.1 + 1) * (3 * a1e v.1 + 1 - 9 * Lattice.sq v.2) -
        ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + ob v.2 = n},
          (6 * v.1 + 1) * (3 * a2e v.1 - 9 * ob v.2 - 2) := by
  have h12 := twelve_mul_rung_three (3 * n + 1)
  have hKf := cubeFibre_finite ((3 * n + 1 : ℕ) : ℤ)
  have s := finsum_mem_split2 hKf (fun v ↦ v.1) (fun v ↦ v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2))
  beta_reduce at s
  have b0 : 8 * ∑ᶠ v ∈ {v : ℤ × ℤ | a1e v.1 + Lattice.sq v.2 = n},
        (3 * v.1 + 1) * (3 * a1e v.1 + 1 - 9 * Lattice.sq v.2) =
      ∑ᶠ v ∈ cubeFibre ((3 * n + 1 : ℕ) : ℤ) ∩ {v | v.1 % 2 = 0},
        v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2) := by
    rw [mul_finsum_mem]
    refine finsum_mem_bij (fun v ↦ (2 * (3 * v.1 + 1), 2 * v.2))
      (fun v ↦ ((v.1 / 2 - 1) / 3, v.2 / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, t⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold a1e Lattice.sq at hv
      push_cast
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨X, Y⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3⟩, h2⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨m, rfl⟩ : ∃ m, X = 2 * (3 * m + 1) := ⟨(X / 2 - 1) / 3, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, Y = 2 * t := ⟨Y / 2, by omega⟩
      rw [show (2 * (3 * m + 1) / 2 - 1) / 3 = m by omega, show 2 * t / 2 = t by omega]
      push_cast at hv
      unfold a1e Lattice.sq
      linarith
    · rintro ⟨m, t⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨X, Y⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm_three hv.1.1
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, t⟩ _
      simp only
      unfold a1e Lattice.sq
      ring
  have b1 : -(4 * ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + ob v.2 = n},
        (6 * v.1 + 1) * (3 * a2e v.1 - 9 * ob v.2 - 2)) =
      ∑ᶠ v ∈ cubeFibre ((3 * n + 1 : ℕ) : ℤ) ∩ {v | v.1 % 2 = 1},
        v.1 * (v.1 ^ 2 - 9 * v.2 ^ 2) := by
    rw [mul_finsum_mem, neg_eq_neg_one_mul, mul_finsum_mem]
    refine finsum_mem_bij (fun v ↦ (-(6 * v.1 + 1), 2 * v.2 + 1))
      (fun v ↦ ((-v.1 - 1) / 6, (v.2 - 1) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, u⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold a2e ob at hv
      push_cast
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨X, Y⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3⟩, h2⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨m, rfl⟩ : ∃ m, X = -(6 * m + 1) := ⟨(-X - 1) / 6, by omega⟩
      obtain ⟨u, rfl⟩ : ∃ u, Y = 2 * u + 1 := ⟨(Y - 1) / 2, by omega⟩
      rw [show (-(-(6 * m + 1)) - 1) / 6 = m by omega, show (2 * u + 1 - 1) / 2 = u by omega]
      push_cast at hv
      unfold a2e ob
      linarith
    · rintro ⟨m, u⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨X, Y⟩ hv
      simp only [cubeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      have hp := parity_of_norm_three hv.1.1
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, u⟩ _
      simp only
      unfold a2e ob
      ring
  rw [s, ← b0, ← b1] at h12
  linarith

/-! ### The third rung is `η(3z)⁸` -/

/-- **`2·[(3θ + 1)A₁·φ − 9A₁·θφ] − [3θA₂·ψ − 9A₂·θψ − 2A₂·ψ] = 6P⁸`.** -/
theorem cubic_combination :
    C 2 * ((C 3 * thetaD A1 + A1) * phi - C 9 * (A1 * thetaD phi)) -
      (C 3 * (thetaD A2 * psi) - C 9 * (A2 * thetaD psi) - C 2 * (A2 * psi)) = C 6 * P ^ 8 := by
  have h1 := pent_sq_mul_psi
  have h2 := pent_sq_mul_phi
  have hW := wronskian
  have d1 : C 2 * thetaD A1 = (thetaD P * P + P * thetaD P) * psi + P ^ 2 * thetaD psi := by
    rw [← thetaD_const_mul, ← h1, thetaD_mul, pow_two, thetaD_mul]
  have d2 : thetaD A2 = (thetaD P * P + P * thetaD P) * phi + P ^ 2 * thetaD phi := by
    rw [← h2, thetaD_mul, pow_two, thetaD_mul]
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c6 : (C 6 : ℤ⟦X⟧) = 6 := by simp
  have c9 : (C 9 : ℤ⟦X⟧) = 9 := by simp
  rw [c2, c3, c6, c9]
  rw [c2] at h1 d1 hW
  rw [c4] at hW
  linear_combination (3 * phi) * d1 - (phi - 9 * thetaD phi) * h1 - (3 * psi) * d2 -
    (9 * thetaD psi + 2 * psi) * h2 + (3 * P ^ 2) * hW

/-- The coefficients of the left side of `cubic_combination` are the cubic rung. -/
theorem coeff_cubic_combination (n : ℕ) :
    coeff n (C 2 * ((C 3 * thetaD A1 + A1) * phi - C 9 * (A1 * thetaD phi)) -
      (C 3 * (thetaD A2 * psi) - C 9 * (A2 * thetaD psi) - C 2 * (A2 * psi))) =
      3 * rung 3 (3 * n + 1) := by
  have hE : ∀ N : ℤ, {v : ℤ × ℤ | a1e v.1 + Lattice.sq v.2 = N}.Finite :=
    finFib_prod a1e Lattice.sq a1e_nonneg sq_nonneg' finFib_a1e finFib_sq
  have hO : ∀ N : ℤ, {v : ℤ × ℤ | a2e v.1 + ob v.2 = N}.Finite :=
    finFib_prod a2e ob a2e_nonneg ob_nonneg finFib_a2e finFib_ob
  rw [three_mul_rung_three, add_mul, mul_assoc (C 3), A1, A2, phi, psi, thetaD_ser, thetaD_ser,
    thetaD_ser, thetaD_ser,
    ser_mul _ _ _ _ a1e_nonneg sq_nonneg' finFib_a1e finFib_sq,
    ser_mul _ _ _ _ a1e_nonneg sq_nonneg' finFib_a1e finFib_sq,
    ser_mul _ _ _ _ a1e_nonneg sq_nonneg' finFib_a1e finFib_sq,
    ser_mul _ _ _ _ a2e_nonneg ob_nonneg finFib_a2e finFib_ob,
    ser_mul _ _ _ _ a2e_nonneg ob_nonneg finFib_a2e finFib_ob,
    ser_mul _ _ _ _ a2e_nonneg ob_nonneg finFib_a2e finFib_ob]
  simp only [map_sub, map_add, coeff_C_mul, coeff_ser]
  have e1 : ∑ᶠ v ∈ {v : ℤ × ℤ | a1e v.1 + Lattice.sq v.2 = n},
      (3 * v.1 + 1) * (3 * a1e v.1 + 1 - 9 * Lattice.sq v.2) =
      3 * ∑ᶠ v ∈ {v : ℤ × ℤ | a1e v.1 + Lattice.sq v.2 = n}, a1e v.1 * (3 * v.1 + 1) * 1 +
        ∑ᶠ v ∈ {v : ℤ × ℤ | a1e v.1 + Lattice.sq v.2 = n}, (3 * v.1 + 1) * 1 -
        9 * ∑ᶠ v ∈ {v : ℤ × ℤ | a1e v.1 + Lattice.sq v.2 = n},
          (3 * v.1 + 1) * (Lattice.sq v.2 * 1) := by
    rw [mul_finsum_mem, mul_finsum_mem, ← finsum_mem_add_distrib (hE n),
      ← finsum_mem_sub_distrib _ _ (hE n)]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  have e2 : ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + ob v.2 = n},
      (6 * v.1 + 1) * (3 * a2e v.1 - 9 * ob v.2 - 2) =
      3 * ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + ob v.2 = n}, a2e v.1 * (6 * v.1 + 1) * 1 -
        9 * ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + ob v.2 = n}, (6 * v.1 + 1) * (ob v.2 * 1) -
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ | a2e v.1 + ob v.2 = n}, (6 * v.1 + 1) * 1 := by
    rw [mul_finsum_mem, mul_finsum_mem, mul_finsum_mem, ← finsum_mem_sub_distrib _ _ (hO n),
      ← finsum_mem_sub_distrib _ _ (hO n)]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  rw [e1, e2]

/-- The series `η(3z)⁸ = q·∏(1 − q^{3n})⁸`. -/
noncomputable def eta9Series : ℤ⟦X⟧ := X * (expand 3 (by norm_num) P) ^ 8

/-- **The third rung is `η(3z)⁸`**: `Σ_{α ∈ 1 + 3ℤ[ω]} α³·q^{N(α)} = η(3z)⁸`. -/
theorem rung_three (N : ℕ) : rung 3 N = 2 * coeff N eta9Series := by
  rw [eta9Series, ← map_pow]
  rcases N with _ | m
  · rw [rung_of_mod_three 3 (by norm_num), coeff_zero_X_mul, mul_zero]
  · rw [coeff_succ_X_mul, coeff_expand]
    by_cases h : 3 ∣ m
    · obtain ⟨n, rfl⟩ := h
      rw [if_pos (Dvd.intro n rfl), Nat.mul_div_cancel_left n (by norm_num)]
      have h1 := coeff_cubic_combination n
      rw [cubic_combination, coeff_C_mul] at h1
      linarith
    · rw [if_neg h, mul_zero]
      exact rung_of_mod_three 3 (by omega)

end TauTrack.LatticeLadder
