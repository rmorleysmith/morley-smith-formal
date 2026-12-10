module

public import TauTrack.LatticeLadder.AtRhoRungThree
public import TauTrack.LatticeCounts.LambertChi3

/-!
# Euler's logarithmic derivative: `θP = −P·Σ σ(n)xⁿ`

With `P = ∏ (1 − xⁿ)` (Mathlib's `pentagonalSeries`, by the pentagonal number theorem
`coeff_prod_one_sub_X_pow_eventually_eq`) and `θ = x·d/dx` (`thetaD`):

* `thetaD_prod`: on a finite product, `θ ∏_{n ∈ s} (1 − x^{n+1}) = −∏·Σ_{n ∈ s} (n+1)·x^{n+1}/(1 − x^{n+1})`.
* `thetaD_pent`: **`θP = −P·Σ_{N ≥ 1} σ(N) x^N`**, coefficient by coefficient from the finite
  products.

Also the small rules for `θ` (`thetaD_one`, `thetaD_add`, `thetaD_sub`, `thetaD_X_pow`,
`thetaD_expand`).

Used for the fourth rung of the ladder at `ρ` (`LatticeLadder/AtRhoRungFour.lean`).

Batch S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### Rules for `θ` -/

theorem thetaD_one : thetaD (1 : ℤ⟦X⟧) = 0 := by
  ext n
  rw [coeff_thetaD, coeff_one, map_zero]
  split_ifs with h
  · simp [h]
  · simp

theorem thetaD_add (f g : ℤ⟦X⟧) : thetaD (f + g) = thetaD f + thetaD g := by
  ext n
  simp only [coeff_thetaD, map_add]
  ring

theorem thetaD_sub (f g : ℤ⟦X⟧) : thetaD (f - g) = thetaD f - thetaD g := by
  ext n
  simp only [coeff_thetaD, map_sub]
  ring

theorem thetaD_X_pow (k : ℕ) : thetaD ((X : ℤ⟦X⟧) ^ k) = C (k : ℤ) * X ^ k := by
  ext n
  rw [coeff_thetaD, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [h]
  · simp

/-- `θ(f(x^k)) = k·(θf)(x^k)`. -/
theorem thetaD_expand (k : ℕ) (hk : k ≠ 0) (f : ℤ⟦X⟧) :
    thetaD (expand k hk f) = C (k : ℤ) * expand k hk (thetaD f) := by
  ext n
  rw [coeff_thetaD, coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk), coeff_thetaD]
    push_cast
    ring
  · simp

/-! ### The finite products -/

theorem thetaD_prod (s : Finset ℕ) :
    thetaD (∏ n ∈ s, (1 - (X : ℤ⟦X⟧) ^ (n + 1))) =
      -((∏ n ∈ s, (1 - (X : ℤ⟦X⟧) ^ (n + 1))) *
        ∑ n ∈ s, C ((n + 1 : ℕ) : ℤ) * geo (n + 1)) := by
  induction s using Finset.induction_on with
  | empty => simp [thetaD_one]
  | insert m s hm ih =>
    rw [prod_insert hm, sum_insert hm, thetaD_mul, ih, thetaD_sub, thetaD_one, thetaD_X_pow]
    have g := one_sub_mul_geo (n := m + 1) (by omega)
    linear_combination (C ((m + 1 : ℕ) : ℤ) * ∏ n ∈ s, (1 - (X : ℤ⟦X⟧) ^ (n + 1))) * g

/-- `Σ_{N ≥ 1} σ(N) x^N`. -/
noncomputable def sigmaS : ℤ⟦X⟧ := mk fun N ↦ ∑ d ∈ N.divisors, (d : ℤ)

theorem coeff_sigmaS (N : ℕ) : coeff N sigmaS = ∑ d ∈ N.divisors, (d : ℤ) := coeff_mk _ _

theorem coeff_sum_geo (s : Finset ℕ) (j : ℕ) (hs : range j ⊆ s) :
    coeff j (∑ n ∈ s, C ((n + 1 : ℕ) : ℤ) * geo (n + 1)) = coeff j sigmaS := by
  rw [map_sum, coeff_sigmaS]
  simp only [coeff_C_mul, coeff_geo, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_nbij' (fun n ↦ n + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter] at hn
    exact Nat.mem_divisors.mpr ⟨hn.2.1, hn.2.2⟩
  · intro k hk
    have hk' := Nat.mem_divisors.mp hk
    have hpos : 0 < k := Nat.pos_of_dvd_of_pos hk'.1 (Nat.pos_of_ne_zero hk'.2)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk'.2) hk'.1
    simp only [mem_filter]
    refine ⟨hs (mem_range.mpr (by omega)), ?_, hk'.2⟩
    rw [Nat.sub_add_cancel hpos]
    exact hk'.1
  · intro n _
    simp
  · intro k hk
    have hk' := Nat.mem_divisors.mp hk
    have hpos : 0 < k := Nat.pos_of_dvd_of_pos hk'.1 (Nat.pos_of_ne_zero hk'.2)
    show k - 1 + 1 = k
    omega
  · intro n _
    rfl

/-- **Euler**: `θP = −P·Σ σ(N) x^N`. -/
theorem thetaD_pent : thetaD P = -(P * sigmaS) := by
  ext d
  have ev : ∀ᶠ s : Finset ℕ in Filter.atTop, (∀ i ∈ range (d + 1),
      coeff i (∏ n ∈ s, (1 - (X : ℤ⟦X⟧) ^ (n + 1))) = coeff i P) ∧ range (d + 1) ≤ s :=
    ((Filter.eventually_all_finset _).mpr fun i _ ↦
      coeff_prod_one_sub_X_pow_eventually_eq ℤ i).and (Filter.eventually_ge_atTop _)
  obtain ⟨s, hs, hsub⟩ := ev.exists
  have hd := hs d (mem_range.mpr (Nat.lt_succ_self d))
  rw [coeff_thetaD, ← hd, ← coeff_thetaD, thetaD_prod, map_neg, map_neg, coeff_mul, coeff_mul]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  have hp' := mem_antidiagonal.mp hp
  rw [hs p.1 (mem_range.mpr (by omega)),
    coeff_sum_geo s p.2 fun x hx ↦ hsub (mem_range.mpr (by have := mem_range.mp hx; omega))]

end TauTrack.LatticeLadder
