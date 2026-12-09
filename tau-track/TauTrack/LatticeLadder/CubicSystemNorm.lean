module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The norm of Euler's product over a cube root of unity

For a commutative ring `R` and `w : R` with `w² + w + 1 = 0`, and `P = ∏ (1 − xⁿ)`
(Mathlib's `pentagonalSeries R`, by the pentagonal number theorem
`coeff_prod_one_sub_X_pow_eventually_eq`):

* `pent_norm`: **`P(x)·P(wx)·P(w²x)·P(x⁹) = P(x³)⁴`**.

Factor by factor, `(1 − xⁿ)(1 − wⁿxⁿ)(1 − w²ⁿxⁿ)` is `1 − x³ⁿ` when `3 ∤ n` and `(1 − xⁿ)³` when
`3 ∣ n` (`factor_one`, `factor_two`, `factor_zero`); `norm_fin` is the identity on the finite
products over `n ≤ 3K`, and the passage to `P` is coefficient by coefficient
(`exists_eulerFin_approx`, congruences modulo `x^{d+1}`).

* `cube_norm`: if `p³ = U − V` with `U` a series in `x³` and `V` a series in `x·(x³)`, then
  `(p(x)·p(wx)·p(w²x))³ = U³ − V³`.

Used for the cubic identity `a³ = b³ + c³` (`LatticeLadder/CubicSystem.lean`).

Batch S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.LatticeLadder.Cubic

variable {R : Type*} [CommRing R]

/-- The finite Euler product `∏_{n ∈ s} (1 − x^{n+1})`. -/
noncomputable def eulerFin (R : Type*) [CommRing R] (s : Finset ℕ) : R⟦X⟧ :=
  ∏ n ∈ s, (1 - X ^ (n + 1))

theorem rescale_eulerFin (w : R) (s : Finset ℕ) :
    rescale w (eulerFin R s) = ∏ n ∈ s, (1 - C (w ^ (n + 1)) * X ^ (n + 1)) := by
  rw [eulerFin, map_prod]
  refine prod_congr rfl fun n _ ↦ ?_
  rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow]

theorem expand_eulerFin (p : ℕ) (hp : p ≠ 0) (s : Finset ℕ) :
    expand p hp (eulerFin R s) = ∏ n ∈ s, (1 - X ^ (p * (n + 1))) := by
  rw [eulerFin, map_prod]
  refine prod_congr rfl fun n _ ↦ ?_
  rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]

/-! ### The three factors -/

theorem cube_eq_one {w : R} (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

theorem C_root {w : R} (hw : w ^ 2 + w + 1 = 0) : (C w : R⟦X⟧) ^ 2 + C w + 1 = 0 := by
  have h := congrArg (C : R → R⟦X⟧) hw
  simpa only [map_add, map_pow, map_one, map_zero] using h

theorem factor_gen {c : R⟦X⟧} (hc : c ^ 2 + c + 1 = 0) (t : R⟦X⟧) :
    (1 - t) * (1 - c * t) * (1 - c ^ 2 * t) = 1 - t ^ 3 := by
  linear_combination (-t + c * t ^ 2 - (c - 1) * t ^ 3) * hc

theorem factor_one {w : R} (hw : w ^ 2 + w + 1 = 0) (k : ℕ) (t : R⟦X⟧) :
    (1 - t) * (1 - C (w ^ (3 * k + 1)) * t) * (1 - C ((w ^ 2) ^ (3 * k + 1)) * t) = 1 - t ^ 3 := by
  have hw3 := cube_eq_one hw
  have hw6 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, pow_mul', hw3, one_pow]
  have h1 : w ^ (3 * k + 1) = w := by rw [pow_succ, pow_mul, hw3, one_pow, one_mul]
  have h2 : (w ^ 2) ^ (3 * k + 1) = w ^ 2 := by rw [pow_succ, pow_mul, hw6, one_pow, one_mul]
  rw [h1, h2, map_pow]
  exact factor_gen (C_root hw) t

theorem factor_two {w : R} (hw : w ^ 2 + w + 1 = 0) (k : ℕ) (t : R⟦X⟧) :
    (1 - t) * (1 - C (w ^ (3 * k + 1 + 1)) * t) * (1 - C ((w ^ 2) ^ (3 * k + 1 + 1)) * t) =
      1 - t ^ 3 := by
  have hw3 := cube_eq_one hw
  have hw6 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, pow_mul', hw3, one_pow]
  have h1 : w ^ (3 * k + 1 + 1) = w ^ 2 := by
    rw [pow_succ, pow_succ, pow_mul, hw3, one_pow, one_mul, pow_two]
  have h2 : (w ^ 2) ^ (3 * k + 1 + 1) = w := by
    rw [pow_succ, pow_succ, pow_mul, hw6, one_pow, one_mul]
    linear_combination w * hw3
  rw [h1, h2, map_pow]
  have h := factor_gen (C_root hw) t
  linear_combination h

theorem factor_zero {w : R} (hw : w ^ 2 + w + 1 = 0) (k : ℕ) (t : R⟦X⟧) :
    (1 - t) * (1 - C (w ^ (3 * k + 1 + 1 + 1)) * t) *
      (1 - C ((w ^ 2) ^ (3 * k + 1 + 1 + 1)) * t) = (1 - t) ^ 3 := by
  have hw3 := cube_eq_one hw
  have hw6 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, pow_mul', hw3, one_pow]
  have h1 : w ^ (3 * k + 1 + 1 + 1) = 1 := by
    rw [show 3 * k + 1 + 1 + 1 = 3 * (k + 1) by ring, pow_mul, hw3, one_pow]
  have h2 : (w ^ 2) ^ (3 * k + 1 + 1 + 1) = 1 := by
    rw [show 3 * k + 1 + 1 + 1 = 3 * (k + 1) by ring, pow_mul, hw6, one_pow]
  rw [h1, h2, map_one]
  ring

/-! ### The finite products -/

theorem norm_fin_aux {w : R} (hw : w ^ 2 + w + 1 = 0) (K : ℕ) :
    (∏ n ∈ range (3 * K), ((1 - X ^ (n + 1)) * (1 - C (w ^ (n + 1)) * X ^ (n + 1)) *
        (1 - C ((w ^ 2) ^ (n + 1)) * X ^ (n + 1)) : R⟦X⟧)) *
      ∏ n ∈ range K, (1 - X ^ (9 * (n + 1)) : R⟦X⟧) =
    (∏ n ∈ range (3 * K), (1 - X ^ (3 * (n + 1)) : R⟦X⟧)) *
      (∏ n ∈ range K, (1 - X ^ (3 * (n + 1)) : R⟦X⟧)) ^ 3 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 3 * (K + 1) = 3 * K + 1 + 1 + 1 by ring]
    simp only [prod_range_succ]
    rw [factor_one hw K, factor_two hw K, factor_zero hw K]
    linear_combination ((1 - ((X : R⟦X⟧) ^ (3 * K + 1)) ^ 3) * (1 - (X ^ (3 * K + 1 + 1)) ^ 3) *
      (1 - X ^ (3 * K + 1 + 1 + 1)) ^ 3 * (1 - X ^ (9 * (K + 1)))) * ih

/-- The norm identity on the finite products over `n ≤ 3K`. -/
theorem norm_fin {w : R} (hw : w ^ 2 + w + 1 = 0) (K : ℕ) :
    eulerFin R (range (3 * K)) * rescale w (eulerFin R (range (3 * K))) *
        rescale (w ^ 2) (eulerFin R (range (3 * K))) *
        expand 9 (by norm_num) (eulerFin R (range K)) =
      expand 3 (by norm_num) (eulerFin R (range (3 * K))) *
        expand 3 (by norm_num) (eulerFin R (range K)) ^ 3 := by
  rw [rescale_eulerFin, rescale_eulerFin, expand_eulerFin, expand_eulerFin, expand_eulerFin,
    eulerFin, ← prod_mul_distrib, ← prod_mul_distrib]
  exact norm_fin_aux hw K

/-! ### Congruences modulo a power of `x` -/

theorem dvd_mul_sub_mul {x f f' g g' : R⟦X⟧} (hf : x ∣ f - f') (hg : x ∣ g - g') :
    x ∣ f * g - f' * g' := by
  have e : f * g - f' * g' = (f - f') * g + f' * (g - g') := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right hg _)

theorem X_pow_dvd_rescale (a : R) {k : ℕ} {f g : R⟦X⟧} (h : (X : R⟦X⟧) ^ k ∣ f - g) :
    (X : R⟦X⟧) ^ k ∣ rescale a f - rescale a g := by
  obtain ⟨q, hq⟩ := h
  rw [← map_sub, hq, map_mul, map_pow, rescale_X, mul_pow]
  exact ⟨C a ^ k * rescale a q, by ring⟩

theorem X_pow_dvd_expand (p : ℕ) (hp : p ≠ 0) {k : ℕ} {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ k ∣ f - g) : (X : R⟦X⟧) ^ k ∣ expand p hp f - expand p hp g := by
  obtain ⟨q, hq⟩ := h
  rw [← map_sub, hq, map_mul, map_pow, expand_X, ← pow_mul]
  exact Dvd.dvd.mul_right
    (pow_dvd_pow X (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hp))) _

/-- The finite Euler products agree with `P` modulo `x^{d+1}` from some point on. -/
theorem exists_eulerFin_approx (R : Type*) [CommRing R] (d : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K →
      (X : R⟦X⟧) ^ (d + 1) ∣ pentagonalSeries R - eulerFin R (range K) := by
  have ev : ∀ᶠ s : Finset ℕ in Filter.atTop, ∀ i ∈ range (d + 1),
      coeff i (∏ n ∈ s, (1 - (X : R⟦X⟧) ^ (n + 1))) = coeff i (pentagonalSeries R) :=
    (Filter.eventually_all_finset _).mpr fun i _ ↦ coeff_prod_one_sub_X_pow_eventually_eq R i
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨s₀.sup id + 1, fun K hK ↦ ?_⟩
  have hsub : s₀ ≤ range K := fun x hx ↦ by
    have : x ≤ s₀.sup id := Finset.le_sup (f := id) hx
    exact mem_range.mpr (by omega)
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, eulerFin, hs₀ (range K) hsub m (mem_range.mpr hm), sub_self]

/-- **`P(x)·P(wx)·P(w²x)·P(x⁹) = P(x³)⁴`** for `w² + w + 1 = 0`. -/
theorem pent_norm {w : R} (hw : w ^ 2 + w + 1 = 0) :
    pentagonalSeries R * rescale w (pentagonalSeries R) * rescale (w ^ 2) (pentagonalSeries R) *
        expand 9 (by norm_num) (pentagonalSeries R) =
      expand 3 (by norm_num) (pentagonalSeries R) ^ 4 := by
  rw [← sub_eq_zero]
  ext d
  rw [map_zero]
  obtain ⟨K₀, hK⟩ := exists_eulerFin_approx R d
  have h1 := hK K₀ le_rfl
  have h3 := hK (3 * K₀) (by omega)
  have hfin := norm_fin hw K₀
  have hL := dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul h3 (X_pow_dvd_rescale w h3))
    (X_pow_dvd_rescale (w ^ 2) h3)) (X_pow_dvd_expand 9 (by norm_num) h1)
  have hR := dvd_mul_sub_mul (X_pow_dvd_expand 3 (by norm_num) h3)
    ((X_pow_dvd_expand 3 (by norm_num) h1).trans (sub_dvd_pow_sub_pow _ _ 3))
  have key := dvd_sub hL hR
  rw [hfin] at key
  have e : pentagonalSeries R * rescale w (pentagonalSeries R) *
        rescale (w ^ 2) (pentagonalSeries R) * expand 9 (by norm_num) (pentagonalSeries R) -
      expand 3 (by norm_num) (pentagonalSeries R) ^ 4 =
      pentagonalSeries R * rescale w (pentagonalSeries R) *
          rescale (w ^ 2) (pentagonalSeries R) * expand 9 (by norm_num) (pentagonalSeries R) -
        expand 3 (by norm_num) (eulerFin R (range (3 * K₀))) *
          expand 3 (by norm_num) (eulerFin R (range K₀)) ^ 3 -
      (expand 3 (by norm_num) (pentagonalSeries R) *
          expand 3 (by norm_num) (pentagonalSeries R) ^ 3 -
        expand 3 (by norm_num) (eulerFin R (range (3 * K₀))) *
          expand 3 (by norm_num) (eulerFin R (range K₀)) ^ 3) := by ring
  rw [e]
  exact X_pow_dvd_iff.mp key d (Nat.lt_succ_self d)

/-! ### The norm of a cube -/

theorem rescale_sq (w : R) (f : R⟦X⟧) : rescale (w ^ 2) f = rescale w (rescale w f) := by
  rw [rescale_rescale, pow_two]

/-- If `p³ = U − V` with `U(wx) = U(x)` and `V(wx) = w·V(x)`, then
`(p(x)·p(wx)·p(w²x))³ = U³ − V³`. -/
theorem cube_norm {w : R} (hw : w ^ 2 + w + 1 = 0) {p U V : R⟦X⟧}
    (hU : rescale w U = U) (hV : rescale w V = C w * V) (hp : p ^ 3 = U - V) :
    (p * rescale w p * rescale (w ^ 2) p) ^ 3 = U ^ 3 - V ^ 3 := by
  have h1 : rescale w p ^ 3 = U - C w * V := by
    rw [← map_pow, hp, map_sub, hU, hV]
  have h2 : rescale (w ^ 2) p ^ 3 = U - C w ^ 2 * V := by
    rw [rescale_sq, ← map_pow, h1, map_sub, hU, map_mul, hV]
    have hc : rescale w (C w : R⟦X⟧) = C w := by
      ext n
      rw [coeff_rescale, coeff_C]
      split_ifs with h
      · rw [h, pow_zero, one_mul]
      · rw [mul_zero]
    rw [hc]
    ring
  have hc := C_root hw
  rw [mul_pow, mul_pow, hp, h1, h2]
  linear_combination (-(U ^ 2 * V) + C w * U * V ^ 2 - (C w - 1) * V ^ 3) * hc

/-! ### Small facts about `expand 3`, `rescale` and base change -/

theorem rescale_expand_three {w : R} (hw3 : w ^ 3 = 1) (f : R⟦X⟧) :
    rescale w (expand 3 (by norm_num) f) = expand 3 (by norm_num) f := by
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [pow_mul, hw3, one_pow, one_mul]
  · rw [mul_zero]

theorem expand_three_injective {f g : R⟦X⟧}
    (h : expand 3 (by norm_num) f = expand 3 (by norm_num) g) : f = g := by
  ext n
  have := congrArg (coeff (3 * n)) h
  rwa [coeff_expand_mul, coeff_expand_mul] at this

theorem map_pentagonalSeries {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]
    simp
  · rw [coeff_pentagonalSeries_eq_zero (R := R) h, coeff_pentagonalSeries_eq_zero (R := S) h,
      map_zero]

end TauTrack.LatticeLadder.Cubic
