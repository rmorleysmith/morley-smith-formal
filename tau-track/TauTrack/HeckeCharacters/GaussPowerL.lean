module

public import TauTrack.HeckeCharacters.GaussTheta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# The Hecke L-function of `α ↦ αⁿ` on the Gaussian integers: continuation and functional equation

For `n ≥ 1` put `Z_n(s) = ∑_{α ∈ ℤ[i]} αⁿ / |α|^{2s}` (`gaussL n s`; the term `α = 0` is `0`). For
`4 ∣ n` this is `4 L(χ_n, s)`, where `χ_n((α)) = αⁿ` is the unramified Hecke character of `ℚ(i)` of
infinity type `zⁿ`; for `4 ∤ n` it is `0`.

* `norm_gaussTheta_le`, `isBigO_gaussTheta`: `θ_n(t) = O(e^{−πt})` as `t → ∞` (no constant term,
  and `|α| ≥ 1` for `α ≠ 0`).
* `continuousOn_gaussTheta`: `θ_n` is continuous on `(0, ∞)`.
* `gaussFEPair n hn`: the pair `(θ_n, θ_n)` is a strong functional-equation pair of weight
  `n + 1` and root number `(−i)ⁿ` (Mathlib's `WeakFEPair`, `IsStrongFEPair`), by `gaussTheta_inv`.
* `completedGaussL n hn`: its Mellin transform `Λ_n`. It is **entire**
  (`differentiable_completedGaussL`), satisfies **`Λ_n(n + 1 − s) = (−i)ⁿ Λ_n(s)`**
  (`completedGaussL_sub`), and equals **`π^{−s} Γ(s) Z_n(s)`** for `Re s > n/2 + 1`
  (`completedGaussL_eq`).
* `completedGaussL_four_sub`: `Λ₄(5 − s) = Λ₄(s)`: the functional equation of `L(χ₄, s)`.

This is Hecke's proof for the one lattice `ℤ[i]`. TauCeti's `main` branch has the theta inversion
for all lattices and work in progress on Hecke L-functions of Grössencharaktere; neither was at
the commit `83769e4` pinned when this file was written (scan of the pin and of TauCeti `main`,
25 Nov 2026: `docs/batches/S42-progress.md`, §0.2 and §0.5).

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex Filter Asymptotics Set Submodule
open scoped Real Topology SchwartzMap

namespace TauTrack.HeckeCharacters

/-! ## The terms of the theta series -/

theorem gaussTerm_eq (t : ℝ) (z : ℂ) :
    cexp (-((π * t : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) = ((Real.exp (-π * ‖z‖ ^ 2 * t) : ℝ) : ℂ) := by
  rw [ofReal_exp]
  congr 1
  push_cast
  ring

theorem norm_gaussTerm (n : ℕ) (t : ℝ) (z : ℂ) :
    ‖z ^ n * cexp (-((π * t : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2)‖ =
      ‖z‖ ^ n * Real.exp (-π * ‖z‖ ^ 2 * t) := by
  rw [gaussTerm_eq, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem summable_gaussTerm (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun ℓ : gaussLat ↦ (ℓ : ℂ) ^ n * cexp (-((π * t : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2) := by
  have hb : 0 < ((π * t : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  have h := ZLattice.summable_poisson_left gaussLat (SchwartzMap.complexPowMulGaussian hb n) 0
  simpa only [zero_add, SchwartzMap.complexPowMulGaussian_apply] using h

theorem summable_norm_gaussTerm (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun ℓ : gaussLat ↦ ‖(ℓ : ℂ)‖ ^ n * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) := by
  have h := (summable_gaussTerm n ht).norm
  simpa only [norm_gaussTerm] using h

theorem hasSum_gaussTheta (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun ℓ : gaussLat ↦ (ℓ : ℂ) ^ n * ((Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) : ℝ) : ℂ))
      (gaussTheta n t) := by
  have h : HasSum (fun ℓ : gaussLat ↦
      (ℓ : ℂ) ^ n * cexp (-((π * t : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2)) (gaussTheta n t) :=
    (summable_gaussTerm n ht).hasSum
  simpa only [gaussTerm_eq] using h

/-- A non-zero Gaussian integer has absolute value at least `1`. -/
theorem one_le_norm_of_ne_zero {z : ℂ} (hz : z ∈ gaussLat) (h0 : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨a, b, rfl⟩ := mem_gaussLat.mp hz
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by simp [h.1, h.2])
  have hZ : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := Int.one_le_abs h
      nlinarith [sq_nonneg b, sq_abs a, abs_nonneg a]
    · have := Int.one_le_abs h
      nlinarith [sq_nonneg a, sq_abs b, abs_nonneg b]
  have hR : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hZ
  have hn : ‖(a : ℂ) + b * I‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [Complex.sq_norm, ← ofReal_intCast a, ← ofReal_intCast b, normSq_add_mul_I]
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg ((a : ℂ) + b * I)]

/-! ## Decay and continuity -/

/-- For `n ≥ 1` and `t ≥ 1`: `|θ_n(t)| ≤ e^{−π(t−1)} ∑ |α|ⁿ e^{−π|α|²}`. -/
theorem norm_gaussTheta_le {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 1 ≤ t) :
    ‖gaussTheta n t‖ ≤ Real.exp (-π * (t - 1)) *
      ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ n * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hs := summable_norm_gaussTerm n ht0
  have h1 := summable_norm_gaussTerm n one_pos
  calc ‖gaussTheta n t‖
      ≤ ∑' ℓ : gaussLat, ‖(ℓ : ℂ) ^ n * cexp (-((π * t : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2)‖ :=
        norm_tsum_le_tsum_norm (summable_gaussTerm n ht0).norm
    _ = ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ n * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) :=
        tsum_congr fun ℓ ↦ norm_gaussTerm n t ℓ
    _ ≤ ∑' ℓ : gaussLat, Real.exp (-π * (t - 1)) *
          (‖(ℓ : ℂ)‖ ^ n * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1)) := by
        refine hs.tsum_le_tsum (fun ℓ ↦ ?_) (h1.mul_left _)
        by_cases h0 : (ℓ : ℂ) = 0
        · rw [h0, norm_zero, zero_pow hn.ne', zero_mul, zero_mul, mul_zero]
        · have hle : 1 ≤ ‖(ℓ : ℂ)‖ := one_le_norm_of_ne_zero ℓ.2 h0
          have he : Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t) ≤
              Real.exp (-π * (t - 1)) * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hsq : 1 ≤ ‖(ℓ : ℂ)‖ ^ 2 := by nlinarith
            nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht),
              mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hsq)]
          calc ‖(ℓ : ℂ)‖ ^ n * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * t)
              ≤ ‖(ℓ : ℂ)‖ ^ n *
                  (Real.exp (-π * (t - 1)) * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1)) :=
                mul_le_mul_of_nonneg_left he (by positivity)
            _ = _ := by ring
    _ = _ := tsum_mul_left

/-- `θ_n` decays faster than every power at infinity (`n ≥ 1`). -/
theorem isBigO_gaussTheta {n : ℕ} (hn : 0 < n) (r : ℝ) : gaussTheta n =O[atTop] (· ^ r) := by
  have h1 : gaussTheta n =O[atTop] fun t ↦ Real.exp (-π * t) := by
    refine IsBigO.of_bound (Real.exp π *
      ∑' ℓ : gaussLat, ‖(ℓ : ℂ)‖ ^ n * Real.exp (-π * ‖(ℓ : ℂ)‖ ^ 2 * 1)) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (norm_gaussTheta_le hn ht).trans (le_of_eq ?_)
    rw [show -π * (t - 1) = π + -π * t by ring, Real.exp_add]
    ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO

theorem continuousOn_gaussTheta (n : ℕ) : ContinuousOn (gaussTheta n) (Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  have ht2 : 0 < t / 2 := by positivity
  have hcont : ContinuousOn (gaussTheta n) (Ioi (t / 2)) := by
    have hfun : gaussTheta n = fun x ↦ ∑' ℓ : gaussLat,
        (ℓ : ℂ) ^ n * cexp (-((π * x : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2) := rfl
    rw [hfun]
    refine continuousOn_tsum (fun ℓ ↦ ?_) (summable_norm_gaussTerm n ht2) fun ℓ x hx ↦ ?_
    · fun_prop
    · rw [norm_gaussTerm]
      have hx' : t / 2 < x := hx
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [Real.pi_pos, sq_nonneg ‖(ℓ : ℂ)‖,
        mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ‖(ℓ : ℂ)‖)) (sub_nonneg.mpr hx'.le)]
  exact (hcont.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

/-! ## The functional-equation pair -/

theorem gaussTheta_feq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    gaussTheta n (1 / x) = ((-I) ^ n * ((x ^ (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) • gaussTheta n x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h := gaussTheta_inv n (one_div_pos.mpr hx)
  rw [one_div, inv_inv] at h
  rw [one_div, h, Real.rpow_natCast, ofReal_pow, ofReal_inv, inv_inv, smul_eq_mul]

/-- **The pair `(θ_n, θ_n)`**: weight `n + 1`, root number `(−i)ⁿ`, no constant terms. -/
noncomputable def gaussFEPair (n : ℕ) (hn : 0 < n) : WeakFEPair ℂ where
  f := gaussTheta n
  g := gaussTheta n
  k := ((n + 1 : ℕ) : ℝ)
  ε := (-I) ^ n
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_gaussTheta n).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_gaussTheta n).locallyIntegrableOn measurableSet_Ioi
  hk := by positivity
  hε := pow_ne_zero n (neg_ne_zero.mpr I_ne_zero)
  h_feq := fun _ hx ↦ gaussTheta_feq n hx
  hf_top := fun r ↦ by simpa only [sub_zero] using isBigO_gaussTheta hn r
  hg_top := fun r ↦ by simpa only [sub_zero] using isBigO_gaussTheta hn r

theorem isStrong_gaussFEPair (n : ℕ) (hn : 0 < n) : IsStrongFEPair (gaussFEPair n hn) :=
  ⟨rfl, rfl⟩

/-- **The completed L-function `Λ_n`**: the Mellin transform of `θ_n`. -/
noncomputable def completedGaussL (n : ℕ) (hn : 0 < n) (s : ℂ) : ℂ := (gaussFEPair n hn).Λ s

theorem completedGaussL_eq_mellin (n : ℕ) (hn : 0 < n) :
    completedGaussL n hn = mellin (gaussTheta n) :=
  (isStrong_gaussFEPair n hn).Λ_eq

/-- **`Λ_n` is entire.** -/
theorem differentiable_completedGaussL (n : ℕ) (hn : 0 < n) :
    Differentiable ℂ (completedGaussL n hn) :=
  (isStrong_gaussFEPair n hn).differentiable_Λ

/-- **The functional equation `Λ_n(n + 1 − s) = (−i)ⁿ Λ_n(s)`.** -/
theorem completedGaussL_sub (n : ℕ) (hn : 0 < n) (s : ℂ) :
    completedGaussL n hn ((n : ℂ) + 1 - s) = (-I) ^ n * completedGaussL n hn s := by
  have hP := isStrong_gaussFEPair n hn
  have h := (gaussFEPair n hn).functional_equation s
  have hsymm : (gaussFEPair n hn).symm.Λ = (gaussFEPair n hn).Λ := by
    rw [hP.symm_Λ_eq, hP.Λ_eq]
    rfl
  have hk : (((gaussFEPair n hn).k : ℝ) : ℂ) = (n : ℂ) + 1 := by
    change (((n + 1 : ℕ) : ℝ) : ℂ) = _
    push_cast
    ring
  rw [hsymm, hk, smul_eq_mul] at h
  exact h

/-! ## The Mellin transform is the lattice Dirichlet series -/

/-- **The Dirichlet series `Z_n(s) = ∑ αⁿ / |α|^{2s}`** over the Gaussian integers. -/
noncomputable def gaussL (n : ℕ) (s : ℂ) : ℂ :=
  ∑' ℓ : gaussLat, (ℓ : ℂ) ^ n / (((‖(ℓ : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ s

theorem pow_div_sq_rpow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hσ : (n : ℝ) - 2 * σ ≠ 0) : x ^ n / (x ^ 2) ^ σ = x ^ ((n : ℝ) - 2 * σ) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_pow hn.ne', zero_div, Real.zero_rpow hσ]
  · rw [Real.rpow_sub hx, Real.rpow_natCast, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    norm_num

theorem finrank_gaussLat : Module.finrank ℤ gaussLat = 2 := by
  rw [ZLattice.rank ℝ gaussLat, Complex.finrank_real_complex]

/-- For `Re s > n/2 + 1` the Mellin transform of `θ_n` is `π^{−s} Γ(s)` times the series. -/
theorem hasSum_mellin_gaussTheta {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : (n : ℝ) / 2 + 1 < s.re) :
    HasSum (fun ℓ : gaussLat ↦ (π : ℂ) ^ (-s) * Gamma s * (ℓ : ℂ) ^ n /
      (((‖(ℓ : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ s) (mellin (gaussTheta n) s) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : 0 < s.re := by linarith
  refine hasSum_mellin_pi_mul (a := fun ℓ : gaussLat ↦ (ℓ : ℂ) ^ n)
    (q := fun ℓ : gaussLat ↦ ‖(ℓ : ℂ)‖ ^ 2) (fun ℓ ↦ ?_) hs0
    (fun t ht ↦ hasSum_gaussTheta n ht) ?_
  · by_cases h0 : (ℓ : ℂ) = 0
    · exact Or.inl (by rw [h0, zero_pow hn.ne'])
    · exact Or.inr (by positivity)
  · have hσ : (n : ℝ) - 2 * s.re < -(Module.finrank ℤ gaussLat : ℝ) := by
      rw [finrank_gaussLat]
      push_cast
      linarith
    have hne : (n : ℝ) - 2 * s.re ≠ 0 := by
      rw [finrank_gaussLat] at hσ
      push_cast at hσ
      linarith
    refine (ZLattice.summable_norm_rpow gaussLat _ hσ).congr fun ℓ ↦ ?_
    rw [norm_pow, pow_div_sq_rpow (norm_nonneg _) hn hne]
    rfl

/-- **`Λ_n(s) = π^{−s} Γ(s) Z_n(s)` for `Re s > n/2 + 1`.** -/
theorem completedGaussL_eq {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : (n : ℝ) / 2 + 1 < s.re) :
    completedGaussL n hn s = (π : ℂ) ^ (-s) * Gamma s * gaussL n s := by
  rw [completedGaussL_eq_mellin, ← (hasSum_mellin_gaussTheta hn hs).tsum_eq, gaussL,
    ← tsum_mul_left]
  exact tsum_congr fun ℓ ↦ mul_div_assoc _ _ _

/-- **The functional equation of `L(χ₄, s)`**: `Λ₄(5 − s) = Λ₄(s)`. -/
theorem completedGaussL_four_sub (s : ℂ) :
    completedGaussL 4 (by norm_num) (5 - s) = completedGaussL 4 (by norm_num) s := by
  have h := completedGaussL_sub 4 (by norm_num) s
  have hI : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  rw [hI, one_mul] at h
  convert h using 2
  push_cast
  ring

end TauTrack.HeckeCharacters
