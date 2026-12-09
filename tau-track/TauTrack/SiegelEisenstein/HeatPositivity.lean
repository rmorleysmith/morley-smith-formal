module

public import TauTrack.SiegelEisenstein.SpectralPositivity
public import TauTrack.RankinSelberg.SymSquare

/-!
# Positivity of `L(Sym² F, σ)` and of the `τ²` kernel of the Plücker series

**`L(Sym² F, σ) > 0` for real `σ > k`** (`LSeries_symSq_pos`), for every level-one newform `F` of
weight `k`. No Euler product is needed: the corpus's `LSeries_symSq_mul_riemannZeta` gives
`ζ(σ − k + 1) L(Sym² F, σ) = ζ(2σ − 2k + 2) Σ aₙ² n^{−σ}`, the Dirichlet series `Σ aₙ² n^{−σ}` has
nonnegative terms and `a₁ = 1`, and Mathlib's `riemannZeta_pos_of_one_lt` gives the two zeta values.

The value `L(Sym² F, 2k)` of `heat_spectral` (weight `k + 2`, `2k > k + 2`) and Garrett's
`L(Sym² F, 2k − 2)` (weight `k`, `LSeries_symSq_garrett_pos`) both lie in this range.

**The `τ²` kernel is positive semidefinite** (`heatPl_posSemidef`). With
`H_k(z, w) = (∂²_τ/2 − (1/k)∂_z∂_w) Pl_k|_{τ=0}` (`heatPl`), for even `k > 6`,

`(−1)^{(k+2)/2} ζ(k)ζ(2k − 2) Σ_{i,j} cᵢ conj(cⱼ) H_k(zᵢ, −z̄ⱼ)
  = Σ_F 2(k + 1)(2k − 1) c_{k+2} L(Sym² F, 2k)/⟨F, F⟩ · |Σᵢ cᵢ F(zᵢ)|² ≥ 0`

(`heatPl_quadratic`), every coefficient positive. In the language of `docs/GARRETT-PULLBACK-NOTE.tex`, the
non-split part of the `τ²` pullback is `c·Σ_x x² T^{prim}_{x²}` and this operator is positive, its eigenvalues
being the positive numbers `L(Sym² F, 2k)/(ζ(k)ζ(2k − 2))` up to a positive constant.

## Status (29 Nov 2026)

Done, no inputs. The `τ⁰` analogue is `garrettCusp_posSemidef` (`SiegelEisenstein/GarrettPullback.lean`).
-/

@[expose] public section

open Matrix
open UpperHalfPlane hiding I
open scoped MatrixGroups Nat ModularForm ComplexOrder

namespace TauTrack.Siegel

open TauCeti HeckeRing.GL2 ArithmeticFunction

/-- A positive complex number is a positive real. -/
theorem exists_ofReal_of_pos {z : ℂ} (h : 0 < z) : ∃ r : ℝ, 0 < r ∧ z = r := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.mp h
  exact ⟨z.re, h1, Complex.ext (by simp) (by simp [h2])⟩

/-- **`Σ aₙ² n^{−σ} > 0`** for a level-one newform and real `σ > k`. -/
theorem rsL_newform_pos {k : ℤ} (hk : 0 < k) (F : Newform 1 k) {σ : ℝ} (hσ : (k : ℝ) < σ) :
    0 < TauTrack.RankinSelberg.rsL (levelOneNewformBasis k F) σ := by
  rw [TauTrack.RankinSelberg.rsL_ofReal hk _ hσ]
  refine Complex.zero_lt_real.mpr (Summable.tsum_pos
    (TauTrack.RankinSelberg.summable_norm_sq_mul_rpow_neg hk _ hσ)
    (fun n ↦ by positivity) 1 ?_)
  rw [coe_levelOneNewformBasis_apply]
  simp [F.isNorm]

/-- **`L(Sym² F, σ) > 0`** for every level-one newform `F` of weight `k` and real `σ > k`. -/
theorem LSeries_symSq_pos {k : ℤ} (hk : 0 < k) (F : Newform 1 k) {σ : ℝ} (hσ : (k : ℝ) < σ) :
    0 < LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) σ := by
  have hσ' : (k : ℝ) < (σ : ℂ).re := by simpa using hσ
  have h := TauTrack.RankinSelberg.LSeries_symSq_mul_riemannZeta hk F hσ'
  have ha : 0 < riemannZeta ((σ : ℂ) - k + 1) := by
    have := riemannZeta_pos_of_one_lt (x := σ - k + 1) (by linarith)
    simpa using this
  have hb : 0 < riemannZeta (2 * (σ : ℂ) - 2 * k + 2) := by
    have := riemannZeta_pos_of_one_lt (x := 2 * σ - 2 * k + 2) (by linarith)
    simpa using this
  obtain ⟨a, ha0, ha'⟩ := exists_ofReal_of_pos ha
  obtain ⟨b, hb0, hb'⟩ := exists_ofReal_of_pos hb
  obtain ⟨c, hc0, hc'⟩ := exists_ofReal_of_pos (rsL_newform_pos hk F hσ)
  rw [ha', hb', hc'] at h
  have hL : LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) σ = ((b * c / a : ℝ) : ℂ) := by
    have ha1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    push_cast
    field_simp
    linear_combination h
  rw [hL]
  exact Complex.zero_lt_real.mpr (by positivity)

/-- **Garrett's value**: `L(Sym² F, 2k − 2) > 0` for a level-one newform of weight `k ≥ 3`. -/
theorem LSeries_symSq_garrett_pos {k : ℕ} (hk : 3 ≤ k) (F : Newform 1 (k : ℤ)) :
    0 < LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k - 2) := by
  have h := LSeries_symSq_pos (k := (k : ℤ)) (by omega) F (σ := 2 * k - 2)
    (by push_cast; have h3 : (3 : ℝ) ≤ k := (by exact_mod_cast hk); linarith)
  simpa using h

/-- A Hermitian form of the shape `Σ_b A_b · f_b(i) conj f_b(j)` is a weighted sum of squares. -/
theorem quadratic_of_kernel {ι β : Type*} [Fintype β] (s : Finset ι) (c : ι → ℂ)
    (K : ι → ι → ℂ) (A : β → ℂ) (f : β → ι → ℂ)
    (hK : ∀ i j, K i j = ∑ b, A b * (f b i * (starRingEnd ℂ) (f b j))) :
    ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * K i j =
      ∑ b, A b * (Complex.normSq (∑ i ∈ s, c i * f b i) : ℂ) := by
  have e : ∀ b, (Complex.normSq (∑ i ∈ s, c i * f b i) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * f b i) * (starRingEnd ℂ) (c j * f b j) := fun b ↦ by
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  simp_rw [e, hK, Finset.mul_sum]
  calc ∑ i ∈ s, ∑ j ∈ s, ∑ b, c i * (starRingEnd ℂ) (c j) * (A b * (f b i * (starRingEnd ℂ) (f b j)))
      = ∑ i ∈ s, ∑ j ∈ s, ∑ b, A b * ((c i * f b i) * (starRingEnd ℂ) (c j * f b j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        rw [(starRingEnd ℂ).map_mul]; ring
    _ = ∑ i ∈ s, ∑ b, ∑ j ∈ s, A b * ((c i * f b i) * (starRingEnd ℂ) (c j * f b j)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ b, ∑ i ∈ s, ∑ j ∈ s, A b * ((c i * f b i) * (starRingEnd ℂ) (c j * f b j)) :=
        Finset.sum_comm

/-- The corrected `τ²` coefficient of the weight-`k` Plücker series at `diag(z, w)`:
`H_k(z, w) = (∂²_τ/2 − (1/k)∂_z∂_w) Pl_k|_{τ=0}`. -/
noncomputable def heatPl (k : ℕ) (z w : ℍ) : ℂ :=
  deriv (deriv (fun τ ↦ holPl k z τ w)) 0 / 2 -
    (1 / k) * deriv (fun z' ↦ deriv (fun w' ↦ holPl k z' 0 w') w) z

/-- The positive spectral weight of `F` in the `τ²` kernel. -/
noncomputable def heatWeight (k : ℕ) (F : Newform 1 ((k + 2 : ℕ) : ℤ)) : ℂ :=
  2 * (((k : ℂ) + 1) * (2 * k - 1)) * (spectralConst (k + 2) : ℂ) *
    LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k) /
      CuspForm.peterssonInnerFd (levelOneNewformBasis _ F) (levelOneNewformBasis _ F)

theorem heatWeight_pos {k : ℕ} (hk : 6 < k) (F : Newform 1 ((k + 2 : ℕ) : ℤ)) :
    0 < heatWeight k F := by
  have h1 : (0 : ℂ) < 2 * (((k : ℂ) + 1) * (2 * k - 1)) := by
    have : (0 : ℝ) < 2 * (((k : ℝ) + 1) * (2 * k - 1)) := by
      have h6 : (6 : ℝ) < k := by exact_mod_cast hk
      exact mul_pos two_pos (mul_pos (by linarith) (by linarith))
    exact_mod_cast this
  have h2 : (0 : ℂ) < (spectralConst (k + 2) : ℂ) :=
    Complex.zero_lt_real.mpr (spectralConst_pos (by omega))
  have h3 : 0 < LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k) := by
    have := LSeries_symSq_pos (k := ((k + 2 : ℕ) : ℤ)) (by omega) F (σ := 2 * k)
      (by push_cast; have h6 : (6 : ℝ) < k := (by exact_mod_cast hk); linarith)
    simpa using this
  exact div_pos (mul_pos (mul_pos h1 h2) h3) (peterssonInnerFd_newform_pos F)

variable {k : ℕ} [Fintype (Newform 1 ((k + 2 : ℕ) : ℤ))]

/-- **The `τ²` kernel, reflected**: `(−1)^{(k+2)/2} ζ(k)ζ(2k − 2) H_k(z, −w̄) = Σ_F w_F F(z) conj F(w)`
with every `w_F > 0`. -/
theorem heatPl_J (hk : 6 < k) (he : Even k) (z w : ℍ) :
    (-1 : ℂ) ^ ((k + 2) / 2) * (riemannZeta k * riemannZeta (2 * k - 2)) *
        heatPl k z (UpperHalfPlane.J • w : ℍ) =
      ∑ F : Newform 1 ((k + 2 : ℕ) : ℤ), heatWeight k F *
        (levelOneNewformBasis _ F z * (starRingEnd ℂ) (levelOneNewformBasis _ F w)) := by
  have h := heat_spectral hk z (UpperHalfPlane.J • w : ℍ)
  rw [mul_assoc, heatPl, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hs := sign_mul_const (κ := k + 2) (he.add even_two)
  rw [newform_J_smul, heatWeight, ← hs]
  push_cast
  ring

/-- **The weighted sum of squares** for the `τ²` kernel. -/
theorem heatPl_quadratic (hk : 6 < k) (he : Even k) {ι : Type*} (s : Finset ι) (z : ι → ℍ)
    (c : ι → ℂ) :
    (-1 : ℂ) ^ ((k + 2) / 2) * (riemannZeta k * riemannZeta (2 * k - 2)) *
        ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * heatPl k (z i) (UpperHalfPlane.J • z j : ℍ) =
      ∑ F : Newform 1 ((k + 2 : ℕ) : ℤ), heatWeight k F *
        (Complex.normSq (∑ i ∈ s, c i * levelOneNewformBasis _ F (z i)) : ℂ) := by
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← quadratic_of_kernel s c
    (fun i j ↦ (-1 : ℂ) ^ ((k + 2) / 2) * (riemannZeta k * riemannZeta (2 * k - 2)) *
      heatPl k (z i) (UpperHalfPlane.J • z j : ℍ))
    (heatWeight k) (fun F i ↦ levelOneNewformBasis _ F (z i)) (fun i j ↦ heatPl_J hk he _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The `τ²` kernel of the Plücker series is positive semidefinite**: for even `k > 6`,
`(−1)^{(k+2)/2} H_k(z, −w̄)` is a positive semidefinite kernel on `ℍ`. -/
theorem heatPl_posSemidef (hk : 6 < k) (he : Even k) {ι : Type*} (s : Finset ι) (z : ι → ℍ)
    (c : ι → ℂ) :
    0 ≤ (-1 : ℂ) ^ ((k + 2) / 2) *
        ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * heatPl k (z i) (UpperHalfPlane.J • z j : ℍ) := by
  have hq := heatPl_quadratic hk he s z c
  have h0 : 0 ≤ ∑ F : Newform 1 ((k + 2 : ℕ) : ℤ), heatWeight k F *
      (Complex.normSq (∑ i ∈ s, c i * levelOneNewformBasis _ F (z i)) : ℂ) :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (heatWeight_pos hk F).le
      (by exact_mod_cast Complex.normSq_nonneg _)
  have hz1 : 0 < riemannZeta k := by
    have := riemannZeta_pos_of_one_lt (x := k) (by exact_mod_cast (by omega : 1 < k)); simpa
  have hz2 : 0 < riemannZeta (2 * k - 2) := by
    have := riemannZeta_pos_of_one_lt (x := 2 * k - 2)
      (by have h6 : (6 : ℝ) < k := (by exact_mod_cast hk); linarith)
    simpa using this
  obtain ⟨r, hr, hr'⟩ := exists_ofReal_of_pos (mul_pos hz1 hz2)
  rw [hr', mul_comm ((-1 : ℂ) ^ _), mul_assoc] at hq
  set X := (-1 : ℂ) ^ ((k + 2) / 2) *
    ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * heatPl k (z i) (UpperHalfPlane.J • z j : ℍ)
  have hX : X = ((r⁻¹ : ℝ) : ℂ) * (r * X) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast; field_simp
  rw [hX, hq]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le)) h0

end TauTrack.Siegel
