module

public import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
public import TauCeti.Analysis.Fourier.Poisson.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Theta inversion with a harmonic polynomial on the Gaussian integers

The Gaussian integers `ℤ[i] = ℤ + ℤ i ⊂ ℂ` are the lattice spanned by the orthonormal basis `1, I`
of `ℂ` (as a real inner product space): covolume `1`, equal to its own dual. For `n : ℕ` and
`t > 0` put

`θ_n(t) = ∑_{α ∈ ℤ[i]} α^n e^{−π t |α|²}`  (`gaussTheta n t`).

`α^n` is a harmonic polynomial of degree `n` in the real coordinates of `α`.

* `mem_gaussLat`: `z ∈ ℤ[i] ↔ z = a + b i` with integers `a, b`.
* `gaussTheta_inv`: **`θ_n(t) = (−i)^n t^{−(n+1)} θ_n(1/t)`** (Hecke's theta inversion with a
  harmonic polynomial). It is Poisson summation over `ℤ[i]` (TauCeti's
  `SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis`) applied to the Schwartz function
  `z^n e^{−π t |z|²}`, whose Fourier transform is `t^{−(n+1)} (−i)^n ξ^n e^{−π |ξ|²/t}`
  (TauCeti's `fourier_pow_mul_cexp_neg_mul_norm_sq`).
* `gaussTheta_eq_zero`: `θ_n = 0` unless `4 ∣ n` (multiplication by `i` permutes `ℤ[i]` and
  multiplies `α^n` by `i^n`).
* `gaussTheta_four_inv`: `θ_4(1/t) = t⁵ θ_4(t)`, the transformation law of the cusp form of weight
  `5` whose L-function is `L(χ₄, s)`, `χ₄((α)) = α⁴`.

TauCeti's `main` branch (newer than the pin used here) has theta inversion with harmonic factors
on any lattice of the mixed space of any number field
(`tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual`). This file is the case of `ℤ[i] ⊂ ℂ`,
from the two TauCeti results available at the pin.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex Submodule FourierTransform
open scoped Real RealInnerProductSpace SchwartzMap

namespace TauTrack.HeckeCharacters

/-- **The Gaussian integers as a lattice in `ℂ`**: the `ℤ`-span of the orthonormal basis `1, I`. -/
noncomputable abbrev gaussLat : Submodule ℤ ℂ :=
  span ℤ (Set.range Complex.orthonormalBasisOneI)

theorem mem_gaussLat {z : ℂ} : z ∈ gaussLat ↔ ∃ a b : ℤ, z = a + b * I := by
  rw [gaussLat, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨![a, b], by simp [Fin.sum_univ_two]⟩

theorem I_mul_mem_gaussLat {z : ℂ} (hz : z ∈ gaussLat) : I * z ∈ gaussLat := by
  obtain ⟨a, b, rfl⟩ := mem_gaussLat.mp hz
  refine mem_gaussLat.mpr ⟨-b, a, ?_⟩
  push_cast
  linear_combination (b : ℂ) * I_mul_I

/-- **The theta series of `ℤ[i]` with the harmonic polynomial `α^n`.** -/
noncomputable def gaussTheta (n : ℕ) (t : ℝ) : ℂ :=
  ∑' ℓ : gaussLat, (ℓ : ℂ) ^ n * cexp (-((π * t : ℝ) : ℂ) * ‖(ℓ : ℂ)‖ ^ 2)

/-- **Theta inversion with a harmonic polynomial**:
`θ_n(t) = (−i)^n t^{−(n+1)} θ_n(1/t)` for `t > 0`. -/
theorem gaussTheta_inv (n : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussTheta n t = (-I) ^ n * ((t : ℂ)⁻¹) ^ (n + 1) * gaussTheta n t⁻¹ := by
  have hb : 0 < ((π * t : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis
    (SchwartzMap.complexPowMulGaussian hb n) Complex.orthonormalBasisOneI 0
  have hcoe : (SchwartzMap.complexPowMulGaussian hb n : ℂ → ℂ) =
      fun z ↦ z ^ n * cexp (-((π * t : ℝ) : ℂ) * ‖z‖ ^ 2) :=
    funext (SchwartzMap.complexPowMulGaussian_apply hb n)
  simp only [zero_add, inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hcoe,
    TauCeti.fourier_pow_mul_cexp_neg_mul_norm_sq hb] at h
  rw [gaussTheta, h, gaussTheta, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have h1 : (π : ℂ) / ((π * t : ℝ) : ℂ) = (t : ℂ)⁻¹ := by
    push_cast
    field_simp
  have h2 : -(π : ℂ) ^ 2 * ‖(m : ℂ)‖ ^ 2 / ((π * t : ℝ) : ℂ) =
      -((π * t⁻¹ : ℝ) : ℂ) * ‖(m : ℂ)‖ ^ 2 := by
    push_cast
    field_simp
  rw [h1, h2]
  ring

/-- Multiplication by `i` as a permutation of the Gaussian integers. -/
noncomputable def mulI : gaussLat ≃ gaussLat where
  toFun ℓ := ⟨I * ℓ, I_mul_mem_gaussLat ℓ.2⟩
  invFun ℓ := ⟨-(I * ℓ), neg_mem (I_mul_mem_gaussLat ℓ.2)⟩
  left_inv ℓ := Subtype.ext (by
    change -(I * (I * (ℓ : ℂ))) = ℓ
    rw [← mul_assoc, I_mul_I]
    ring)
  right_inv ℓ := Subtype.ext (by
    change I * -(I * (ℓ : ℂ)) = ℓ
    rw [mul_neg, ← mul_assoc, I_mul_I]
    ring)

/-- The fourfold symmetry of the lattice: `θ_n = i^n θ_n`. -/
theorem gaussTheta_eq_I_pow_mul (n : ℕ) (t : ℝ) : gaussTheta n t = I ^ n * gaussTheta n t := by
  conv_lhs => rw [gaussTheta, ← mulI.tsum_eq]
  rw [gaussTheta, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  change (I * (ℓ : ℂ)) ^ n * cexp (-((π * t : ℝ) : ℂ) * ‖I * (ℓ : ℂ)‖ ^ 2) = _
  rw [mul_pow, norm_mul, norm_I, one_mul]
  ring

/-- **`θ_n = 0` unless `4 ∣ n`.** -/
theorem gaussTheta_eq_zero {n : ℕ} (hn : ¬ 4 ∣ n) (t : ℝ) : gaussTheta n t = 0 := by
  have h := gaussTheta_eq_I_pow_mul n t
  have hI : I ^ n ≠ 1 := fun h1 ↦ hn (Complex.isPrimitiveRoot_I.dvd_of_pow_eq_one n h1)
  have h0 : (1 - I ^ n) * gaussTheta n t = 0 := by linear_combination h
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hI))

/-- **`θ_4(1/t) = t⁵ θ_4(t)`**: the transformation law behind `L(χ₄, s)`. -/
theorem gaussTheta_four_inv {t : ℝ} (ht : 0 < t) :
    gaussTheta 4 t⁻¹ = (t : ℂ) ^ 5 * gaussTheta 4 t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have h := gaussTheta_inv 4 ht
  have hI : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  rw [h, hI, one_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]

end TauTrack.HeckeCharacters
