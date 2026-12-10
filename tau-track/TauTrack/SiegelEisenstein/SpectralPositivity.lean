module

public import TauTrack.SiegelEisenstein.HeckeSpectral
public import TauTrack.Haberland.Positivity


/-!
# Spectral positivity of the primitive Hecke kernel

At `x = 1` the spectral expansion `heckeKernel_spectral` has coefficient `primAF F 1 = a₁ = 1`
(`primAF_one`), and level-one newforms have real coefficients, so `F(−w̄) = conj F(w)`
(`newform_J_smul`, with Mathlib's reflection `UpperHalfPlane.J`). Hence, for even `κ > 6`,

**`(−1)^{κ/2} K_{κ,1}(z, −w̄) = c_κ Σ_F F(z) conj F(w)/⟨F, F⟩`,   `c_κ = π/(2^{κ−3}(κ − 1)) > 0`**

(`heckeKernel_one_J`, `spectralConst_eq`), the reproducing kernel of `S_κ` up to the positive constant
`c_κ`. Its quadratic form is a sum of squares (`heckeKernel_one_quadratic`):

`(−1)^{κ/2} Σ_{i,j} cᵢ conj(cⱼ) K_{κ,1}(zᵢ, −z̄ⱼ) = c_κ Σ_F |Σᵢ cᵢ F(zᵢ)|²/⟨F, F⟩ ≥ 0`

(`heckeKernel_one_posSemidef`; the diagonal `heckeKernel_one_diag_nonneg`). The sign `(−1)^{κ/2}` and
`c_κ` agree with `scripts/numerics/hecke_kernel_spectral.py` (`C₁₂ = π/(2⁹·11)`). The kernel
`K_{κ,1}(z, w) = Σ_{ad−bc=1} (czw + dz + aw + b)^{−κ}` is a sum over `SL₂(ℤ)`; the positivity is the
statement that the orbit sum `Σ_γ (γ-twisted pairing)^{−κ}` is, after the reflection, the Gram kernel of
the Petersson Hilbert space.

## Status (29 Nov 2026)

Done, no inputs. Open: positivity of the coefficient `L(Sym² F, 2k)` in `heat_spectral` (the Euler
product at a real point in the region of absolute convergence; Hecke's bound suffices there, Deligne's
is not needed for `s = 2k`), which would make the `τ²` kernel `(−1)^{k/2+1}·(heat kernel)(z, −w̄)`
positive semidefinite as well; at `x > 1` the coefficients `primAF F x` have no sign.
-/

@[expose] public section

open Matrix
open UpperHalfPlane hiding I
open scoped MatrixGroups Nat ModularForm ComplexOrder

namespace TauTrack.Siegel

open TauCeti HeckeRing.GL2 ArithmeticFunction

/-- A level-one newform at the reflected point: `F(−w̄) = conj F(w)` (real coefficients). -/
theorem newform_J_smul {κ : ℕ} (F : Newform 1 (κ : ℤ)) (w : ℍ) :
    levelOneNewformBasis κ F (UpperHalfPlane.J • w : ℍ) = (starRingEnd ℂ) (levelOneNewformBasis κ F w) := by
  have hq : qExpansion 1 (levelOneNewformBasis κ F) = qExpansion 1 F.toCuspForm := by
    rw [coe_levelOneNewformBasis_apply]
  rw [cusp_qExpansion, cusp_qExpansion, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_pow, hq, TauTrack.RankinSelberg.conj_coeff_newform F n, ← Complex.exp_conj,
    UpperHalfPlane.coe_J_smul]
  congr 3
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- `primAF F 1 = a₁ = 1`. -/
theorem primAF_one {κ : ℕ} (F : Newform 1 (κ : ℤ)) : primAF F 1 = 1 := by
  rw [primAF_eq, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
    TauTrack.RankinSelberg.eigenAF_apply F (by norm_num)]
  simp [F.isNorm]

/-- The positive constant `(−1)^{κ/2} C_κ` of the spectral expansion. -/
noncomputable def spectralConst (κ : ℕ) : ℝ :=
  2 * (2 * Real.pi) ^ κ / (κ - 1)! * ((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1))

theorem spectralConst_pos {κ : ℕ} (hκ : 1 < κ) : 0 < spectralConst κ := by
  have hG : 0 < Real.Gamma ((κ : ℝ) - 1) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr (by exact_mod_cast hκ))
  have hr : 0 < (1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) :=
    Real.rpow_pos_of_pos (by positivity) _
  unfold spectralConst
  positivity

/-- The closed form `spectralConst κ = π/(2^{κ−3}(κ − 1))` (`C₁₂ = π/(2⁹·11)` up to sign). -/
theorem spectralConst_eq {κ : ℕ} (hκ : 3 ≤ κ) :
    spectralConst κ = Real.pi / (2 ^ (κ - 3) * (κ - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, κ = n + 3 := ⟨κ - 3, by omega⟩
  have e1 : ((n + 3 : ℕ) : ℝ) - 1 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [spectralConst, e1, Real.rpow_natCast,
    show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial, show n + 3 - 1 = (n + 1) + 1 by omega, Nat.factorial_succ,
    show n + 3 - 3 = n by omega, div_pow, one_pow,
    show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf : ((n + 1)! : ℝ) ≠ 0 := by positivity
  push_cast
  simp only [mul_pow, ← pow_mul]
  field_simp
  ring

/-- **The sign of `C_κ`**: `(−1)^{κ/2} C_κ = spectralConst κ > 0` for even `κ`. -/
theorem sign_mul_const {κ : ℕ} (hκ : Even κ) :
    (-1 : ℂ) ^ (κ / 2) * (2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
      (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ)) =
      (spectralConst κ : ℂ) := by
  obtain ⟨m, rfl⟩ := hκ
  have hm : (m + m) / 2 = m := by omega
  have hI : (-2 * (Real.pi : ℂ) * Complex.I) ^ (m + m) = (-1) ^ m * (2 * Real.pi) ^ (m + m) := by
    rw [← two_mul, pow_mul, pow_mul,
      show (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -1 * (2 * Real.pi) ^ 2 by
        ring_nf; rw [Complex.I_sq]; ring, mul_pow]
  set A : ℝ := (1 / (4 * Real.pi)) ^ (((m + m : ℕ) : ℝ) - 1) * Real.Gamma (((m + m : ℕ) : ℝ) - 1)
    with hA
  rw [hm, hI, spectralConst]
  simp only [hA, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  have h1 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination
    (2 * ((2 * (Real.pi : ℂ)) ^ (m + m) / ((m + m - 1)! : ℂ)) *
      ((((1 / (4 * Real.pi)) ^ (((m + m : ℕ) : ℝ) - 1) : ℝ) : ℂ) *
        ((Real.Gamma (((m + m : ℕ) : ℝ) - 1) : ℝ) : ℂ))) * h1

variable {κ : ℕ} [Fintype (Newform 1 (κ : ℤ))]

/-- **The primitive kernel at `x = 1`, reflected**: `(−1)^{κ/2} K_{κ,1}(z, −w̄) = Σ_F c_κ F(z) conj F(w)/⟨F, F⟩`
with `c_κ = spectralConst κ > 0`. -/
theorem heckeKernel_one_J (hκ : 6 < κ) (he : Even κ) (z w : ℍ) :
    (-1 : ℂ) ^ (κ / 2) * heckeKernel κ 1 z (UpperHalfPlane.J • w : ℍ) = ∑ F : Newform 1 (κ : ℤ),
      (spectralConst κ : ℂ) / CuspForm.peterssonInnerFd (levelOneNewformBasis κ F)
        (levelOneNewformBasis κ F) *
        (levelOneNewformBasis κ F z * (starRingEnd ℂ) (levelOneNewformBasis κ F w)) := by
  have h := heckeKernel_spectral hκ (x := 1) one_ne_zero z (UpperHalfPlane.J • w : ℍ)
  rw [one_pow] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [newform_J_smul, Int.natAbs_one, primAF_one, ← sign_mul_const he]
  ring

omit [Fintype (Newform 1 (κ : ℤ))] in
/-- The Petersson norm of a basis newform, as a positive complex number. -/
theorem peterssonInnerFd_newform_pos (F : Newform 1 (κ : ℤ)) :
    0 < CuspForm.peterssonInnerFd (levelOneNewformBasis κ F) (levelOneNewformBasis κ F) := by
  rw [CuspForm.peterssonInnerFd_def]
  exact TauTrack.Haberland.peterssonInner_self_pos ((levelOneNewformBasis (κ : ℤ)).ne_zero F)

/-- **Spectral positivity of the primitive Hecke kernel.** For even `κ > 6`, points `zᵢ ∈ ℍ` and
coefficients `cᵢ ∈ ℂ`,
`(−1)^{κ/2} Σ_{i,j} cᵢ conj(cⱼ) K_{κ,1}(zᵢ, −z̄ⱼ) = Σ_F c_κ |Σᵢ cᵢ F(zᵢ)|²/⟨F, F⟩`. -/
theorem heckeKernel_one_quadratic (hκ : 6 < κ) (he : Even κ) {ι : Type*} (s : Finset ι)
    (z : ι → ℍ) (c : ι → ℂ) :
    (-1 : ℂ) ^ (κ / 2) * ∑ i ∈ s, ∑ j ∈ s,
        c i * (starRingEnd ℂ) (c j) * heckeKernel κ 1 (z i) (UpperHalfPlane.J • z j : ℍ) =
      ∑ F : Newform 1 (κ : ℤ), (spectralConst κ : ℂ) /
        CuspForm.peterssonInnerFd (levelOneNewformBasis κ F) (levelOneNewformBasis κ F) *
          (Complex.normSq (∑ i ∈ s, c i * levelOneNewformBasis κ F (z i)) : ℂ) := by
  have key : ∀ i j, c i * (starRingEnd ℂ) (c j) * ((-1 : ℂ) ^ (κ / 2) *
      heckeKernel κ 1 (z i) (UpperHalfPlane.J • z j : ℍ)) = ∑ F : Newform 1 (κ : ℤ),
        (spectralConst κ : ℂ) / CuspForm.peterssonInnerFd (levelOneNewformBasis κ F)
          (levelOneNewformBasis κ F) * ((c i * levelOneNewformBasis κ F (z i)) *
            (starRingEnd ℂ) (c j * levelOneNewformBasis κ F (z j))) := fun i j ↦ by
    rw [heckeKernel_one_J hκ he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [(starRingEnd ℂ).map_mul]; ring
  have e1 : (-1 : ℂ) ^ (κ / 2) * ∑ i ∈ s, ∑ j ∈ s,
      c i * (starRingEnd ℂ) (c j) * heckeKernel κ 1 (z i) (UpperHalfPlane.J • z j : ℍ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * ((-1 : ℂ) ^ (κ / 2) *
        heckeKernel κ 1 (z i) (UpperHalfPlane.J • z j : ℍ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [e1]
  simp_rw [key]
  symm
  simp_rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- **Positive semidefiniteness**: `(−1)^{κ/2} K_{κ,1}(z, −w̄)` is a positive semidefinite kernel on `ℍ`. -/
theorem heckeKernel_one_posSemidef (hκ : 6 < κ) (he : Even κ) {ι : Type*} (s : Finset ι)
    (z : ι → ℍ) (c : ι → ℂ) :
    0 ≤ (-1 : ℂ) ^ (κ / 2) * ∑ i ∈ s, ∑ j ∈ s,
        c i * (starRingEnd ℂ) (c j) * heckeKernel κ 1 (z i) (UpperHalfPlane.J • z j : ℍ) := by
  rw [heckeKernel_one_quadratic hκ he]
  refine Finset.sum_nonneg fun F _ ↦ ?_
  refine mul_nonneg (div_nonneg ?_ (peterssonInnerFd_newform_pos F).le) ?_
  · exact_mod_cast (spectralConst_pos (by omega)).le
  · exact_mod_cast Complex.normSq_nonneg _

/-- The diagonal: `(−1)^{κ/2} K_{κ,1}(z, −z̄) = Σ_F c_κ |F(z)|²/⟨F, F⟩ ≥ 0`. -/
theorem heckeKernel_one_diag_nonneg (hκ : 6 < κ) (he : Even κ) (z : ℍ) :
    0 ≤ (-1 : ℂ) ^ (κ / 2) * heckeKernel κ 1 z (UpperHalfPlane.J • z : ℍ) := by
  have h := heckeKernel_one_posSemidef hκ he {()} (fun _ ↦ z) (fun _ ↦ 1)
  simpa using h

end TauTrack.Siegel
