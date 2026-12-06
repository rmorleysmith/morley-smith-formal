module

public import TauTrack.RankinSelberg.LFunction
public import TauTrack.Haberland.EigenDecomposition
import Mathlib.Tactic

/-!
# The Rankin–Selberg `L`-function of two cusp forms, by polarization

For level-one cusp forms `f = ∑ aₙ qⁿ`, `g = ∑ bₙ qⁿ` of weight `k > 0`, the four forms
`hⱼ = f + iʲ g` have coefficients `aₙ + iʲ bₙ`, and `4 aₙ b̄ₙ = ∑ⱼ iʲ |aₙ + iʲ bₙ|²`
(`mul_conj_eq_polarization`). So

`Λ_RS(f, g; s) = ¼ ∑ⱼ iʲ Λ_RS(hⱼ; s)`   (`rsΛ₂`)

inherits everything from the diagonal case: it is meromorphic with `Λ(1 − s) = Λ(s)`
(`rsΛ₂_one_sub`), holomorphic away from `0, 1`, with residue `⟨g, f⟩ = ∫_𝒟 f ḡ yᵏ dμ` at
`s = 1` (`tendsto_rsΛ₂_residue_one`), and for `Re s > 1`

`Λ_RS(f, g; s) = π^{−s}Γ(s)ζ(2s) · 2Γ(s + k − 1)(4π)^{−(s+k−1)} ∑ aₙ b̄ₙ n^{−(s+k−1)}`
(`rsΛ₂_eq`).

Distinct normalised level-one eigenforms are orthogonal
(`peterssonInnerFd_levelOneNewformBasis_of_ne`), so for them `Λ_RS(f, g; s)` is entire
(`differentiable_rsΛ₂_of_ne`).

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg).
-/

@[expose] public section

open Complex Filter Topology Set LSeries
open UpperHalfPlane hiding I
open scoped MatrixGroups Real ComplexConjugate
open CuspForm TauTrack.Haberland HeckeRing.GL2 TauCeti

namespace TauTrack.RankinSelberg

variable {k : ℤ}

/-- **Polarization**: `a b̄ = ¼ ∑ⱼ iʲ |a + iʲ b|²`. -/
theorem mul_conj_eq_polarization (a b : ℂ) :
    a * conj b = 1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * ((‖a + I ^ (j : ℕ) * b‖ ^ 2 : ℝ) : ℂ) := by
  have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3, pow_zero, pow_one,
    Complex.I_sq, hI3, hn, map_add, map_mul, map_neg, map_one, Complex.conj_I, one_mul, neg_mul]
  linear_combination (1 / 2 * (a * conj b - b * conj a)) * Complex.I_sq

theorem coeff_add_smul (f g : CuspForm 𝒮ℒ k) (c : ℂ) (n : ℕ) :
    (qExpansion 1 (⇑(f + c • g) : ℍ → ℂ)).coeff n =
      (qExpansion 1 f).coeff n + c * (qExpansion 1 g).coeff n := by
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL f (c • g),
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c g]
  simp

/-- The coefficients `aₙ b̄ₙ`. -/
noncomputable def rsCoeff₂ (f g : CuspForm 𝒮ℒ k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n)

/-- The Rankin–Selberg series `∑ aₙ b̄ₙ n^{−s}`. -/
noncomputable def rsL₂ (f g : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ := LSeries (rsCoeff₂ f g) s

/-- The four forms `f + iʲ g`. -/
noncomputable def polForm (f g : CuspForm 𝒮ℒ k) (j : Fin 4) : CuspForm 𝒮ℒ k := f + I ^ (j : ℕ) • g

theorem rsCoeff₂_eq (f g : CuspForm 𝒮ℒ k) (n : ℕ) :
    rsCoeff₂ f g n = 1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * rsCoeff (polForm f g j) n := by
  rw [rsCoeff₂, mul_conj_eq_polarization]
  congr 2
  funext j
  rw [rsCoeff, polForm, coeff_add_smul]

theorem term_rsCoeff₂ (f g : CuspForm 𝒮ℒ k) (s : ℂ) (n : ℕ) :
    term (rsCoeff₂ f g) s n = 1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * term (rsCoeff (polForm f g j)) s n := by
  simp only [term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, rsCoeff₂_eq, Finset.mul_sum, Finset.sum_div, mul_div_assoc]

/-- The completed Rankin–Selberg function of `f` and `g`. -/
noncomputable def rsΛ₂ (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ :=
  1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * rsΛ hk (polForm f g j) s

/-- **Functional equation** `Λ_RS(f, g; 1 − s) = Λ_RS(f, g; s)`. -/
theorem rsΛ₂_one_sub (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) (s : ℂ) :
    rsΛ₂ hk f g (1 - s) = rsΛ₂ hk f g s := by
  simp only [rsΛ₂, rsΛ_one_sub]

theorem differentiableAt_rsΛ₂ (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : DifferentiableAt ℂ (rsΛ₂ hk f g) s := by
  unfold rsΛ₂
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (differentiableAt_rsΛ hk _ hs0 hs1).const_mul _

theorem rsNorm_eq_peterssonInnerFd (f : CuspForm 𝒮ℒ k) :
    (rsNorm f : ℂ) = peterssonInnerFd f f := by
  rw [rsNorm_eq, ← peterssonInnerFd_def]
  exact Complex.ext (by simp) (by simp [peterssonInnerFd_self_im])

/-- `∑ⱼ iʲ ⟨f + iʲ g, f + iʲ g⟩ = 4⟨g, f⟩`. -/
theorem sum_peterssonInnerFd_polForm (f g : CuspForm 𝒮ℒ k) :
    ∑ j : Fin 4, I ^ (j : ℕ) * peterssonInnerFd (polForm f g j) (polForm f g j) =
      4 * peterssonInnerFd g f := by
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [polForm, Fin.sum_univ_four, peterssonInnerFd_add_left, peterssonInnerFd_add_right,
    peterssonInnerFd_smul_left, peterssonInnerFd_smul_right, Fin.val_zero, Fin.val_one,
    Fin.val_two, h3, pow_zero, pow_one, Complex.I_sq, hI3, map_neg, map_one, Complex.conj_I]
  linear_combination 2 * (peterssonInnerFd f g - peterssonInnerFd g f) * Complex.I_sq

/-- **The residue at `s = 1` is `⟨g, f⟩ = ∫_𝒟 f ḡ yᵏ dμ`.** -/
theorem tendsto_rsΛ₂_residue_one (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) :
    Tendsto (fun s : ℂ ↦ (s - 1) * rsΛ₂ hk f g s) (𝓝[≠] 1) (𝓝 (peterssonInnerFd g f)) := by
  have h : Tendsto (fun s : ℂ ↦ 1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * ((s - 1) * rsΛ hk (polForm f g j) s))
      (𝓝[≠] 1) (𝓝 (1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * (rsNorm (polForm f g j) : ℂ))) :=
    (tendsto_finsetSum _ fun j _ ↦ (tendsto_rsΛ_residue_one hk _).const_mul _).const_mul _
  simp_rw [rsNorm_eq_peterssonInnerFd, sum_peterssonInnerFd_polForm] at h
  rw [show (1 : ℂ) / 4 * (4 * peterssonInnerFd g f) = peterssonInnerFd g f by ring] at h
  refine h.congr fun s ↦ ?_
  simp only [rsΛ₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **For `Re s > 1`**: `Λ_RS(f, g; s) = π^{−s}Γ(s)ζ(2s) · 2Γ(s + k − 1)(4π)^{−(s+k−1)}
∑ aₙ b̄ₙ n^{−(s+k−1)}`. -/
theorem rsΛ₂_eq (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) {s : ℂ} (hs : 1 < s.re) :
    rsΛ₂ hk f g s = (π : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) *
      (2 * (Complex.Gamma (s + k - 1) * (4 * π : ℂ) ^ (-(s + k - 1))) * rsL₂ f g (s + k - 1)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsum : ∀ j : Fin 4, Summable (term (rsCoeff (polForm f g j)) (s + k - 1)) := by
    intro j
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    refine (abscissaOfAbsConv_rsCoeff_le hk _).trans_lt ?_
    have hre : (s + k - 1).re = s.re + k - 1 := by simp
    rw [hre]
    exact_mod_cast (by linarith : (k : ℝ) < s.re + k - 1)
  have hL : rsL₂ f g (s + k - 1) =
      1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * rsL (polForm f g j) (s + k - 1) := by
    rw [rsL₂, LSeries]
    simp_rw [term_rsCoeff₂]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ ↦ (hsum j).mul_left _)]
    simp_rw [tsum_mul_left]
    rfl
  simp only [rsΛ₂, rsΛ_eq hk _ hs, rsΛRhs, hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ## Entire for orthogonal forms -/

/-- `¼ ∑ⱼ iʲ Λ₀(f + iʲ g)`, entire. -/
noncomputable def rsΛ₂₀ (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ :=
  1 / 4 * ∑ j : Fin 4, I ^ (j : ℕ) * rsΛ₀ hk (polForm f g j) s

theorem differentiable_rsΛ₂₀ (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) :
    Differentiable ℂ (rsΛ₂₀ hk f g) := fun s ↦ by
  unfold rsΛ₂₀
  exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun j _ ↦
    ((differentiable_rsΛ₀ hk _) s).const_mul _) _

/-- `Λ_RS(f, g; s) = Λ₀(s) − ⟨g, f⟩/s − ⟨g, f⟩/(1 − s)` with `Λ₀` entire. -/
theorem rsΛ₂_eq_sub (hk : 0 < k) (f g : CuspForm 𝒮ℒ k) (s : ℂ) :
    rsΛ₂ hk f g s = rsΛ₂₀ hk f g s - peterssonInnerFd g f / s - peterssonInnerFd g f / (1 - s) := by
  have h : ∑ j : Fin 4, I ^ (j : ℕ) * (rsNorm (polForm f g j) : ℂ) = 4 * peterssonInnerFd g f := by
    simp_rw [rsNorm_eq_peterssonInnerFd]
    exact sum_peterssonInnerFd_polForm f g
  simp only [rsΛ₂, rsΛ₂₀, rsΛ_eq_sub]
  have e : ∀ j : Fin 4, I ^ (j : ℕ) * (rsΛ₀ hk (polForm f g j) s - (rsNorm (polForm f g j) : ℂ) / s -
      (rsNorm (polForm f g j) : ℂ) / (1 - s)) = I ^ (j : ℕ) * rsΛ₀ hk (polForm f g j) s -
      I ^ (j : ℕ) * (rsNorm (polForm f g j) : ℂ) * (1 / s + 1 / (1 - s)) := fun j ↦ by ring
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.sum_mul, h]
  ring

/-- Level-one eigenforms have real coefficients. -/
theorem conj_coeff_newform (f : Newform 1 k) (n : ℕ) :
    conj ((qExpansion 1 f.toCuspForm).coeff n) = (qExpansion 1 f.toCuspForm).coeff n := by
  have h := congrArg (fun P ↦ PowerSeries.coeff n P) (Newform.qExpansion_conj f)
  rw [Newform.conj_eq_self_of_χ_eq_one f (Subsingleton.elim _ _)] at h
  simp only [PowerSeries.coeff_map] at h
  exact h.symm

/-- **Distinct level-one eigenforms are orthogonal** (self-adjointness of `Tₚ` at a prime where
the eigenvalues differ). -/
theorem peterssonInnerFd_levelOneNewformBasis_of_ne {f g : Newform 1 k} (h : f ≠ g) :
    peterssonInnerFd (levelOneNewformBasis k g) (levelOneNewformBasis k f) = 0 := by
  obtain ⟨p, hp, hne⟩ := exists_prime_coeff_ne h
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsa := peterssonInner_heckeTCuspLevelOne_prime hp (levelOneNewformBasis k g)
    (levelOneNewformBasis k f)
  rw [heckeTCuspLevelOne_levelOneNewformBasis, heckeTCuspLevelOne_levelOneNewformBasis,
    ← peterssonInnerFd_def, ← peterssonInnerFd_def, peterssonInnerFd_smul_left,
    peterssonInnerFd_smul_right, conj_coeff_newform] at hsa
  have h' : ((qExpansion 1 g.toCuspForm).coeff p - (qExpansion 1 f.toCuspForm).coeff p) *
      peterssonInnerFd (levelOneNewformBasis k g) (levelOneNewformBasis k f) = 0 := by
    linear_combination hsa
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm hne))

/-- **For distinct level-one eigenforms `f ≠ g`, `Λ_RS(f, g; s)` is entire** (the residue
`⟨g, f⟩` vanishes). -/
theorem differentiable_rsΛ₂_of_ne (hk : 0 < k) {f g : Newform 1 k} (h : f ≠ g) :
    Differentiable ℂ (rsΛ₂ hk (levelOneNewformBasis k f) (levelOneNewformBasis k g)) := by
  have e : rsΛ₂ hk (levelOneNewformBasis k f) (levelOneNewformBasis k g) =
      rsΛ₂₀ hk (levelOneNewformBasis k f) (levelOneNewformBasis k g) := by
    funext s
    rw [rsΛ₂_eq_sub, peterssonInnerFd_levelOneNewformBasis_of_ne h]
    simp
  rw [e]
  exact differentiable_rsΛ₂₀ hk _ _

end TauTrack.RankinSelberg
