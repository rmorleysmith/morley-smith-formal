module

public import TauTrack.Hub.HexFrames
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
public import TauCeti.Analysis.Normed.Ring.InfiniteSum
public import TauTrack.Hub.CodeTheta
public import Mathlib.Analysis.Complex.Isometry

/-!
# Theta constants at the Coxeter–Todd point: `1 : 1/3 : 1/9`

The Coxeter–Todd frame `k12Frame` (`Hub/HexFrames.lean`) is the period point `Z` of Grushevsky's
Coxeter–Todd abelian sixfold. Its `2080` even theta characteristics fall into three orbits of the
automorphism group (sizes `1`, `378`, `1701`), and numerically `|θ[m](Z)|²` takes the values
`1 : 1/3 : 1/9` on them. By Poisson summation,

  `|θ[m](Z)|² = (2⁶ det Y)^{−1/2} Σ_{λ ∈ ℤ¹²} (−1)^{λ'·λ'' + m'·λ'' + m''·λ'} e^{−(π/2) λᵀSλ}`,
  `S = G/√3`.

This file proves the ratios for the right-hand sums `frameCharSum m` (`k12_theta_ratios`). The route:

* **Hexacode coordinates.** An explicit change of basis `P` carries `(ℤ¹², G)` onto
  `K₁₂ = {x ∈ ℤ[ω]⁶ : x mod 2 ∈ H₆}` with the norm `Σ |x_i|²`, `H₆` the hexacode (`hexP_gram`,
  `hexMap_injective`, `exists_hexMap_eq`, `redHex_hexMap_mem`; the integer facts by `decide`). A
  parity certificate turns the characteristic sign into `(−1)^{Σ|x_i|²/2} ∏_{i ∈ S} (−1)^{b_i}`
  (`sum_hexNorm_eq_charExp`), so at `τ₀ = 1/2 + i/(2√3)` the term is a product over the six
  coordinates (`frameTerm_eq_prod`).
* **Factorisation over the hexacode.** Summing over the cosets of `2ℤ[ω]` turns the lattice sum into
  a signed weight enumerator of `H₆` in `A = Σ_{x ≡ 0} e^{πiτ₀|x|²}` and `B = Σ_{x ≡ 1} e^{πiτ₀|x|²}`
  (`tsum_hexacode_factor`, `frameCharSum_eq_enum`): `A⁶ + 45A²B⁴ + 18B⁶`, `A⁶ + 5A²B⁴ − 6B⁶`,
  `A⁶ − 3A²B⁴ + 2B⁶` for the three orbits (`enum_zero`, `enum_one`, `enum_two`).
* **One identity in genus one.** With `T(τ) = Σ_{x ∈ ℤ[ω]} e^{πiτ|x|²}` (the Borweins' cubic theta
  function), `A = T(2i/√3)` and `A + 3B = T(τ₀)`. The Fricke involution `τ ↦ −1/(3τ)`, i.e. Tau Ceti's
  inversion law of lattice theta series with the dual lattice `(2/√−3)ℤ[ω]`
  (`mem_dual_eisLattice_iff`, `eisTheta_fricke`), applied at its fixed point and at `−1/τ₀`, gives
  `T(τ₀) = (1 + √−3)·T(2i/√3)` (`eisTheta_tauZero`). So `3B = √−3·A` and `A² = −3B²` (`cosetA_sq`).
* **The ratios.** Then `3F₄ = F₀`, `9F₈ = F₀` and `F₀ = (16/3)A⁶ ≠ 0`, with `A ≥ 1` real.

The genus-six Poisson identity above is proved in `TauTrack.Hub.K12ThetaConst`
(`k12_thetaNull_ratios`), from the genus-`g` identity of `TauTrack.Hub.ThetaPoisson`. Not formalised:
the orbit decomposition of the even characteristics (the classes `d + 2K₁₂` have minimal norms `0`, `4`, `8`; `k12Char4` is itself of norm
`4` and `k12Char8 ≡ k12Rep8` of norm `8`); both are computed in `scripts/numerics/frames_eisenstein.py`.

Classical: the hexacode model of `K₁₂` is Construction A over the Eisenstein integers at the prime `2`
(Conway–Sloane, *Sphere Packings, Lattices and Groups*, Ch. 7); the transformation of the cubic theta
function under `τ ↦ −1/(3τ)` is due to J. M. and P. B. Borwein (1991). The Coxeter–Todd
abelian sixfold is Grushevsky's (arXiv:2611.02013). Account in `docs/CS-FRAMES.md` §11.19.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.K12Theta

open Complex Module Submodule ZLattice Matrix
open TauTrack.Hub.SiegelCayley (k12Frame)
open scoped Real UpperHalfPlane RealInnerProductSpace Pointwise

/-! ## The Eisenstein lattice `ℤ[ω] ⊂ ℂ` and its theta series -/

/-- `ω = e^{2πi/3} = −1/2 + (√3/2) i`. -/
noncomputable def eisOmega : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem sqrt_three_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

theorem sqrt_three_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)

theorem linearIndependent_one_eisOmega : LinearIndependent ℝ ![(1 : ℂ), eisOmega] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [eisOmega, add_re, add_im, smul_re, smul_im, one_re, one_im, smul_eq_mul,
    zero_re, zero_im] at h1 h2
  have ht : t = 0 := by nlinarith [sqrt_three_pos]
  subst ht
  constructor <;> linarith

/-- The real basis `(1, ω)` of `ℂ`. -/
noncomputable def eisBasis : Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_one_eisOmega
    (by simp [Complex.finrank_real_complex])

theorem eisBasis_zero : eisBasis 0 = 1 := by
  simp [eisBasis]

theorem eisBasis_one : eisBasis 1 = eisOmega := by
  simp [eisBasis]

/-- The Eisenstein integers `ℤ[ω]` as a lattice in `ℂ`. -/
noncomputable abbrev eisLattice : Submodule ℤ ℂ := span ℤ (Set.range eisBasis)

/-- The norm form of `ℤ[ω]` in the coordinates `a + bω`: `|a + bω|² = a² − ab + b²`. -/
def hexNorm (p : Fin 2 → ℤ) : ℤ := p 0 ^ 2 - p 0 * p 1 + p 1 ^ 2

/-- Coordinates `ℤ² ≃ ℤ[ω]`, `p ↦ p₀ + p₁ ω`. -/
noncomputable def eisCoords : (Fin 2 → ℤ) ≃ eisLattice :=
  (eisBasis.restrictScalars ℤ).equivFun.symm.toEquiv

theorem coe_eisCoords (p : Fin 2 → ℤ) : (eisCoords p : ℂ) = (p 0 : ℂ) + (p 1 : ℂ) * eisOmega := by
  simp [eisCoords, Basis.equivFun_symm_apply, Fin.sum_univ_two, eisBasis_zero, eisBasis_one]

theorem norm_sq_eisCoords (p : Fin 2 → ℤ) : ‖(eisCoords p : ℂ)‖ ^ 2 = (hexNorm p : ℝ) := by
  rw [coe_eisCoords, Complex.sq_norm, Complex.normSq_apply]
  simp [eisOmega, hexNorm]
  nlinarith [sqrt_three_sq]

/-- The theta function of `ℤ[ω]` in the variable `exp(πiτ)`: `T(τ) = Σ_{p ∈ ℤ²} e^{πi τ (a² − ab + b²)}`.
In the usual variable `q = e^{2πiτ}` it is the Borweins' cubic theta function `a(q)` at `τ/2`. -/
noncomputable def eisTheta (τ : ℂ) : ℂ := ∑' p : Fin 2 → ℤ, cexp (π * I * (hexNorm p : ℂ) * τ)

theorem thetaSeries_eisLattice (τ : ℍ) : thetaSeries eisLattice τ = eisTheta τ := by
  rw [thetaSeries_apply, eisTheta, ← eisCoords.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [norm_sq_eisCoords]
  push_cast
  ring_nf

/-! ## The dual lattice and the Fricke involution -/

/-- Multiplication by `i`, a linear isometry of `ℂ`. -/
noncomputable def mulI : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (π / 2))

theorem mulI_apply (z : ℂ) : mulI z = I * z := by
  rw [mulI, rotation_apply, Circle.coe_exp]
  push_cast
  rw [exp_pi_div_two_mul_I]

theorem real_inner_complex (x y : ℂ) : ⟪x, y⟫ = x.re * y.re + x.im * y.im := by
  rw [Complex.inner]; simp; ring

theorem mem_eisLattice {z : ℂ} : z ∈ eisLattice ↔ ∃ a b : ℤ, z = a + b * eisOmega := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, by simp [Fin.sum_univ_two, eisBasis_zero, eisBasis_one]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨![a, b], by simp [Fin.sum_univ_two, eisBasis_zero, eisBasis_one]⟩

/-- **The dual of `ℤ[ω]`** under `⟪x, y⟫ = Re(x̄ y)` is `(2/√−3)·ℤ[ω]`: `x` lies in it exactly when
`i (√3/2) x ∈ ℤ[ω]`. -/
theorem mem_dual_eisLattice_iff {x : ℂ} :
    x ∈ dual eisLattice ↔ I * ((√3 / 2 : ℝ) * x) ∈ eisLattice := by
  rw [mem_dual, mem_eisLattice]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 1 (mem_eisLattice.mpr ⟨1, 0, by simp⟩)
    obtain ⟨b, hb⟩ := h eisOmega (mem_eisLattice.mpr ⟨0, 1, by simp⟩)
    rw [real_inner_complex] at ha hb
    simp only [one_re, one_im, mul_one, mul_zero, add_zero, eisOmega] at ha hb
    refine ⟨-b, a, ?_⟩
    apply Complex.ext
    · simp [eisOmega]
      linear_combination -hb - (1 / 2 : ℝ) * ha
    · simp [eisOmega]
      linear_combination (√3 / 2) * ha
  · rintro ⟨a, b, hab⟩ y hy
    obtain ⟨c, d, rfl⟩ := mem_eisLattice.mp hy
    have hre := congrArg re hab
    have him := congrArg im hab
    simp [eisOmega] at hre him
    refine ⟨b * c - a * d, ?_⟩
    rw [real_inner_complex]
    simp [eisOmega]
    have hx : x.re = b := by nlinarith [sqrt_three_pos]
    rw [hx]
    linear_combination (-(d : ℝ)) * hre

theorem dual_eisLattice :
    dual eisLattice = (2 / √3 : ℝ) • ZLattice.comap ℝ eisLattice mulI.toLinearEquiv.toLinearMap := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, mem_dual_eisLattice_iff]
  constructor
  · intro h
    refine ⟨(√3 / 2 : ℝ) • x, ?_, ?_⟩
    · simpa [ZLattice.comap, mulI_apply, Complex.real_smul] using h
    · rw [smul_smul]
      field_simp
      simp
  · rintro ⟨y, hy, rfl⟩
    have : I * ((√3 / 2 : ℝ) * ((2 / √3 : ℝ) • y)) = I * y := by
      rw [Complex.real_smul]
      push_cast
      field_simp
    rw [this]
    simpa [ZLattice.comap, mulI_apply] using hy

theorem thetaSeries_dual_eisLattice (τ : ℍ) :
    thetaSeries (dual eisLattice) τ = eisTheta ((4 / 3 : ℝ) * τ) := by
  rw [dual_eisLattice, thetaSeries_smul _ (by positivity), thetaSeries_comap,
    thetaSeries_eisLattice, UpperHalfPlane.coe_pos_real_smul]
  have h43 : (2 / √3 : ℝ) ^ 2 = 4 / 3 := by rw [div_pow, sqrt_three_sq]; norm_num
  show eisTheta (((2 / √3 : ℝ) ^ 2 : ℝ) * τ) = _
  rw [h43]

/-- **The Fricke involution `τ ↦ −1/(3τ)` on the cubic theta function**, in the form
`T(−1/σ) = c·σ·T(4σ/3)` with `c = covol(ℤ[ω])⁻¹·(−i)`. -/
theorem eisTheta_fricke (σ : ℍ) :
    eisTheta (-(σ : ℂ)⁻¹) =
      (covolume eisLattice : ℂ)⁻¹ * -I * σ * eisTheta ((4 / 3 : ℝ) * σ) := by
  have h := thetaSeries_S_smul eisLattice (k := 1) (by simp [Complex.finrank_real_complex]) σ
  rw [thetaSeries_eisLattice, thetaSeries_dual_eisLattice, UpperHalfPlane.modular_S_smul] at h
  simp only [pow_one] at h
  rw [neg_inv, h]
  ring

theorem eisTheta_add_two_mul_int (τ : ℂ) (n : ℤ) : eisTheta (τ + 2 * n) = eisTheta τ := by
  refine tsum_congr fun p => ?_
  have : π * I * (hexNorm p : ℂ) * (τ + 2 * n) =
      π * I * (hexNorm p : ℂ) * τ + (hexNorm p * n : ℤ) * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem neg_inv_eq_of_mul_eq_neg_one {z w : ℂ} (h : z * w = -1) : -z⁻¹ = w := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  calc -z⁻¹ = z⁻¹ * (z * w) := by rw [h]; ring
    _ = w := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]

/-- The Fricke fixed point direction: `t₁ = 2i/√3`. -/
noncomputable def tOne : ℂ := I * (2 / √3 : ℝ)

/-- The Coxeter–Todd point `τ₀ = 1/2 + i/(2√3)`, the elliptic point of `Γ₀(3)` shifted by `1/2`. -/
noncomputable def tauZero : ℂ := 1 / 2 + I * (1 / (2 * √3) : ℝ)

/-- `A = T(2i/√3)` is real and at least `1`: a theta series on the imaginary axis. -/
theorem one_le_re_eisTheta_tOne : 1 ≤ (eisTheta tOne).re := by
  have := one_le_re_thetaSeries eisLattice (τ := ⟨tOne, by simp [tOne]⟩) (by simp [tOne])
  rwa [thetaSeries_eisLattice] at this

theorem eisTheta_tOne_ne_zero : eisTheta tOne ≠ 0 := fun h => by
  have := one_le_re_eisTheta_tOne
  rw [h, zero_re] at this
  linarith

/-- **The CM value**: `T(τ₀) = (1 + √−3)·T(2i/√3)`. It comes from two applications of the Fricke law,
at its fixed point `σ₁ = i√3/2` (which fixes the constant) and at `σ₂ = −1/τ₀ = (−3 + √−3)/2`, whose
image `4σ₂/3 = −2 + 2i/√3` is `t₁` up to the period `2`. -/
theorem eisTheta_tauZero : eisTheta tauZero = (1 + √3 * I) * eisTheta tOne := by
  have h3 := sqrt_three_pos
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, sqrt_three_sq]; norm_num
  have hs0 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h3.ne'
  let σ₁ : ℍ := ⟨I * (√3 / 2 : ℝ), by simp⟩
  let σ₂ : ℍ := ⟨-3 / 2 + I * (√3 / 2 : ℝ), by simp⟩
  have e1 : -((σ₁ : ℂ))⁻¹ = tOne := by
    refine neg_inv_eq_of_mul_eq_neg_one ?_
    simp only [σ₁, tOne]
    push_cast
    field_simp
    linear_combination I_sq
  have e2 : ((4 / 3 : ℝ) : ℂ) * σ₁ = tOne := by
    simp only [σ₁, tOne]
    push_cast
    field_simp
    linear_combination (4 : ℂ) * hs
  have e3 : -((σ₂ : ℂ))⁻¹ = tauZero := by
    refine neg_inv_eq_of_mul_eq_neg_one ?_
    simp only [σ₂, tauZero]
    push_cast
    field_simp
    linear_combination ((√3 : ℝ) : ℂ) * I_sq + I * hs
  have e4 : ((4 / 3 : ℝ) : ℂ) * σ₂ = tOne + 2 * ((-1 : ℤ) : ℂ) := by
    simp only [σ₂, tOne]
    push_cast
    field_simp
    linear_combination (4 * I : ℂ) * hs
  have hne := eisTheta_tOne_ne_zero
  have h1 := eisTheta_fricke σ₁
  rw [e1, e2] at h1
  have h2 := eisTheta_fricke σ₂
  rw [e3, e4, eisTheta_add_two_mul_int] at h2
  set K := (covolume eisLattice : ℂ)⁻¹ * -I
  have hK : K * σ₁ = 1 := by
    have := mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm)
    exact this
  have hσ : (σ₂ : ℂ) = (1 + √3 * I) * σ₁ := by
    simp only [σ₁, σ₂]
    push_cast
    linear_combination (-3 / 2 : ℂ) * I_sq - (I ^ 2 / 2) * hs
  rw [h2, hσ]
  linear_combination (1 + √3 * I) * eisTheta tOne * hK

/-! ## Coset sums at the Coxeter–Todd point -/

/-- The upper half-plane point `τ₀`. -/
noncomputable def tauZeroH : ℍ := ⟨tauZero, by simp [tauZero]⟩

/-- Reduction `ℤ[ω] → ℤ[ω]/2ℤ[ω] = 𝔽₄` in coordinates. -/
def redTwo (p : Fin 2 → ℤ) : Fin 2 → ZMod 2 := fun j => (p j : ZMod 2)

/-- The Gaussian weight `e(p) = exp(πi τ₀ |p|²)` at the Coxeter–Todd point. -/
noncomputable def ctWeight (p : Fin 2 → ℤ) : ℂ := cexp (π * I * (hexNorm p : ℂ) * tauZero)

theorem summable_norm_eisTerm (τ : ℍ) :
    Summable fun p : Fin 2 → ℤ => ‖cexp (π * I * (hexNorm p : ℂ) * τ)‖ := by
  have h := summable_norm_thetaCoset eisLattice 0 τ
  rw [← eisCoords.summable_iff] at h
  refine h.congr fun p => ?_
  simp only [Function.comp_apply, zero_add, norm_sq_eisCoords]
  push_cast
  ring_nf

theorem summable_norm_ctWeight : Summable fun p => ‖ctWeight p‖ :=
  summable_norm_eisTerm tauZeroH

/-- The sum of `e(p)` over the coset `p ≡ c (mod 2)`. -/
noncomputable def cosetSum (c : Fin 2 → ZMod 2) : ℂ :=
  ∑' p : Fin 2 → ℤ, if redTwo p = c then ctWeight p else 0

theorem summable_norm_ite_ctWeight (c : Fin 2 → ZMod 2) :
    Summable fun p => ‖if redTwo p = c then ctWeight p else 0‖ :=
  summable_norm_ctWeight.of_nonneg_of_le (fun _ => norm_nonneg _)
    fun p => by split_ifs <;> simp

/-- `A = Σ_{p ≡ 0} e(p) = T(4τ₀) = T(2i/√3)`. -/
theorem cosetSum_zero : cosetSum 0 = eisTheta tOne := by
  have hinj : Function.Injective fun q : Fin 2 → ℤ => (2 : ℤ) • q :=
    smul_right_injective _ two_ne_zero
  rw [cosetSum, ← hinj.tsum_eq]
  · have h4 : (4 : ℂ) * tauZero = tOne + 2 * ((1 : ℤ) : ℂ) := by
      simp only [tauZero, tOne]
      push_cast
      field_simp
      ring
    rw [← eisTheta_add_two_mul_int tOne 1, ← h4, eisTheta]
    refine tsum_congr fun q => ?_
    have hr : redTwo ((2 : ℤ) • q) = 0 := by
      funext j; simp [redTwo]
      exact Or.inl rfl
    simp only [hr, ↓reduceIte, ctWeight]
    congr 1
    simp only [hexNorm, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · intro p hp
    rw [Function.mem_support] at hp
    have hp0 : redTwo p = 0 := by by_contra h; exact hp (by simp [h])
    refine ⟨fun j => p j / 2, funext fun j => ?_⟩
    have : (2 : ℤ) ∣ p j := by
      have := congrFun hp0 j
      simp only [redTwo, Pi.zero_apply] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
    simp [Int.mul_ediv_cancel' this]

/-- Multiplication by `ω` in coordinates: `(a + bω)ω = −b + (a − b)ω`. -/
def rotOmega : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun p := ![-p 1, p 0 - p 1]
  invFun p := ![p 1 - p 0, -p 0]
  left_inv p := by funext j; fin_cases j <;> simp
  right_inv p := by funext j; fin_cases j <;> simp

theorem hexNorm_rotOmega (p : Fin 2 → ℤ) : hexNorm (rotOmega p) = hexNorm p := by
  simp [rotOmega, hexNorm]; ring

/-- Multiplication by `ω` on `𝔽₄`. -/
def rotF4 (c : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := ![c 1, c 0 + c 1]

theorem redTwo_rotOmega (p : Fin 2 → ℤ) : redTwo (rotOmega p) = rotF4 (redTwo p) := by
  funext j
  fin_cases j
  · simp [redTwo, rotOmega, rotF4]
  · simp [redTwo, rotOmega, rotF4, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

theorem rotF4_injective : Function.Injective rotF4 := by decide

theorem cosetSum_rotF4 (c : Fin 2 → ZMod 2) : cosetSum (rotF4 c) = cosetSum c := by
  rw [cosetSum, ← rotOmega.tsum_eq, cosetSum]
  refine tsum_congr fun p => ?_
  simp only [redTwo_rotOmega, rotF4_injective.eq_iff, ctWeight, hexNorm_rotOmega]

/-- `B`, the common value of the three non-zero coset sums. -/
noncomputable def cosetB : ℂ := cosetSum ![1, 0]

theorem cosetSum_of_ne_zero {c : Fin 2 → ZMod 2} (hc : c ≠ 0) : cosetSum c = cosetB := by
  have h01 : cosetSum ![0, 1] = cosetB := by
    rw [cosetB, ← cosetSum_rotF4 ![1, 0]]; rfl
  have h11 : cosetSum ![1, 1] = cosetB := by
    rw [← h01, ← cosetSum_rotF4 ![0, 1]]; rfl
  have : c = ![1, 0] ∨ c = ![0, 1] ∨ c = ![1, 1] := by
    revert c; decide
  rcases this with rfl | rfl | rfl
  · rfl
  · exact h01
  · exact h11

theorem sum_cosetSum : ∑ c, cosetSum c = eisTheta tauZero := by
  rw [eisTheta]
  simp only [cosetSum]
  rw [← Summable.tsum_finsetSum fun c _ => (summable_norm_ite_ctWeight c).of_norm]
  refine tsum_congr fun p => ?_
  rw [Finset.sum_ite_eq]
  simp [ctWeight]

theorem sum_cosetSum_eq : ∑ c, cosetSum c = eisTheta tOne + 3 * cosetB := by
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {0, ![1, 0], ![0, 1], ![1, 1]} := by
    decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, cosetSum_zero,
    cosetSum_of_ne_zero (by decide), cosetSum_of_ne_zero (by decide),
    cosetSum_of_ne_zero (by decide)]
  ring

/-- **`3B = √−3·A`**, from `A + 3B = T(τ₀) = (1 + √−3) A`. -/
theorem three_mul_cosetB : 3 * cosetB = √3 * I * eisTheta tOne := by
  have h := sum_cosetSum_eq
  rw [sum_cosetSum, eisTheta_tauZero] at h
  linear_combination -h

/-- **`A² = −3B²`**: the single genus-one identity behind the Coxeter–Todd theta constants. -/
theorem cosetA_sq : eisTheta tOne ^ 2 = -3 * cosetB ^ 2 := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, sqrt_three_sq]; norm_num
  have h := three_mul_cosetB
  linear_combination ((3 * cosetB + √3 * I * eisTheta tOne) / 3) * h
    + (eisTheta tOne ^ 2 * I ^ 2 / 3) * hs + eisTheta tOne ^ 2 * I_sq

/-! ## The hexacode and the Coxeter–Todd lattice in hexacode coordinates

`K₁₂ = {x ∈ ℤ[ω]⁶ : x mod 2 ∈ H₆}` with norm `Σ |x_i|²`, where `H₆ ⊂ 𝔽₄⁶` is the hexacode. A point
of `ℤ[ω]⁶` is `x : Fin 6 → Fin 2 → ℤ` (`x i = a + bω`), and `𝔽₄ = ℤ[ω]/2` is `Fin 2 → ZMod 2`. -/

/-- A systematic generator matrix of the hexacode over `𝔽₂`; row `2i + j` is bit `j` of coordinate
`i`, the first six rows are the identity. -/
def hexGen12 : Matrix (Fin 12) (Fin 6) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1;
    1, 0, 1, 0, 1, 0;
    0, 1, 0, 1, 0, 1;
    1, 1, 0, 1, 1, 0;
    1, 0, 1, 1, 0, 1;
    0, 1, 1, 1, 1, 0;
    1, 1, 1, 0, 0, 1]

/-- The generator matrix with rows indexed by `(i, j) : Fin 6 × Fin 2`. -/
def hexGen : Matrix (Fin 6 × Fin 2) (Fin 6) (ZMod 2) :=
  Matrix.of fun a k => hexGen12 (finProdFinEquiv a) k

/-- The hexacode word with information bits `s`. -/
def genHex (s : Fin 6 → ZMod 2) : Fin 6 → Fin 2 → ZMod 2 := fun i j => (hexGen *ᵥ s) (i, j)

/-- The hexacode `H₆ ⊂ 𝔽₄⁶`: 64 words, weight distribution `1 + 45 y⁴ + 18 y⁶`. -/
def hexacode : Finset (Fin 6 → Fin 2 → ZMod 2) := Finset.univ.image genHex

/-- The information bits of a word: its first three coordinates. -/
def infoBits (c : Fin 6 → Fin 2 → ZMod 2) : Fin 6 → ZMod 2 :=
  ![c 0 0, c 0 1, c 1 0, c 1 1, c 2 0, c 2 1]

theorem infoBits_genHex : ∀ s, infoBits (genHex s) = s := by decide

theorem genHex_injective : Function.Injective genHex :=
  Function.LeftInverse.injective infoBits_genHex

/-- Reduction mod 2 on `ℤ[ω]⁶`. -/
def redHex (x : Fin 6 → Fin 2 → ℤ) : Fin 6 → Fin 2 → ZMod 2 := fun i => redTwo (x i)

/-! ### The signed weight enumerators -/

/-- `±1` according to a bit. -/
def bitSign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- The number of zero coordinates of a word. -/
def zeroCount (c : Fin 6 → Fin 2 → ZMod 2) : ℕ := (Finset.univ.filter fun i => c i = 0).card

/-- The sign `Π_{i ∈ S} (−1)^{b_i}` of a word, `b_i` the `ω`-bit of coordinate `i`. -/
def wordSign (S : Finset (Fin 6)) (c : Fin 6 → Fin 2 → ZMod 2) : ℤ := ∏ i ∈ S, bitSign (c i 1)

/-- The coefficient of `A^k B^{6−k}` in the signed weight enumerator of the hexacode. -/
def enumCoeff (S : Finset (Fin 6)) (k : ℕ) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s => zeroCount (genHex s) = k), wordSign S (genHex s)

/-- The factor of coordinate `i` in the signed theta sum. -/
noncomputable def coordFactor (S : Finset (Fin 6)) (A B : ℂ) (i : Fin 6) (c : Fin 2 → ZMod 2) : ℂ :=
  ((if i ∈ S then bitSign (c 1) else 1 : ℤ) : ℂ) * (if c = 0 then A else B)

theorem prod_coordFactor (S : Finset (Fin 6)) (A B : ℂ) (c : Fin 6 → Fin 2 → ZMod 2) :
    ∏ i, coordFactor S A B i (c i) = (wordSign S c : ℂ) * A ^ zeroCount c * B ^ (6 - zeroCount c) := by
  simp only [coordFactor, Finset.prod_mul_distrib]
  have h1 : ∏ i, ((if i ∈ S then bitSign (c i 1) else 1 : ℤ) : ℂ) = (wordSign S c : ℂ) := by
    rw [wordSign, Int.cast_prod,
      show (∏ i, ((if i ∈ S then bitSign (c i 1) else 1 : ℤ) : ℂ)) =
        ∏ i, (if i ∈ S then ((bitSign (c i 1) : ℤ) : ℂ) else 1) from
        Finset.prod_congr rfl fun i _ => by split_ifs <;> simp,
      Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : ∏ i, (if c i = 0 then A else B) = A ^ zeroCount c * B ^ (6 - zeroCount c) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, zeroCount]
    congr 2
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin 6 => c i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [h1, h2]
  ring

theorem sum_prod_coordFactor (S : Finset (Fin 6)) (A B : ℂ) :
    ∑ c ∈ hexacode, ∏ i, coordFactor S A B i (c i) =
      ∑ k ∈ Finset.range 7, (enumCoeff S k : ℂ) * A ^ k * B ^ (6 - k) := by
  rw [hexacode, Finset.sum_image fun s _ t _ h => genHex_injective h]
  simp only [prod_coordFactor]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 7)
    (g := fun s => zeroCount (genHex s))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [enumCoeff, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  · intro s _
    rw [Finset.mem_range, Nat.lt_succ_iff, zeroCount]
    exact (Finset.card_filter_le _ _).trans (by simp)

theorem enum_zero (A B : ℂ) :
    ∑ c ∈ hexacode, ∏ i, coordFactor ∅ A B i (c i) = A ^ 6 + 45 * A ^ 2 * B ^ 4 + 18 * B ^ 6 := by
  rw [sum_prod_coordFactor]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    show enumCoeff ∅ 0 = 18 from by decide, show enumCoeff ∅ 1 = 0 from by decide,
    show enumCoeff ∅ 2 = 45 from by decide, show enumCoeff ∅ 3 = 0 from by decide,
    show enumCoeff ∅ 4 = 0 from by decide, show enumCoeff ∅ 5 = 0 from by decide,
    show enumCoeff ∅ 6 = 1 from by decide]
  push_cast
  ring

theorem enum_one (A B : ℂ) :
    ∑ c ∈ hexacode, ∏ i, coordFactor {0} A B i (c i) = A ^ 6 + 5 * A ^ 2 * B ^ 4 - 6 * B ^ 6 := by
  rw [sum_prod_coordFactor]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    show enumCoeff {0} 0 = -6 from by decide, show enumCoeff {0} 1 = 0 from by decide,
    show enumCoeff {0} 2 = 5 from by decide, show enumCoeff {0} 3 = 0 from by decide,
    show enumCoeff {0} 4 = 0 from by decide, show enumCoeff {0} 5 = 0 from by decide,
    show enumCoeff {0} 6 = 1 from by decide]
  push_cast
  ring

theorem enum_two (A B : ℂ) :
    ∑ c ∈ hexacode, ∏ i, coordFactor {0, 1} A B i (c i) = A ^ 6 - 3 * A ^ 2 * B ^ 4 + 2 * B ^ 6 := by
  rw [sum_prod_coordFactor]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    show enumCoeff {0, 1} 0 = 2 from by decide, show enumCoeff {0, 1} 1 = 0 from by decide,
    show enumCoeff {0, 1} 2 = -3 from by decide, show enumCoeff {0, 1} 3 = 0 from by decide,
    show enumCoeff {0, 1} 4 = 0 from by decide, show enumCoeff {0, 1} 5 = 0 from by decide,
    show enumCoeff {0, 1} 6 = 1 from by decide]
  push_cast
  ring

/-! ### Factorising a lattice sum over the hexacode -/

/-- **A lattice sum over `K₁₂` whose terms factor over the six coordinates is a sum over the hexacode
of products of coset sums.** The case `C = H₆` of `CodeTheta.tsum_code_factor`, which holds for every
code. -/
theorem tsum_hexacode_factor (f : Fin 6 → (Fin 2 → ℤ) → ℂ) (hf : ∀ i, Summable fun p => ‖f i p‖) :
    ∑' x : Fin 6 → Fin 2 → ℤ, (if redHex x ∈ hexacode then ∏ i, f i (x i) else 0) =
      ∑ c ∈ hexacode, ∏ i, ∑' p, (if redTwo p = c i then f i p else 0) :=
  TauTrack.Hub.CodeTheta.tsum_code_factor redTwo hexacode f hf

/-! ## From the frame basis to hexacode coordinates -/

/-- Columns: the frame basis of `k12Frame` in hexacode coordinates (row `2i + j`, column `k` for
`inl k`, `6 + k` for `inr k`). Found by `qfisom`; `scripts/numerics/frames_eisenstein.py` (g). -/
def hexP12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 1, 0, 0, -1, 0, 1, 0, -1, -1, 2;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    1, 0, -1, 1, 2, 1, 1, 1, -1, 0, 0, 0;
    -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    -1, 0, 1, -1, 0, 0, -1, 0, 1, 0, 0, 0;
    -1, -2, 0, 0, 0, 1, 0, -1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 1, -1, 0, -1, -1, 0, -1, -1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, -1, 0, 0, 1, -1, 1, 0, 0, 0;
    -1, 0, 0, -1, 0, 0, 1, -1, 1, -1, 0, 0]

/-- `2·P⁻¹`. -/
def hexR12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 1, -1;
    0, -1, 1, 0, 0, 0, -1, 1, 0, 0, -1, 1;
    0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 1, -1;
    0, 1, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0;
    0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0;
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 1, -1, 0, -1, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0;
    0, 1, 1, 0, -1, 1, 0, 0, -1, 1, 0, 0;
    0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 1, -1;
    0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0]

/-- `P mod 2 = Gen · T`. -/
def hexT12 : Matrix (Fin 6) (Fin 12) (ZMod 2) :=
  !![0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0;
    1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0]

/-- The upper triangular certificate for the parity of the zero characteristic. -/
def hexD12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 1, -1, 1, 1, 0, 0, 1, -1, 1, 1, 0;
    0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0;
    0, 0, 1, -1, -1, -1, -1, 0, 0, -1, -1, 1;
    0, 0, 0, 1, 1, 1, 1, 1, -1, 0, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 1, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The change of basis `ℤ¹² → ℤ[ω]⁶`. -/
def hexP : Matrix (Fin 6 × Fin 2) (Fin 6 ⊕ Fin 6) ℤ :=
  Matrix.of fun a b => hexP12 (finProdFinEquiv a) (finSumFinEquiv b)

def hexR : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 × Fin 2) ℤ :=
  Matrix.of fun b a => hexR12 (finSumFinEquiv b) (finProdFinEquiv a)

def hexT : Matrix (Fin 6) (Fin 6 ⊕ Fin 6) (ZMod 2) :=
  Matrix.of fun k b => hexT12 k (finSumFinEquiv b)

def hexD : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℤ :=
  Matrix.of fun a b => hexD12 (finSumFinEquiv a) (finSumFinEquiv b)

/-- The norm form `Σ |x_i|²` on `ℤ[ω]⁶`, doubled: blocks `(2 −1; −1 2)`. -/
def hexM : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℤ :=
  Matrix.of fun a b => if a.1 = b.1 then (if a.2 = b.2 then 2 else -1) else 0

/-- `J' = (0 1; 0 0)`: `λ ⬝ J' λ = λ'·λ''`. -/
def charJ : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℤ := fromBlocks 0 1 0 0

/-- `(0 1; 1 0)`: `m ⬝ swap λ = m'·λ'' + m''·λ'`. -/
def charSwap : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℤ := fromBlocks 0 1 1 0

theorem hexP_gram : hexPᵀ * hexM * hexP = (2 : ℤ) • k12Frame := by decide

theorem hexR_mul_hexP : hexR * hexP = (2 : ℤ) • (1 : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℤ) := by
  decide

theorem hexP_mul_hexR : hexP * hexR = (2 : ℤ) • (1 : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℤ) := by
  decide

theorem hexP_mod_two : hexP.map (Int.castRingHom (ZMod 2)) = hexGen * hexT := by decide

theorem hexR_mod_two_mul_hexGen : hexR.map (Int.castRingHom (ZMod 2)) * hexGen = 0 := by decide

theorem k12Frame_parity_cert :
    (k12Frame - (2 : ℤ) • charJ) + (k12Frame - (2 : ℤ) • charJ)ᵀ =
      (4 : ℤ) • hexD + ((4 : ℤ) • hexD)ᵀ := by decide

/-- The point of `ℤ[ω]⁶` with frame coordinates `l`. -/
def hexMap (l : Fin 6 ⊕ Fin 6 → ℤ) : Fin 6 → Fin 2 → ℤ := fun i j => (hexP *ᵥ l) (i, j)

theorem redHex_hexMap (l : Fin 6 ⊕ Fin 6 → ℤ) :
    redHex (hexMap l) = genHex (hexT *ᵥ fun b => (l b : ZMod 2)) := by
  funext i j
  have h := RingHom.map_mulVec (Int.castRingHom (ZMod 2)) hexP l (i, j)
  simp only [redHex, redTwo, hexMap, genHex, mulVec_mulVec, ← hexP_mod_two]
  simpa [Function.comp_def] using h

theorem redHex_hexMap_mem (l : Fin 6 ⊕ Fin 6 → ℤ) : redHex (hexMap l) ∈ hexacode := by
  rw [redHex_hexMap]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem hexMap_injective : Function.Injective hexMap := by
  intro l l' h
  have h' : hexP *ᵥ l = hexP *ᵥ l' := funext fun a => congrFun (congrFun h a.1) a.2
  have h2 := congrArg (hexR *ᵥ ·) h'
  simp only [mulVec_mulVec, hexR_mul_hexP, smul_mulVec, one_mulVec] at h2
  funext b
  have := congrFun h2 b
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

theorem exists_hexMap_eq {x : Fin 6 → Fin 2 → ℤ} (hx : redHex x ∈ hexacode) :
    ∃ l, hexMap l = x := by
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hx
  let xv : Fin 6 × Fin 2 → ℤ := fun a => x a.1 a.2
  have hxv : (Int.castRingHom (ZMod 2)) ∘ xv = hexGen *ᵥ s := by
    funext a
    have := congrFun (congrFun hs a.1) a.2
    simpa [genHex, redHex, redTwo, xv] using this.symm
  have hdiv : ∀ b, (2 : ℤ) ∣ (hexR *ᵥ xv) b := by
    intro b
    have h := RingHom.map_mulVec (Int.castRingHom (ZMod 2)) hexR xv b
    rw [hxv, mulVec_mulVec, hexR_mod_two_mul_hexGen, zero_mulVec] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using h)
  refine ⟨fun b => (hexR *ᵥ xv) b / 2, ?_⟩
  have hl : (2 : ℤ) • (fun b => (hexR *ᵥ xv) b / 2) = hexR *ᵥ xv :=
    funext fun b => by simp [Int.mul_ediv_cancel' (hdiv b)]
  have hP : (2 : ℤ) • (hexP *ᵥ fun b => (hexR *ᵥ xv) b / 2) = (2 : ℤ) • xv := by
    rw [← mulVec_smul, hl, mulVec_mulVec, hexP_mul_hexR, smul_mulVec, one_mulVec]
  funext i j
  have := congrFun hP (i, j)
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hexMap, xv] using mul_left_cancel₀ two_ne_zero this

/-! ### The norm and the characteristic signs in hexacode coordinates -/

theorem two_mul_sum_hexNorm (x : Fin 6 × Fin 2 → ℤ) :
    2 * ∑ i, hexNorm (fun j => x (i, j)) = x ⬝ᵥ (hexM *ᵥ x) := by
  simp [hexNorm, hexM, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

/-- **The norm `Σ |x_i|²` of the hexacode point is the frame norm `λᵀ G λ`.** -/
theorem sum_hexNorm_hexMap (l : Fin 6 ⊕ Fin 6 → ℤ) :
    ∑ i, hexNorm (hexMap l i) = l ⬝ᵥ (k12Frame *ᵥ l) := by
  have h := two_mul_sum_hexNorm (hexP *ᵥ l)
  have h2 : (hexP *ᵥ l) ⬝ᵥ (hexM *ᵥ (hexP *ᵥ l)) = 2 * (l ⬝ᵥ (k12Frame *ᵥ l)) := by
    rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
      ← dotProduct_mulVec, ← Matrix.mul_assoc, hexP_gram, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have : ∑ i, hexNorm (hexMap l i) = ∑ i, hexNorm (fun j => (hexP *ᵥ l) (i, j)) := rfl
  omega

theorem dotProduct_transpose_mulVec_self {n : Type*} [Fintype n] (A : Matrix n n ℤ) (l : n → ℤ) :
    l ⬝ᵥ (Aᵀ *ᵥ l) = l ⬝ᵥ (A *ᵥ l) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem dotProduct_mulVec_eq_of_add_transpose {n : Type*} [Fintype n] {A B : Matrix n n ℤ}
    (h : A + Aᵀ = B + Bᵀ) (l : n → ℤ) : l ⬝ᵥ (A *ᵥ l) = l ⬝ᵥ (B *ᵥ l) := by
  have := congrArg (fun M => l ⬝ᵥ (M *ᵥ l)) h
  simp only [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec_self] at this
  omega

/-- The indicator of the `ω`-bits of the coordinates in `S`. -/
def hexU (S : Finset (Fin 6)) : Fin 6 × Fin 2 → ℤ := fun a => if a.1 ∈ S ∧ a.2 = 1 then 1 else 0

theorem sum_hexMap_one (S : Finset (Fin 6)) (l : Fin 6 ⊕ Fin 6 → ℤ) :
    ∑ i ∈ S, hexMap l i 1 = (hexPᵀ *ᵥ hexU S) ⬝ᵥ l := by
  rw [mulVec_transpose, ← dotProduct_mulVec]
  simp [dotProduct, hexU, hexMap, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_ite_mem]

/-- The exponent `λ'·λ'' + m'·λ'' + m''·λ'` of the theta characteristic `m` at `λ = (λ', λ'')`. -/
def charExp (m l : Fin 6 ⊕ Fin 6 → ℤ) : ℤ := l ⬝ᵥ (charJ *ᵥ l) + m ⬝ᵥ (charSwap *ᵥ l)

/-- **The parity identity**: `Σ |x_i|² = 2·charExp(m, λ) − 2 Σ_{i ∈ S} b_i + 4·W`, from the
certificate `Pᵀu_S − (swap) m = 2v`. -/
theorem sum_hexNorm_eq_charExp (m v : Fin 6 ⊕ Fin 6 → ℤ) (S : Finset (Fin 6))
    (hv : hexPᵀ *ᵥ hexU S - charSwapᵀ *ᵥ m = (2 : ℤ) • v) (l : Fin 6 ⊕ Fin 6 → ℤ) :
    ∑ i, hexNorm (hexMap l i) =
      2 * charExp m l - 2 * ∑ i ∈ S, hexMap l i 1 + 4 * (l ⬝ᵥ (hexD *ᵥ l) + v ⬝ᵥ l) := by
  rw [sum_hexNorm_hexMap, sum_hexMap_one, charExp]
  have hq := dotProduct_mulVec_eq_of_add_transpose k12Frame_parity_cert l
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
  have hm : m ⬝ᵥ (charSwap *ᵥ l) = (charSwapᵀ *ᵥ m) ⬝ᵥ l := by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hlin := congrArg (· ⬝ᵥ l) hv
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hlin
  rw [hm]
  linarith

/-! ### The signed theta sums of the frame -/

theorem cexp_pi_I_mul_int (n : ℤ) : cexp (π * I * n) = ((n.negOnePow : ℤ) : ℂ) := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Int.negOnePow_two_mul]
    have : π * I * ((2 * k : ℤ) : ℂ) = k * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp
  · rw [Int.negOnePow_two_mul_add_one]
    have : π * I * ((2 * k + 1 : ℤ) : ℂ) = k * (2 * π * I) + π * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    simp

theorem negOnePow_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, f i).negOnePow = ∏ i ∈ S, (f i).negOnePow := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Int.negOnePow_add, ih]

theorem negOnePow_eq_bitSign (n : ℤ) : (n.negOnePow : ℤ) = bitSign (n : ZMod 2) := by
  rcases Int.even_or_odd n with h | h
  · rw [Int.negOnePow_even n h, bitSign]
    simp [ZMod.intCast_eq_zero_iff_even.mpr h]
  · have h' : ¬ (n : ZMod 2) = 0 := by
      rw [ZMod.intCast_eq_zero_iff_even]
      exact Int.not_even_iff_odd.mpr h
    rw [Int.negOnePow_odd n h, bitSign]
    simp [h']

/-- The term of coordinate `i`: `(−1)^{b}·e(p)` if `i ∈ S`, `e(p)` otherwise (`p = a + bω`). -/
noncomputable def coordTerm (S : Finset (Fin 6)) (i : Fin 6) (p : Fin 2 → ℤ) : ℂ :=
  (((if i ∈ S then (p 1).negOnePow else 1 : ℤˣ) : ℤ) : ℂ) * ctWeight p

theorem summable_norm_coordTerm (S : Finset (Fin 6)) (i : Fin 6) :
    Summable fun p => ‖coordTerm S i p‖ := by
  refine summable_norm_ctWeight.congr fun p => ?_
  rw [coordTerm, norm_mul]
  have : ‖(((if i ∈ S then (p 1).negOnePow else 1 : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (if i ∈ S then (p 1).negOnePow else 1 : ℤˣ) with h | h <;>
      simp [h]
  rw [this, one_mul]

theorem prod_coordTerm (S : Finset (Fin 6)) (x : Fin 6 → Fin 2 → ℤ) :
    ∏ i, coordTerm S i (x i) =
      (((∑ i ∈ S, x i 1).negOnePow : ℤ) : ℂ) *
        cexp (π * I * ((∑ i, hexNorm (x i) : ℤ) : ℂ) * tauZero) := by
  simp only [coordTerm, Finset.prod_mul_distrib, ctWeight]
  congr 1
  · rw [← Int.cast_prod, ← Units.coe_prod, Finset.prod_ite_mem, Finset.univ_inter,
      negOnePow_finsetSum]
  · rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]

/-- The term `(−1)^{λ'·λ'' + m'·λ'' + m''·λ'} e^{−π λᵀGλ/(2√3)}` of the signed theta sum. -/
noncomputable def frameTerm (m l : Fin 6 ⊕ Fin 6 → ℤ) : ℂ :=
  (((charExp m l).negOnePow : ℤ) : ℂ) *
    cexp (-(π / (2 * √3) : ℝ) * ((l ⬝ᵥ (k12Frame *ᵥ l) : ℤ) : ℂ))

/-- **The signed theta sum of the Coxeter–Todd frame at the characteristic `m`**:
`Σ_{λ ∈ ℤ¹²} (−1)^{λ'·λ'' + m'·λ'' + m''·λ'} e^{−(π/2) λᵀ S λ}` with `S = G/√3`. By Poisson summation it
is `(2⁶ det Y)^{1/2} |θ[m](Z)|²` at the period point `Z` of the frame
(`TauTrack.Hub.K12ThetaConst.k12_thetaNull_mul_conj`). -/
noncomputable def frameCharSum (m : Fin 6 ⊕ Fin 6 → ℤ) : ℂ := ∑' l, frameTerm m l

theorem frameTerm_eq_prod (m v : Fin 6 ⊕ Fin 6 → ℤ) (S : Finset (Fin 6))
    (hv : hexPᵀ *ᵥ hexU S - charSwapᵀ *ᵥ m = (2 : ℤ) • v) (l : Fin 6 ⊕ Fin 6 → ℤ) :
    frameTerm m l = ∏ i, coordTerm S i (hexMap l i) := by
  rw [prod_coordTerm]
  have hQ := sum_hexNorm_eq_charExp m v S hv l
  have hG := sum_hexNorm_hexMap l
  set Q := ∑ i, hexNorm (hexMap l i)
  set s := ∑ i ∈ S, hexMap l i 1
  set W := l ⬝ᵥ (hexD *ᵥ l) + v ⬝ᵥ l
  have hs3 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr sqrt_three_pos.ne'
  have hexp : π * I * (Q : ℂ) * tauZero =
      π * I * ((charExp m l - s + 2 * W : ℤ) : ℂ) + (-(π / (2 * √3) : ℝ)) * (Q : ℂ) := by
    rw [hQ]
    simp only [tauZero]
    push_cast
    field_simp
    linear_combination (2 * (charExp m l : ℂ) - 2 * s + 4 * W) * I_sq
  rw [frameTerm, ← hG, hexp, Complex.exp_add, cexp_pi_I_mul_int, ← mul_assoc]
  congr 1
  rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
    show s + (charExp m l - s + 2 * W) = charExp m l + 2 * W by ring, Int.negOnePow_add,
    Int.negOnePow_two_mul, mul_one]

theorem cosetSum_eq_ite (c : Fin 2 → ZMod 2) :
    cosetSum c = if c = 0 then eisTheta tOne else cosetB := by
  split_ifs with h
  · rw [h, cosetSum_zero]
  · exact cosetSum_of_ne_zero h

theorem tsum_coordTerm_coset (S : Finset (Fin 6)) (i : Fin 6) (c : Fin 2 → ZMod 2) :
    ∑' p, (if redTwo p = c then coordTerm S i p else 0) =
      coordFactor S (eisTheta tOne) cosetB i c := by
  have h : ∀ p, (if redTwo p = c then coordTerm S i p else 0) =
      ((if i ∈ S then bitSign (c 1) else 1 : ℤ) : ℂ) *
        (if redTwo p = c then ctWeight p else 0) := by
    intro p
    split_ifs with h1 h2 h2
    · subst h1
      simp [coordTerm, h2, negOnePow_eq_bitSign, redTwo]
    · subst h1
      simp [coordTerm, h2]
    · simp
    · simp
  rw [tsum_congr h, tsum_mul_left, ← cosetSum, cosetSum_eq_ite, coordFactor]

/-- **The signed theta sum is a signed weight enumerator of the hexacode in `A` and `B`.** -/
theorem frameCharSum_eq_enum (m v : Fin 6 ⊕ Fin 6 → ℤ) (S : Finset (Fin 6))
    (hv : hexPᵀ *ᵥ hexU S - charSwapᵀ *ᵥ m = (2 : ℤ) • v) :
    frameCharSum m = ∑ c ∈ hexacode, ∏ i, coordFactor S (eisTheta tOne) cosetB i (c i) := by
  let F : (Fin 6 → Fin 2 → ℤ) → ℂ := fun x =>
    if redHex x ∈ hexacode then ∏ i, coordTerm S i (x i) else 0
  have hF : ∀ l, frameTerm m l = F (hexMap l) := fun l => by
    simp only [F, redHex_hexMap_mem l, ↓reduceIte]
    exact frameTerm_eq_prod m v S hv l
  rw [frameCharSum, tsum_congr hF, hexMap_injective.tsum_eq]
  · rw [tsum_hexacode_factor _ fun i => summable_norm_coordTerm S i]
    exact Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun i _ =>
      tsum_coordTerm_coset S i (c i)
  · intro x hx
    rw [Function.mem_support] at hx
    have : redHex x ∈ hexacode := by
      by_contra h
      exact hx (by simp [F, h])
    exact exists_hexMap_eq this

/-! ## The theta constants at the Coxeter–Todd point -/

/-- A frame vector from its twelve coordinates (`inl k ↦ k`, `inr k ↦ 6 + k`). -/
def frameVec (v : Fin 12 → ℤ) : Fin 6 ⊕ Fin 6 → ℤ := fun b => v (finSumFinEquiv b)

/-- An even characteristic in the orbit of size `378`: `m = e''₆`, itself a vector of norm `4`. -/
def k12Char4 : Fin 6 ⊕ Fin 6 → ℤ := frameVec ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- An even characteristic in the orbit of size `1701`. -/
def k12Char8 : Fin 6 ⊕ Fin 6 → ℤ := frameVec ![1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0]

/-- A vector of norm `8` congruent to `k12Char8` mod 2. -/
def k12Rep8 : Fin 6 ⊕ Fin 6 → ℤ := frameVec ![1, 1, -1, 0, 0, 0, -1, 0, 1, -1, -2, 0]

theorem k12Char4_norm : k12Char4 ⬝ᵥ (k12Frame *ᵥ k12Char4) = 4 := by decide

theorem k12Rep8_norm : k12Rep8 ⬝ᵥ (k12Frame *ᵥ k12Rep8) = 8 := by decide

theorem k12Rep8_mod_two : ∀ b, (k12Rep8 b : ZMod 2) = k12Char8 b := by decide

/-- Both characteristics are even: `m'·m''` is `0` and `2`. -/
theorem k12Char_even :
    k12Char4 ⬝ᵥ (charJ *ᵥ k12Char4) = 0 ∧ k12Char8 ⬝ᵥ (charJ *ᵥ k12Char8) = 2 := by decide

theorem k12Cert0 : hexPᵀ *ᵥ hexU ∅ - charSwapᵀ *ᵥ 0 = (2 : ℤ) • (0 : Fin 6 ⊕ Fin 6 → ℤ) := by
  decide

theorem k12Cert4 : hexPᵀ *ᵥ hexU {0} - charSwapᵀ *ᵥ k12Char4 =
    (2 : ℤ) • frameVec ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] := by decide

theorem k12Cert8 : hexPᵀ *ᵥ hexU {0, 1} - charSwapᵀ *ᵥ k12Char8 =
    (2 : ℤ) • frameVec ![0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0] := by decide

theorem frameCharSum_zero_enum :
    frameCharSum 0 = eisTheta tOne ^ 6 + 45 * eisTheta tOne ^ 2 * cosetB ^ 4 + 18 * cosetB ^ 6 := by
  rw [frameCharSum_eq_enum 0 0 ∅ k12Cert0, enum_zero]

theorem frameCharSum_four_enum :
    frameCharSum k12Char4 = eisTheta tOne ^ 6 + 5 * eisTheta tOne ^ 2 * cosetB ^ 4 - 6 * cosetB ^ 6 := by
  rw [frameCharSum_eq_enum _ _ {0} k12Cert4, enum_one]

theorem frameCharSum_eight_enum :
    frameCharSum k12Char8 = eisTheta tOne ^ 6 - 3 * eisTheta tOne ^ 2 * cosetB ^ 4 + 2 * cosetB ^ 6 := by
  rw [frameCharSum_eq_enum _ _ {0, 1} k12Cert8, enum_two]

theorem frameCharSum_zero_eq : frameCharSum 0 = 16 / 3 * eisTheta tOne ^ 6 := by
  rw [frameCharSum_zero_enum]
  linear_combination (-(13 / 3) * eisTheta tOne ^ 4 + 13 * eisTheta tOne ^ 2 * cosetB ^ 2
    + 6 * cosetB ^ 4) * cosetA_sq

theorem frameCharSum_zero_ne_zero : frameCharSum 0 ≠ 0 := by
  rw [frameCharSum_zero_eq]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ eisTheta_tOne_ne_zero)

/-- **The theta constants of the Coxeter–Todd sixfold, `1 : 1/3 : 1/9`.** The signed theta sums of the
frame `k12Frame` at its three kinds of even characteristic (the zero characteristic, `k12Char4`,
`k12Char8`) are in ratio `1 : 1/3 : 1/9`, and the first is `(16/3) A⁶` with `A = a(i/√3) ≥ 1`. -/
theorem k12_theta_ratios :
    3 * frameCharSum k12Char4 = frameCharSum 0 ∧ 9 * frameCharSum k12Char8 = frameCharSum 0 ∧
      frameCharSum 0 = 16 / 3 * eisTheta tOne ^ 6 ∧ frameCharSum 0 ≠ 0 := by
  refine ⟨?_, ?_, frameCharSum_zero_eq, frameCharSum_zero_ne_zero⟩
  · rw [frameCharSum_four_enum, frameCharSum_zero_enum]
    linear_combination (2 * eisTheta tOne ^ 4 - 6 * eisTheta tOne ^ 2 * cosetB ^ 2
      - 12 * cosetB ^ 4) * cosetA_sq
  · rw [frameCharSum_eight_enum, frameCharSum_zero_enum]
    linear_combination (8 * eisTheta tOne ^ 2 * (eisTheta tOne ^ 2 - 3 * cosetB ^ 2)) * cosetA_sq

theorem k12_theta_ratio_four : frameCharSum k12Char4 / frameCharSum 0 = 1 / 3 := by
  rw [div_eq_iff frameCharSum_zero_ne_zero, ← k12_theta_ratios.1]
  ring

theorem k12_theta_ratio_eight : frameCharSum k12Char8 / frameCharSum 0 = 1 / 9 := by
  rw [div_eq_iff frameCharSum_zero_ne_zero, ← k12_theta_ratios.2.1]
  ring

end TauTrack.Hub.K12Theta
