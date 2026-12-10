module

public import TauTrack.Siegel.ThetaInversion
public import TauCeti.Analysis.Fourier.Poisson.Lattice
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Integral
public import TauCeti.Algebra.Module.ZLattice.Dual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Matrix.Order

/-!
# Theta constants with characteristics: the Poisson identity for `|θ[a, b](Z)|²`

For `Z = X + iY` in the Siegel upper half space of genus `g` and integer characteristics
`a, b ∈ ℤ^g` (read mod 2), the theta constant
`θ[a, b](Z) = Σ_n exp(πi (n + a/2)ᵀ Z (n + a/2) + πi (n + a/2) · b)` satisfies

  `|θ[a, b](Z)|² = (2^g det Y)^{-1/2} Σ_{λ = (λ', λ'') ∈ ℤ^{2g}}`
      `(−1)^{λ'·λ'' + a·λ'' + b·λ'} exp(−(π/2) λᵀ S_Z λ)`,

where `S_Z = (Y + X Y⁻¹ X, −X Y⁻¹; −Y⁻¹ X, Y⁻¹)` is the positive symmetric symplectic matrix
attached to `Z` (Siegel's majorant of the symplectic form). So `|θ[a, b]|²` is a signed theta
series of the lattice `ℤ^{2g}` with Gram matrix `S_Z`, and the characteristic enters only
through a character of `ℤ^{2g} / 2ℤ^{2g}`.

## Route

Write `Y = Rᵀ R` and `S = R⁻¹`. Expand the product as a double sum over `(n, n')`, put
`n = w + k`, `n' = k`, and sum over `k` first. The `k`-sum is a Gaussian with a linear phase
over the lattice `2R ℤ^g`; Poisson summation (Tau Ceti's
`SchwartzMap.tsum_eq_tsum_dual_fourier`, dual lattice `Sᵀ ℤ^g / 2`, covolume `2^g |det R|`)
turns it into a sum over `d ∈ ℤ^g`, and the pair `(w, d)` is `λ`.

## Main results

* `tsum_cexp_gauss_phase`: Poisson for `exp(−b ‖v + M k‖² + 2πi ⟨y, v + M k⟩)` over `k ∈ ℤ^g`.
* `thetaNullChar_mul_conj_of_eq`: the identity for an explicit factorisation `Y = Rᵀ R`.
* `thetaNullChar_mul_conj`: the identity for every positive definite `Y` (with `R = √Y`).

## Classical background

This is Poisson summation in half of the variables: the computation behind the theta
inversion formula and behind reading `|θ|²` as a theta series of the doubled lattice
(compare Mumford, *Tata Lectures on Theta I*, Ch. II). For frames (CS-FRAMES §11.16–§11.19):
when `G J G = c² J`, the period matrix of the frame has `S_Z = G / c`, so `|θ[m]|²` is the
signed frame sum used for Varley's fourfold and in `TauTrack.Hub.K12Theta`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.ThetaPoisson

open Complex Matrix Module Submodule TauTrack.Siegel
open scoped Real RealInnerProductSpace FourierTransform ComplexConjugate SchwartzMap

/-! ## The integer lattice in `ℝ^κ` and its linear images -/

section Lattice

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A real vector as a point of the Euclidean space `ℝ^κ`. -/
abbrev vecV (x : κ → ℝ) : PiLp 2 (fun _ : κ => ℝ) := WithLp.toLp 2 x

/-- An integer vector as a point of `ℝ^κ`. -/
abbrev intVec (k : κ → ℤ) : PiLp 2 (fun _ : κ => ℝ) := vecV fun i => (k i : ℝ)

/-- The lattice `ℤ^κ ⊂ ℝ^κ`. -/
abbrev stdLat : Submodule ℤ (PiLp 2 fun _ : κ => ℝ) := piLattice (span ℤ {(1 : ℝ)})

theorem isUnimodular_stdLat : ZLattice.IsUnimodular (stdLat (κ := κ)) :=
  isUnimodular_piLattice ZLattice.isUnimodular_span_one

instance : DiscreteTopology (stdLat (κ := κ)) := isUnimodular_stdLat.isIntegral.discreteTopology

instance : IsZLattice ℝ (stdLat (κ := κ)) := ⟨isUnimodular_stdLat.span_eq_top⟩

theorem mem_span_one_iff (x : ℝ) : x ∈ span ℤ {(1 : ℝ)} ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [mem_span_singleton]
  simp

/-- Integer vectors are the points of `ℤ^κ`. -/
noncomputable def intEquiv : (κ → ℤ) ≃ stdLat (κ := κ) where
  toFun k := ⟨intVec k, fun i => (mem_span_one_iff _).mpr ⟨k i, rfl⟩⟩
  invFun x i := ((mem_span_one_iff _).mp (x.2 i)).choose
  left_inv k := by
    funext i
    have h := ((mem_span_one_iff _).mp
      ((⟨intVec k, fun i => (mem_span_one_iff _).mpr ⟨k i, rfl⟩⟩ : stdLat (κ := κ)).2 i)).choose_spec
    exact Int.cast_injective h
  right_inv x := by
    ext i
    exact ((mem_span_one_iff _).mp (x.2 i)).choose_spec

theorem coe_intEquiv (k : κ → ℤ) : (intEquiv k : PiLp 2 fun _ : κ => ℝ) = intVec k := rfl

/-- The points `R k`, `k ∈ ℤ^κ`, of the lattice `R ℤ^κ`. -/
noncomputable def latEquiv {R S : Matrix κ κ ℝ} (hRS : R * S = 1) (hSR : S * R = 1) :
    (κ → ℤ) ≃ ZLattice.comap ℝ (stdLat (κ := κ)) (mixEquiv (E := ℝ) hSR hRS).toLinearMap :=
  intEquiv.trans
    (ZLattice.comap_equiv ℝ (stdLat (κ := κ)) (mixEquiv (E := ℝ) hSR hRS).toLinearEquiv).toEquiv

theorem coe_latEquiv {R S : Matrix κ κ ℝ} (hRS : R * S = 1) (hSR : S * R = 1) (k : κ → ℤ) :
    (latEquiv hRS hSR k : PiLp 2 fun _ : κ => ℝ) = mix R (intVec k) := rfl

theorem mix_vecV (R : Matrix κ κ ℝ) (x : κ → ℝ) : mix (E := ℝ) R (vecV x) = vecV (R *ᵥ x) := by
  ext i
  simp [mix_apply, mulVec, dotProduct]

theorem norm_vecV_sq (x : κ → ℝ) : ‖vecV x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

theorem inner_vecV (x y : κ → ℝ) : ⟪vecV x, vecV y⟫ = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Gaussians are absolutely summable over a lattice `R ℤ^κ`. -/
theorem summable_exp_neg_mul_norm_sq {R S : Matrix κ κ ℝ} (hRS : R * S = 1) (hSR : S * R = 1)
    (c : PiLp 2 fun _ : κ => ℝ) {b : ℝ} (hb : 0 < b) :
    Summable fun k : κ → ℤ => Real.exp (-b * ‖c + mix R (intVec k)‖ ^ 2) := by
  have hb' : 0 < ((b : ℂ)).re := by simpa using hb
  have h := ZLattice.summable_norm_poisson_left
    (ZLattice.comap ℝ (stdLat (κ := κ)) (mixEquiv (E := ℝ) hSR hRS).toLinearMap)
    (SchwartzMap.gaussian hb') c
  rw [← (latEquiv hRS hSR).summable_iff] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, coe_latEquiv, SchwartzMap.gaussian_apply, Complex.norm_exp]
  congr 1
  norm_cast

/-- **Poisson summation for a Gaussian with a phase over the lattice `M ℤ^κ`.** -/
theorem tsum_cexp_gauss_phase {M N : Matrix κ κ ℝ} (hMN : M * N = 1) (hNM : N * M = 1)
    (v y : PiLp 2 fun _ : κ => ℝ) {b : ℝ} (hb : 0 < b) :
    ∑' k : κ → ℤ, cexp (-(b : ℂ) * ‖v + mix M (intVec k)‖ ^ 2 +
        2 * π * I * ⟪y, v + mix M (intVec k)⟫) =
      ((|M.det| : ℝ) : ℂ)⁻¹ * ((π / (b : ℂ)) ^ ((Fintype.card κ : ℂ) / 2)) *
        ∑' d : κ → ℤ, cexp (-π ^ 2 * ‖y - mix Nᵀ (intVec d)‖ ^ 2 / (b : ℂ)) *
          cexp (2 * π * I * ⟪v, mix Nᵀ (intVec d)⟫) := by
  set Λ := ZLattice.comap ℝ (stdLat (κ := κ)) (mixEquiv (E := ℝ) hNM hMN).toLinearMap with hΛ
  have hb' : 0 < ((b : ℂ)).re := by simpa using hb
  let g : (PiLp 2 fun _ : κ => ℝ) → ℂ := fun x => cexp (((2 * π * ⟪y, x⟫ : ℝ) : ℂ) * I)
  have hg : g.HasTemperateGrowth := by
    have h1 : (fun x : PiLp 2 (fun _ : κ => ℝ) => 2 * π * ⟪y, x⟫).HasTemperateGrowth := by
      fun_prop
    exact Complex.hasTemperateGrowth_exp_mul_I.comp h1
  let φ : 𝓢(PiLp 2 (fun _ : κ => ℝ), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ g (SchwartzMap.gaussian hb')
  have hφ : (φ : (PiLp 2 fun _ : κ => ℝ) → ℂ) =
      fun x => cexp (-(b : ℂ) * ‖x‖ ^ 2 + 2 * π * I * ⟪y, x⟫) := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.gaussian_apply, smul_eq_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key := SchwartzMap.tsum_eq_tsum_dual_fourier φ Λ v
  have hMNt : Mᵀ * Nᵀ = 1 := by rw [← Matrix.transpose_mul, hNM, Matrix.transpose_one]
  have hNMt : Nᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMN, Matrix.transpose_one]
  have hdual : ZLattice.dual Λ =
      ZLattice.comap ℝ (stdLat (κ := κ)) (mixEquiv (E := ℝ) hMNt hNMt).toLinearMap := by
    rw [hΛ, ZLattice.dual_comap_continuousLinearEquiv, dual_piLattice,
      ZLattice.isUnimodular_span_one.dual_eq]
    ext z
    have hadj : ContinuousLinearMap.adjoint
        (((mixEquiv (E := ℝ) hNM hMN).symm : (PiLp 2 fun _ : κ => ℝ) ≃L[ℝ] _) :
          (PiLp 2 fun _ : κ => ℝ) →L[ℝ] _) z = mix Mᵀ z := by
      refine ext_inner_left ℝ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_mix]
      rfl
    simp only [ZLattice.comap, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      ContinuousLinearMap.coe_coe, hadj]
    rfl
  have hcov : ZLattice.covolume Λ = |M.det| := by
    have h := ZLattice.covolume_comap_continuousLinearEquiv (stdLat (κ := κ))
      (mixEquiv (E := ℝ) hNM hMN) MeasureTheory.volume
    rw [← hΛ] at h
    rw [h, isUnimodular_stdLat.covolume_eq_one, mul_one]
    have : (mixEquiv (E := ℝ) hNM hMN).toLinearMap = mix N := rfl
    rw [this, det_mix, Module.finrank_self, pow_one]
    have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [← abs_inv, inv_eq_of_mul_eq_one_left hdet]
  rw [hφ, hcov, hdual, ← (latEquiv hMN hNM).tsum_eq, ← (latEquiv hNMt hMNt).tsum_eq] at key
  simp only [coe_latEquiv] at key
  simp_rw [fourier_gaussian_innerProductSpace' hb', finrank_euclideanSpace] at key
  rw [key, mul_assoc, ← tsum_mul_left]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
  congr 1
  exact tsum_mul_left

end Lattice

/-! ## Theta constants with characteristics -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The period matrix `Z = X + iY`. -/
noncomputable def periodOf (X Y : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  X.map (↑) + I • Y.map (↑)

/-- The term of `θ[a, b](Z)` at `n`: `exp (πi (n + a/2)ᵀ Z (n + a/2) + πi (n + a/2)·b)`. -/
noncomputable def thetaNullTerm (Z : Matrix ι ι ℂ) (a b n : ι → ℤ) : ℂ :=
  cexp (π * I * ((fun i => (n i : ℂ) + (a i : ℂ) / 2) ⬝ᵥ
      (Z *ᵥ fun i => (n i : ℂ) + (a i : ℂ) / 2)) +
    π * I * ((fun i => (n i : ℂ) + (a i : ℂ) / 2) ⬝ᵥ fun i => (b i : ℂ)))

/-- **The theta constant with characteristic `[a, b]`** (half-integral, `a b : ι → ℤ`):
`θ[a, b](Z) = Σ_{n ∈ ℤ^g} exp (πi (n + a/2)ᵀ Z (n + a/2) + 2πi (n + a/2)·(b/2))`. -/
noncomputable def thetaNullChar (Z : Matrix ι ι ℂ) (a b : ι → ℤ) : ℂ :=
  ∑' n : ι → ℤ, thetaNullTerm Z a b n

/-- The sign `λ'·λ'' + a·λ'' + b·λ'` of the Poisson identity, for `λ = (λ', λ'')`. -/
def poissonSign (a b : ι → ℤ) (p : ι ⊕ ι → ℤ) : ℤ :=
  (fun i => p (.inl i)) ⬝ᵥ (fun i => p (.inr i)) + a ⬝ᵥ (fun i => p (.inr i)) +
    b ⬝ᵥ (fun i => p (.inl i))

/-- The quadratic form `λ'ᵀ Y λ' + (λ'' − X λ')ᵀ Y⁻¹ (λ'' − X λ')`, i.e. `λᵀ S λ` for the
symplectic matrix `S = (Y + X Y⁻¹ X, −X Y⁻¹; −Y⁻¹ X, Y⁻¹)` of `Z = X + iY`. -/
noncomputable def poissonForm (X Y W : Matrix ι ι ℝ) (p : ι ⊕ ι → ℤ) : ℝ :=
  (fun i => (p (.inl i) : ℝ)) ⬝ᵥ (Y *ᵥ fun i => (p (.inl i) : ℝ)) +
    ((fun i => (p (.inr i) : ℝ)) - X *ᵥ fun i => (p (.inl i) : ℝ)) ⬝ᵥ
      (W *ᵥ ((fun i => (p (.inr i) : ℝ)) - X *ᵥ fun i => (p (.inl i) : ℝ)))

/-- `n + a/2` as a real vector. -/
noncomputable def halfVec (a n : ι → ℤ) : ι → ℝ := fun i => (n i : ℝ) + (a i : ℝ) / 2

theorem dotProduct_map_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (fun i => (x i : ℂ)) ⬝ᵥ (A.map (↑) *ᵥ fun i => (x i : ℂ)) = ((x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rfl

/-- The term of `θ[a, b](X + iY)` in real coordinates. -/
theorem thetaNullTerm_periodOf (X Y : Matrix ι ι ℝ) (a b n : ι → ℤ) :
    thetaNullTerm (periodOf X Y) a b n =
      cexp (((π * (halfVec a n ⬝ᵥ (X *ᵥ halfVec a n) + halfVec a n ⬝ᵥ fun i => (b i : ℝ)) : ℝ) :
          ℂ) * I - ((π * (halfVec a n ⬝ᵥ (Y *ᵥ halfVec a n)) : ℝ) : ℂ)) := by
  have hv : (fun i => (n i : ℂ) + (a i : ℂ) / 2) = fun i => ((halfVec a n i : ℝ) : ℂ) := by
    funext i
    simp [halfVec]
  have hb : (fun i => (b i : ℂ)) = fun i => (((fun i => (b i : ℝ)) i : ℝ) : ℂ) := by
    funext i
    simp
  rw [thetaNullTerm, periodOf, hv, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    dotProduct_map_mulVec, dotProduct_map_mulVec, hb]
  congr 1
  have hd : ((fun i => ((halfVec a n i : ℝ) : ℂ)) ⬝ᵥ fun i => (((fun i => (b i : ℝ)) i : ℝ) : ℂ)) =
      ((halfVec a n ⬝ᵥ fun i => (b i : ℝ) : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hd, smul_eq_mul]
  push_cast
  linear_combination (π * ((halfVec a n ⬝ᵥ (Y *ᵥ halfVec a n) : ℝ) : ℂ)) * I_sq

theorem dotProduct_transpose_mul_mulVec (R : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Rᵀ * R) *ᵥ x) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem norm_thetaNullTerm {X Y R : Matrix ι ι ℝ} (hY : Y = Rᵀ * R) (a b n : ι → ℤ) :
    ‖thetaNullTerm (periodOf X Y) a b n‖ =
      Real.exp (-π * ‖mix R (vecV (fun i => (a i : ℝ) / 2)) + mix R (intVec n)‖ ^ 2) := by
  rw [thetaNullTerm_periodOf, Complex.norm_exp, ← map_add, ← WithLp.toLp_add, mix_vecV,
    norm_vecV_sq]
  congr 1
  have : (fun i => (a i : ℝ) / 2) + (fun i => (n i : ℝ)) = halfVec a n := by
    funext i; simp [halfVec]; ring
  rw [this, hY, dotProduct_transpose_mul_mulVec]
  simp

theorem summable_norm_thetaNullTerm {X Y R S : Matrix ι ι ℝ} (hY : Y = Rᵀ * R)
    (hRS : R * S = 1) (hSR : S * R = 1) (a b : ι → ℤ) :
    Summable fun n => ‖thetaNullTerm (periodOf X Y) a b n‖ := by
  simp_rw [norm_thetaNullTerm hY]
  exact summable_exp_neg_mul_norm_sq hRS hSR _ Real.pi_pos

theorem dot_mulVec_comm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

theorem cexp_pi_I_intCast (m : ℤ) : cexp (π * I * m) = ((m.negOnePow : ℤ) : ℂ) := by
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [Int.negOnePow_two_mul]
    have : π * I * ((2 * k : ℤ) : ℂ) = k * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp
  · rw [Int.negOnePow_two_mul_add_one]
    have : π * I * ((2 * k + 1 : ℤ) : ℂ) = k * (2 * π * I) + π * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    simp

/-- The real vector of an integer vector. -/
abbrev realVec (w : ι → ℤ) : ι → ℝ := fun i => (w i : ℝ)

/-- **Half sums and half differences.** With `n = w + k`, `n′ = k` and `u = w + a + 2k`,
`θ`-term times conjugate `θ`-term is a sign, a Gaussian in `w`, and a Gaussian in `u` with a
phase. -/
theorem thetaNullTerm_mul_conj {X Y R S : Matrix ι ι ℝ} (hX : Xᵀ = X) (hY : Y = Rᵀ * R)
    (hSR : S * R = 1) (a b w k : ι → ℤ) :
    thetaNullTerm (periodOf X Y) a b (w + k) * conj (thetaNullTerm (periodOf X Y) a b k) =
      (((w ⬝ᵥ b).negOnePow : ℤ) : ℂ) *
        cexp (-((π / 2 : ℝ) : ℂ) * ((realVec w ⬝ᵥ (Y *ᵥ realVec w) : ℝ) : ℂ)) *
        cexp (-((π / 2 : ℝ) : ℂ) *
            ‖mix R (vecV (realVec w + realVec a)) + mix ((2 : ℝ) • R) (intVec k)‖ ^ 2 +
          2 * π * I * ⟪mix Sᵀ (vecV ((1 / 2 : ℝ) • (X *ᵥ realVec w))),
            mix R (vecV (realVec w + realVec a)) + mix ((2 : ℝ) • R) (intVec k)⟫) := by
  set u : ι → ℝ := realVec w + realVec a + (2 : ℝ) • realVec k with hu
  have hmix : mix R (vecV (realVec w + realVec a)) + mix ((2 : ℝ) • R) (intVec k) =
      vecV (R *ᵥ u) := by
    rw [mix_vecV, mix_vecV, ← WithLp.toLp_add, smul_mulVec, ← mulVec_smul, ← mulVec_add]
  rw [hmix, mix_vecV, ← Complex.ofReal_pow, norm_vecV_sq, inner_vecV, thetaNullTerm_periodOf,
    thetaNullTerm_periodOf,
    ← Complex.exp_conj, ← Complex.exp_add, ← cexp_pi_I_intCast, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  set v' := halfVec a k with hv'
  have hv : halfVec a (w + k) = v' + realVec w := by
    funext i; simp [hv', halfVec, realVec]; ring
  have hu' : u = (2 : ℝ) • v' + realVec w := by
    funext i; simp [hu, hv', halfVec, realVec]; ring
  have hYt : Yᵀ = Y := by rw [hY, transpose_mul, transpose_transpose]
  have hRu : (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (Y *ᵥ u) := by
    rw [hY, dotProduct_transpose_mul_mulVec]
  have hSu : (Sᵀ *ᵥ ((1 / 2 : ℝ) • (X *ᵥ realVec w))) ⬝ᵥ (R *ᵥ u) =
      (1 / 2 : ℝ) * ((X *ᵥ realVec w) ⬝ᵥ u) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hSR, one_mulVec, smul_dotProduct,
      smul_eq_mul]
  have hwb : ((w ⬝ᵥ b : ℤ) : ℂ) = ((realVec w ⬝ᵥ fun i => (b i : ℝ) : ℝ) : ℂ) := by
    simp [dotProduct, realVec]
  have h1 : halfVec a (w + k) ⬝ᵥ (X *ᵥ halfVec a (w + k)) - v' ⬝ᵥ (X *ᵥ v') =
      (X *ᵥ realVec w) ⬝ᵥ u := by
    rw [hv, hu']
    simp only [mulVec_add, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [dot_mulVec_comm hX (realVec w) v', dotProduct_comm (X *ᵥ realVec w) v',
      dotProduct_comm (X *ᵥ realVec w) (realVec w)]
    ring
  have h2 : halfVec a (w + k) ⬝ᵥ (Y *ᵥ halfVec a (w + k)) + v' ⬝ᵥ (Y *ᵥ v') =
      (u ⬝ᵥ (Y *ᵥ u) + realVec w ⬝ᵥ (Y *ᵥ realVec w)) / 2 := by
    rw [hv, hu']
    simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dot_mulVec_comm hYt (realVec w) v']
    ring
  have h3 : (halfVec a (w + k) ⬝ᵥ fun i => (b i : ℝ)) - (v' ⬝ᵥ fun i => (b i : ℝ)) =
      realVec w ⬝ᵥ fun i => (b i : ℝ) := by
    rw [hv, add_dotProduct]
    ring
  have h1c := congrArg (fun r : ℝ => (r : ℂ)) h1
  have h2c := congrArg (fun r : ℝ => (r : ℂ)) h2
  have h3c := congrArg (fun r : ℝ => (r : ℂ)) h3
  rw [hRu, hSu, hwb, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast at h1c h2c h3c ⊢
  linear_combination (↑π * I) * h1c + (↑π * I) * h3c - ↑π * h2c

theorem two_cpow_half_card : (2 : ℂ) ^ ((Fintype.card ι : ℂ) / 2) =
    (((√2) ^ Fintype.card ι : ℝ) : ℂ) := by
  have h : (2 : ℂ) ^ ((1 : ℂ) / 2) = ((√2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
    push_cast
    rfl
  rw [show ((Fintype.card ι : ℂ) / 2) = (Fintype.card ι : ℕ) * ((1 : ℂ) / 2) by ring,
    Complex.cpow_nat_mul, h]
  push_cast
  rfl

/-- **The inner sum.** Poisson summation over `k` in `u = w + a + 2k`. -/
theorem tsum_thetaNull_inner {X R S : Matrix ι ι ℝ} (hRS : R * S = 1) (hSR : S * R = 1)
    (a w : ι → ℤ) :
    ∑' k : ι → ℤ, cexp (-((π / 2 : ℝ) : ℂ) *
            ‖mix R (vecV (realVec w + realVec a)) + mix ((2 : ℝ) • R) (intVec k)‖ ^ 2 +
          2 * π * I * ⟪mix Sᵀ (vecV ((1 / 2 : ℝ) • (X *ᵥ realVec w))),
            mix R (vecV (realVec w + realVec a)) + mix ((2 : ℝ) • R) (intVec k)⟫) =
      (((√2) ^ Fintype.card ι * |R.det| : ℝ) : ℂ)⁻¹ *
        ∑' d : ι → ℤ, ((((w + a) ⬝ᵥ d).negOnePow : ℤ) : ℂ) *
          cexp (-((π / 2 : ℝ) : ℂ) * (((realVec d - X *ᵥ realVec w) ⬝ᵥ
            ((S * Sᵀ) *ᵥ (realVec d - X *ᵥ realVec w)) : ℝ) : ℂ)) := by
  have hMN : ((2 : ℝ) • R) * ((1 / 2 : ℝ) • S) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hRS, smul_smul]; norm_num
  have hNM : ((1 / 2 : ℝ) • S) * ((2 : ℝ) • R) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hSR, smul_smul]; norm_num
  have hdet : R.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hRS
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [tsum_cexp_gauss_phase hMN hNM _ _ (by positivity : (0 : ℝ) < π / 2)]
  have hc : (((|((2 : ℝ) • R).det| : ℝ) : ℂ))⁻¹ * ((π : ℂ) / ((π / 2 : ℝ) : ℂ)) ^
      ((Fintype.card ι : ℂ) / 2) = (((√2) ^ Fintype.card ι * |R.det| : ℝ) : ℂ)⁻¹ := by
    have hπ : (π : ℂ) / ((π / 2 : ℝ) : ℂ) = 2 := by
      push_cast
      field_simp
    rw [hπ, two_cpow_half_card, Matrix.det_smul, abs_mul, abs_pow, abs_two]
    have h2 : (2 : ℝ) ^ Fintype.card ι = (√2) ^ Fintype.card ι * (√2) ^ Fintype.card ι := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    rw [h2]
    have hs : ((√2) ^ Fintype.card ι : ℝ) ≠ 0 := by positivity
    have hd : |R.det| ≠ 0 := abs_ne_zero.mpr hdet
    push_cast
    field_simp
  rw [hc]
  congr 1
  refine tsum_congr fun d => ?_
  have hvec : mix Sᵀ (vecV ((1 / 2 : ℝ) • (X *ᵥ realVec w))) -
      mix ((1 / 2 : ℝ) • S)ᵀ (intVec d) =
      vecV (Sᵀ *ᵥ ((1 / 2 : ℝ) • (X *ᵥ realVec w - realVec d))) := by
    rw [mix_vecV, mix_vecV, ← WithLp.toLp_sub]
    congr 1
    rw [transpose_smul, smul_mulVec, smul_sub, mulVec_sub, mulVec_smul Sᵀ (1 / 2 : ℝ) (realVec d)]
  have hn : (Sᵀ *ᵥ ((1 / 2 : ℝ) • (X *ᵥ realVec w - realVec d))) ⬝ᵥ
      (Sᵀ *ᵥ ((1 / 2 : ℝ) • (X *ᵥ realVec w - realVec d))) =
      (1 / 4 : ℝ) * ((realVec d - X *ᵥ realVec w) ⬝ᵥ
        ((S * Sᵀ) *ᵥ (realVec d - X *ᵥ realVec w))) := by
    have h := dotProduct_transpose_mul_mulVec Sᵀ ((1 / 2 : ℝ) • (X *ᵥ realVec w - realVec d))
    rw [transpose_transpose] at h
    rw [← h, ← neg_sub (realVec d)]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_neg, neg_dotProduct,
      dotProduct_neg, smul_eq_mul]
    ring
  have hi : (R *ᵥ (realVec w + realVec a)) ⬝ᵥ (((1 / 2 : ℝ) • S)ᵀ *ᵥ realVec d) =
      (1 / 2 : ℝ) * (((w + a) ⬝ᵥ d : ℤ) : ℝ) := by
    rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, Matrix.smul_mul,
      hSR, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, realVec, mul_comm]
  rw [hvec, ← Complex.ofReal_pow ‖vecV (Sᵀ *ᵥ ((1 / 2 : ℝ) • (X *ᵥ realVec w - realVec d)))‖ 2,
    norm_vecV_sq, mix_vecV, mix_vecV, inner_vecV, hn, hi,
    ← cexp_pi_I_intCast, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The Gaussian of the Poisson form is summable over `ℤ^{2g}`: `λ ↦ (Rλ', Sᵀ(λ'' − Xλ'))` is
invertible. -/
theorem summable_exp_poissonForm {X Y R S : Matrix ι ι ℝ} (hY : Y = Rᵀ * R) (hRS : R * S = 1)
    (hSR : S * R = 1) :
    Summable fun p : ι ⊕ ι → ℤ => Real.exp (-(π / 2) * poissonForm X Y (S * Sᵀ) p) := by
  let K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks R 0 (-(Sᵀ * X)) Sᵀ
  let K' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks S 0 (X * S) Rᵀ
  have hRSt : Rᵀ * Sᵀ = 1 := by rw [← transpose_mul, hSR, transpose_one]
  have hSRt : Sᵀ * Rᵀ = 1 := by rw [← transpose_mul, hRS, transpose_one]
  have hKK : K * K' = 1 := by
    simp only [K, K', fromBlocks_multiply, hRS, hSRt, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel, fromBlocks_one]
  have hRSX : Rᵀ * (Sᵀ * X) = X := by rw [← Matrix.mul_assoc, hRSt, Matrix.one_mul]
  have hK'K : K' * K = 1 := by
    simp only [K, K', fromBlocks_multiply, hSR, hRSt, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.mul_assoc, hRSX, Matrix.mul_one, add_neg_cancel, neg_zero,
      fromBlocks_one]
  have h := summable_exp_neg_mul_norm_sq hKK hK'K 0 (by positivity : (0 : ℝ) < π / 2)
  refine h.congr fun p => ?_
  rw [zero_add, mix_vecV, norm_vecV_sq]
  congr 1
  have hp : (fun j => (p j : ℝ)) = Sum.elim (fun i => (p (.inl i) : ℝ)) (fun i => (p (.inr i) : ℝ)) := by
    funext j; cases j <;> rfl
  rw [hp, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec]
  rw [poissonForm, hY, dotProduct_transpose_mul_mulVec]
  have h2 := dotProduct_transpose_mul_mulVec Sᵀ
    ((fun i => (p (.inr i) : ℝ)) - X *ᵥ fun i => (p (.inl i) : ℝ))
  rw [transpose_transpose] at h2
  rw [h2, mulVec_sub, ← mulVec_mulVec]
  congr 1
  abel_nf

theorem norm_negOnePow_cast (k : ℤ) : ‖(((k.negOnePow : ℤ)) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]

/-- One term of the signed lattice sum, split along `λ = (w, d)`. -/
theorem poissonTerm_split (X Y W : Matrix ι ι ℝ) (a b w d : ι → ℤ) :
    (((poissonSign a b ((Equiv.sumArrowEquivProdArrow ι ι ℤ).symm (w, d))).negOnePow : ℤ) : ℂ) *
        cexp (-((π / 2 : ℝ) : ℂ) *
          (poissonForm X Y W ((Equiv.sumArrowEquivProdArrow ι ι ℤ).symm (w, d)) : ℂ)) =
      (((w ⬝ᵥ b).negOnePow : ℤ) : ℂ) *
        cexp (-((π / 2 : ℝ) : ℂ) * ((realVec w ⬝ᵥ (Y *ᵥ realVec w) : ℝ) : ℂ)) *
        (((((w + a) ⬝ᵥ d).negOnePow : ℤ) : ℂ) *
          cexp (-((π / 2 : ℝ) : ℂ) * (((realVec d - X *ᵥ realVec w) ⬝ᵥ
            (W *ᵥ (realVec d - X *ᵥ realVec w)) : ℝ) : ℂ))) := by
  simp only [poissonSign, poissonForm, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  have hs : w ⬝ᵥ d + a ⬝ᵥ d + b ⬝ᵥ w = w ⬝ᵥ b + (w + a) ⬝ᵥ d := by
    rw [add_dotProduct, dotProduct_comm b]; ring
  rw [hs, Int.negOnePow_add, Units.val_mul, Int.cast_mul, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  ring

/-- **The Poisson identity for theta constants**, with `Y = Rᵀ R`. -/
theorem thetaNullChar_mul_conj_of_eq {X Y R S : Matrix ι ι ℝ} (hX : Xᵀ = X) (hY : Y = Rᵀ * R)
    (hRS : R * S = 1) (hSR : S * R = 1) (a b : ι → ℤ) :
    thetaNullChar (periodOf X Y) a b * conj (thetaNullChar (periodOf X Y) a b) =
      (((√2) ^ Fintype.card ι * |R.det| : ℝ) : ℂ)⁻¹ *
        ∑' p : ι ⊕ ι → ℤ, (((poissonSign a b p).negOnePow : ℤ) : ℂ) *
          cexp (-((π / 2 : ℝ) : ℂ) * (poissonForm X Y Y⁻¹ p : ℂ)) := by
  have hYinv : Y⁻¹ = S * Sᵀ := by
    rw [hY]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRS, Matrix.one_mul, ← Matrix.transpose_mul, hSR,
      Matrix.transpose_one]
  rw [hYinv]
  have hs := summable_norm_thetaNullTerm (X := X) hY hRS hSR a b
  have hsc : Summable fun n => ‖conj (thetaNullTerm (periodOf X Y) a b n)‖ := by
    simpa only [RCLike.norm_conj] using hs
  have hprod := summable_mul_of_summable_norm hs hsc
  let e : (ι → ℤ) × (ι → ℤ) ≃ (ι → ℤ) × (ι → ℤ) :=
    { toFun := fun q => (q.1 + q.2, q.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun q => by simp
      right_inv := fun p => by simp }
  rw [thetaNullChar, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm hs hsc, ← e.tsum_eq]
  have hprod' : Summable fun c : (ι → ℤ) × (ι → ℤ) =>
      thetaNullTerm (periodOf X Y) a b (c.1 + c.2) * conj (thetaNullTerm (periodOf X Y) a b c.2) :=
    e.summable_iff.mpr hprod
  simp only [e, Equiv.coe_fn_mk]
  rw [hprod'.tsum_prod]
  simp_rw [thetaNullTerm_mul_conj hX hY hSR, tsum_mul_left, tsum_thetaNull_inner hRS hSR]
  have hF : Summable fun p : ι ⊕ ι → ℤ => (((poissonSign a b p).negOnePow : ℤ) : ℂ) *
      cexp (-((π / 2 : ℝ) : ℂ) * (poissonForm X Y (S * Sᵀ) p : ℂ)) := by
    refine Summable.of_norm ((summable_exp_poissonForm (X := X) hY hRS hSR).congr fun p => ?_)
    rw [norm_mul, norm_negOnePow_cast, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal, neg_mul]
  rw [← (Equiv.sumArrowEquivProdArrow ι ι ℤ).symm.tsum_eq]
  have hF' : Summable fun q : (ι → ℤ) × (ι → ℤ) =>
      (((poissonSign a b ((Equiv.sumArrowEquivProdArrow ι ι ℤ).symm q)).negOnePow : ℤ) : ℂ) *
        cexp (-((π / 2 : ℝ) : ℂ) *
          (poissonForm X Y (S * Sᵀ) ((Equiv.sumArrowEquivProdArrow ι ι ℤ).symm q) : ℂ)) :=
    (Equiv.sumArrowEquivProdArrow ι ι ℤ).symm.summable_iff.mpr hF
  rw [hF'.tsum_prod]
  simp_rw [← tsum_mul_left]
  congr 1; funext w; congr 1; funext d
  rw [poissonTerm_split]
  ring

open scoped MatrixOrder in
/-- **The Poisson identity for `|θ[a, b](Z)|²`**, `Z = X + iY` with `Y` positive definite:
`|θ[a, b](Z)|² = (2^g det Y)^{-1/2} Σ_λ (−1)^{λ'·λ'' + a·λ'' + b·λ'} e^{−(π/2) λᵀ S λ}`. -/
theorem thetaNullChar_mul_conj {X Y : Matrix ι ι ℝ} (hX : Xᵀ = X) (hY : Y.PosDef)
    (a b : ι → ℤ) :
    thetaNullChar (periodOf X Y) a b * conj (thetaNullChar (periodOf X Y) a b) =
      (((√2) ^ Fintype.card ι * √Y.det : ℝ) : ℂ)⁻¹ *
        ∑' p : ι ⊕ ι → ℤ, (((poissonSign a b p).negOnePow : ℤ) : ℂ) *
          cexp (-((π / 2 : ℝ) : ℂ) * (poissonForm X Y Y⁻¹ p : ℂ)) := by
  set R := CFC.sqrt Y with hR
  have hRR : R * R = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  have hRt : Rᵀ = R := by
    have h := (CFC.sqrt_nonneg Y).isSelfAdjoint
    rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hdet : R.det = √Y.det := by
    rw [hR, hY.posSemidef.det_sqrt, RCLike.sqrt_real]
  have hdetpos : 0 < R.det := by rw [hdet]; exact Real.sqrt_pos.mpr hY.det_pos
  have hu : IsUnit R.det := hdetpos.ne'.isUnit
  rw [thetaNullChar_mul_conj_of_eq hX (R := R) (S := R⁻¹) (by rw [hRt, hRR])
    (mul_nonsing_inv R hu) (nonsing_inv_mul R hu) a b, abs_of_pos hdetpos, hdet]

/-! ## The quadratic form as a block matrix, and period points of frames -/

theorem dot_transpose_mulVec (M : Matrix ι ι ℝ) (x v : ι → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ x) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- `poissonForm X Y W` is the quadratic form of `(Y + Xᵀ W X, −Xᵀ W; −W X, W)`. -/
theorem poissonForm_eq_fromBlocks (X Y W : Matrix ι ι ℝ) (p : ι ⊕ ι → ℤ) :
    poissonForm X Y W p = (fun j => (p j : ℝ)) ⬝ᵥ
      (fromBlocks (Y + Xᵀ * W * X) (-(Xᵀ * W)) (-(W * X)) W *ᵥ fun j => (p j : ℝ)) := by
  set w : ι → ℝ := fun i => (p (.inl i) : ℝ)
  set d : ι → ℝ := fun i => (p (.inr i) : ℝ)
  have hp : (fun j => (p j : ℝ)) = Sum.elim w d := by
    funext j; cases j <;> rfl
  rw [hp, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, poissonForm]
  change w ⬝ᵥ (Y *ᵥ w) + (d - X *ᵥ w) ⬝ᵥ (W *ᵥ (d - X *ᵥ w)) = _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_sub,
    sub_dotProduct, dotProduct_neg, dot_transpose_mulVec]
  ring

/-- **The period point of a frame.** If `G = (A, B; Bᵀ, D)` and `Z = X + iY` satisfy `c Y⁻¹ = D`,
`D X = −Bᵀ` and `c Y + Xᵀ D X = A`, then `λᵀ S_Z λ = λᵀ G λ / c`. -/
theorem poissonForm_frame {X Y A B D : Matrix ι ι ℝ} {c : ℝ} (hc : c ≠ 0) (hD : Dᵀ = D)
    (hYD : Y * (c⁻¹ • D) = 1) (hDX : D * X = -Bᵀ) (hA : c • Y + Xᵀ * D * X = A)
    (p : ι ⊕ ι → ℤ) :
    poissonForm X Y Y⁻¹ p = c⁻¹ * ((fun j => (p j : ℝ)) ⬝ᵥ
      (fromBlocks A B Bᵀ D *ᵥ fun j => (p j : ℝ))) := by
  have hinv : Y⁻¹ = c⁻¹ • D := Matrix.inv_eq_right_inv hYD
  have hXD : Xᵀ * D = -B := by
    rw [← hD, ← transpose_mul, hDX, transpose_neg, transpose_transpose]
  have h1 : Y + Xᵀ * (c⁻¹ • D) * X = c⁻¹ • A := by
    rw [← hA, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, Matrix.mul_smul,
      Matrix.smul_mul]
  have h2 : -(Xᵀ * (c⁻¹ • D)) = c⁻¹ • B := by
    rw [Matrix.mul_smul, hXD, smul_neg, neg_neg]
  have h3 : -((c⁻¹ • D) * X) = c⁻¹ • Bᵀ := by
    rw [Matrix.smul_mul, hDX, smul_neg, neg_neg]
  rw [poissonForm_eq_fromBlocks, hinv, h1, h2, h3, ← fromBlocks_smul, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

end TauTrack.Hub.ThetaPoisson
