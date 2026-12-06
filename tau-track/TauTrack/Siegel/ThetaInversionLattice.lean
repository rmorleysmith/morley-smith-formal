module

public import TauTrack.Siegel.ThetaInversionGeneral
public import TauCeti.Analysis.Normed.Ring.InfiniteSum
public import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# The inversion of the theta series of any lattice, and the Fricke involution

`ThetaInversionGeneral.lean` proves `Θ_L(−Z⁻¹) = (−i)^{nk} det(Z)^k Θ_L(Z)` for a unimodular
lattice. For a lattice `L` of rank `2k` that need not be unimodular, the inversion exchanges `L`
with its dual `L^∨`:

  `Θ_L(−Z⁻¹) = covol(L)^{−n} · (−i)^{nk} · det(Z)^k · Θ_{L^∨}(Z)`,   `Z ∈ ℍ_n`.

The constant first appears as the covolume of the lattice `Lⁿ` of `n`-tuples (`piLattice L`);
`covolume_piLattice` identifies it with `covol(L)ⁿ` by comparing the inversion at the fixed
point `Z = i·1` in degree `n` and in degree one.

Applied to `N·Z` it gives the action of the Fricke involution `Z ↦ −(N Z)⁻¹` on theta series
(`siegelTheta_fricke`).

* `discreteTopology_piLattice`, `isZLattice_piLattice`: `Lⁿ` is a lattice.
* `siegelTheta_inversion_smul_lattice`: the inversion on scalar multiples of real matrices.
* `siegelTheta_inversion_imag_lattice`: the inversion on the imaginary axis.
* `siegelTheta_I_smul_one`: `Θ_M(i·1) = (∑_{v ∈ M} exp(−π‖v‖²))ⁿ`.
* `covolume_piLattice`: `covol(Lⁿ) = covol(L)ⁿ` (even rank).
* `siegelTheta_inversion_lattice`: the inversion on `ℍ_n`.
* `siegelTheta_fricke`: `Θ_L(−(N Z)⁻¹) = covol(L)^{−n} (−i)^{nk} N^{nk} det(Z)^k Θ_{L^∨}(N Z)`.
* `siegelTheta_smul_lattice`: `Θ_{c·L}(Z) = Θ_L(c² Z)`; `siegelTheta_fricke_sqrt`: the Fricke
  formula with `Θ_{√N·L^∨}(Z)` on the right.

The one-variable inversion for a general lattice is TauCeti's `ZLattice.thetaSeries_S_smul`.

Batch S12(a), (b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex Module Filter Topology
open scoped Real RealInnerProductSpace ComplexOrder MatrixOrder Pointwise

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## `Lⁿ` is a lattice -/

instance discreteTopology_piLattice (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (piLattice (n := n) L) := by
  have hc : Continuous (piLatticeEquiv (n := n) L).symm := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 (fun _ : n => E)).comp continuous_subtype_val)
  exact DiscreteTopology.of_continuous_injective hc (piLatticeEquiv L).symm.injective

instance isZLattice_piLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (piLattice (n := n) L) := by
  refine ⟨eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x = ∑ i, WithLp.toLp 2 (Pi.single i (x i)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => ?_
  let ι : E →ₗ[ℝ] (PiLp 2 fun _ : n => E) :=
    (WithLp.linearEquiv 2 ℝ (n → E)).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ : n => E) i
  have hi : x i ∈ Submodule.span ℝ (L : Set E) := by
    rw [IsZLattice.span_top]; trivial
  have h1 : ι (x i) ∈ Submodule.map ι (Submodule.span ℝ (L : Set E)) :=
    Submodule.mem_map_of_mem hi
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨y, hy, rfl⟩ j
  by_cases h : j = i
  · subst h; simpa [ι] using hy
  · simp [ι, h]

/-! ## The inversion on scalar multiples of real matrices -/

variable [MeasurableSpace E] [BorelSpace E]

/-- **Inversion on scalar multiples of real matrices, for any lattice.** For a lattice `L` of
rank `2k`, real matrices `R`, `S` inverse to each other, and `τ ∈ ℍ`:

  `Θ_L(−τ⁻¹ · Rᵀ R) = |det S|^{2k} · covol(Lⁿ)⁻¹ · (−i)^{nk} τ^{nk} · Θ_{L^∨}(τ · S Sᵀ)`. -/
theorem siegelTheta_inversion_smul_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {k : ℕ} (hk : finrank ℝ E = 2 * k) {R S : Matrix n n ℝ} (hRS : R * S = 1)
    (hSR : S * R = 1) (τ : UpperHalfPlane) :
    siegelTheta L (((ModularGroup.S • τ : UpperHalfPlane) : ℂ) • cx (Rᵀ * R)) =
      ((|S.det| ^ (2 * k) : ℝ) : ℂ) * (ZLattice.covolume (piLattice (n := n) L) : ℂ)⁻¹ *
        ((-I) ^ (Fintype.card n * k) * (τ : ℂ) ^ (Fintype.card n * k)) *
        siegelTheta (ZLattice.dual L) ((τ : ℂ) • cx (S * Sᵀ)) := by
  have hfin : finrank ℝ (PiLp 2 fun _ : n => E) = 2 * (Fintype.card n * k) := by
    rw [finrank_tuple, hk]; ring
  have hRSt : Rᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, hSR, Matrix.transpose_one]
  have hSRt : Sᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, hRS, Matrix.transpose_one]
  have hdual : ZLattice.dual
      (ZLattice.comap ℝ (piLattice (n := n) L) (mixEquiv (E := E) hSR hRS).toLinearMap) =
      ZLattice.comap ℝ (piLattice (n := n) (ZLattice.dual L))
        (mixEquiv (E := E) hRSt hSRt).toLinearMap := by
    rw [ZLattice.dual_comap_continuousLinearEquiv, dual_piLattice]
    ext y
    have hadj : ContinuousLinearMap.adjoint
        (((mixEquiv (E := E) hSR hRS).symm : (PiLp 2 fun _ : n => E) ≃L[ℝ] _) :
          (PiLp 2 fun _ : n => E) →L[ℝ] _) y = mix Rᵀ y := by
      refine ext_inner_left ℝ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_mix]
      rfl
    simp only [ZLattice.comap, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      ContinuousLinearMap.coe_coe, hadj]
    rfl
  have hcov : ZLattice.covolume
      (ZLattice.comap ℝ (piLattice (n := n) L) (mixEquiv (E := E) hSR hRS).toLinearMap) =
      (|S.det| ^ (2 * k))⁻¹ * ZLattice.covolume (piLattice (n := n) L) := by
    have h := ZLattice.covolume_comap_continuousLinearEquiv (piLattice (n := n) L)
      (mixEquiv (E := E) hSR hRS) MeasureTheory.volume
    rw [h]
    congr 2
    have : (mixEquiv (E := E) hSR hRS).toLinearMap = mix S := rfl
    rw [this, det_mix, hk, abs_pow]
  have key := ZLattice.thetaSeries_S_smul
    (ZLattice.comap ℝ (piLattice (n := n) L) (mixEquiv (E := E) hSR hRS).toLinearMap) hfin τ
  rw [thetaSeries_comap_mix, hdual, thetaSeries_comap_mix, hcov] at key
  rw [key, Matrix.transpose_transpose]
  push_cast
  rw [mul_inv, inv_inv]

/-- **Inversion on the imaginary axis, for any lattice**:
`Θ_L(i Y⁻¹) = det(Y)^k · covol(Lⁿ)⁻¹ · Θ_{L^∨}(i Y)`. -/
theorem siegelTheta_inversion_imag_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {k : ℕ} (hk : finrank ℝ E = 2 * k) {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    siegelTheta L (I • cx Y⁻¹) =
      ((Y.det ^ k : ℝ) : ℂ) * (ZLattice.covolume (piLattice (n := n) L) : ℂ)⁻¹ *
        siegelTheta (ZLattice.dual L) (I • cx Y) := by
  obtain ⟨S, R, hRS, hSR, hSY⟩ := exists_mul_transpose_of_posDef hY
  have h := siegelTheta_inversion_smul_lattice L hk hRS hSR UpperHalfPlane.I
  have hSI : ((ModularGroup.S • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = I := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [UpperHalfPlane.coe_I]
  have hinv : Y⁻¹ = Rᵀ * R := by
    apply Matrix.inv_eq_left_inv
    rw [← hSY, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRS, Matrix.one_mul, ← Matrix.transpose_mul,
      hSR, transpose_one]
  have hdet : |S.det| ^ (2 * k) = Y.det ^ k := by
    rw [← hSY, det_mul, det_transpose, pow_mul, sq_abs, ← sq]
  rw [hSI, UpperHalfPlane.coe_I, ← hinv, hSY, hdet] at h
  rw [h, ← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow, mul_one]

/-! ## The covolume of `Lⁿ`, from the theta series at `Z = i` -/

/-- The Gaussian sum `∑_{v ∈ M} exp(−π ‖v‖²)`: the value of the theta series of `M` at `τ = i`. -/
noncomputable def gaussSum (M : Submodule ℤ E) : ℂ :=
  ∑' v : M, cexp ((-(π * ‖(v : E)‖ ^ 2) : ℝ) : ℂ)

theorem isSiegel_I_smul_one : (((I : ℂ) • (1 : Matrix n n ℂ)).map Complex.im).PosDef := by
  have : ((I : ℂ) • (1 : Matrix n n ℂ)).map Complex.im = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [this]; exact Matrix.PosDef.one

/-- At `Z = i·1` each term of the theta series is a product over the entries of the tuple. -/
theorem thetaTerm_I_smul_one {M : Submodule ℤ E} (x : n → M) :
    thetaTerm x ((I : ℂ) • (1 : Matrix n n ℂ)) =
      ∏ i, cexp ((-(π * ‖(x i : E)‖ ^ 2) : ℝ) : ℂ) := by
  rw [thetaTerm, ← Complex.exp_sum]
  congr 1
  have h : (cx (gramL x) * ((I : ℂ) • (1 : Matrix n n ℂ))).trace = I * ((gramL x).trace : ℝ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp [cx, Matrix.trace]
  rw [h, trace_gramL]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (π * (‖(x i : E)‖ : ℂ) ^ 2) * I_mul_I

theorem summable_norm_gauss (M : Submodule ℤ E) [DiscreteTopology M] :
    Summable fun v : M => ‖cexp ((-(π * ‖(v : E)‖ ^ 2) : ℝ) : ℂ)‖ := by
  have h := summable_norm_thetaTerm (n := Unit) M isSiegel_I_smul_one
  have h2 := (Equiv.funUnique Unit M).symm.summable_iff.mpr h
  refine h2.congr fun v => ?_
  simp only [Function.comp_apply]
  rw [thetaTerm_I_smul_one]
  simp

/-- **The theta series at `Z = i·1` is a power of the Gaussian sum**:
`Θ_M^{(n)}(i·1) = (∑_{v ∈ M} exp(−π ‖v‖²))ⁿ`. -/
theorem siegelTheta_I_smul_one (M : Submodule ℤ E) [DiscreteTopology M] :
    siegelTheta M ((I : ℂ) • (1 : Matrix n n ℂ)) = gaussSum M ^ Fintype.card n := by
  rw [siegelTheta]
  simp only [thetaTerm_I_smul_one]
  rw [← TauCeti.prod_tsum_of_summable_norm (fun _ : n => summable_norm_gauss M), gaussSum,
    Finset.prod_const, Finset.card_univ]

/-- The Gaussian sum of a lattice is not zero: it is a sum of positive real numbers. -/
theorem gaussSum_ne_zero (M : Submodule ℤ E) [DiscreteTopology M] : gaussSum M ≠ 0 := by
  intro h0
  have hs : Summable fun v : M => cexp ((-(π * ‖(v : E)‖ ^ 2) : ℝ) : ℂ) :=
    (summable_norm_gauss M).of_norm
  have hre := congrArg Complex.re h0
  rw [gaussSum, Complex.re_tsum hs, Complex.zero_re] at hre
  have hsr : Summable fun v : M => (cexp ((-(π * ‖(v : E)‖ ^ 2) : ℝ) : ℂ)).re :=
    (Complex.hasSum_re hs.hasSum).summable
  have hpos : ∀ v : M, 0 < (cexp ((-(π * ‖(v : E)‖ ^ 2) : ℝ) : ℂ)).re := fun v => by
    rw [Complex.exp_ofReal_re]; exact Real.exp_pos _
  exact (hsr.tsum_pos (fun v => (hpos v).le) 0 (hpos 0)).ne' hre

/-- The degree-one theta series at `τ = i` is the Gaussian sum. -/
theorem thetaSeries_I (M : Submodule ℤ E) :
    ZLattice.thetaSeries M UpperHalfPlane.I = gaussSum M := by
  rw [ZLattice.thetaSeries_apply, gaussSum]
  refine tsum_congr fun v => ?_
  congr 1
  rw [UpperHalfPlane.coe_I]
  push_cast
  linear_combination (π * (‖(v : E)‖ : ℂ) ^ 2) * I_mul_I

/-- Degree one at `τ = i`: `∑_{v ∈ L} exp(−π‖v‖²) = covol(L)⁻¹ · ∑_{v ∈ L^∨} exp(−π‖v‖²)`. -/
theorem gaussSum_eq_covolume_inv_mul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk : finrank ℝ E = 2 * k) :
    gaussSum L = (ZLattice.covolume L : ℂ)⁻¹ * gaussSum (ZLattice.dual L) := by
  have h := ZLattice.thetaSeries_S_smul L hk UpperHalfPlane.I
  have hSI : (ModularGroup.S • UpperHalfPlane.I : UpperHalfPlane) = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    simp [UpperHalfPlane.coe_I]
  rw [hSI, thetaSeries_I, thetaSeries_I, UpperHalfPlane.coe_I, ← mul_pow, neg_mul, I_mul_I,
    neg_neg, one_pow, mul_one] at h
  exact h

/-- **The covolume of `Lⁿ`** for a lattice of even rank: `covol(Lⁿ) = covol(L)ⁿ`. The proof
compares the inversion of the theta series at the fixed point `Z = i·1` in degree `n` and in
degree one. (The identity holds in every rank; only even rank is proved here.) -/
theorem covolume_piLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk : finrank ℝ E = 2 * k) :
    ZLattice.covolume (piLattice (n := n) L) = ZLattice.covolume L ^ Fintype.card n := by
  have h := siegelTheta_inversion_imag_lattice (n := n) L hk (Y := 1) Matrix.PosDef.one
  rw [inv_one, cx_one, det_one, one_pow, Complex.ofReal_one, one_mul, siegelTheta_I_smul_one,
    siegelTheta_I_smul_one, gaussSum_eq_covolume_inv_mul L hk, mul_pow] at h
  have hg : gaussSum (ZLattice.dual L) ^ Fintype.card n ≠ 0 :=
    pow_ne_zero _ (gaussSum_ne_zero _)
  have h2 := mul_right_cancel₀ hg h
  rw [inv_pow, _root_.inv_inj] at h2
  exact_mod_cast h2.symm

/-! ## The inversion on `ℍ_n` -/

/-- **Inversion of the degree-`n` theta series of any lattice**: for a lattice `L` of rank `2k`
and `Z` in the Siegel upper half-space,

  `Θ_L(−Z⁻¹) = covol(Lⁿ)⁻¹ · (−i)^{nk} · det(Z)^k · Θ_{L^∨}(Z)`. -/
theorem siegelTheta_inversion_lattice_aux (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {k : ℕ} (hk : finrank ℝ E = 2 * k) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    siegelTheta L (-Z⁻¹) =
      (ZLattice.covolume (piLattice (n := n) L) : ℂ)⁻¹ * (-I) ^ (Fintype.card n * k) *
        Z.det ^ k * siegelTheta (ZLattice.dual L) Z := by
  set c : ℂ := (ZLattice.covolume (piLattice (n := n) L) : ℂ)⁻¹ with hc
  let f : ℂ → ℂ := fun s => siegelTheta L (-(pathM Z s)⁻¹)
  let g : ℂ → ℂ := fun s =>
    c * (-I) ^ (Fintype.card n * k) * (pathM Z s).det ^ k *
      siegelTheta (ZLattice.dual L) (pathM Z s)
  have hopen := isOpen_pathSet hZ.1
  have hθ : ∀ (M : Submodule ℤ E) [DiscreteTopology M] (W : Matrix n n ℂ), IsSiegel W →
      DifferentiableAt ℂ (fun X : n → n → ℂ => siegelTheta M (Matrix.of X)) (fun i j => W i j) :=
    fun M _ W hW => (differentiableOn_siegelTheta M).differentiableAt
      (isOpen_domain.mem_nhds (mem_domain_of_isSiegel hW))
  have hf : DifferentiableOn ℂ f (pathSet Z) := by
    intro s hs
    have h1 : DifferentiableAt ℂ
        (fun s => (fun i j => (-(pathM Z s)⁻¹) i j : n → n → ℂ)) s := by
      refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
      simp only [Matrix.neg_apply]
      exact (differentiableAt_inv_apply (fun a b => differentiableAt_pathM_apply Z s a b)
        (IsSiegel.det_ne_zero hs) i j).neg
    have h2 : DifferentiableAt ℂ ((fun X : n → n → ℂ => siegelTheta L (Matrix.of X)) ∘
        fun s => (fun i j => (-(pathM Z s)⁻¹) i j : n → n → ℂ)) s :=
      DifferentiableAt.comp s (hθ L _ (IsSiegel.neg_inv hs)) h1
    exact h2.differentiableWithinAt
  have hg : DifferentiableOn ℂ g (pathSet Z) := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s => (fun i j => pathM Z s i j : n → n → ℂ)) s :=
      (differentiable_pathM Z).differentiableAt
    have h2 : DifferentiableAt ℂ (fun s => siegelTheta (ZLattice.dual L) (pathM Z s)) s := by
      change DifferentiableAt ℂ
        ((fun X : n → n → ℂ => siegelTheta (ZLattice.dual L) (Matrix.of X)) ∘
          fun s => (fun i j => pathM Z s i j : n → n → ℂ)) s
      exact DifferentiableAt.comp s (hθ (ZLattice.dual L) _ hs) h1
    exact (((differentiableAt_const _).mul
      ((differentiableAt_det fun a b => differentiableAt_pathM_apply Z s a b).pow k)).mul
      h2).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ pathSet Z := by
    rw [mem_pathSet_iff hZ.1]
    simpa using hZ.2
  have h1 : (1 : ℂ) ∈ pathSet Z := by
    change IsSiegel (pathM Z 1)
    rw [pathM_one]
    exact hZ
  have haxis : ∀ t : ℝ, (t * I : ℂ) ∈ pathSet Z → f (t * I) = g (t * I) := by
    intro t ht
    have hY : (t • Z.map Complex.re + Z.map Complex.im).PosDef := by
      simpa using (mem_pathSet_iff hZ.1).mp ht
    simp only [f, g]
    rw [pathM_mul_I, neg_inv_I_smul_cx hY.det_pos.ne'.isUnit,
      siegelTheta_inversion_imag_lattice L hk hY, det_smul, det_cx, mul_pow, ← pow_mul]
    have hI : (-I) ^ (Fintype.card n * k) * I ^ (Fintype.card n * k) = 1 := by
      rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
    push_cast
    linear_combination (-(c * ((t • Z.map Complex.re + Z.map Complex.im).det : ℂ) ^ k *
      siegelTheta (ZLattice.dual L) (I • cx (t • Z.map Complex.re + Z.map Complex.im)))) * hI
  have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℂ), f s = g s := by
    have hcont : Continuous fun t : ℝ => (t * I : ℂ) := by fun_prop
    have htend0 : Tendsto (fun t : ℝ => (t * I : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have h := hcont.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ => (t * I : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, f (t * I) = g (t * I) :=
      (htend0.eventually (hopen.mem_nhds h0)).mono fun t ht => haxis t ht
    exact htend.frequently hev.frequently
  have key := (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hopen) (convex_pathSet hZ.1).isPreconnected h0 hfreq
  have h := key h1
  simpa only [f, g, pathM_one] using h

/-- **Inversion of the degree-`n` theta series of any lattice**: for a lattice `L` of rank `2k`
and `Z` in the Siegel upper half-space,

  `Θ_L(−Z⁻¹) = covol(L)^{−n} · (−i)^{nk} · det(Z)^k · Θ_{L^∨}(Z)`. -/
theorem siegelTheta_inversion_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk : finrank ℝ E = 2 * k) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    siegelTheta L (-Z⁻¹) =
      ((ZLattice.covolume L : ℂ) ^ Fintype.card n)⁻¹ * (-I) ^ (Fintype.card n * k) *
        Z.det ^ k * siegelTheta (ZLattice.dual L) Z := by
  rw [siegelTheta_inversion_lattice_aux L hk hZ, covolume_piLattice L hk]
  push_cast
  rfl

/-! ## The Fricke involution -/

theorem IsSiegel.smul_pos {Z : Matrix n n ℂ} (hZ : IsSiegel Z) {N : ℝ} (hN : 0 < N) :
    IsSiegel ((N : ℂ) • Z) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.smul_apply]
    rw [hZ.1.apply i j]
  · have h : ((N : ℂ) • Z).map Complex.im = N • Z.map Complex.im := by
      ext i j; simp
    rw [h]
    exact hZ.2.smul hN

/-- **The Fricke involution on theta series.** For a lattice `L` of rank `2k`, a real `N > 0`
and `Z ∈ ℍ_n`:

  `Θ_L(−(N Z)⁻¹) = covol(L)^{−n} · (−i)^{nk} · N^{nk} · det(Z)^k · Θ_{L^∨}(N Z)`.

So `Z ↦ −(N Z)⁻¹` exchanges the theta series of `L` with that of its dual, evaluated at `N Z`
(equivalently, with the theta series of `√N · L^∨` at `Z`). -/
theorem siegelTheta_fricke (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk : finrank ℝ E = 2 * k) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) {N : ℝ}
    (hN : 0 < N) :
    siegelTheta L (-((N : ℂ) • Z)⁻¹) =
      ((ZLattice.covolume L : ℂ) ^ Fintype.card n)⁻¹ * (-I) ^ (Fintype.card n * k) *
        (N : ℂ) ^ (Fintype.card n * k) * Z.det ^ k *
        siegelTheta (ZLattice.dual L) ((N : ℂ) • Z) := by
  rw [siegelTheta_inversion_lattice L hk (hZ.smul_pos hN), det_smul, mul_pow, ← pow_mul]
  ring

/-! ## Rescaling the lattice -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The theta series of the scaled lattice `c • L` at `Z` is the theta series of `L` at
`c² Z`. -/
theorem siegelTheta_smul_lattice (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) (Z : Matrix n n ℂ) :
    siegelTheta (c • L) Z = siegelTheta L (((c ^ 2 : ℝ) : ℂ) • Z) := by
  let e : L ≃ (c • L : Submodule ℤ E) := Equiv.ofBijective
    (fun v => ⟨c • (v : E), Submodule.smul_mem_pointwise_smul _ c _ v.2⟩)
    ⟨fun v w h => Subtype.ext (smul_right_injective E hc (congrArg Subtype.val h)),
      fun w => by
        obtain ⟨v, hv, hvw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp w.2
        exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
  rw [siegelTheta, siegelTheta, ← (Equiv.arrowCongr (Equiv.refl n) e).tsum_eq]
  refine tsum_congr fun x => ?_
  have hG : gramL (Equiv.arrowCongr (Equiv.refl n) e x) = (c ^ 2) • gramL x := by
    have he : ∀ v : L, ((e v : (c • L : Submodule ℤ E)) : E) = c • (v : E) := fun v => rfl
    ext i j
    change ⟪((e (x i) : (c • L : Submodule ℤ E)) : E), ((e (x j) : (c • L : Submodule ℤ E)) : E)⟫ =
      c ^ 2 * ⟪(x i : E), (x j : E)⟫
    rw [he, he, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [thetaTerm, thetaTerm, hG]
  congr 2
  have hcx : cx ((c ^ 2) • gramL x) = ((c ^ 2 : ℝ) : ℂ) • cx (gramL x) := by
    ext i j; simp [cx]
  rw [hcx, Matrix.smul_mul, Matrix.mul_smul]

/-- **The Fricke involution exchanges `L` and `√N · L^∨`.** For a lattice `L` of rank `2k`,
a real `N > 0` and `Z ∈ ℍ_n`:

  `Θ_L(−(N Z)⁻¹) = covol(L)^{−n} · (−i)^{nk} · N^{nk} · det(Z)^k · Θ_{√N · L^∨}(Z)`. -/
theorem siegelTheta_fricke_sqrt (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk : finrank ℝ E = 2 * k) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) {N : ℝ}
    (hN : 0 < N) :
    siegelTheta L (-((N : ℂ) • Z)⁻¹) =
      ((ZLattice.covolume L : ℂ) ^ Fintype.card n)⁻¹ * (-I) ^ (Fintype.card n * k) *
        (N : ℂ) ^ (Fintype.card n * k) * Z.det ^ k *
        siegelTheta (√N • ZLattice.dual L) Z := by
  rw [siegelTheta_fricke L hk hZ hN,
    siegelTheta_smul_lattice _ (Real.sqrt_ne_zero'.mpr hN), Real.sq_sqrt hN.le]

end TauTrack.Siegel
