module

public import TauTrack.Siegel.SiegelPhiCusp
public import TauTrack.Siegel.ThetaJacobi
public import TauTrack.Siegel.GradedRing
import Mathlib.Tactic

/-!
# Siegel's `Φ` operator in degree two: the limit formula, linearity, products, theta series

* `tendsto_siegelPhi`: **`(Φ F)(τ) = lim_{Im τ' → ∞} F(diag(τ, τ'))`**. This is the classical
  definition of `Φ`; here it is a theorem about the constant Fourier–Jacobi coefficient.
* `siegelPhiₗ`: `Φ` is linear, and `ker_siegelPhiₗ`: its kernel is the space of cusp forms.
* `siegelPhi_mul`: `Φ(F G) = Φ(F) Φ(G)`, and `siegelPhi_const`: `Φ(c) = c`.
* `siegelPhi_thetaModularForm`: `Φ(Θ⁽²⁾_L) = Θ_L`, the theta series of the lattice in degree
  one.

The limit formula comes from the Fourier–Jacobi expansion `F(diag(τ, τ')) = ∑_c φ_c(τ, 0)
e^{πi c τ'}` by dominated convergence: every term with `c > 0` tends to `0`, and for `Im τ' ≥ 1`
the terms are bounded by their values at `τ' = i`. Products then follow because a limit of a
product is the product of the limits.

Batch S5 (`Φ` in degree two; Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularForm Filter Topology
open scoped Real MatrixGroups Manifold

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k l : ℤ}

/-! ## Linearity -/

theorem fjCoeff_add (F G : SiegelModularForm (Fin 2) k) (c : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : fjCoeff (F + G) c τ z = fjCoeff F c τ z + fjCoeff G c τ z := by
  unfold fjCoeff
  rw [← (summable_fjCoeff F c hτ z).tsum_add (summable_fjCoeff G c hτ z)]
  refine tsum_congr fun M => ?_
  rw [SiegelModularForm.coeff_add, add_mul]

theorem fjCoeff_smul (a : ℂ) (F : SiegelModularForm (Fin 2) k) (c : ℤ) (τ z : ℂ) :
    fjCoeff (a • F) c τ z = a * fjCoeff F c τ z := by
  unfold fjCoeff
  rw [← tsum_mul_left]
  refine tsum_congr fun M => ?_
  rw [SiegelModularForm.coeff_smul, mul_assoc]

theorem SiegelModularForm.siegelPhi_add (F G : SiegelModularForm (Fin 2) k) :
    (F + G).siegelPhi = F.siegelPhi + G.siegelPhi := by
  ext z
  change (F + G).siegelPhi z = F.siegelPhi z + G.siegelPhi z
  rw [siegelPhi_apply, siegelPhi_apply, siegelPhi_apply, fjCoeff_add F G 0 z.im_pos 0]

theorem SiegelModularForm.siegelPhi_smul (a : ℂ) (F : SiegelModularForm (Fin 2) k) :
    (a • F).siegelPhi = a • F.siegelPhi := by
  ext z
  change (a • F).siegelPhi z = a • F.siegelPhi z
  rw [siegelPhi_apply, siegelPhi_apply, fjCoeff_smul, smul_eq_mul]

/-- **`Φ` as a linear map** from Siegel modular forms of degree two to modular forms of level
one. -/
noncomputable def siegelPhiₗ (k : ℤ) : SiegelModularForm (Fin 2) k →ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun F := F.siegelPhi
  map_add' := SiegelModularForm.siegelPhi_add
  map_smul' := SiegelModularForm.siegelPhi_smul

@[simp] theorem siegelPhiₗ_apply (F : SiegelModularForm (Fin 2) k) :
    siegelPhiₗ k F = F.siegelPhi := rfl

/-- **The kernel of `Φ` is the space of cusp forms.** -/
theorem ker_siegelPhiₗ : LinearMap.ker (siegelPhiₗ k) = cuspSubmodule (Fin 2) k := by
  ext F
  rw [LinearMap.mem_ker, mem_cuspSubmodule, siegelPhiₗ_apply,
    SiegelModularForm.isCusp_iff_siegelPhi_eq_zero]

/-! ## The limit formula -/

/-- The point `diag(τ, τ')` of the Siegel upper half-space of degree two. -/
noncomputable def diagPoint (z w : ℍ) : SiegelUpperHalfSpace (Fin 2) :=
  ⟨!![(z : ℂ), 0; 0, (w : ℂ)], isSiegel_two z.im_pos (by
    have := mul_pos z.im_pos w.im_pos
    simpa using this)⟩

theorem diagPoint_val (z w : ℍ) : (diagPoint z w).1 = !![(z : ℂ), 0; 0, (w : ℂ)] := rfl

/-- The expansion along the diagonal: `F(diag(τ, τ')) = ∑_c φ_c(τ, 0) e^{πi c τ'}`. -/
theorem SiegelModularForm.hasSum_diagPoint (F : SiegelModularForm (Fin 2) k) (z w : ℍ) :
    HasSum (fun c : ℤ => fjCoeff F c (z : ℂ) 0 * cexp (π * Complex.I * (c * (w : ℂ))))
      (F (diagPoint z w)) :=
  F.hasSum_fourierJacobi (diagPoint z w).2

theorem norm_cexp_pi_int (c : ℤ) (w : ℂ) :
    ‖cexp (π * Complex.I * (c * w))‖ = Real.exp (-(π * c * w.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

/-- **The limit formula for `Φ`**: `F(diag(τ, τ')) → (Φ F)(τ)` as `Im τ' → ∞`. -/
theorem SiegelModularForm.tendsto_siegelPhi (F : SiegelModularForm (Fin 2) k) (z : ℍ) :
    Tendsto (fun w : ℍ => F (diagPoint z w)) atImInfty (𝓝 (F.siegelPhi z)) := by
  let g : ℤ → ℂ := fun c => if c = 0 then fjCoeff F 0 (z : ℂ) 0 else 0
  have hg : ∑' c, g c = F.siegelPhi z := by
    rw [tsum_ite_eq, F.siegelPhi_apply]
  have hI : IsSiegel (!![(z : ℂ), 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) :=
    (diagPoint z UpperHalfPlane.I).2
  have hbound := F.summable_norm_fourierJacobi hI
  have key : Tendsto (fun w : ℍ => ∑' c : ℤ, fjCoeff F c (z : ℂ) 0 *
      cexp (π * Complex.I * (c * (w : ℂ)))) atImInfty (𝓝 (∑' c, g c)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun c => ?_) ?_
    · by_cases hc : c = 0
      · subst hc
        simp only [g, ↓reduceIte, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
        exact tendsto_const_nhds
      · simp only [g, hc, ↓reduceIte]
        rcases lt_or_gt_of_ne hc with hneg | hpos
        · simp only [fjCoeff_eq_zero_of_neg F hneg, zero_mul]
          exact tendsto_const_nhds
        · have h0 : Tendsto (fun w : ℍ => cexp (π * Complex.I * (c * (w : ℂ)))) atImInfty
              (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            simp only [norm_cexp_pi_int]
            have hpc : (0 : ℝ) < π * c := mul_pos Real.pi_pos (by exact_mod_cast hpos)
            have h1 : Tendsto (fun w : ℍ => π * (c : ℝ) * w.im) atImInfty atTop :=
              Tendsto.const_mul_atTop hpc tendsto_comap
            exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
          have h2 := (tendsto_const_nhds (x := fjCoeff F c (z : ℂ) 0)).mul h0
          rwa [mul_zero] at h2
    · have h1 : ∀ᶠ w : ℍ in atImInfty, 1 ≤ w.im :=
        (atImInfty_mem _).mpr ⟨1, fun w hw => hw⟩
      filter_upwards [h1] with w hw c
      by_cases hφ : fjCoeff F c (z : ℂ) 0 = 0
      · rw [hφ, zero_mul, zero_mul]
      · have hc : 0 ≤ c := by
          by_contra hneg
          exact hφ (fjCoeff_eq_zero_of_neg F (not_le.mp hneg) _ _)
        rw [norm_mul, norm_mul, norm_cexp_pi_int, norm_cexp_pi_int]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
        have hw' : (1 : ℝ) ≤ (w : ℂ).im := hw
        rw [Complex.I_im]
        nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hc']
  rw [hg] at key
  refine key.congr fun w => ?_
  exact (F.hasSum_diagPoint z w).tsum_eq

/-! ## Products and constants -/

/-- **`Φ` is multiplicative**: `Φ(F G) = Φ(F) Φ(G)`. -/
theorem SiegelModularForm.siegelPhi_mul (F : SiegelModularForm (Fin 2) k)
    (G : SiegelModularForm (Fin 2) l) :
    (F.mul G).siegelPhi = (F.siegelPhi).mul (G.siegelPhi) := by
  ext z
  have h1 := (F.mul G).tendsto_siegelPhi z
  have h2 := (F.tendsto_siegelPhi z).mul (G.tendsto_siegelPhi z)
  exact tendsto_nhds_unique h1 h2

/-- `Φ` of a constant is that constant. -/
theorem SiegelModularForm.siegelPhi_const (c : ℂ) (z : ℍ) :
    (SiegelModularForm.const (Fin 2) c).siegelPhi z = c :=
  tendsto_nhds_unique ((SiegelModularForm.const (Fin 2) c).tendsto_siegelPhi z)
    tendsto_const_nhds

/-! ## Theta series -/

section Theta

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **`Φ(Θ⁽²⁾_L) = Θ_L`**: the constant Fourier–Jacobi coefficient of the theta series of degree
two is the theta series of the lattice. -/
theorem siegelPhi_thetaModularForm (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    {k : ℕ} (hk : finrank ℝ E = 2 * k) (z : ℍ) :
    (thetaModularForm (n := Fin 2) hL hU hk).siegelPhi z =
      ∑' u : L, cexp (π * Complex.I * (‖(u : E)‖ ^ 2 * (z : ℂ))) := by
  rw [SiegelModularForm.siegelPhi_apply, fjCoeff_thetaModularForm hL hU hk 0 z.im_pos 0]
  have h := tsum_subtype {v : L | ‖(v : E)‖ ^ 2 = ((0 : ℤ) : ℝ)}
    (fun v : L => jacobiThetaL L (z : ℂ) 0 (v : E))
  refine h.trans ?_
  rw [tsum_eq_single (0 : L)]
  · rw [Set.indicator_of_mem (by simp), jacobiThetaL_zero]
  · intro v hv
    rw [Set.indicator_of_notMem]
    simpa using hv

/-- The same statement with the degree-one theta series written as a Siegel modular form of
degree one. -/
theorem siegelPhi_thetaModularForm_eq (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    {k : ℕ} (hk : finrank ℝ E = 2 * k) (z : ℍ) :
    (thetaModularForm (n := Fin 2) hL hU hk).siegelPhi z =
      thetaModularForm (n := Fin 1) hL hU hk (DegreeOne.toSiegel z) := by
  rw [siegelPhi_thetaModularForm, thetaModularForm_apply, DegreeOne.toSiegel_val,
    siegelTheta_m1, ZLattice.thetaSeries_apply]
  refine tsum_congr fun u => ?_
  congr 1
  push_cast
  ring

end Theta

end TauTrack.Siegel
