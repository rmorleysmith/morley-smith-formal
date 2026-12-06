module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

/-!
# Green's theorem on a sheared rectangle

The shear `φ(u, v) = (u, h(u) + v)` maps the rectangle `[a₁, b₁] × [a₂, b₂]` onto the region
between the graphs of `h + a₂` and `h + b₂` over `[a₁, b₁]`. It has Jacobian `1`, so it
preserves area, and the pull-back of a one-form `P dx + Q dy` is
`(P ∘ φ + h' · Q ∘ φ) du + (Q ∘ φ) dv`, whose curl is `(∂ₓQ − ∂ᵧP) ∘ φ` (the `h''` term is
multiplied by `du(∂ᵥ) = 0`). Mathlib's divergence theorem on the rectangle
(`MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le`) then gives Green's
theorem for the sheared region (`integral_curl_shear`):

`∫_{[a, b]} (∂ₓQ − ∂ᵧP)(φ p) dp = ∫_{bottom} (P + h' Q) du − ∫_{top} (P + h' Q) du
  + ∫_{right} Q dv − ∫_{left} Q dv`.

With `h(u) = √(1 − u²)` on `[−½, ½]` the region is the standard fundamental domain of `SL(2, ℤ)`
cut off along the translate `h + L` of its lower arc; the bottom edge is the arc from `ρ` to
`ρ + 1`, the sides are the vertical lines `Re z = ±½`. This is the analytic input to Haberland's
formula (ROADMAP S34(c), `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open MeasureTheory Set

namespace TauTrack.Haberland

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shear `(u, v) ↦ (u, h u + v)`. -/
def shear (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, h p.1 + p.2)

@[simp]
theorem shear_apply (h : ℝ → ℝ) (u v : ℝ) : shear h (u, v) = (u, h u + v) := rfl

/-- The derivative `(du, dv) ↦ (du, h' du + dv)` of the shear. -/
noncomputable def shearDeriv (h' : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (h' • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem shearDeriv_apply (h' : ℝ) (q : ℝ × ℝ) : shearDeriv h' q = (q.1, h' * q.1 + q.2) := by
  simp [shearDeriv]

theorem hasFDerivAt_shear {h : ℝ → ℝ} {h' : ℝ} {p : ℝ × ℝ} (hh : HasDerivAt h h' p.1) :
    HasFDerivAt (shear h) (shearDeriv h') p := by
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => h q.1) (h' • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    HasFDerivAt.congr_fderiv (HasFDerivAt.comp p hh.hasFDerivAt hasFDerivAt_fst)
      (ContinuousLinearMap.ext fun q => by simp [mul_comm])
  exact HasFDerivAt.prodMk hasFDerivAt_fst (HasFDerivAt.add h2 hasFDerivAt_snd)

theorem continuousAt_shear {h : ℝ → ℝ} {p : ℝ × ℝ} (hh : ContinuousAt h p.1) :
    ContinuousAt (shear h) p :=
  continuousAt_fst.prodMk ((hh.comp continuousAt_fst).add continuousAt_snd)

/-- **Green's theorem on a sheared rectangle.** For a one-form `P dx + Q dy` with derivatives
`P'`, `Q'` along the region `φ([a, b])`, `φ(u, v) = (u, h u + v)`, the integral of the curl
`∂ₓQ − ∂ᵧP` pulled back to the rectangle is the integral of the form over the boundary of the
region: bottom and top edges `v = a₂, b₂` (where `dy = h' du`), right and left edges
`u = b₁, a₁`. -/
theorem integral_curl_shear {h h' h'' : ℝ → ℝ} {P Q : ℝ × ℝ → E}
    {P' Q' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E} {a b : ℝ × ℝ} (hab : a ≤ b)
    (hh : ∀ u ∈ Icc a.1 b.1, HasDerivAt h (h' u) u)
    (hh' : ∀ u ∈ Icc a.1 b.1, HasDerivAt h' (h'' u) u)
    (hP : ∀ p ∈ Icc a b, HasFDerivAt P (P' (shear h p)) (shear h p))
    (hQ : ∀ p ∈ Icc a b, HasFDerivAt Q (Q' (shear h p)) (shear h p))
    (hP' : ContinuousOn (fun p => P' (shear h p)) (Icc a b))
    (hQ' : ContinuousOn (fun p => Q' (shear h p)) (Icc a b)) :
    ∫ p in Icc a b, (Q' (shear h p) (1, 0) - P' (shear h p) (0, 1)) =
      (∫ u in a.1..b.1, (P (u, h u + a.2) + h' u • Q (u, h u + a.2))) -
        (∫ u in a.1..b.1, (P (u, h u + b.2) + h' u • Q (u, h u + b.2))) +
        (∫ v in a.2..b.2, Q (b.1, h b.1 + v)) - ∫ v in a.2..b.2, Q (a.1, h a.1 + v) := by
  have hmem : ∀ p ∈ Icc a b, p.1 ∈ Icc a.1 b.1 := fun p hp => ⟨hp.1.1, hp.2.1⟩
  have hsub : Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 ⊆ Icc a b := by
    rw [Icc_prod_eq]
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- the pulled-back form `(P ∘ φ + h' Q ∘ φ) du + (Q ∘ φ) dv`, as `f = Q ∘ φ`, `g = −(…)`
  set f : ℝ × ℝ → E := fun p => Q (shear h p) with hf
  set g : ℝ × ℝ → E := fun p => -(P (shear h p) + h' p.1 • Q (shear h p)) with hg
  set f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E := fun p => (Q' (shear h p)).comp (shearDeriv (h' p.1))
    with hf'
  set g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E := fun p =>
    -((P' (shear h p)).comp (shearDeriv (h' p.1)) +
      (h' p.1 • (Q' (shear h p)).comp (shearDeriv (h' p.1)) +
        (h'' p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Q (shear h p)))) with hg'
  have hcurl : ∀ p, f' p (1, 0) + g' p (0, 1) = Q' (shear h p) (1, 0) - P' (shear h p) (0, 1) := by
    intro p
    have e : ((1 : ℝ), h' p.1) = (1, 0) + h' p.1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    simp only [hf', hg', ContinuousLinearMap.comp_apply, shearDeriv_apply,
      neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', mul_zero, zero_add, mul_one, smul_zero, add_zero, zero_smul]
    rw [e, map_add, map_smul]
    abel
  have hcont_h : ∀ p ∈ Icc a b, ContinuousAt (shear h) p := fun p hp =>
    continuousAt_shear (hh p.1 (hmem p hp)).continuousAt
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g' a b hab
    (fun p hp => ((hQ p hp).continuousAt.comp (hcont_h p hp)).continuousWithinAt)
    (fun p hp => (((hP p hp).continuousAt.comp (hcont_h p hp)).add
      (((hh' p.1 (hmem p hp)).continuousAt.comp continuousAt_fst).smul
        ((hQ p hp).continuousAt.comp (hcont_h p hp)))).neg.continuousWithinAt)
    (fun p hp => HasFDerivAt.comp p (hQ p (hsub hp))
      (hasFDerivAt_shear (hh p.1 (hmem p (hsub hp)))))
    (fun p hp => by
      have hφ := hasFDerivAt_shear (hh p.1 (hmem p (hsub hp)))
      have hc : HasFDerivAt (fun q : ℝ × ℝ => h' q.1)
          (h'' p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        HasFDerivAt.congr_fderiv
          (HasFDerivAt.comp p (hh' p.1 (hmem p (hsub hp))).hasFDerivAt hasFDerivAt_fst)
          (ContinuousLinearMap.ext fun q => by simp [mul_comm])
      exact HasFDerivAt.neg (HasFDerivAt.add (HasFDerivAt.comp p (hP p (hsub hp)) hφ)
        (HasFDerivAt.smul hc (HasFDerivAt.comp p (hQ p (hsub hp)) hφ))))
    (by
      refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).congr_fun
        (fun p _ => (hcurl p).symm) measurableSet_Icc
      exact (hQ'.clm_apply continuousOn_const).sub (hP'.clm_apply continuousOn_const))
  rw [setIntegral_congr_fun measurableSet_Icc (fun p _ => hcurl p)] at hdiv
  rw [hdiv]
  simp only [hf, hg, shear_apply, intervalIntegral.integral_neg]
  abel

/-! ## The complex form `G dz̄` -/

open Complex ComplexConjugate

/-- `(x, y) ↦ x + i y`. -/
noncomputable def toC : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

theorem toC_apply (p : ℝ × ℝ) : toC p = p.1 + p.2 * I := Complex.equivRealProdCLM_symm_apply p

/-- **Green's theorem for `G dz̄` on a sheared rectangle.** With `z = x + iy` and
`G dz̄ = G dx − i G dy`, the curl is `−i ∂ₓG − ∂ᵧG = −2i ∂G/∂z`, written here with the real
derivative of `G` as `−i G'(1) − G'(i)`. The bottom and top edges `v = a₂, b₂` are the curves
`u ↦ u + i(h u + a₂)`, along which `dz̄ = (1 − i h') du`; on the vertical sides `dz̄ = −i dv`. -/
theorem integral_dzbar_shear {h h' h'' : ℝ → ℝ} {G : ℂ → ℂ} {a b : ℝ × ℝ} (hab : a ≤ b)
    (hh : ∀ u ∈ Icc a.1 b.1, HasDerivAt h (h' u) u)
    (hh' : ∀ u ∈ Icc a.1 b.1, HasDerivAt h' (h'' u) u)
    (hG : ∀ p ∈ Icc a b, DifferentiableAt ℝ G (toC (shear h p)))
    (hG' : ContinuousOn (fun p => fderiv ℝ G (toC (shear h p))) (Icc a b)) :
    ∫ p in Icc a b, (-I * fderiv ℝ G (toC (shear h p)) 1 - fderiv ℝ G (toC (shear h p)) I) =
      (∫ u in a.1..b.1, (1 - h' u * I) * G (u + (h u + a.2) * I)) -
        (∫ u in a.1..b.1, (1 - h' u * I) * G (u + (h u + b.2) * I)) -
        I * (∫ v in a.2..b.2, G (b.1 + (h b.1 + v) * I)) +
        I * ∫ v in a.2..b.2, G (a.1 + (h a.1 + v) * I) := by
  have hP : ∀ p ∈ Icc a b, HasFDerivAt (fun q => G (toC q))
      ((fderiv ℝ G (toC (shear h p))).comp toC) (shear h p) := fun p hp =>
    HasFDerivAt.comp (shear h p) (hG p hp).hasFDerivAt toC.hasFDerivAt
  have hQ : ∀ p ∈ Icc a b, HasFDerivAt (fun q => -I * G (toC q))
      ((-I) • (fderiv ℝ G (toC (shear h p))).comp toC) (shear h p) := fun p hp =>
    HasFDerivAt.const_mul (hP p hp) (-I)
  have key := integral_curl_shear (E := ℂ) (P := fun q => G (toC q))
    (Q := fun q => -I * G (toC q)) (P' := fun q => (fderiv ℝ G (toC q)).comp toC)
    (Q' := fun q => (-I) • (fderiv ℝ G (toC q)).comp toC) hab hh hh' hP hQ
    (hG'.clm_comp continuousOn_const)
    (ContinuousOn.const_smul (hG'.clm_comp continuousOn_const) (-I))
  have lhs : ∀ p : ℝ × ℝ,
      ((-I) • (fderiv ℝ G (toC (shear h p))).comp toC) (1, 0) -
          ((fderiv ℝ G (toC (shear h p))).comp toC) (0, 1) =
        -I * fderiv ℝ G (toC (shear h p)) 1 - fderiv ℝ G (toC (shear h p)) I := by
    intro p
    simp [toC_apply]
  rw [setIntegral_congr_fun measurableSet_Icc (fun p _ => lhs p)] at key
  rw [key]
  have eA : ∀ c : ℝ, (∫ u in a.1..b.1, (G (toC (u, h u + c)) + h' u • (-I * G (toC (u, h u + c))))) =
      ∫ u in a.1..b.1, (1 - h' u * I) * G (u + (h u + c) * I) := by
    intro c
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [toC_apply, Complex.real_smul]
    push_cast
    ring
  have eB : ∀ x : ℝ, (∫ v in a.2..b.2, -I * G (toC (x, h x + v))) =
      -I * ∫ v in a.2..b.2, G (x + (h x + v) * I) := by
    intro x
    rw [intervalIntegral.integral_const_mul]
    simp only [toC_apply]
    push_cast
    rfl
  rw [eA, eA, eB, eB]
  ring

/-- For `a`, `B` holomorphic, the curl of `conj(a) B dz̄` is `−2i conj(a) B'`: the factor
`conj(a)` is antiholomorphic, so only `B` is differentiated. -/
theorem curl_conj_mul {a B : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℂ a z)
    (hB : DifferentiableAt ℂ B z) :
    -I * fderiv ℝ (fun w => conj (a w) * B w) z 1 - fderiv ℝ (fun w => conj (a w) * B w) z I =
      -2 * I * (conj (a z) * deriv B z) := by
  have hA : HasFDerivAt (fun w => conj (a w))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ a z).restrictScalars ℝ)) z :=
    HasFDerivAt.comp z conjCLE.hasFDerivAt (HasFDerivAt.restrictScalars ℝ ha.hasFDerivAt)
  have hAB := HasFDerivAt.mul hA (HasFDerivAt.restrictScalars ℝ hB.hasFDerivAt)
  rw [show (fun w => conj (a w) * B w) = (fun w => conj (a w)) * B from rfl, hAB.fderiv]
  have eI : ∀ f : ℂ →L[ℂ] ℂ, f I = I * f 1 := fun f => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
  rw [eI (fderiv ℂ B z), eI (fderiv ℂ a z)]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul, conj_I, deriv]
  ring

/-! ## The lower arc of the fundamental domain -/

/-- The height `√(1 − u²)` of the unit circle; on `[−½, ½]` its graph is the lower arc of the
standard fundamental domain, from `ρ = −½ + i√3/2` through `i` to `ρ + 1`. -/
noncomputable def arcHeight (u : ℝ) : ℝ := √(1 - u ^ 2)

theorem contDiffAt_arcHeight {u : ℝ} (hu : u ^ 2 < 1) : ContDiffAt ℝ 2 arcHeight u :=
  (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp; linarith)

theorem hasDerivAt_arcHeight {u : ℝ} (hu : u ^ 2 < 1) :
    HasDerivAt arcHeight (deriv arcHeight u) u :=
  ((contDiffAt_arcHeight hu).differentiableAt (by norm_num)).hasDerivAt

theorem hasDerivAt_deriv_arcHeight {u : ℝ} (hu : u ^ 2 < 1) :
    HasDerivAt (deriv arcHeight) (deriv (deriv arcHeight) u) u := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ arcHeight) u :=
    (contDiffAt_arcHeight hu).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun x => fderiv ℝ arcHeight x 1) u := h1.clm_apply contDiffAt_const
  have h3 : (fun x => fderiv ℝ arcHeight x 1) = deriv arcHeight := by
    funext x
    rfl
  rw [h3] at h2
  exact (h2.differentiableAt (by norm_num)).hasDerivAt

theorem sq_lt_one_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : u ^ 2 < 1 := by
  obtain ⟨h1, h2⟩ := hu
  nlinarith

theorem arcHeight_pos {u : ℝ} (hu : u ^ 2 < 1) : 0 < arcHeight u :=
  Real.sqrt_pos.mpr (by linarith)

end TauTrack.Haberland
