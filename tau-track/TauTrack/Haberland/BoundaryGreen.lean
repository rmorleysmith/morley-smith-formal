module

public import TauTrack.Haberland.BoundaryForm
import Mathlib.Tactic

/-!
# Green's theorem for the boundary form on the truncated fundamental domain

For level-one cusp forms `f`, `g` of weight `k = w + 2`, the boundary form
`G = −Φ_f · conj(g)` (`TauTrack.Haberland.boundaryG`) is smooth on the upper half-plane, and

`d(G dz̄) = −2i f(z) conj(g(z)) (z̄ − z)ʷ dx ∧ dy`   (`curl_boundaryG`).

The proof writes `G = ∑ⱼ cⱼ conj(zʲ g(z)) A_{w−j}(z)`, a sum of products `conj(a) B` of
holomorphic functions, whose curls are `−2i conj(a) B'` (`TauTrack.Haberland.curl_conj_mul`), and
`A_m' = −f zᵐ`; the binomial theorem collects the sum into `(z̄ − z)ʷ`.

Green's theorem on the sheared rectangle `[−1/2, 1/2] × [0, T]`, sheared by the arc
`h(u) = √(1 − u²)` (`TauTrack.Haberland.integral_dzbar_shear`), is the truncated fundamental
domain `{|x| ≤ 1/2, h(x) ≤ y ≤ h(x) + T}`. Its vertical sides cancel because `G` is
`1`-periodic, so (`green_boundaryG`)

`∫∫ −2i f ḡ (z̄ − z)ʷ = ∫_arc G dz̄ − ∫_top G dz̄`.

Batch S34(c) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Complex MvPolynomial MulOpposite OnePoint Matrix.SpecialLinearGroup ModularGroup Set
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate

namespace TauTrack.Haberland

variable {k : ℤ} {w : ℕ}

/-- The open upper half-plane in `ℂ`. -/
abbrev upperSet : Set ℂ := {z : ℂ | 0 < z.im}

/-- `G` as a sum of products `conj(a) B` of holomorphic functions. -/
theorem boundaryG_eq_sum (f g : ℍ → ℂ) :
    boundaryG w f g = fun z ↦ ∑ j : Fin (w + 1),
      -((-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ)) *
        (conj (z ^ (j : ℕ) * g (ofComplex z)) * rayMoment f (w - j) z) := by
  funext z
  rw [boundaryG, Phi_eq_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow]
  ring

theorem differentiableOn_g (g : CuspForm 𝒮ℒ k) :
    DifferentiableOn ℂ (fun z ↦ g (ofComplex z)) upperSet :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo g)

theorem differentiableOn_rayMoment (f : CuspForm 𝒮ℒ k) (m : ℕ) :
    DifferentiableOn ℂ (rayMoment f m) upperSet := fun _ hz ↦
  (hasDerivAt_rayMoment f one_pos one_mem_strictPeriods_SL m hz).differentiableAt
    |>.differentiableWithinAt

/-- **`G` is smooth** on the upper half-plane. -/
theorem contDiffOn_boundaryG (f g : CuspForm 𝒮ℒ k) :
    ContDiffOn ℝ 1 (boundaryG w f g) upperSet := by
  have hU : IsOpen upperSet := isOpen_lt continuous_const Complex.continuous_im
  rw [boundaryG_eq_sum]
  refine ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (ContDiffOn.mul ?_ ?_)
  · have ha : ContDiffOn ℂ 1 (fun z : ℂ ↦ z ^ (j : ℕ) * g (ofComplex z)) upperSet :=
      ((differentiableOn_pow _).mul (differentiableOn_g g)).contDiffOn hU
    have hc : ContDiff ℝ 1 (fun z : ℂ ↦ conj z) := Complex.conjCLE.contDiff
    exact hc.comp_contDiffOn (ha.restrict_scalars ℝ)
  · exact ((differentiableOn_rayMoment f _).contDiffOn hU).restrict_scalars ℝ

/-- **The curl of the boundary form**: `d(G dz̄) = −2i f ḡ (z̄ − z)ʷ dx ∧ dy`. -/
theorem curl_boundaryG (f g : CuspForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    -I * fderiv ℝ (boundaryG w f g) z 1 - fderiv ℝ (boundaryG w f g) z I =
      -2 * I * (f (ofComplex z) * conj (g (ofComplex z)) * (conj z - z) ^ w) := by
  have hU : upperSet ∈ nhds z := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have ha (j : ℕ) : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ j * g (ofComplex z)) z :=
    ((differentiableOn_pow _).mul (differentiableOn_g g)).differentiableAt hU
  have hB (m : ℕ) : DifferentiableAt ℂ (rayMoment f m) z :=
    (differentiableOn_rayMoment f m).differentiableAt hU
  have hterm (j : ℕ) (m : ℕ) : DifferentiableAt ℝ
      (fun z : ℂ ↦ conj (z ^ j * g (ofComplex z)) * rayMoment f m z) z :=
    ((Complex.conjCLE.differentiableAt.comp z ((ha j).restrictScalars ℝ)).mul
      ((hB m).restrictScalars ℝ))
  have hfd : fderiv ℝ (boundaryG w f g) z = ∑ j : Fin (w + 1),
      (-((-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ))) •
        fderiv ℝ (fun z : ℂ ↦ conj (z ^ (j : ℕ) * g (ofComplex z)) * rayMoment f (w - j) z) z := by
    rw [boundaryG_eq_sum]
    exact (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun (j : Fin (w + 1)) (z : ℂ) ↦ -((-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ)) *
        (conj (z ^ (j : ℕ) * g (ofComplex z)) * rayMoment f (w - j) z))
      fun j _ ↦ ((hterm j _).hasFDerivAt.const_mul _)).fderiv
  rw [hfd]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have hcurl (j : Fin (w + 1)) :
      -I * fderiv ℝ (fun z : ℂ ↦ conj (z ^ (j : ℕ) * g (ofComplex z)) *
          rayMoment f (w - j) z) z 1 -
        fderiv ℝ (fun z : ℂ ↦ conj (z ^ (j : ℕ) * g (ofComplex z)) *
          rayMoment f (w - j) z) z I =
      -2 * I * (conj (z ^ (j : ℕ) * g (ofComplex z)) * (-f (ofComplex z) * z ^ (w - j))) := by
    rw [curl_conj_mul (ha j) (hB _),
      (hasDerivAt_rayMoment f one_pos one_mem_strictPeriods_SL (w - j) hz).deriv]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin (w + 1))),
      -I * (-((-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ)) *
          fderiv ℝ (fun z : ℂ ↦ conj (z ^ (j : ℕ) * g (ofComplex z)) *
            rayMoment f (w - j) z) z 1) -
        -((-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ)) *
          fderiv ℝ (fun z : ℂ ↦ conj (z ^ (j : ℕ) * g (ofComplex z)) *
            rayMoment f (w - j) z) z I =
      -2 * I * (f (ofComplex z) * conj (g (ofComplex z)) *
        (conj z ^ (j : ℕ) * (-z) ^ (w - j : ℕ) * (w.choose j : ℂ))) := by
    intro j _
    have h := hcurl j
    rw [map_mul, map_pow] at h
    rw [neg_pow z (w - j : ℕ)]
    linear_combination (-((-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ))) * h
  rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ conj z ^ j * (-z) ^ (w - j) * (w.choose j : ℂ)),
    ← add_pow, ← sub_eq_add_neg]

/-! ## Green's theorem on the truncated fundamental domain -/

/-- The shear `(u, v) ↦ (u, h(u) + v)` by the arc, as a point of `ℂ`. -/
theorem toC_shear_arcHeight (p : ℝ × ℝ) :
    toC (shear arcHeight p) = p.1 + (arcHeight p.1 + p.2) * I := by
  rw [toC_apply, shear]
  push_cast
  ring

theorem continuous_arcHeight : Continuous arcHeight := by
  unfold arcHeight
  fun_prop

theorem im_toC_shear_pos {T : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc ((-(1 / 2) : ℝ), (0 : ℝ)) ((1 / 2 : ℝ), T)) :
    0 < (toC (shear arcHeight p)).im := by
  rw [toC_shear_arcHeight]
  have h1 : p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨hp.1.1, hp.2.1⟩
  have h2 : 0 ≤ p.2 := hp.1.2
  simpa using add_pos_of_pos_of_nonneg (arcHeight_pos (sq_lt_one_of_mem_Icc h1)) h2

/-- The top edge of the truncated fundamental domain, at height `T` above the arc, for a
general `G`. -/
noncomputable def topEdge (G : ℂ → ℂ) (T : ℝ) : ℂ :=
  ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
    (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G (u + (arcHeight u + T) * I)

/-- The top edge of the truncated fundamental domain, at height `T` above the arc. -/
noncomputable def topIntegral (w : ℕ) (f g : ℍ → ℂ) (T : ℝ) : ℂ :=
  topEdge (boundaryG w f g) T

/-- **Green's theorem for `G dz̄` on the truncated fundamental domain**
`{|x| ≤ 1/2, h(x) ≤ y ≤ h(x) + T}` (as the shear of `[−1/2, 1/2] × [0, T]`), for any `G` that is
smooth on the upper half-plane and `1`-periodic, with curl `c`: the vertical sides cancel,
leaving the arc and the top edge. -/
theorem green_of_periodic {G c : ℂ → ℂ} (hsm : ContDiffOn ℝ 1 G upperSet)
    (hcurl : ∀ z : ℂ, 0 < z.im → -I * fderiv ℝ G z 1 - fderiv ℝ G z I = c z)
    (hper : ∀ z : ℍ, G ((ModularGroup.T • z : ℍ) : ℂ) = G z) {T : ℝ} (hT : 0 ≤ T) :
    ∫ p in Icc ((-(1 / 2) : ℝ), (0 : ℝ)) ((1 / 2 : ℝ), T), c (toC (shear arcHeight p)) =
      (∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G (arcPt u)) -
        topEdge G T := by
  have hU : IsOpen upperSet := isOpen_lt continuous_const Complex.continuous_im
  have hab : ((-(1 / 2) : ℝ), (0 : ℝ)) ≤ ((1 / 2 : ℝ), T) := ⟨by norm_num, hT⟩
  have hshear : Continuous fun p : ℝ × ℝ ↦ toC (shear arcHeight p) :=
    toC.continuous.comp (continuous_fst.prodMk
      ((continuous_arcHeight.comp continuous_fst).add continuous_snd))
  have key := integral_dzbar_shear (G := G) (h' := deriv arcHeight)
    (h'' := deriv (deriv arcHeight)) hab
    (fun u hu ↦ hasDerivAt_arcHeight (sq_lt_one_of_mem_Icc hu))
    (fun u hu ↦ hasDerivAt_deriv_arcHeight (sq_lt_one_of_mem_Icc hu))
    (fun p hp ↦ (hsm.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (im_toC_shear_pos hp)))
    ((hsm.continuousOn_fderiv_of_isOpen hU le_rfl).comp hshear.continuousOn
      fun p hp ↦ im_toC_shear_pos hp)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun p hp ↦
    (hcurl _ (im_toC_shear_pos hp)).symm, key]
  -- the vertical sides cancel by periodicity
  have hside : ∫ v in (0 : ℝ)..T, G (↑(1 / 2 : ℝ) + (arcHeight (1 / 2) + v) * I) =
      ∫ v in (0 : ℝ)..T, G (↑(-(1 / 2) : ℝ) + (arcHeight (-(1 / 2)) + v) * I) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hT] at hv
    have hpos : 0 < arcHeight (-(1 / 2)) + v :=
      add_pos_of_pos_of_nonneg (arcHeight_pos (by norm_num)) hv.1
    set z : ℍ := ⟨↑(-(1 / 2) : ℝ) + (arcHeight (-(1 / 2)) + v) * I, by simpa using hpos⟩
    have hcoe : ((ModularGroup.T • z : ℍ) : ℂ) =
        ↑(1 / 2 : ℝ) + (arcHeight (1 / 2) + v) * I := by
      rw [modular_T_smul, coe_vadd, ← arcHeight_neg]
      simp only [z]
      push_cast
      ring
    rw [← hcoe, hper z]
  dsimp only
  rw [hside, topEdge]
  simp only [Complex.ofReal_zero, add_zero]
  rw [sub_add_cancel]
  rfl

/-- **Green's theorem for the boundary form `G = −Φ_f ḡ`** on the truncated fundamental domain. -/
theorem green_boundaryG (hk : k = w + 2) (f g : CuspForm 𝒮ℒ k) {T : ℝ} (hT : 0 ≤ T) :
    ∫ p in Icc ((-(1 / 2) : ℝ), (0 : ℝ)) ((1 / 2 : ℝ), T),
        -2 * I * (f (ofComplex (toC (shear arcHeight p))) *
          conj (g (ofComplex (toC (shear arcHeight p)))) *
          (conj (toC (shear arcHeight p)) - toC (shear arcHeight p)) ^ w) =
      (∫ u in (-(1 / 2) : ℝ)..(1 / 2),
        (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * boundaryG w f g (arcPt u)) -
        topIntegral w f g T :=
  green_of_periodic (contDiffOn_boundaryG f g) (fun _ hz ↦ curl_boundaryG f g hz)
    (boundaryG_T hk f g) hT

end TauTrack.Haberland
