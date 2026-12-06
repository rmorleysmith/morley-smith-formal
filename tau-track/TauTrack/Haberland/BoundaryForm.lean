module

public import TauTrack.Haberland.ArcPairing
public import TauTrack.Cohomology.PeriodConjPoly
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
# The boundary form of Haberland's formula, and its reflection on the arc

For level-one cusp forms `f`, `g` of weight `k = w + 2` (`w` even) put

`Φ_f(z) = ∫_z^{i∞} f(τ) (z̄ − τ)ʷ dτ = R^f_z(z̄, 1)`,   `G(z) = −Φ_f(z) · conj(g(z))`.

The one-form `G dz̄` is the boundary form of Haberland's formula: its exterior derivative is
`−2i f ḡ (2iy)ʷ dx ∧ dy`, a multiple of the Petersson integrand (`BoundaryGreen`).

This file proves the two transformation properties used on the boundary of the fundamental
domain, and the reflection of the arc integral.

* `Phi_T`: `Φ_f(z + 1) = Φ_f(z)`, so `G` is `1`-periodic and the vertical sides cancel.
* `Phi_S`: `z̄ʷ Φ_f(−1/z) = Φ_f(z) − r_f(z̄, 1)`.
* `integral_bottom_eq`: along the arc `z(u) = u + i√(1 − u²)`, `−1/2 ≤ u ≤ 1/2`, where
  `S z(u) = z(−u)`,

  `∫ G dz̄ = −conj ∫_ρ^i g(z) r̄_f(z, 1) dz`,

  with `r̄_f` the period polynomial with conjugated coefficients. With `six_mul_integral_arc`:
  `6 ∫_arc G dz̄ = conj {r̄_f, r_g}` (`six_mul_integral_bottom`).

Batch S34(c) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Complex MvPolynomial MulOpposite OnePoint Matrix.SpecialLinearGroup ModularGroup Set
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate

namespace TauTrack.Haberland

variable {k : ℤ} {w : ℕ}

/-! ## The function `Φ_f` -/

/-- `Φ_f(z) = R^f_z(z̄, 1) = ∫_z^{i∞} f(τ) (z̄ − τ)ʷ dτ`. -/
noncomputable def Phi (w : ℕ) (f : ℍ → ℂ) (z : ℂ) : ℂ :=
  eval ![conj z, 1] (eichlerForm w f z : MvPolynomial (Fin 2) ℂ)

/-- `Φ_f` through the moments: `Φ_f(z) = ∑ⱼ (−1)ʷ⁻ʲ (w choose j) A_{w−j}(z) z̄ʲ`. -/
theorem Phi_eq_sum (f : ℍ → ℂ) (z : ℂ) :
    Phi w f z = ∑ j : Fin (w + 1), (-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ) *
      rayMoment f (w - j) z * conj z ^ (j : ℕ) := by
  rw [Phi, eichlerForm, binaryFormDual_apply, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.coe_smul, smul_eval, coe_binaryFormMonomialBasis, eichlerFunctional,
    Module.Basis.constr_basis, Fin.val_rev]
  simp only [eval_mul, eval_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, mul_one]
  rw [show w + 1 - (j + 1) = w - j by omega]

/-- Evaluation of the action of `S`. -/
theorem eval_sl_S (Q : homogeneousSubmodule (Fin 2) ℂ w) (x y : ℂ) :
    eval ![x, y] (sl ℂ w S Q : MvPolynomial (Fin 2) ℂ) =
      eval ![-y, x] (Q : MvPolynomial (Fin 2) ℂ) := by
  rw [sl, eval_binaryFormRep]
  simp [ModularGroup.coe_S]

/-- Evaluation of the action of `T⁻¹`. -/
theorem eval_sl_T_inv (Q : homogeneousSubmodule (Fin 2) ℂ w) (x y : ℂ) :
    eval ![x, y] (sl ℂ w T⁻¹ Q : MvPolynomial (Fin 2) ℂ) =
      eval ![x - y, y] (Q : MvPolynomial (Fin 2) ℂ) := by
  rw [sl, eval_binaryFormRep, ModularGroup.coe_T_inv]
  simp [sub_eq_add_neg]

/-- **`Φ_f` is `1`-periodic.** -/
theorem Phi_T (hk : k = w + 2) (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    Phi w f ((T • z : ℍ) : ℂ) = Phi w f z := by
  rw [Phi, eichlerForm_T hk, eval_sl_T_inv, Phi, modular_T_smul]
  simp

/-- **The law of `Φ_f` under `S`**: `z̄ʷ Φ_f(−1/z) = Φ_f(z) − r_f(z̄, 1)`. -/
theorem Phi_S (hk : k = w + 2) (hw : Even w) (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    conj (z : ℂ) ^ w * Phi w f ((S • z : ℍ) : ℂ) =
      Phi w f z - eval ![conj (z : ℂ), 1] (periodPolynomial hk f : MvPolynomial (Fin 2) ℂ) := by
  have hz : conj (z : ℂ) ≠ 0 := (map_ne_zero _).mpr (UpperHalfPlane.ne_zero z)
  have hS : ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]
  have hv : (![-1, conj ((S • z : ℍ) : ℂ)] : Fin 2 → ℂ) =
      (-(conj (z : ℂ))⁻¹) • (![conj (z : ℂ), 1] : Fin 2 → ℂ) := by
    rw [hS]
    ext i
    fin_cases i <;> simp [hz]
  have hQ := (mem_homogeneousSubmodule w _).mp
    (eichlerForm w f z - (periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w)).2
  have hneg : conj (z : ℂ) * -(conj (z : ℂ))⁻¹ = -1 := by
    rw [mul_neg, mul_inv_cancel₀ hz]
  rw [Phi, eichlerForm_S hk hw, eval_sl_S, hv, hQ.eval_smul, ← mul_assoc,
    ← mul_pow, hneg, hw.neg_one_pow, one_mul, Phi, Submodule.coe_sub, map_sub]

/-! ## The boundary form `G` -/

/-- The boundary form `G(z) = −Φ_f(z) · conj(g(z))` of Haberland's formula. -/
noncomputable def boundaryG (w : ℕ) (f g : ℍ → ℂ) (z : ℂ) : ℂ :=
  -Phi w f z * conj (g (ofComplex z))

/-- A level-one cusp form at `−1/z`: `g(−1/z) = zᵏ g(z)`. -/
theorem cuspForm_S_smul (hk : k = w + 2) (g : CuspForm 𝒮ℒ k) (z : ℍ) :
    g (S • z) = (z : ℂ) ^ (w + 2) * g z := by
  subst hk
  have h := congrFun (slash_SL_eq g S) z
  rw [ModularForm.SL_slash_apply, denom_S] at h
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hp : (z : ℂ) ^ (-((w : ℤ) + 2)) = ((z : ℂ) ^ (w + 2))⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [hp] at h
  rw [← h, mul_comm (g (S • z)), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul]

/-- **`G` under `S`**: `G(−1/z) = z̄² (G(z) + r_f(z̄, 1) conj(g(z)))`. -/
theorem boundaryG_S (hk : k = w + 2) (hw : Even w) (f g : CuspForm 𝒮ℒ k) (z : ℍ) :
    boundaryG w f g ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (boundaryG w f g z +
      eval ![conj (z : ℂ), 1] (periodPolynomial hk f : MvPolynomial (Fin 2) ℂ) *
        conj (g z)) := by
  have hz : conj (z : ℂ) ≠ 0 := (map_ne_zero _).mpr (UpperHalfPlane.ne_zero z)
  have hP := Phi_S hk hw f z
  have hPS : Phi w f ((S • z : ℍ) : ℂ) = (conj (z : ℂ) ^ w)⁻¹ * (Phi w f z -
      eval ![conj (z : ℂ), 1] (periodPolynomial hk f : MvPolynomial (Fin 2) ℂ)) := by
    rw [← hP, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]
  rw [boundaryG, boundaryG, ofComplex_apply, ofComplex_apply, hPS, cuspForm_S_smul hk g z,
    map_mul, map_pow]
  field_simp
  ring

/-- **`G` is `1`-periodic.** -/
theorem boundaryG_T (hk : k = w + 2) (f g : CuspForm 𝒮ℒ k) (z : ℍ) :
    boundaryG w f g ((T • z : ℍ) : ℂ) = boundaryG w f g z := by
  rw [boundaryG, boundaryG, ofComplex_apply, ofComplex_apply, Phi_T hk]
  congr 2
  have h := congrFun (slash_SL_eq g T) z
  rw [ModularForm.SL_slash_apply] at h
  simpa [ModularGroup.coe_T, denom] using h

/-! ## The arc and its reflection -/

theorem arcHeight_neg (u : ℝ) : arcHeight (-u) = arcHeight u := by
  simp [arcHeight]

theorem arcHeight_sq {u : ℝ} (hu : u ^ 2 < 1) : arcHeight u ^ 2 = 1 - u ^ 2 :=
  Real.sq_sqrt (by linarith)

/-- `h'(u) = −u / √(1 − u²)`. -/
theorem deriv_arcHeight {u : ℝ} (hu : u ^ 2 < 1) : deriv arcHeight u = -u / arcHeight u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_sub 1
  have h2 := h1.sqrt (by linarith)
  rw [show arcHeight = fun y : ℝ ↦ √(1 - y ^ 2) from rfl, h2.deriv]
  have hpos : 0 < √(1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
  field_simp

theorem deriv_arcHeight_neg {u : ℝ} (hu : u ^ 2 < 1) :
    deriv arcHeight (-u) = -deriv arcHeight u := by
  rw [deriv_arcHeight (by simpa using hu), deriv_arcHeight hu, arcHeight_neg]
  ring

/-- On the arc, `z z̄ = 1`. -/
theorem arcPt_mul_conj {u : ℝ} (hu : u ^ 2 < 1) : arcPt u * conj (arcPt u) = 1 := by
  apply Complex.ext <;> simp [arcPt] <;> nlinarith [arcHeight_sq hu]

/-- **`S` reflects the arc**: `−1/z(u) = z(−u)`. -/
theorem arcPt_neg {u : ℝ} (hu : u ^ 2 < 1) : arcPt (-u) = -(arcPt u)⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right (arcPt_mul_conj hu)]
  apply Complex.ext <;> simp [arcPt, arcHeight_neg]

theorem ofComplex_arcPt_neg {u : ℝ} (hu : u ^ 2 < 1) :
    ofComplex (arcPt (-u)) = S • ofComplex (arcPt u) := by
  apply UpperHalfPlane.ext
  rw [ofComplex_apply_of_im_pos (arcPt_im_pos (by simpa using hu)), modular_S_smul,
    UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk, ofComplex_apply_of_im_pos (arcPt_im_pos hu),
    UpperHalfPlane.coe_mk, arcPt_neg hu, inv_neg]

/-- The unit-circle identity `(1 + h' i) z̄² = −(1 − h' i)`. -/
theorem arc_tangent_identity {u : ℝ} (hu : u ^ 2 < 1) :
    (1 + ((deriv arcHeight u : ℝ) : ℂ) * I) * conj (arcPt u) ^ 2 =
      -(1 - ((deriv arcHeight u : ℝ) : ℂ) * I) := by
  have hpos := arcHeight_pos hu
  have hsq := arcHeight_sq hu
  rw [deriv_arcHeight hu]
  apply Complex.ext <;> simp [arcPt, pow_two] <;> field_simp
  · linear_combination (-1 : ℝ) * hsq
  · linear_combination (-u) * hsq

/-- `Φ_f` is continuous on the upper half-plane. -/
theorem continuousOn_Phi (f : CuspForm 𝒮ℒ k) :
    ContinuousOn (Phi w f) {z : ℂ | 0 < z.im} := by
  have hA : ∀ m : ℕ, ContinuousOn (rayMoment f m) {z : ℂ | 0 < z.im} := fun m z hz ↦
    (hasDerivAt_rayMoment f one_pos one_mem_strictPeriods_SL m hz).continuousAt.continuousWithinAt
  have h : Phi w f = fun z ↦ ∑ j : Fin (w + 1), (-1 : ℂ) ^ (w - j : ℕ) * (w.choose j : ℂ) *
      rayMoment f (w - j) z * conj z ^ (j : ℕ) := funext (Phi_eq_sum f)
  rw [h]
  exact continuousOn_finsetSum _ fun j _ ↦ ((continuousOn_const.mul (hA _)).mul
    ((Complex.continuous_conj.pow _).continuousOn))

/-- `G` is continuous on the upper half-plane. -/
theorem continuousOn_boundaryG (f g : CuspForm 𝒮ℒ k) :
    ContinuousOn (boundaryG w f g) {z : ℂ | 0 < z.im} := by
  have hg : ContinuousOn (fun z ↦ g (ofComplex z)) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo g)).continuousOn
  exact (continuousOn_Phi f).neg.mul (Complex.continuous_conj.comp_continuousOn hg)

theorem intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- Conjugating the coefficients of a binary form conjugates its values. -/
theorem eval_binaryConj (P : homogeneousSubmodule (Fin 2) ℂ w) (x : ℂ) :
    eval ![conj x, 1] (binaryConj w P : MvPolynomial (Fin 2) ℂ) =
      conj (eval ![x, 1] (P : MvPolynomial (Fin 2) ℂ)) := by
  have hv : (![conj x, 1] : Fin 2 → ℂ) = fun i ↦ conj ((![x, 1] : Fin 2 → ℂ) i) := by
    ext i
    fin_cases i <;> simp
  rw [coe_binaryConj, hv, eval_cmap]

/-- **The reflection of an arc integral**, for any `G` with the law
`G(−1/z) = z̄² (G(z) + Q(z̄, 1) conj(g(z)))` under `S`: along the whole arc from `ρ` to `ρ + 1`,

`∫ G dz̄ = −conj ∫_ρ^i g(z) Q̄(z, 1) dz`,

with `Q̄` the form `Q` with conjugated coefficients. -/
theorem integral_bottom_eq_of_S {G : ℂ → ℂ} (g : ℍ → ℂ) (Q : homogeneousSubmodule (Fin 2) ℂ w)
    (hGc : ContinuousOn G {z : ℂ | 0 < z.im})
    (hGS : ∀ z : ℍ, G ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (G z +
      eval ![conj (z : ℂ), 1] (Q : MvPolynomial (Fin 2) ℂ) * conj (g z))) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
        (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G (arcPt u) =
      -conj (∫ u in (-(1 / 2) : ℝ)..0, g (ofComplex (arcPt u)) *
        aeval ![arcPt u, 1] (binaryConj w Q : MvPolynomial (Fin 2) ℂ) *
          (1 + ((deriv arcHeight u : ℝ) : ℂ) * I)) := by
  set ψ : ℝ → ℂ := fun u ↦ (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G (arcPt u)
    with hψ
  have hI : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), u ^ 2 < 1 := fun u hu ↦ sq_lt_one_of_mem_Icc hu
  have hcont : ContinuousOn ψ (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have hd : ContinuousOn (deriv arcHeight) (Icc (-(1 / 2) : ℝ) (1 / 2)) := fun u hu ↦
      (hasDerivAt_deriv_arcHeight (hI u hu)).continuousAt.continuousWithinAt
    refine (continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hd).mul
      continuousOn_const)).mul ?_
    exact hGc.comp continuous_arcPt.continuousOn fun u hu ↦ arcPt_im_pos (hI u hu)
  have hsub1 : Icc (-(1 / 2) : ℝ) 0 ⊆ Icc (-(1 / 2)) (1 / 2) :=
    Icc_subset_Icc le_rfl (by norm_num)
  have hsub2 : Icc (0 : ℝ) (1 / 2) ⊆ Icc (-(1 / 2)) (1 / 2) :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hint1 : IntervalIntegrable ψ MeasureTheory.volume (-(1 / 2)) 0 :=
    (hcont.mono hsub1).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable ψ MeasureTheory.volume 0 (1 / 2) :=
    (hcont.mono hsub2).intervalIntegrable_of_Icc (by norm_num)
  have hint3 : IntervalIntegrable (fun u ↦ ψ (-u)) MeasureTheory.volume (-(1 / 2)) 0 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact hcont.comp continuous_neg.continuousOn fun u hu ↦ by
      simp only [mem_Icc] at hu ⊢
      constructor <;> linarith [hu.1, hu.2]
  -- split at `0` and reflect the right half
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hrefl : ∫ u in (0 : ℝ)..(1 / 2), ψ u = ∫ u in (-(1 / 2) : ℝ)..0, ψ (-u) := by
    rw [intervalIntegral.integral_comp_neg]
    simp only [neg_zero, neg_neg]
  rw [hrefl, ← intervalIntegral.integral_add hint1 hint3, ← intervalIntegral_conj,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hu
  have hu1 : u ^ 2 < 1 := hI u (hsub1 hu)
  set z : ℍ := ofComplex (arcPt u) with hz
  have hzc : (z : ℂ) = arcPt u := by rw [hz, ofComplex_apply_of_im_pos (arcPt_im_pos hu1)]
  have hGS' : G (arcPt (-u)) = conj (arcPt u) ^ 2 * (G (arcPt u) +
      eval ![conj (arcPt u), 1] (Q : MvPolynomial (Fin 2) ℂ) * conj (g z)) := by
    have h := hGS z
    rw [← ofComplex_arcPt_neg hu1, hzc] at h
    rw [← h, ofComplex_apply_of_im_pos (arcPt_im_pos (by simpa using hu1))]
  have hconj : aeval ![arcPt u, 1] (binaryConj w Q : MvPolynomial (Fin 2) ℂ) =
      conj (eval ![conj (arcPt u), 1] (Q : MvPolynomial (Fin 2) ℂ)) := by
    change eval ![arcPt u, 1] _ = _
    rw [← eval_binaryConj, conj_conj]
  simp only [hψ]
  rw [hGS', deriv_arcHeight_neg hu1, hconj]
  have ht := arc_tangent_identity hu1
  simp only [map_mul, map_add, map_one, Complex.conj_ofReal, conj_I, conj_conj]
  push_cast
  linear_combination (G (arcPt u) +
    eval ![conj (arcPt u), 1] (Q : MvPolynomial (Fin 2) ℂ) * conj (g z)) * ht

/-- **The reflection of the arc integral** for the boundary form `G = −Φ_f ḡ`. Along the whole
arc from `ρ` to `ρ + 1`,

`∫ G dz̄ = −conj ∫_ρ^i g(z) r̄_f(z, 1) dz`. -/
theorem integral_bottom_eq (hk : k = w + 2) (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
        (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * boundaryG w f g (arcPt u) =
      -conj (∫ u in (-(1 / 2) : ℝ)..0, g (ofComplex (arcPt u)) *
        aeval ![arcPt u, 1] (binaryConj w (periodPolynomial hk f) : MvPolynomial (Fin 2) ℂ) *
          (1 + ((deriv arcHeight u : ℝ) : ℂ) * I)) :=
  integral_bottom_eq_of_S g _ (continuousOn_boundaryG f g) (boundaryG_S hk hw f g)

/-- **The bottom of the fundamental domain**, for any `G` with the law
`G(−1/z) = z̄² (G(z) + Q(z̄, 1) conj(g(z)))` under `S`, where `Q̄ ∈ W_w`:
`6 ∫_arc G dz̄ = conj {Q̄, r_g}`. -/
theorem six_mul_integral_bottom_of_S (hk : k = w + 2) (hw : Even w) {G : ℂ → ℂ}
    (g : CuspForm 𝒮ℒ k) (Q : homogeneousSubmodule (Fin 2) ℂ w)
    (hQ : binaryConj w Q ∈ periodPolynomials ℂ w)
    (hGc : ContinuousOn G {z : ℂ | 0 < z.im})
    (hGS : ∀ z : ℍ, G ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (G z +
      eval ![conj (z : ℂ), 1] (Q : MvPolynomial (Fin 2) ℂ) * conj (g z))) :
    6 * ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
        (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G (arcPt u) =
      conj (bracket ℂ w (binaryConj w Q) (periodPolynomial hk g)) := by
  rw [integral_bottom_eq_of_S g Q hGc hGS, mul_neg, ← map_ofNat (starRingEnd ℂ) 6, ← map_mul,
    six_mul_integral_arc hk hw g hQ, map_neg, neg_neg]

/-- **The bottom of the fundamental domain**: `6 ∫_arc G dz̄ = conj {r̄_f, r_g}`. -/
theorem six_mul_integral_bottom (hk : k = w + 2) (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    6 * ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
        (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * boundaryG w f g (arcPt u) =
      conj (bracket ℂ w (binaryConj w (periodPolynomial hk f)) (periodPolynomial hk g)) :=
  six_mul_integral_bottom_of_S hk hw g _
    (binaryConj_mem_periodPolynomials (periodPolynomial hk f).2) (continuousOn_boundaryG f g)
    (boundaryG_S hk hw f g)

end TauTrack.Haberland
