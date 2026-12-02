module

public import TauTrack.Haberland.TopDecay
import Mathlib.Tactic

/-!
# The period polynomials of cusp forms are isotropic: `{r_f, r_g} = 0`

For level-one cusp forms `f`, `g` of weight `k = w + 2`, `w` even, with period polynomials `r_f`,
`r_g` (TauCeti's `periodPolynomial`),

**`{r_f, r_g} = 0`**   (`bracket_periodPolynomial_eq_zero`),

for the bracket `{P, Q} = ⟨P ∣ T − P ∣ T⁻¹, Q⟩` of `TauTrack.Cohomology.bracket`. This is the
holomorphic companion of Haberland's formula (Kohnen–Zagier, *Modular forms with rational
periods*, 1984, §1; from memory) and the first Hodge–Riemann relation for the Hodge structure of
`Cohomology/HodgeStructure.lean`: `H^{k−1,0}` is isotropic for the polarization.

## The proof

The same Stokes argument as for Haberland's formula, with the boundary form

`G(z) = −conj(Ψ_f(z) g(z))`,   `Ψ_f(z) = R^f_z(z, 1) = ∫_z^{i∞} f(τ) (z − τ)ʷ dτ`,

in place of `−Φ_f ḡ`. Now `Ψ_f g` is holomorphic, so the curl of `G dz̄` vanishes
(`curl_isoG`), and Green's theorem leaves only the boundary: the arc and the top edge.

* `Psi_T`, `Psi_S`: `Ψ_f(z + 1) = Ψ_f(z)` and `zʷ Ψ_f(−1/z) = Ψ_f(z) − r_f(z, 1)`; so `G` is
  `1`-periodic and `G(−1/z) = z̄² (G(z) + r̄_f(z̄, 1) ḡ(z))` (`isoG_S`), the law of the general arc
  reflection `six_mul_integral_bottom_of_S` with `Q = r̄_f`.
* `Psi_eq_rayEichler`: `Ψ_f = e_w`, the Eichler integral, bounded at `i∞`; so `G → 0` there and
  the top edge vanishes in the limit.

Hence `6 · 0 = conj {r_f, r_g}`.

Part of S31(b) and S34(c) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MvPolynomial MulOpposite OnePoint Matrix.SpecialLinearGroup ModularGroup Set Filter
  Asymptotics MeasureTheory
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate Topology Real Nat

namespace TauTrack.Haberland

variable {k : ℤ} {w : ℕ}

/-! ## The function `Ψ_f` -/

/-- `Ψ_f(z) = R^f_z(z, 1) = ∫_z^{i∞} f(τ) (z − τ)ʷ dτ`. -/
noncomputable def Psi (w : ℕ) (f : ℍ → ℂ) (z : ℂ) : ℂ :=
  eval ![z, 1] (eichlerForm w f z : MvPolynomial (Fin 2) ℂ)

/-- **`Ψ_f` is the Eichler integral** `e_w(z) = ∫_0^∞ f(z + it) (it)ʷ i dt` (for `w` even). -/
theorem Psi_eq_rayEichler (hw : Even w) (f : CuspForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    Psi w f z = rayEichler f w z := by
  have h1 : Psi w f z = eichlerFunctional w f z (linearFormPow ℂ w z 1) := by
    rw [Psi, eichlerForm, eval_binaryFormDual]
    rfl
  rw [h1, eichlerFunctional_eq_integral f one_pos one_mem_strictPeriods_SL hz, rayEichler]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [periodIntegrand_apply, coe_ofComplex_ray hz ht, coe_linearFormPow]
  simp only [map_pow, map_sub, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply,
    one_mul, mul_one]
  rw [show z - (z + t * I) = -(t * I) by ring, hw.neg_pow]

theorem hasDerivAt_Psi (hw : Even w) (f : CuspForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (Psi w f)
      (if w = 0 then -f (ofComplex z) else -(w : ℂ) * rayEichler f (w - 1) z) z := by
  have hU : upperSet ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  refine (hasDerivAt_rayEichler f one_pos one_mem_strictPeriods_SL w hz).congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  exact Psi_eq_rayEichler hw f hy

/-- **`Ψ_f` is `1`-periodic.** -/
theorem Psi_T (hk : k = w + 2) (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    Psi w f ((T • z : ℍ) : ℂ) = Psi w f z := by
  rw [Psi, eichlerForm_T hk, eval_sl_T_inv, Psi, modular_T_smul]
  simp

/-- **The law of `Ψ_f` under `S`**: `zʷ Ψ_f(−1/z) = Ψ_f(z) − r_f(z, 1)`. -/
theorem Psi_S (hk : k = w + 2) (hw : Even w) (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    (z : ℂ) ^ w * Psi w f ((S • z : ℍ) : ℂ) =
      Psi w f z - eval ![(z : ℂ), 1] (periodPolynomial hk f : MvPolynomial (Fin 2) ℂ) := by
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hS : ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]
  have hv : (![-1, ((S • z : ℍ) : ℂ)] : Fin 2 → ℂ) =
      (-(z : ℂ)⁻¹) • (![(z : ℂ), 1] : Fin 2 → ℂ) := by
    rw [hS]
    ext i
    fin_cases i <;> simp [hz]
  have hQ := (mem_homogeneousSubmodule w _).mp
    (eichlerForm w f z - (periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w)).2
  have hneg : (z : ℂ) * -(z : ℂ)⁻¹ = -1 := by
    rw [mul_neg, mul_inv_cancel₀ hz]
  rw [Psi, eichlerForm_S hk hw, eval_sl_S, hv, hQ.eval_smul, ← mul_assoc,
    ← mul_pow, hneg, hw.neg_one_pow, one_mul, Psi, Submodule.coe_sub, map_sub]

/-! ## The boundary form -/

/-- The boundary form `G(z) = −conj(Ψ_f(z) g(z))`: the conjugate of a holomorphic function. -/
noncomputable def isoG (w : ℕ) (f g : ℍ → ℂ) (z : ℂ) : ℂ :=
  -conj (Psi w f z * g (ofComplex z))

theorem differentiableOn_Psi_mul (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    DifferentiableOn ℂ (fun z ↦ Psi w f z * g (ofComplex z)) upperSet := by
  have h1 : DifferentiableOn ℂ (Psi w f) upperSet := fun _ hz ↦
    (hasDerivAt_Psi hw f hz).differentiableAt.differentiableWithinAt
  exact h1.mul (differentiableOn_g g)

/-- `G` is smooth on the upper half-plane. -/
theorem contDiffOn_isoG (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    ContDiffOn ℝ 1 (isoG w f g) upperSet := by
  have hU : IsOpen upperSet := isOpen_lt continuous_const Complex.continuous_im
  have ha : ContDiffOn ℂ 1 (fun z ↦ Psi w f z * g (ofComplex z)) upperSet :=
    (differentiableOn_Psi_mul hw f g).contDiffOn hU
  have hc : ContDiff ℝ 1 (fun z : ℂ ↦ -conj z) := (Complex.conjCLE.contDiff).neg
  exact hc.comp_contDiffOn (ha.restrict_scalars ℝ)

/-- **The curl of `G dz̄` vanishes**: `G` is antiholomorphic. -/
theorem curl_isoG (hw : Even w) (f g : CuspForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    -I * fderiv ℝ (isoG w f g) z 1 - fderiv ℝ (isoG w f g) z I = 0 := by
  have hU : upperSet ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have ha : DifferentiableAt ℂ (fun z ↦ Psi w f z * g (ofComplex z)) z :=
    (differentiableOn_Psi_mul hw f g).differentiableAt hU
  have h := curl_conj_mul (B := fun _ ↦ (-1 : ℂ)) ha (differentiableAt_const _)
  rw [deriv_const, mul_zero, mul_zero] at h
  have he : isoG w f g = fun y ↦ conj (Psi w f y * g (ofComplex y)) * (-1) := by
    funext y
    rw [isoG, mul_neg_one]
  rw [he]
  exact h

/-- `G` is continuous on the upper half-plane. -/
theorem continuousOn_isoG (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    ContinuousOn (isoG w f g) {z : ℂ | 0 < z.im} :=
  (contDiffOn_isoG hw f g).continuousOn

/-- **`G` is `1`-periodic.** -/
theorem isoG_T (hk : k = w + 2) (f g : CuspForm 𝒮ℒ k) (z : ℍ) :
    isoG w f g ((T • z : ℍ) : ℂ) = isoG w f g z := by
  rw [isoG, isoG, ofComplex_apply, ofComplex_apply, Psi_T hk]
  congr 3
  have h := congrFun (slash_SL_eq g T) z
  rw [ModularForm.SL_slash_apply] at h
  simpa [ModularGroup.coe_T, denom] using h

/-- **`G` under `S`**: `G(−1/z) = z̄² (G(z) + r̄_f(z̄, 1) conj(g(z)))`. -/
theorem isoG_S (hk : k = w + 2) (hw : Even w) (f g : CuspForm 𝒮ℒ k) (z : ℍ) :
    isoG w f g ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (isoG w f g z +
      eval ![conj (z : ℂ), 1] (binaryConj w (periodPolynomial hk f) : MvPolynomial (Fin 2) ℂ) *
        conj (g z)) := by
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hP := Psi_S hk hw f z
  have hPS : Psi w f ((S • z : ℍ) : ℂ) = ((z : ℂ) ^ w)⁻¹ * (Psi w f z -
      eval ![(z : ℂ), 1] (periodPolynomial hk f : MvPolynomial (Fin 2) ℂ)) := by
    rw [← hP, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]
  rw [isoG, isoG, ofComplex_apply, ofComplex_apply, hPS, cuspForm_S_smul hk g z,
    eval_binaryConj]
  have hcalc : ((z : ℂ) ^ w)⁻¹ * (Psi w f z -
      eval ![(z : ℂ), 1] (periodPolynomial hk f : MvPolynomial (Fin 2) ℂ)) *
        ((z : ℂ) ^ (w + 2) * g z) = (z : ℂ) ^ 2 * ((Psi w f z -
      eval ![(z : ℂ), 1] (periodPolynomial hk f : MvPolynomial (Fin 2) ℂ)) * g z) := by
    field_simp
    ring
  rw [hcalc]
  simp only [map_mul, map_sub, map_pow]
  ring

/-! ## The top edge -/

/-- **`G` vanishes at `i∞`**: `Ψ_f = e_w` is bounded there and `g → 0`. -/
theorem tendsto_isoG (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    Tendsto (fun τ : ℍ ↦ isoG w f g τ) atImInfty (𝓝 0) := by
  have hg : Tendsto (fun τ : ℍ ↦ g τ) atImInfty (𝓝 0) :=
    CuspFormClass.zero_at_infty g
  have hPsi : (fun τ : ℍ ↦ Psi w f τ) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    refine IsBigO.of_bound ‖((w ! : ℂ) / (-2 * π * I) ^ (w + 1))‖ ?_
    filter_upwards [eventually_norm_rayEichler_le f w] with τ hτ
    rw [Psi_eq_rayEichler hw f τ.im_pos, norm_one, mul_one]
    exact hτ
  have h : Tendsto (fun τ : ℍ ↦ Psi w f τ * g τ) atImInfty (𝓝 0) :=
    (hPsi.mul (isBigO_refl (fun τ : ℍ ↦ g τ) atImInfty)).trans_tendsto (by simpa using hg)
  have h' := ((continuous_conj.tendsto 0).comp h).neg
  rw [map_zero, neg_zero] at h'
  refine h'.congr fun τ ↦ ?_
  simp [isoG, ofComplex_apply]

/-! ## The isotropy -/

/-- **The period polynomials of cusp forms are isotropic for the bracket**:
`{r_f, r_g} = 0`. -/
theorem bracket_periodPolynomial_eq_zero (hk : k = w + 2) (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    bracket ℂ w (periodPolynomial hk f) (periodPolynomial hk g) = 0 := by
  subst hk
  set B := ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
    (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * isoG w f g (arcPt u) with hB
  -- Green on each truncated domain: the area term vanishes
  have hgreen : ∀ n : ℕ, B - topEdge (isoG w f g) n = 0 := by
    intro n
    rw [← green_of_periodic (c := fun _ ↦ 0) (contDiffOn_isoG hw f g)
      (fun _ hz ↦ curl_isoG hw f g hz) (isoG_T rfl f g) (Nat.cast_nonneg n)]
    simp
  have hlim : Tendsto (fun n : ℕ ↦ B - topEdge (isoG w f g) n) atTop (𝓝 (B - 0)) :=
    tendsto_const_nhds.sub ((tendsto_topEdge (tendsto_isoG hw f g)).comp
      tendsto_natCast_atTop_atTop)
  have hB0 : B = 0 := by
    have h := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hgreen n).symm) hlim
    rw [sub_zero] at h
    exact h.symm
  have h6 := six_mul_integral_bottom_of_S rfl hw g (binaryConj w (periodPolynomial rfl f))
    (by rw [show binaryConj w (binaryConj w (periodPolynomial rfl f) :
        homogeneousSubmodule (Fin 2) ℂ w) = periodPolynomial rfl f from
        binaryConjLin_involutive _]; exact (periodPolynomial rfl f).2)
    (continuousOn_isoG hw f g) (isoG_S rfl hw f g)
  rw [← hB, hB0, mul_zero,
    show binaryConj w (binaryConj w (periodPolynomial rfl f) :
      homogeneousSubmodule (Fin 2) ℂ w) = periodPolynomial rfl f from
      binaryConjLin_involutive _] at h6
  have h7 := congrArg conj h6
  rw [map_zero, conj_conj] at h7
  exact h7.symm

end TauTrack.Haberland
