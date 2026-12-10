module

public import TauTrack.LatticeLadder.RungForms
public import TauTrack.ElevenFunctionalEquation.CentralValue
public import TauTrack.GaussianSurface.H2Package
public import TauTrack.ExteriorBridge.SmallPowers


/-!
# The shape of Tate's conjecture for `E_i × E_i`

`GaussianSurface/H2Package.lean` writes the `L`-function of `H²(E_i × E_i)` over `ℚ` as
`ζ(s − 1)³ · L(χ₋₄, s − 1) · L(η(4z)⁶, s)` and proves that the first two factors have a pole of
order exactly `3` at `s = 2`. Tate's conjecture predicts that this order equals the rank of the
algebraic classes defined over `ℚ`: those of `E × 0`, `0 × E` and the diagonal. The missing input
was `L(η(4z)⁶, 2) ≠ 0`, where `s = 2` is the edge of absolute convergence.

This file supplies that input by positivity, not by a nonvanishing theorem on the edge. On the
imaginary axis `η(it)` is real and nonzero, so `η(4it)⁶ > 0`. Mathlib writes the completed
`L`-function of a cusp form as the Mellin transform `Λ(f, s) = ∫₀^∞ f(it) t^{s−1} dt`, which
converges for every `s`. For real `σ > 0` this is the integral of a positive function, and
`L = Λ · 2/Γ_ℂ`, where `Γ_ℂ(σ) > 0`. So `L(η(4z)⁶, σ) > 0` for every real `σ > 0`
(`L_eta16Form_ofReal_pos`). This covers the edge `σ = 2` and the centre `σ = 3/2`.

The same argument works for any cusp form that is positive on the imaginary axis
(`L_ofReal_pos_of_imagAxis`). Eta products are the natural source of such forms.

## Main results

* `L_ofReal_pos_of_imagAxis`: a cusp form that is positive on `iℝ_{>0}` has `L(f, σ) > 0` for
  every real `σ > 0`.
* `L_eta16Form_ofReal_pos`, `L_eta16Form_two_ne_zero`, `L_eta16Form_central_ne_zero`.
* `LSeries_rungCoeff_two_eq_L`: the lattice Dirichlet series of S56 is Mathlib's `L(η(4z)⁶, s)`
  on `Re s > 2` (S56 has `Re s > 5/2`; the rest by the identity theorem).
* `LH2`, the continued `L(H², s)`, and `LSeries_h2Fun_eq_LH2` (on `Re s > 2`).
* `hasPoleOfOrder_LH2`: **`L(H²(E_i × E_i), s)` has a pole of order exactly `3` at `s = 2`.**
* `tate_shape_gauss`: over `ℚ(i)` the analogous product has a pole of order `4`, and `4` is the
  dimension of the rational `(1, 1)` classes (S52).

## Status (29 Nov 2026)

* Proved: everything above, with the standard axioms only.
* Closed in `GaussianSurface/GaloisTate.lean` (29 Nov 2026, night): base change to `ℚ(i)` as a theorem
  (`LH2_mul_LH2tw`, with `η(4z)⁶ ⊗ χ₋₄ = η(4z)⁶` proved and the ramified factor `1 − 2^{1−s}`
  explicit), and the Galois side: Frobenius on `NS` is `diag(χ₋₄(p), 1, 1, 1)`, its invariants have
  rank `3`, and the pole order equals that rank (`tate_EiEi_rat`).
* Not formalised: étale cohomology and the cycle class map. `H²` here means the Künneth local
  factor (`h2CharPoly`), as in `GaussianSurface/H2Package.lean`.
* The positivity route needs a form that is positive on the imaginary axis. Other forms need another
  argument, such as Hecke's nonvanishing on the edge (not in Mathlib or TauCeti).

S62 stage (f) (the unpublished plan of S62).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.GaussianSurface

/-- **A cusp form that is positive on the imaginary axis has `L(f, σ) > 0` for every real
`σ > 0`.** `Λ(σ) = ∫₀^∞ f(it) t^{σ−1} dt` is the integral of a positive function (Mathlib's
`CuspForm.Λ_eq_mellin`, convergent everywhere by `IsStrongFEPair.hasMellin`), and
`L = Λ · 2/Γ_ℂ(σ)` with `Γ_ℂ(σ) = 2(2π)^{−σ}Γ(σ) > 0`. -/
theorem L_ofReal_pos_of_imagAxis {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (hk : 0 < k) (f : CuspForm Γ k) (g : ℝ → ℝ)
    (hfg : ∀ t : ℝ, 0 < t → f (ofComplex (I * t)) = (g t : ℂ)) (hg : ∀ t : ℝ, 0 < t → 0 < g t)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L hk f σ = r := by
  have hM := (CuspForm.isStrongFEPair hk f).hasMellin (σ : ℂ)
  have hpt : ∀ t : ℝ, 0 < t → (t : ℂ) ^ ((σ : ℂ) - 1) • (ModularForm.weakFEPair hk f).f t =
      (((t ^ (σ - 1) * g t : ℝ)) : ℂ) := by
    intro t ht
    rw [ModularForm.weakFEPair_f, hfg t ht, smul_eq_mul, ofReal_mul,
      ofReal_cpow ht.le, ofReal_sub, ofReal_one]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * g t) (Ioi 0) := by
    have h := hM.1
    rw [MellinConvergent] at h
    have h' : IntegrableOn (fun t : ℝ ↦ (((t ^ (σ - 1) * g t : ℝ)) : ℂ)) (Ioi 0) :=
      h.congr_fun (fun t ht ↦ hpt t ht) measurableSet_Ioi
    simpa using h'.re
  have hI : 0 < ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * g t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        (mul_pos (Real.rpow_pos_of_pos ht _) (hg t ht)).le) hint]
    refine lt_of_lt_of_le (by simp) (measure_mono (s := Ioi (0 : ℝ)) fun t (ht : 0 < t) ↦
      ⟨(mul_pos (Real.rpow_pos_of_pos ht _) (hg t ht)).ne', ht⟩)
  have hΛ : ModularForm.Λ hk f σ = ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * g t : ℝ) : ℂ) := by
    rw [show ModularForm.Λ hk f σ = (ModularForm.weakFEPair hk f).Λ σ from rfl, ← hM.2, mellin,
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hpt t ht
  have hG : Gammaℂ (σ : ℂ) = ((2 * (2 * π) ^ (-σ) * Real.Gamma σ : ℝ) : ℂ) := by
    rw [Gammaℂ_def, Complex.Gamma_ofReal, ofReal_mul, ofReal_mul,
      ofReal_cpow (by positivity), ofReal_neg]
    push_cast; ring
  have hGpos : 0 < 2 * (2 * π) ^ (-σ) * Real.Gamma σ := by
    have := Real.Gamma_pos_of_pos hσ
    positivity
  refine ⟨(∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * g t) * (2 / (2 * (2 * π) ^ (-σ) * Real.Gamma σ)),
    by positivity, ?_⟩
  rw [ModularForm.L_apply_of_ne_zero _ _ (by exact_mod_cast hσ.ne'), hΛ, hG]
  push_cast
  ring

/-! ### The Tate pole, parameterised

One theorem for every surface of the shape `ζ(s − 1)^a · L(χ, s − 1)^b · L(f, s)^c`: a pole of
order exactly `a` at `s = 2` whenever `χ ≠ 1` and the cusp form `f` is positive on the imaginary
axis. The poles of `E_i × E_i` (below) and `E_ρ × E_ρ` (`Zeta12/TatePoleRho.lean`) are instances. -/

open TauTrack.TatePoles Filter Topology in
/-- **`ζ(s − w)^a` gives a pole of order `a` at `s = w + 1`** against any factor `G` that is
continuous and nonzero there. -/
theorem hasPoleOfOrder_zeta_sub_pow_mul {G : ℂ → ℂ} {w : ℂ} (hG : ContinuousAt G (w + 1))
    (hG0 : G (w + 1) ≠ 0) (a : ℕ) :
    HasPoleOfOrder (fun s ↦ riemannZeta (s - w) ^ a * G s) (w + 1) a := by
  have e : (1 : ℂ) + w = w + 1 := add_comm _ _
  have h1 : HasPoleOfOrder (fun s ↦ riemannZeta s ^ a * G (s + w)) 1 a := by
    refine ⟨G (1 + w), by rwa [e], ?_⟩
    have hc : ContinuousAt (fun s ↦ G (s + w)) 1 :=
      ContinuousAt.comp (g := G) (by rwa [e]) (continuous_id.add continuous_const).continuousAt
    have := (riemannZeta_residue_one.pow a).mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
    rw [one_pow, one_mul] at this
    refine this.congr' (Eventually.of_forall fun s ↦ ?_)
    simp only [mul_pow, mul_assoc]
  have h2 := h1.comp_sub w
  rw [e] at h2
  simpa only [sub_add_cancel] using h2

open TauTrack.TatePoles in
/-- **The algebraic part**: for a nontrivial Dirichlet character `χ`,
`ζ(s − w)^a L(χ, s − w)^b G(s)` has a pole of order exactly `a` at `s = w + 1`, since
`L(χ, 1) ≠ 0` (Dirichlet). -/
theorem hasPoleOfOrder_zeta_sub_pow_mul_LFunction {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {G : ℂ → ℂ} {w : ℂ} (hG : ContinuousAt G (w + 1)) (hG0 : G (w + 1) ≠ 0)
    (a b : ℕ) :
    HasPoleOfOrder (fun s ↦ riemannZeta (s - w) ^ a * χ.LFunction (s - w) ^ b * G s) (w + 1)
      a := by
  have hχc : ContinuousAt (fun s ↦ χ.LFunction (s - w) ^ b) (w + 1) :=
    (((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      (continuous_sub_right w)).pow b).continuousAt
  have hχ0 : χ.LFunction (w + 1 - w) ^ b ≠ 0 := by
    rw [add_sub_cancel_left]
    exact pow_ne_zero _ (DirichletCharacter.LFunction_apply_one_ne_zero hχ)
  have h := hasPoleOfOrder_zeta_sub_pow_mul (hχc.mul hG) (mul_ne_zero hχ0 hG0) a
  simpa only [mul_assoc, Pi.mul_apply, Pi.pow_apply] using h

open TauTrack.TatePoles in
/-- **The Tate pole, parameterised over the weight**: if `χ ≠ 1` and the cusp form `f` is positive
on the imaginary axis, then `ζ(s − w)^a L(χ, s − w)^b L(f, s)^c` has a pole of order exactly `a`
at `s = w + 1`, for every real `w > −1`. The transcendental factor is nonzero there by positivity
(`L_ofReal_pos_of_imagAxis`). -/
theorem hasPoleOfOrder_tateShape {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 < k) (f : CuspForm Γ k)
    (g : ℝ → ℝ) (hfg : ∀ t : ℝ, 0 < t → f (ofComplex (I * t)) = (g t : ℂ))
    (hg : ∀ t : ℝ, 0 < t → 0 < g t) {w : ℝ} (hw : 0 < w + 1) (a b c : ℕ) :
    HasPoleOfOrder (fun s ↦ riemannZeta (s - w) ^ a * χ.LFunction (s - w) ^ b *
      ModularForm.L hk f s ^ c) ((w : ℂ) + 1) a := by
  obtain ⟨r, hr, hL⟩ := L_ofReal_pos_of_imagAxis hk f g hfg hg hw
  have hL0 : ModularForm.L hk f ((w : ℂ) + 1) ^ c ≠ 0 := by
    have e : ((w + 1 : ℝ) : ℂ) = (w : ℂ) + 1 := by push_cast; ring
    rw [← e, hL]
    exact pow_ne_zero _ (by exact_mod_cast hr.ne')
  have h := hasPoleOfOrder_zeta_sub_pow_mul_LFunction hχ
    ((CuspForm.differentiable_L hk f).continuous.pow c).continuousAt hL0 a b
  simpa only [mul_assoc, Pi.mul_apply, Pi.pow_apply] using h

open TauTrack.TatePoles in
/-- **The Tate pole of a CM surface** (`H²`, weight `w = 1`): `ζ(s − 1)^a L(χ, s − 1)^b L(f, s)^c`
has a pole of order exactly `a` at `s = 2` when `χ ≠ 1` and `f(it) > 0`. For `E × E` with `E` of
CM by `𝓞_K`, `a = 3` (the curves `E × 0`, `0 × E`, `Δ`), `b = 1` (the graph of the CM unit, defined
over `K`), `χ = χ_K`, and `f` the weight-3 CM form; over `K`, `a = b = 4` and `c = 2`. -/
theorem hasPoleOfOrder_cmH2 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 < k) (f : CuspForm Γ k)
    (g : ℝ → ℝ) (hfg : ∀ t : ℝ, 0 < t → f (ofComplex (I * t)) = (g t : ℂ))
    (hg : ∀ t : ℝ, 0 < t → 0 < g t) (a b c : ℕ) :
    HasPoleOfOrder (fun s ↦ riemannZeta (s - 1) ^ a * χ.LFunction (s - 1) ^ b *
      ModularForm.L hk f s ^ c) 2 a := by
  have h := hasPoleOfOrder_tateShape hχ hk f g hfg hg (w := 1) (by norm_num) a b c
  rw [Complex.ofReal_one, one_add_one_eq_two] at h
  exact h

/-- `η(4z)⁶` on the imaginary axis: `η(4it)⁶ = (Re η(4it))⁶ > 0`. -/
theorem eta16Form_imagAxis {t : ℝ} (ht : 0 < t) :
    TauTrack.LatticeLadder.eta16Form (ofComplex (I * t)) =
      (((ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re ^ 6 : ℝ) : ℂ) := by
  have h4 : (0 : ℝ) < 4 * t := by positivity
  rw [TauTrack.LatticeLadder.eta16Form_apply, ofComplex_apply_of_im_pos (by simpa using ht), ofReal_pow,
    eta_I_mul_re h4]
  congr 2
  push_cast; ring

theorem eta16_re_pow_pos {t : ℝ} (ht : 0 < t) :
    0 < (ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re ^ 6 := by
  have h4 : (0 : ℝ) < 4 * t := by positivity
  have hne : ModularForm.eta (I * ((4 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h4)
  have hre : (ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re ≠ 0 := fun h ↦
    hne (by rw [← eta_I_mul_re h4, h, ofReal_zero])
  exact Even.pow_pos (by decide) hre

/-- **`L(η(4z)⁶, σ) > 0` for every real `σ > 0`**: in particular at the edge `s = 2` and at the
centre `s = 3/2`. -/
theorem L_eta16Form_ofReal_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form σ = r :=
  L_ofReal_pos_of_imagAxis _ TauTrack.LatticeLadder.eta16Form _ (fun _ ht ↦ eta16Form_imagAxis ht)
    (fun _ ht ↦ eta16_re_pow_pos ht) hσ

theorem L_eta16Form_two_ne_zero :
    ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form 2 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := L_eta16Form_ofReal_pos (σ := 2) (by norm_num)
  have : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [this] at h
  rw [h]; exact_mod_cast hr.ne'

/-! ### The full `L`-function of `H²` and its pole -/

/-- **The central value** `L(η(4z)⁶, 3/2) ≠ 0`, by the same positivity. -/
theorem L_eta16Form_central_ne_zero :
    ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form (3 / 2) ≠ 0 := by
  obtain ⟨r, hr, h⟩ := L_eta16Form_ofReal_pos (σ := 3 / 2) (by norm_num)
  have : (((3 / 2 : ℝ)) : ℂ) = 3 / 2 := by push_cast; ring
  rw [this] at h
  rw [h]; exact_mod_cast hr.ne'


theorem LSeries_rungCoeff_two_eq_L_of_five_half {s : ℂ} (hs : 5 / 2 < s.re) :
    LSeries (TauTrack.LatticeLadder.rungICoeff 2) s = ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s := by
  have h := (TauTrack.LatticeLadder.hasSum_L_rungI_two hs).div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  refine (LSeriesHasSum.LSeries_eq ?_)
  unfold LSeriesHasSum
  convert h using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
    simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn, TauTrack.LatticeLadder.rungICoeff, ← TauTrack.LatticeLadder.two_mul_rungFun]
    push_cast
    ring

open Filter Topology in
/-- **S56's lattice series is Mathlib's `L`-function of the cusp form `η(4z)⁶`** on the whole
half-plane `Re s > 2` of absolute convergence. Both sides are analytic there, they agree on
`Re s > 5/2` (S56), and the half-plane is connected. -/
theorem LSeries_rungCoeff_two_eq_L {s : ℂ} (hs : 2 < s.re) :
    LSeries (TauTrack.LatticeLadder.rungICoeff 2) s = ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s := by
  have hab : LSeries.abscissaOfAbsConv (TauTrack.LatticeLadder.rungICoeff 2) ≤ (2 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      rungCoeff_two_summable (by simpa using hy)
  have hf : AnalyticOnNhd ℂ (LSeries (TauTrack.LatticeLadder.rungICoeff 2)) {s : ℂ | 2 < s.re} :=
    (LSeries_analyticOnNhd _).mono fun z (hz : 2 < z.re) ↦
      lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr hz)
  have hg : AnalyticOnNhd ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form)
      {s : ℂ | 2 < s.re} := fun z _ ↦ TauTrack.LatticeLadder.differentiable_L_rungI_two.analyticAt z
  have h3 : LSeries (TauTrack.LatticeLadder.rungICoeff 2) =ᶠ[𝓝 (3 : ℂ)]
      ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (3 : ℂ) ∈ {b : ℂ | (5 / 2 : ℝ) < b.re} by norm_num)] with z hz
    exact LSeries_rungCoeff_two_eq_L_of_five_half hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 2).isPreconnected
    (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by norm_num) h3 hs

/-- **The `L`-function of `H²(E_i × E_i)`, continued**:
`ζ(s − 1)³ · L(χ₋₄, s − 1) · L(η(4z)⁶, s)`, with Mathlib's `ζ`, Dirichlet `L` and entire `L` of the
cusp form. -/
noncomputable def LH2 (s : ℂ) : ℂ :=
  riemannZeta (s - 1) ^ 3 * chiFour.LFunction (s - 1) *
    ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s

/-- `LH2` continues the Dirichlet series of `h2Fun`. -/
theorem LSeries_h2Fun_eq_LH2 {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2Fun n : ℂ)) s = LH2 s := by
  rw [LSeries_h2Fun hs, LH2, LSeries_rungCoeff_two_eq_L hs]

open TauTrack.TatePoles Filter Topology in
/-- **The shape of Tate's conjecture for `E_i × E_i` over `ℚ`**: `L(H², s)` has a pole of order
exactly `3` at `s = 2`. The three curves `E × 0`, `0 × E`, `Δ` give `ζ(s − 1)³`; the graph of `i`
gives `L(χ₋₄, s − 1)`, finite and nonzero at `s = 2`; and the transcendental part gives
`L(η(4z)⁶, 2) > 0`, because `η(4it)⁶ > 0` (`L_eta16Form_ofReal_pos`). -/
theorem hasPoleOfOrder_LH2 : HasPoleOfOrder LH2 2 3 := by
  have h := hasPoleOfOrder_cmH2 chiFour_ne_one (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form _
    (fun _ ht ↦ eta16Form_imagAxis ht) (fun _ ht ↦ eta16_re_pow_pos ht) 3 1 1
  convert h using 1
  funext s
  rw [LH2, pow_one, pow_one]

open TauTrack.TatePoles Filter Topology in
/-- **Over `ℚ(i)`: order `4`, the number of curves.** After base change to `ℚ(i)` all four curves are
defined, and the `L`-function of `H²` is `ζ_{ℚ(i)}(s − 1)⁴ · L(η(4z)⁶, s)²`. Its pole at `s = 2`
has order exactly `4`, and `4` is the dimension of the rational classes of type `(1, 1)` on
`E_i × E_i` (S52's `finrank_rationalHodge_Ei_two_one`). The base-change factorisation itself (the
twist of `η(4z)⁶` by `χ₋₄` is `η(4z)⁶`, a CM form) is the reading, not a theorem here. -/
theorem tate_shape_gauss :
    HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiFour.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s ^ 2) 2 4 ∧
      Module.finrank ℚ (TauTrack.ExteriorBridge.rationalHodge (TauTrack.ExteriorBridge.complexJ 2) 1) = 4 := by
  refine ⟨?_, TauTrack.ExteriorBridge.finrank_rationalHodge_Ei_two_one⟩
  have h := hasPoleOfOrder_cmH2 chiFour_ne_one (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form _
    (fun _ ht ↦ eta16Form_imagAxis ht) (fun _ ht ↦ eta16_re_pow_pos ht) 4 4 2
  convert h using 1
  funext s
  ring

end TauTrack.GaussianSurface
