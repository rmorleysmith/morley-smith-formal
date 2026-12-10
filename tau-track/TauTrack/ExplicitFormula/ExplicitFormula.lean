module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
import Mathlib.Tactic

/-!
# Weil's explicit formula for `ζ`: the named input, the Tate twist, positivity under RH (S75)

Weil's explicit formula (1952) pairs the zeros of `ξ` with the primes through a test function
`u ∈ C²_c(ℝ, ℂ)` and its bilateral transform `û(s) = ∫ u(x) e^{(s − 1/2)x} dx`:
`Σ_ρ m_ρ û(ρ) = û(0) + û(1) + (1/2π) ∫ û(1/2 + ir) K(r) dr
− Σ_m m^{−1/2} Λ(m) (u(log m) + u(−log m))`, with `K(r) = −log π + Re ψ(1/4 + ir/2)`.
For the Selberg class it is proved in Lean in PaperLib (DeepMind formal-papers):
`IsSelbergClass.weilExplicitFormula`
(`PaperLib/NumberTheory/SelbergClass/ExplicitFormula.lean:1039`), with
`isSelbergClass_riemannZeta`. PaperLib is not a dependency of this project, so the formula for
`ζ` is stated here as `ZetaExplicitFormula`. It is proved on our pin, from TauCeti's
Riesz formula, in `S75/ArchCompare.lean` (`zetaExplicitFormula`); results here take it as a
hypothesis only because that file imports this one.

The Riemann hypothesis enters only as a hypothesis (Mathlib's `RiemannHypothesis`).

## Main results

* `bilatFourier_mul_exp`: **the Tate twist** `u ↦ u·e^{wx}` shifts the transform, `û ↦ û(· + w)`.
* `bilatFourier_weilAdjoint`: for `ũ(x) = conj u(−x)`, `ũ^(s) = conj û(1 − s̄)`.
* `bilatFourier_weilConv`: the transform turns convolution into product.
* `bilatFourier_weilConv_weilAdjoint`: **on the critical line, `(u ⋆ ũ)^ = |û|²`**.
* `ExplicitFormulaFor`, `ZetaExplicitFormula`: the explicit-formula shape and the named input.
  Witnesses: the shape holds for the constant `L`-function `1` (`explicitFormulaFor_one`), and
  fails for a pole with no zeros and no primes (`not_explicitFormulaFor_pole_only`).
* `re_eq_half_of_zetaEntireCompletion_eq_zero`: under RH every zero of `ξ` is on `Re s = 1/2`.
* `zetaZeroSide_weilConv_nonneg`: **under RH the zero side of `u ⋆ ũ` is `Σ_ρ m_ρ |û(ρ)|² ≥ 0`**.
* `weil_positivity`: **E2. RH and E1 give `W(u ⋆ ũ) ≥ 0`**, `W` the pole, archimedean and prime
  side of the formula.

Classical: Weil (1952), Guinand (1948), Bombieri (2000); Rudnick–Sarnak (1996) for the Selberg
class form PaperLib proves.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory TauCeti.LFunctions
open scoped ComplexConjugate ComplexOrder

/-! ### The bilateral transform -/

/-- PaperLib's bilateral transform `û(s) = ∫ u(x) e^{(s − 1/2)x} dx`. -/
noncomputable def bilatFourier (u : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, u x * cexp ((s - 1 / 2) * x)

/-- **The Tate twist**: multiplying `u` by the character `e^{wx}` shifts the transform by `w`. -/
theorem bilatFourier_mul_exp (u : ℝ → ℂ) (w s : ℂ) :
    bilatFourier (fun x ↦ u x * cexp (w * x)) s = bilatFourier u (s + w) := by
  unfold bilatFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Weil's adjoint `ũ(x) = conj u(−x)`. -/
noncomputable def weilAdjoint (u : ℝ → ℂ) : ℝ → ℂ := fun x ↦ conj (u (-x))

/-- `ũ^(s) = conj û(1 − s̄)`. -/
theorem bilatFourier_weilAdjoint (u : ℝ → ℂ) (s : ℂ) :
    bilatFourier (weilAdjoint u) s = conj (bilatFourier u (1 - conj s)) := by
  unfold bilatFourier weilAdjoint
  rw [← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [neg_neg, map_mul, ← Complex.exp_conj, map_sub, map_one, Complex.conj_conj,
    Complex.conj_ofReal, map_div₀, map_ofNat, Complex.ofReal_neg]
  congr 2
  ring

/-- On the critical line `1 − s̄ = s`. -/
theorem one_sub_conj_of_re {s : ℂ} (h : s.re = 1 / 2) : 1 - conj s = s := by
  apply Complex.ext
  · simp [h]
    norm_num
  · simp

/-- The convolution `(u ⋆ v)(x) = ∫ u(t) v(x − t) dt`. -/
noncomputable def weilConv (u v : ℝ → ℂ) : ℝ → ℂ :=
  convolution u v (ContinuousLinearMap.mul ℝ ℂ) volume

/-- Twisting a convolution by a character: `(u ⋆ v)·e^{ax} = (u·e^{a·}) ⋆ (v·e^{a·})`. -/
theorem weilConv_mul_exp (u v : ℝ → ℂ) (a : ℂ) (x : ℝ) :
    weilConv u v x * cexp (a * x) =
      weilConv (fun t ↦ u t * cexp (a * t)) (fun t ↦ v t * cexp (a * t)) x := by
  simp only [weilConv, convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only
  have e : cexp (a * x) = cexp (a * t) * cexp (a * ((x - t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- **The transform turns convolution into product**, for continuous compactly supported `u, v`. -/
theorem bilatFourier_weilConv {u v : ℝ → ℂ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv : Continuous v) (hvs : HasCompactSupport v) (s : ℂ) :
    bilatFourier (weilConv u v) s = bilatFourier u s * bilatFourier v s := by
  unfold bilatFourier
  simp_rw [weilConv_mul_exp u v (s - 1 / 2)]
  have hi : ∀ w : ℝ → ℂ, Continuous w → HasCompactSupport w →
      Integrable (fun t : ℝ ↦ w t * cexp ((s - 1 / 2) * t)) :=
    fun w hw hws ↦ (hw.mul (by fun_prop)).integrable_of_hasCompactSupport hws.mul_right
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (hi u hu hus) (hi v hv hvs)

/-- **On the critical line, `(u ⋆ ũ)^ = |û|²`.** -/
theorem bilatFourier_weilConv_weilAdjoint {u : ℝ → ℂ} (hu : Continuous u)
    (hus : HasCompactSupport u) {s : ℂ} (h : s.re = 1 / 2) :
    bilatFourier (weilConv u (weilAdjoint u)) s = ((‖bilatFourier u s‖ ^ 2 : ℝ) : ℂ) := by
  have hv : Continuous (weilAdjoint u) :=
    Complex.continuous_conj.comp (hu.comp continuous_neg)
  have hvs : HasCompactSupport (weilAdjoint u) :=
    (hus.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))
  rw [bilatFourier_weilConv hu hus hv hvs, bilatFourier_weilAdjoint, one_sub_conj_of_re h,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem continuous_weilAdjoint {u : ℝ → ℂ} (hu : Continuous u) : Continuous (weilAdjoint u) :=
  Complex.continuous_conj.comp (hu.comp continuous_neg)

theorem hasCompactSupport_weilAdjoint {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    HasCompactSupport (weilAdjoint u) :=
  (hus.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))

/-- `u ⋆ ũ` is again a test function. -/
theorem contDiff_weilConv_weilAdjoint {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) : ContDiff ℝ 2 (weilConv u (weilAdjoint u)) :=
  hus.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hu
    ((continuous_weilAdjoint hu.continuous).locallyIntegrable)

theorem hasCompactSupport_weilConv_weilAdjoint {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    HasCompactSupport (weilConv u (weilAdjoint u)) :=
  hus.convolution (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_weilAdjoint hus)

/-! ### The three sides and the named input -/

/-- The zero side `Σ_ρ m_ρ û(ρ)` over the zeros of an entire `ξ`, multiplicities as analytic
orders (PaperLib's left-hand side). -/
noncomputable def zeroSide (ξ : ℂ → ℂ) (u : ℝ → ℂ) : ℂ :=
  ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier u ρ.1

/-- The prime side `Σ_m m^{−1/2} (a(m) u(log m) + b(m) u(−log m))` (PaperLib's, with
`a = Λ_F`, `b = conj Λ_F`). -/
noncomputable def primeSide (a b : ℕ → ℂ) (u : ℝ → ℂ) : ℂ :=
  ∑' m : ℕ, (a m / (m : ℂ) ^ (1 / 2 : ℂ) * u (Real.log m) +
    b m / (m : ℂ) ^ (1 / 2 : ℂ) * u (-Real.log m))

/-- **The explicit-formula shape** for an entire `ξ`, a polar functional, an archimedean
functional and prime coefficients `a, b`: for every `u ∈ C²_c`,
`Σ_ρ m_ρ û(ρ) = pole(u) + arch(u) − Σ_m m^{−1/2}(a(m) u(log m) + b(m) u(−log m))`. -/
def ExplicitFormulaFor (ξ : ℂ → ℂ) (pole arch : (ℝ → ℂ) → ℂ) (a b : ℕ → ℂ) : Prop :=
  ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
    zeroSide ξ u = pole u + arch u - primeSide a b u

/-- The archimedean kernel of `ζ`: `K(r) = −log π + Re ψ(1/4 + ir/2)`, written as PaperLib
writes it (`2 log Q + λ(ψ + ψ̄)` with `Q = π^{−1/2}`, `λ = 1/2`, `μ = 0`). -/
noncomputable def zetaArchKernel (r : ℝ) : ℂ :=
  -(Real.log Real.pi : ℂ) + (1 / 2 : ℂ) *
    (Complex.digamma (1 / 4 + Complex.I * (r : ℂ) / 2) +
      conj (Complex.digamma (1 / 4 + Complex.I * (r : ℂ) / 2)))

/-- The polar term of `ζ`: `û(0) + û(1)`, from the simple pole at `1` and its mirror at `0`. -/
noncomputable def zetaPoleSide (u : ℝ → ℂ) : ℂ := bilatFourier u 0 + bilatFourier u 1

/-- The archimedean term of `ζ`: `(1/2π) ∫ û(1/2 + ir) K(r) dr`. -/
noncomputable def zetaArchSide (u : ℝ → ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ)) *
    ∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) * zetaArchKernel r

/-- **E1 for `ζ`**: PaperLib's `IsSelbergClass.weilExplicitFormula` at `riemannZeta`. An
identity, which does not contain E2's conclusion; proved in `S75/ArchCompare.lean`
(`zetaExplicitFormula`). -/
def ZetaExplicitFormula : Prop :=
  ExplicitFormulaFor zetaEntireCompletion zetaPoleSide zetaArchSide
    (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
    (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ))

/-- Weil's functional `W(u)`: the right-hand side of the explicit formula for `ζ`. -/
noncomputable def weilFunctional (u : ℝ → ℂ) : ℂ :=
  zetaPoleSide u + zetaArchSide u -
    primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
      (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ)) u

/-! ### Witnesses for the named input -/

/-- **The shape can hold**: the constant `L`-function `1` (no zeros, no pole, conductor `1`, no
gamma factors, no primes; PaperLib's other proved member of the Selberg class). -/
theorem explicitFormulaFor_one :
    ExplicitFormulaFor (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro u _ _
  have : IsEmpty {ρ : ℂ // (fun _ : ℂ ↦ (1 : ℂ)) ρ = 0} := ⟨fun ρ ↦ one_ne_zero ρ.2⟩
  simp [zeroSide, primeSide]

/-- A non-negative, non-zero test function: a smooth bump. -/
theorem exists_testFunction_pos :
    ∃ u : ℝ → ℂ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧ (∀ x, 0 ≤ (u x).re ∧ (u x).im = 0) ∧
      u 0 = 1 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x ↦ (φ x : ℂ), ?_, ?_, fun x ↦ ⟨by simpa using φ.nonneg, by simp⟩, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := 2))
  · exact φ.hasCompactSupport.comp_left Complex.ofReal_zero
  · simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]

/-- **The shape is not vacuous**: a pole with no zeros and no primes violates it. The pole of `ζ`
must be balanced by zeros or primes. -/
theorem not_explicitFormulaFor_pole_only :
    ¬ ExplicitFormulaFor (fun _ ↦ 1) zetaPoleSide (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro h
  obtain ⟨u, hu, hus, hpos, h0⟩ := exists_testFunction_pos
  have e := h u hu hus
  have : IsEmpty {ρ : ℂ // (fun _ : ℂ ↦ (1 : ℂ)) ρ = 0} := ⟨fun ρ ↦ one_ne_zero ρ.2⟩
  simp only [zeroSide, tsum_empty, primeSide, zero_div, zero_mul, add_zero, tsum_zero,
    sub_zero] at e
  -- `û(0) + û(1) = ∫ u(x) (e^{−x/2} + e^{x/2}) dx > 0`
  have hc : Continuous u := hu.continuous
  set g : ℝ → ℝ := fun x ↦ (u x).re * (Real.exp (-(x / 2)) + Real.exp (x / 2)) with hg
  have hreal : zetaPoleSide u = ((∫ x, g x : ℝ) : ℂ) := by
    rw [zetaPoleSide, bilatFourier, bilatFourier, ← integral_add, ← integral_complex_ofReal]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hu' : u x = ((u x).re : ℂ) := Complex.ext (by simp) (by simp [(hpos x).2])
      simp only [hg]
      conv_lhs => rw [hu']
      push_cast
      have e1 : (0 - 1 / 2 : ℂ) * x = -(x / 2) := by ring
      have e2 : (1 - 1 / 2 : ℂ) * x = x / 2 := by ring
      rw [e1, e2]
      ring
    · exact (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hus.mul_right
    · exact (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hus.mul_right
  have hgc : Continuous g := by
    simp only [hg]
    exact (Complex.continuous_re.comp hc).mul (by fun_prop)
  have hgs : HasCompactSupport g :=
    (hus.comp_left (g := Complex.re) Complex.zero_re).mul_right
  have hpos' : 0 < ∫ x, g x := by
    refine hgc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgs (fun x ↦ ?_) (x := 0) ?_
    · exact mul_nonneg (hpos x).1 (by positivity)
    · simp [hg, h0]
  rw [hreal] at e
  exact (ne_of_gt hpos') (by exact_mod_cast e.symm)

/-! ### E2: the Riemann hypothesis, as a hypothesis, gives Weil positivity -/

/-- **Under RH every zero of `ξ` lies on the critical line.** The zeros of `ξ` lie in the open
strip (TauCeti), where they are zeros of `ζ`, not trivial ones. -/
theorem re_eq_half_of_zetaEntireCompletion_eq_zero (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : zetaEntireCompletion ρ = 0) : ρ.re = 1 / 2 := by
  have hstrip := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ
  have h0 : ρ ≠ 0 := fun h ↦ by simp [h] at hstrip
  have h1 : ρ ≠ 1 := fun h ↦ by simp [h] at hstrip
  rw [zetaEntireCompletion_eq_mul h0 h1] at hρ
  have hΛ : completedRiemannZeta ρ = 0 := by
    rcases mul_eq_zero.mp hρ with h | h
    · exact absurd h (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    · exact h
  have hζ : riemannZeta ρ = 0 := by rw [riemannZeta_def_of_ne_zero h0, hΛ, zero_div]
  exact (TauCeti.riemannHypothesis_iff_mem_Ioo.mp hRH) ρ hζ hstrip

/-- **Under RH the zero side of `u ⋆ ũ` is `Σ_ρ m_ρ |û(ρ)|²`, a non-negative real.** -/
theorem zetaZeroSide_weilConv_nonneg (hRH : RiemannHypothesis) {u : ℝ → ℂ}
    (hu : Continuous u) (hus : HasCompactSupport u) :
    0 ≤ zeroSide zetaEntireCompletion (weilConv u (weilAdjoint u)) := by
  have hterm : ∀ ρ : {ρ : ℂ // zetaEntireCompletion ρ = 0},
      (analyticOrderNatAt zetaEntireCompletion ρ.1 : ℂ) *
          bilatFourier (weilConv u (weilAdjoint u)) ρ.1 =
        (((analyticOrderNatAt zetaEntireCompletion ρ.1 : ℝ) * ‖bilatFourier u ρ.1‖ ^ 2 : ℝ) :
          ℂ) := fun ρ ↦ by
    rw [bilatFourier_weilConv_weilAdjoint hu hus
      (re_eq_half_of_zetaEntireCompletion_eq_zero hRH ρ.2)]
    push_cast
    ring
  rw [zeroSide, tsum_congr hterm, ← Complex.ofReal_tsum]
  exact Complex.zero_le_real.mpr (tsum_nonneg fun ρ ↦ by positivity)

/-- **E2. RH (a hypothesis) and E1 (the named input) give Weil positivity**: `W(u ⋆ ũ) ≥ 0` for
every test function `u`. -/
theorem weil_positivity (hRH : RiemannHypothesis) (hE1 : ZetaExplicitFormula) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    0 ≤ weilFunctional (weilConv u (weilAdjoint u)) := by
  have h := hE1 _ (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)
  rw [weilFunctional, ← h]
  exact zetaZeroSide_weilConv_nonneg hRH hu.continuous hus

/-! ### The Tate twist of the explicit formula -/

/-- Twisted test functions are test functions. -/
theorem contDiff_mul_exp {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (w : ℂ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ u x * cexp (w * x)) :=
  hu.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

theorem hasCompactSupport_mul_exp {u : ℝ → ℂ} (hus : HasCompactSupport u) (w : ℂ) :
    HasCompactSupport (fun x : ℝ ↦ u x * cexp (w * x)) :=
  hus.mul_right

/-- A compactly supported function vanishes beyond some radius. -/
theorem exists_eq_zero_of_lt_abs {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → u x = 0 := by
  obtain ⟨R, hR⟩ := hus.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have h := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  linarith

/-- **For a test function the prime side is a finite sum**: `u(±log m) = 0` for large `m`. -/
theorem summable_primeSide (a b : ℕ → ℂ) {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    Summable (fun m : ℕ ↦ a m / (m : ℂ) ^ (1 / 2 : ℂ) * u (Real.log m) +
      b m / (m : ℂ) ^ (1 / 2 : ℂ) * u (-Real.log m)) := by
  obtain ⟨R, hR⟩ := exists_eq_zero_of_lt_abs hus
  refine summable_of_ne_finset_zero (s := Finset.range (⌈Real.exp R⌉₊ + 1)) fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  have hm' : Real.exp R < m :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hm)
  have hlog : R < Real.log m := (Real.lt_log_iff_exp_lt ((Real.exp_pos R).trans hm')).mpr hm'
  rw [hR _ (hlog.trans_le (le_abs_self _)),
    hR _ (by rw [abs_neg]; exact hlog.trans_le (le_abs_self _))]
  simp

/-- **The prime side of a twisted test function**: `u ↦ u·e^{jx}` multiplies `a(m)` by `mʲ`
and `b(m)` by `m^{−j}`. -/
theorem primeSide_mul_exp (a b : ℕ → ℂ) (u : ℝ → ℂ) (j : ℕ) :
    primeSide a b (fun x ↦ u x * cexp ((j : ℂ) * x)) =
      primeSide (fun m ↦ a m * (m : ℂ) ^ j) (fun m ↦ b m / (m : ℂ) ^ j) u := by
  unfold primeSide
  refine tsum_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · beta_reduce
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have he : cexp ((j : ℂ) * (Real.log m : ℝ)) = (m : ℂ) ^ j := by
      rw [Complex.exp_natCast_mul, ← Complex.ofReal_exp, Real.exp_log hm0,
        Complex.ofReal_natCast]
    have he' : cexp ((j : ℂ) * ((-Real.log m : ℝ) : ℂ)) = ((m : ℂ) ^ j)⁻¹ := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, he]
    rw [he, he', div_eq_mul_inv (b m)]
    ring

/-- **The Tate twist of any explicit formula**: apply it to `u(x)e^{jx}`. The zeros move to
`ρ + j` and the prime coefficients become `a(m)mʲ` and `b(m)m⁻ʲ`. -/
theorem ExplicitFormulaFor.twist {ξ : ℂ → ℂ} {pole arch : (ℝ → ℂ) → ℂ} {a b : ℕ → ℂ}
    (h : ExplicitFormulaFor ξ pole arch a b) (j : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier u (ρ.1 + j) =
      pole (fun x ↦ u x * cexp ((j : ℂ) * x)) + arch (fun x ↦ u x * cexp ((j : ℂ) * x)) -
        primeSide (fun m ↦ a m * (m : ℂ) ^ j) (fun m ↦ b m / (m : ℂ) ^ j) u := by
  have h' := h _ (contDiff_mul_exp hu j) (hasCompactSupport_mul_exp hus j)
  simp only [zeroSide, bilatFourier_mul_exp, primeSide_mul_exp] at h'
  exact h'

/-- **E1 for `ζ(s − j)`, by the Tate twist**: `ExplicitFormulaFor.twist` at `ζ`. The zeros
move to `ρ + j`, the poles to `j, j + 1`, and the prime coefficients become `Λ(m) m^{±j}`. -/
theorem zetaExplicitFormula_twist (hE1 : ZetaExplicitFormula) (j : ℕ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∑' ρ : {ρ : ℂ // zetaEntireCompletion ρ = 0},
        (analyticOrderNatAt zetaEntireCompletion ρ.1 : ℂ) * bilatFourier u (ρ.1 + j) =
      bilatFourier u j + bilatFourier u (j + 1) +
        zetaArchSide (fun x ↦ u x * cexp ((j : ℂ) * x)) -
        primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ j)
          (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ j) u := by
  have h := ExplicitFormulaFor.twist hE1 j hu hus
  simp only [zetaPoleSide, bilatFourier_mul_exp, zero_add] at h
  rw [h, add_comm (1 : ℂ) j]

/-- **Finitely many explicit formulas add**: prime sides of a test function sum termwise. -/
theorem sum_primeSide {ι : Type*} (s : Finset ι) (a b : ι → ℕ → ℂ) {u : ℝ → ℂ}
    (hus : HasCompactSupport u) :
    ∑ i ∈ s, primeSide (a i) (b i) u =
      primeSide (fun m ↦ ∑ i ∈ s, a i m) (fun m ↦ ∑ i ∈ s, b i m) u := by
  unfold primeSide
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_primeSide (a i) (b i) hus]
  refine tsum_congr fun m ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]

end TauTrack.ExplicitFormula
