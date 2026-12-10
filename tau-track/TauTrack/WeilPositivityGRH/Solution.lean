module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauTrack.ExplicitFormula.BarnerRealSpace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Solution: Barner–Weil positivity criterion for RH, Dirichlet GRH, and Dedekind ERH

Proves all seven statements in `TauTrack.WeilPositivityGRH.Challenge` via
`TauTrack.ExplicitFormula.BarnerRealSpace` and `TauTrack.ExplicitFormula.WeilEquivalence`.
-/

@[expose] public section

namespace WeilPositivityGRH

open scoped ComplexConjugate ComplexOrder ContDiff Classical
open TauCeti TauCeti.LFunctions TauTrack.ExplicitFormula

/-- Bilateral Laplace–Fourier transform `û(s) = ∫ u(x) e^{(s − 1/2)x} dx`. -/
noncomputable def bilatFourier (u : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, u x * Complex.exp ((s - 1 / 2) * (x : ℂ))

/-- Weil's involution `ũ(x) = conj(u(−x))`. -/
noncomputable def weilAdjoint (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  conj (u (-x))

/-- Additive convolution `u ⋆ v`. -/
noncomputable def weilConv (u v : ℝ → ℂ) : ℝ → ℂ :=
  MeasureTheory.convolution u v (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume

/-- Real autocorrelation `(g ⋆ g⁻)(x) = ∫ g(t) g(t − x) dt`. -/
noncomputable def realWeilConv (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, g t * g (t - x)

/-- Barner's real-space archimedean functional for `Γ_ℝ(s)` (`ζ` and real places). -/
noncomputable def barnerArchimedean (u : ℝ → ℂ) : ℂ :=
  ((Real.log (4 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * u 0 +
    ∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (t / 2) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)

/-- Pure `ℝ`-valued Barner archimedean functional for `Γ_ℝ(s)`. -/
noncomputable def barnerArchimedeanReal (f : ℝ → ℝ) : ℝ :=
  (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) * f 0 +
    ∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (t / 2) * (f t + f (-t)) - 2 * f 0) / (Real.exp t - Real.exp (-t))

/-- Barner's real-space archimedean functional for `Γ_ℝ(s + 1)` (odd Dirichlet characters). -/
noncomputable def barnerArchimedeanOdd (u : ℝ → ℂ) : ℂ :=
  ((Real.log (4 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * u 0 +
    ∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)

/-- Barner's real-space archimedean functional for `Γ_ℂ(s)` (complex places). -/
noncomputable def barnerArchimedeanComplex (u : ℝ → ℂ) : ℂ :=
  ((2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) : ℝ) : ℂ) * u 0 +
    ∫ t in Set.Ioi (0 : ℝ),
      (u t + u (-t) - 2 * u 0) /
        ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ)

/-- Pure `ℝ`-valued Barner archimedean functional for `Γ_ℂ(s)`. -/
noncomputable def barnerArchimedeanComplexReal (f : ℝ → ℝ) : ℝ :=
  2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) * f 0 +
    ∫ t in Set.Ioi (0 : ℝ),
      (f t + f (-t) - 2 * f 0) / (Real.exp (t / 2) - Real.exp (-(t / 2)))

/-- Non-archimedean local Barner functional at a rational prime `p` for `ζ`. -/
noncomputable def barnerNonArchimedean (p : Nat.Primes) (u : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, (Real.log (p : ℝ) : ℂ) / ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
    (u (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) + u (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))

/-- Pure `ℝ`-valued non-archimedean local Barner functional at a rational prime `p` for `ζ`. -/
noncomputable def barnerNonArchimedeanReal (p : Nat.Primes) (f : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (p : ℝ) / ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
    (f (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) + f (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))

/-- Barner's real-space archimedean functional for a Dirichlet character `χ` mod `N`. -/
noncomputable def barnerDirichletArchimedean {N : ℕ} (χ : DirichletCharacter ℂ N)
    (u : ℝ → ℂ) : ℂ :=
  -(Real.log (N : ℝ) : ℂ) * u 0 +
    if χ.Even then barnerArchimedean u else barnerArchimedeanOdd u

/-- Non-archimedean local Barner functional at a prime `p` for a Dirichlet character `χ`. -/
noncomputable def barnerDirichletNonArchimedean {N : ℕ} (χ : DirichletCharacter ℂ N)
    (p : Nat.Primes) (u : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, (Real.log (p : ℝ) : ℂ) / ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
    (χ (p : ℕ) ^ (k + 1) * u (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      conj (χ (p : ℕ) ^ (k + 1)) * u (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))

/-- Barner's real-space archimedean functional for the Dedekind zeta function `ζ_K`. -/
noncomputable def barnerDedekindArchimedean (K : Type*) [Field K] [NumberField K]
    (u : ℝ → ℂ) : ℂ :=
  -((Real.log |(NumberField.discr K : ℝ)| : ℝ) : ℂ) * u 0 +
    (NumberField.InfinitePlace.nrRealPlaces K : ℂ) * barnerArchimedean u +
    (NumberField.InfinitePlace.nrComplexPlaces K : ℂ) * barnerArchimedeanComplex u

/-- Pure `ℝ`-valued Barner archimedean functional for `ζ_K`. -/
noncomputable def barnerDedekindArchimedeanReal (K : Type*) [Field K] [NumberField K]
    (f : ℝ → ℝ) : ℝ :=
  -Real.log |(NumberField.discr K : ℝ)| * f 0 +
    (NumberField.InfinitePlace.nrRealPlaces K : ℝ) * barnerArchimedeanReal f +
    (NumberField.InfinitePlace.nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal f

/-- Non-archimedean local Barner functional at a nonzero prime ideal `P` of `𝓞 K` for `ζ_K`. -/
noncomputable def barnerDedekindNonArchimedean (K : Type*) [Field K] [NumberField K]
    (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (u : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, (Real.log (Ideal.absNorm P.asIdeal : ℝ) : ℂ) /
      ((Ideal.absNorm P.asIdeal : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
    (u (((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ)) +
      u (-(((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ))))

/-- Pure `ℝ`-valued non-archimedean local Barner functional at a prime ideal `P` of `𝓞 K`. -/
noncomputable def barnerDedekindNonArchimedeanReal (K : Type*) [Field K] [NumberField K]
    (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (f : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (Ideal.absNorm P.asIdeal : ℝ) /
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
    (f (((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ)) +
      f (-(((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ))))

/-- The Generalized Riemann Hypothesis for a single Dirichlet character `χ` modulo `N`. -/
def DirichletGRH {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Global Generalized Riemann Hypothesis across all moduli `N ≥ 1` and all Dirichlet characters. -/
def GlobalGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), DirichletGRH χ

/-- The Extended Riemann Hypothesis for a number field `K`: Mathlib's `NumberField.dedekindZeta K`
admits an analytic continuation to `ℂ \ {1}` whose zeros in `0 < Re s < 1` all lie on `Re s = 1/2`.
(By the identity theorem on the connected open set `ℂ \ {1}`, the continuation is unique.) -/
def DedekindERH (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ, (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, f s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-! ### Bridges between Challenge definitions and `TauTrack.ExplicitFormula` / `TauCeti` -/

private theorem dirichletGRH_iff_tauCeti {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    DirichletGRH χ ↔ TauCeti.DirichletGRH χ := by
  rw [DirichletCharacter.dirichletGRH_iff_mem_Ioo]
  exact ⟨fun h s hs hioo ↦ h s hs hioo.1 hioo.2, fun h s hs h0 h1 ↦ h s hs ⟨h0, h1⟩⟩

private theorem globalGRH_iff_tauCeti : GlobalGRH ↔ TauCeti.GRH := by
  constructor
  · intro h
    rw [TauCeti.grh_iff_isPrimitive]
    intro N _ χ _
    exact (dirichletGRH_iff_tauCeti χ).mp (h N χ)
  · intro h N _ χ
    exact (dirichletGRH_iff_tauCeti χ).mpr (h.dirichletGRH χ)

private theorem eq_dedekindZetaC_of_continuation (K : Type*) [Field K] [NumberField K]
    {f : ℂ → ℂ} (hdiff : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s)
    (heq : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s)
    {s : ℂ} (hs : s ≠ 1) : f s = dedekindZetaC K s := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hdiffOn : DifferentiableOn ℂ f {(1 : ℂ)}ᶜ :=
    fun z hz ↦ (hdiff z hz).differentiableWithinAt
  have hanF : AnalyticOnNhd ℂ f {(1 : ℂ)}ᶜ := hdiffOn.analyticOnNhd hopen
  have hanZ : AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ :=
    fun z hz ↦ analyticAt_dedekindZetaC K hz
  have h2 : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have hev : f =ᶠ[nhds (2 : ℂ)] dedekindZetaC K := by
    have hnhd : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hnhd] with z hz
    rw [heq z hz, dedekindZetaC_eq_dedekindZeta K hz]
  exact hanF.eqOn_of_preconnected_of_eventuallyEq hanZ hconn h2 hev hs

private theorem dedekindERH_iff_tauCeti (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔ TauCeti.DedekindERH K := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  constructor
  · rintro ⟨f, hdiff, heq, hzeros⟩ ρ hρ
    have hstrip := re_mem_Ioo_of_dedekindXi_eq_zero K hρ
    have h0 : ρ ≠ 0 := fun h ↦ by
      have := hstrip.1; rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
    have h1 : ρ ≠ 1 := fun h ↦ by
      have := hstrip.2; rw [h, Complex.one_re] at this; exact lt_irrefl 1 this
    have hΛ0 : completedDedekindZeta K ρ = 0 := by
      have hξ : dedekindXi K ρ = ρ * (ρ - 1) * completedDedekindZeta K ρ := by
        rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0 h1]
      rw [hξ] at hρ
      exact (mul_eq_zero.mp hρ).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    have hζ0 : dedekindZetaC K ρ = 0 := by
      rw [dedekindZetaC_eq_mul_completedDedekindZeta K h0 h1, hΛ0, mul_zero]
    rw [← eq_dedekindZetaC_of_continuation K hdiff heq h1] at hζ0
    exact hzeros ρ hζ0 hstrip.1 hstrip.2
  · intro hcrit
    refine ⟨dedekindZetaC K, fun s hs ↦ (analyticAt_dedekindZetaC K hs).differentiableAt,
      fun s hs ↦ dedekindZetaC_eq_dedekindZeta K hs, fun s hs h0 h1 ↦ ?_⟩
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
    rw [dedekindZetaC_eq_mul_completedDedekindZeta K hs0 hs1] at hs
    have hdiscr : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast abs_ne_zero.mpr (NumberField.discr_ne_zero K)
    have hfac : ((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
        s.Gammaℝ⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        s.Gammaℂ⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hdiscr))
        (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h0))))
        (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℂ_ne_zero_of_re_pos h0)))
    have hΛ0 : completedDedekindZeta K s = 0 := (mul_eq_zero.mp hs).resolve_left hfac
    have hξ0 : dedekindXi K s = 0 := by
      rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K hs0 hs1, hΛ0, mul_zero]
    exact hcrit s hξ0

/-! ### Main theorems -/

/-- **Barner–Weil positivity criterion for `ζ` (`C²_c(ℝ, ℂ)` form, no pole annihilation)**. -/
theorem riemannHypothesis_iff_barnerWeilPositivity :
    RiemannHypothesis ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerArchimedean (weilConv u (weilAdjoint u)) +
          ∑' p : Nat.Primes, barnerNonArchimedean p (weilConv u (weilAdjoint u)) ≤
          bilatFourier (weilConv u (weilAdjoint u)) 0 +
            bilatFourier (weilConv u (weilAdjoint u)) 1 := by
  rw [TauTrack.ExplicitFormula.riemannHypothesis_iff_weilPositivity]
  refine forall₃_congr fun u hu hus ↦ ?_
  have hF := contDiff_weilConv_weilAdjoint hu hus
  have hFs := hasCompactSupport_weilConv_weilAdjoint hus
  have hW : weilFunctional (TauTrack.ExplicitFormula.weilConv u
      (TauTrack.ExplicitFormula.weilAdjoint u)) =
      (bilatFourier (weilConv u (weilAdjoint u)) 0 +
        bilatFourier (weilConv u (weilAdjoint u)) 1) -
      (barnerArchimedean (weilConv u (weilAdjoint u)) +
        ∑' p : Nat.Primes, barnerNonArchimedean p (weilConv u (weilAdjoint u))) := by
    have h1 := barnerArchimedean_eq_neg_zetaArchSide hF hFs
    have h2 := tsum_barnerNonArchimedean_eq_primeSide hFs
    change (TauTrack.ExplicitFormula.bilatFourier (weilConv u (weilAdjoint u)) 0 +
        TauTrack.ExplicitFormula.bilatFourier (weilConv u (weilAdjoint u)) 1) +
        zetaArchSide (weilConv u (weilAdjoint u)) -
        primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
          (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ)) (weilConv u (weilAdjoint u)) = _
    change barnerArchimedean (weilConv u (weilAdjoint u)) =
      -zetaArchSide (weilConv u (weilAdjoint u)) at h1
    change ∑' p : Nat.Primes, barnerNonArchimedean p (weilConv u (weilAdjoint u)) =
      primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
        (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ)) (weilConv u (weilAdjoint u)) at h2
    change (bilatFourier (weilConv u (weilAdjoint u)) 0 +
        bilatFourier (weilConv u (weilAdjoint u)) 1) +
        zetaArchSide (weilConv u (weilAdjoint u)) -
        primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
          (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ)) (weilConv u (weilAdjoint u)) = _
    linear_combination h1 + h2
  rw [hW, sub_nonneg]

/-- **Barner–Weil positivity criterion for `ζ` (pure `ℝ`-valued pole-annihilated `C^∞_c` form)**. -/
theorem riemannHypothesis_iff_barnerWeilPositivity_real :
    RiemannHypothesis ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        barnerArchimedeanReal (realWeilConv g) +
          ∑' p : Nat.Primes, barnerNonArchimedeanReal p (realWeilConv g) ≤ 0 :=
  TauTrack.ExplicitFormula.riemannHypothesis_iff_barnerWeilPositivity_real

/-- **Barner–Weil positivity criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, even or odd,
real or complex)**. -/
theorem dirichletGRH_iff_barnerWeilPositivity {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    DirichletGRH χ ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerDirichletArchimedean χ (weilConv u (weilAdjoint u)) +
          ∑' p : Nat.Primes, barnerDirichletNonArchimedean χ p (weilConv u (weilAdjoint u)) ≤
          0 := by
  let ψ : PrimitiveDirichletCharacter := ⟨⟨N, NeZero.pos N⟩, χ, hχ⟩
  have hψ : ψ ≠ 1 := fun h ↦ hne (ψ.character_eq_one_iff.mpr h)
  rw [dirichletGRH_iff_tauCeti χ]
  have hbar := TauTrack.ExplicitFormula.dirichletGRH_iff_barnerWeilPositivity ψ hψ
  refine hbar.trans (forall₃_congr fun u _ _ ↦ ?_)
  have harch : TauTrack.ExplicitFormula.barnerDirichletArchimedean ψ.character
      (TauTrack.ExplicitFormula.weilConv u (TauTrack.ExplicitFormula.weilAdjoint u)) =
      barnerDirichletArchimedean χ (weilConv u (weilAdjoint u)) := by
    rcases ψ.character.even_or_odd with he | ho
    · rw [barnerDirichletArchimedean_of_even he]
      have he' : χ.Even := he
      unfold barnerDirichletArchimedean
      simp only [he', ite_true]; rfl
    · rw [barnerDirichletArchimedean_of_odd ho]
      have hne' : ¬χ.Even := fun he ↦ by
        have h1 : χ (-1) = 1 := he
        have h2 : χ (-1) = -1 := ho
        norm_num [h1] at h2
      unfold barnerDirichletArchimedean
      simp only [hne', ite_false]; rfl
  rw [harch]
  rfl

/-- **Global Barner–Weil positivity criterion for `GlobalGRH`** across all moduli `N ≥ 1` and all
Dirichlet characters `χ`. -/
theorem globalGRH_iff_barnerWeilPositivity :
    GlobalGRH ↔
      (∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerArchimedean (weilConv u (weilAdjoint u)) +
          ∑' p : Nat.Primes, barnerNonArchimedean p (weilConv u (weilAdjoint u)) ≤
          bilatFourier (weilConv u (weilAdjoint u)) 0 +
            bilatFourier (weilConv u (weilAdjoint u)) 1) ∧
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
        ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
          barnerDirichletArchimedean χ (weilConv u (weilAdjoint u)) +
            ∑' p : Nat.Primes, barnerDirichletNonArchimedean χ p (weilConv u (weilAdjoint u)) ≤
            0) := by
  rw [globalGRH_iff_tauCeti, ← riemannHypothesis_iff_barnerWeilPositivity]
  refine ⟨fun hGRH ↦ ⟨hGRH.riemannHypothesis, fun N _ χ hχ hne ↦
    (dirichletGRH_iff_barnerWeilPositivity hχ hne).mp
      ((dirichletGRH_iff_tauCeti χ).mpr (hGRH.dirichletGRH χ))⟩, ?_⟩
  rintro ⟨hRH, hprim⟩
  rw [TauCeti.grh_iff_isPrimitive]
  intro N _ χ hχ
  by_cases h1 : χ = 1
  · subst h1
    exact (TauCeti.dirichletGRH_one_iff).mpr hRH
  · exact (dirichletGRH_iff_tauCeti χ).mp
      ((dirichletGRH_iff_barnerWeilPositivity hχ h1).mpr (hprim N χ hχ h1))

/-- **Analytic continuation of Mathlib's `NumberField.dedekindZeta K`**: for every number field `K`,
`NumberField.dedekindZeta K` extends to a function holomorphic on `ℂ \ {1}`. -/
theorem exists_dedekindZeta_continuation (K : Type*) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) :=
  ⟨dedekindZetaC K, fun _ hs ↦ (analyticAt_dedekindZetaC K hs).differentiableAt,
    fun _ hs ↦ dedekindZetaC_eq_dedekindZeta K hs⟩

/-- **Barner–Weil positivity criterion for Dedekind `ζ_K` (`C²_c(ℝ, ℂ)` form)**. -/
theorem dedekindERH_iff_barnerWeilPositivity (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerDedekindArchimedean K (weilConv u (weilAdjoint u)) +
          ∑' P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
            barnerDedekindNonArchimedean K P (weilConv u (weilAdjoint u)) ≤
          bilatFourier (weilConv u (weilAdjoint u)) 0 +
            bilatFourier (weilConv u (weilAdjoint u)) 1 := by
  rw [dedekindERH_iff_tauCeti K]
  exact TauTrack.ExplicitFormula.dedekindERH_iff_barnerWeilPositivity K

/-- **Barner–Weil positivity criterion for Dedekind `ζ_K` (pure `ℝ`-valued pole-annihilated `C^∞_c`
form)**. -/
theorem dedekindERH_iff_barnerWeilPositivity_real (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        barnerDedekindArchimedeanReal K (realWeilConv g) +
          ∑' P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
            barnerDedekindNonArchimedeanReal K P (realWeilConv g) ≤ 0 := by
  rw [dedekindERH_iff_tauCeti K]
  exact TauTrack.ExplicitFormula.dedekindERH_iff_barnerWeilPositivity_real K

end WeilPositivityGRH
