module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Challenge: Barner–Weil positivity criterion for RH, Dirichlet GRH, and Dedekind ERH

For any compactly supported `C²` test function `u : ℝ → ℂ` (or smooth real `g : ℝ → ℝ`), define:

* the bilateral Laplace–Fourier transform
  `bilatFourier u s = ∫ x : ℝ, u x * exp ((s − 1/2) x)`;
* the involution `weilAdjoint u x = conj (u (−x))`, complex convolution `weilConv u v = u ⋆ v`,
  and real autocorrelation `realWeilConv g x = ∫ t : ℝ, g t * g (t − x)`;
* Barner's real-space archimedean functionals for the three gamma factors `Γ_ℝ(s)`, `Γ_ℝ(s + 1)`,
  and `Γ_ℂ(s)`:
  - `barnerArchimedean u = (log(4π) + γ) u(0) +`
    `∫_0^∞ (e^{t/2}(u(t) + u(−t)) − 2u(0)) / (e^t − e^{−t}) dt`,
  - `barnerArchimedeanOdd u = (log(4π) + γ) u(0) +`
    `∫_0^∞ (e^{−t/2}(u(t) + u(−t)) − 2u(0)) / (e^t − e^{−t}) dt`,
  - `barnerArchimedeanComplex u = 2(log(8π) + γ) u(0) +`
    `∫_0^∞ (u(t) + u(−t) − 2u(0)) / (e^{t/2} − e^{−t/2}) dt`,
  together with their pure `ℝ`-valued counterparts `barnerArchimedeanReal`,
  `barnerArchimedeanComplexReal`, and combined forms for Dirichlet characters `χ` mod `N` and
  number fields `K` of discriminant `d_K` with `(r₁, r₂)` real and complex places;
* Barner's non-archimedean prime-power sums over `Nat.Primes` (for `ζ` and Dirichlet `L(s, χ)`)
  and over `HeightOneSpectrum (𝓞 K)` (for Dedekind `ζ_K`).

Define `DirichletGRH χ`, `GlobalGRH`, and `DedekindERH K` (via the unique analytic continuation
to `ℂ \ {1}` of Mathlib's `NumberField.dedekindZeta K`).

The seven statements establish:

1. **Riemann `ζ` (`C²_c(ℝ, ℂ)` and pure real Barner–Weil forms)**:
   `RiemannHypothesis` holds iff `barnerArchimedean (u ⋆ ũ) + Σ_p barnerNonArchimedean p (u ⋆ ũ)
   ≤ ĝ(0) + ĝ(1)` for all `u ∈ C²_c(ℝ, ℂ)`, and iff `barnerArchimedeanReal (g ⋆ g⁻) +
   Σ_p barnerNonArchimedeanReal p (g ⋆ g⁻) ≤ 0` in `ℝ` for all `g ∈ C^∞_c(ℝ, ℝ)` with
   `ĝ(0) = ĝ(1) = 0`.
2. **Primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, even or odd, real or complex) and `GlobalGRH`**:
   `DirichletGRH χ` holds iff `barnerDirichletArchimedean χ (u ⋆ ũ) +
   Σ_p barnerDirichletNonArchimedean χ p (u ⋆ ũ) ≤ 0` for all `u ∈ C²_c(ℝ, ℂ)`; and `GlobalGRH`
   across all moduli `N ≥ 1` and all Dirichlet characters holds iff the Barner–Weil positivity
   criterion holds for `ζ` and for every primitive `χ ≠ 1`.
3. **Dedekind `ζ_K` for every number field `K`**:
   unconditional existence of an analytic continuation of `NumberField.dedekindZeta K` to `ℂ \ {1}`
   (`exists_dedekindZeta_continuation`), and `DedekindERH K` equivalent to Barner–Weil positivity
   both in `C²_c(ℝ, ℂ)` (`dedekindERH_iff_barnerWeilPositivity`) and in pure `ℝ`-valued
   pole-annihilated `C^∞_c(ℝ, ℝ)` (`dedekindERH_iff_barnerWeilPositivity_real`).

Only Mathlib definitions are used. This file states the results only; the proofs are in
`Solution.lean`.
-/

@[expose] public section

namespace WeilPositivityGRH

open scoped ComplexConjugate ComplexOrder ContDiff Classical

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

/-- **Barner–Weil positivity criterion for `ζ` (`C²_c(ℝ, ℂ)` form, no pole annihilation)**:
`RiemannHypothesis` holds iff the real-space archimedean and prime-power Barner sums at `u ⋆ ũ`
are bounded above by `ĝ(0) + ĝ(1)` for all `u ∈ C²_c(ℝ, ℂ)`. -/
theorem riemannHypothesis_iff_barnerWeilPositivity :
    RiemannHypothesis ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerArchimedean (weilConv u (weilAdjoint u)) +
          ∑' p : Nat.Primes, barnerNonArchimedean p (weilConv u (weilAdjoint u)) ≤
          bilatFourier (weilConv u (weilAdjoint u)) 0 +
            bilatFourier (weilConv u (weilAdjoint u)) 1 := by
  sorry

/-- **Barner–Weil positivity criterion for `ζ` (pure `ℝ`-valued pole-annihilated `C^∞_c` form)**:
`RiemannHypothesis` holds iff `barnerArchimedeanReal (g ⋆ g⁻) + Σ_p barnerNonArchimedeanReal p
(g ⋆ g⁻) ≤ 0` in `ℝ` for every real `g ∈ C^∞_c(ℝ, ℝ)` with `ĝ(0) = ĝ(1) = 0`. -/
theorem riemannHypothesis_iff_barnerWeilPositivity_real :
    RiemannHypothesis ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        barnerArchimedeanReal (realWeilConv g) +
          ∑' p : Nat.Primes, barnerNonArchimedeanReal p (realWeilConv g) ≤ 0 := by
  sorry

/-- **Barner–Weil positivity criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, even or odd,
real or complex)**. -/
theorem dirichletGRH_iff_barnerWeilPositivity {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    DirichletGRH χ ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerDirichletArchimedean χ (weilConv u (weilAdjoint u)) +
          ∑' p : Nat.Primes, barnerDirichletNonArchimedean χ p (weilConv u (weilAdjoint u)) ≤
          0 := by
  sorry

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
  sorry

/-- **Analytic continuation of Mathlib's `NumberField.dedekindZeta K`**: for every number field `K`,
`NumberField.dedekindZeta K` extends to a function holomorphic on `ℂ \ {1}`. -/
theorem exists_dedekindZeta_continuation (K : Type*) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) := by
  sorry

/-- **Barner–Weil positivity criterion for Dedekind `ζ_K` (`C²_c(ℝ, ℂ)` form)**: for every number
field `K`, `DedekindERH K` holds iff the Barner archimedean and prime-ideal sums at `u ⋆ ũ` are
bounded above by `ĝ(0) + ĝ(1)` for all `u ∈ C²_c(ℝ, ℂ)`. -/
theorem dedekindERH_iff_barnerWeilPositivity (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerDedekindArchimedean K (weilConv u (weilAdjoint u)) +
          ∑' P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
            barnerDedekindNonArchimedean K P (weilConv u (weilAdjoint u)) ≤
          bilatFourier (weilConv u (weilAdjoint u)) 0 +
            bilatFourier (weilConv u (weilAdjoint u)) 1 := by
  sorry

/-- **Barner–Weil positivity criterion for Dedekind `ζ_K` (pure `ℝ`-valued pole-annihilated `C^∞_c`
form)**: for every number field `K`, `DedekindERH K` holds iff `barnerDedekindArchimedeanReal K
(g ⋆ g⁻) + Σ_P barnerDedekindNonArchimedeanReal K P (g ⋆ g⁻) ≤ 0` in `ℝ` for every real
`g ∈ C^∞_c(ℝ, ℝ)` with `ĝ(0) = ĝ(1) = 0`. -/
theorem dedekindERH_iff_barnerWeilPositivity_real (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        barnerDedekindArchimedeanReal K (realWeilConv g) +
          ∑' P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
            barnerDedekindNonArchimedeanReal K P (realWeilConv g) ≤ 0 := by
  sorry

end WeilPositivityGRH
