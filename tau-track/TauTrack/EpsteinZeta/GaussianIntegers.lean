module

public import TauTrack.EpsteinZeta.FunctionalEquation
public import TauTrack.Zeros.TwoSquares
public import TauTrack.Zeros.IdealCount
public import TauTrack.Zeros.CatalanDerivative
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic

/-!
# The Epstein zeta function of `ℤ[i]`

Let `K = ℚ(i)` (any field with `IsCyclotomicExtension {4} ℚ K`) and `L = σ(𝓞 K)` the image of
its ring of integers `ℤ[i]` in the mixed space `ℂ` (`gaussLattice`). This file specialises the
general Epstein machinery of `EpsteinZeta/FunctionalEquation.lean`.

* `mixedInner_gaussEquiv`: under `(c, d) ↦ d + c i`, the Euclidean length is
  `‖σ(d + c i)‖² = c² + d²` (from `‖x‖² = N(x)` in an imaginary quadratic field).
* `covolume_gaussLattice`: `covol(ℤ[i]) = 2^{−1} √|−4| = 1`; `halfRank_gaussian`: `n/2 = 1`.
* `epsteinZeta_gaussLattice`: **`Z_{ℤ[i]}(s) = 4 ζ(s) L(s, χ₋₄)`** for real `s > 1`.
* `epsteinCont_gaussLattice`: **the same identity for the continuation at every `s ≠ 1`**.
* `epsteinCont_gaussLattice_eq_dedekindZeta`: `Z_{ℤ[i]}(s) = 4 ζ_{ℚ(i)}(s)` for `Re s > 1`;
  the `4` is the number of units of `ℤ[i]`.
* `tendsto_epsteinCont_gaussLattice_residue`: **the residue at `s = 1` is `π`**, the general
  residue `π^{n/2}/(Γ(n/2) covol L)` at `n = 2`, `covol = 1`.

**The flux lattice** (a parallel from physics, recorded in `docs/batches/S41-progress.md`). The supersymmetric fluxes in `T ⊗ T` form a rescaled `ℤ[i]`, with
`½ ∫ G ∧ G = c (c₁² + c₂²)` for a constant `c > 0` (`scaledGaussLattice K c = √c · ℤ[i]`).

* `epsteinCont_scaledGaussLattice`: **`Z_flux(s) = c^{−s} · 4 ζ(s) L(s, χ₋₄)`** for every `s ≠ 1`.
* `tendsto_epsteinCont_scaledGaussLattice_residue`: **the residue at `s = 1` is `π/c`**: the number of
  fluxes with `½ ∫ G ∧ G ≤ X` grows like `πX/c` (the Gauss circle constant of the scaled lattice).

The series identity for real `s > 1` is `tsum_sq_add_sq_rpow` (`Zeros/TwoSquares.lean`, from
Jacobi's two-square theorem); the Dedekind zeta form is `dedekindZeta_gaussian`
(`Zeros/IdealCount.lean`).

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open Complex Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions
open scoped Real Topology Classical

namespace TauTrack.EpsteinZeta

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- `ℤ[i]` in the mixed space of `ℚ(i)`: the image of the ring of integers. -/
noncomputable abbrev gaussLattice : Submodule ℤ (mixedSpace K) := mixedEmbedding.integerLattice K

theorem isTotallyComplex_gaussian : IsTotallyComplex K :=
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) K (by norm_num)

/-- The embedding `𝓞 K → mixedSpace K` as a `ℤ`-linear map; its range is `gaussLattice K`. -/
noncomputable abbrev intEmb : 𝓞 K →ₗ[ℤ] mixedSpace K :=
  ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap

omit [IsCyclotomicExtension {4} ℚ K] in
theorem intEmb_injective : Function.Injective (intEmb K) := fun _ _ h ↦
  RingOfIntegers.ext ((mixedEmbedding K).injective h)

/-- The coordinates `ℤ² ≃ ℤ[i]`, `(c, d) ↦ σ(d + c i)`. -/
noncomputable def gaussEquiv : (Fin 2 → ℤ) ≃ gaussLattice K :=
  (Equiv.ofBijective _ (gaussCoord_bijective K)).trans
    (LinearEquiv.ofInjective (intEmb K) (intEmb_injective K)).toEquiv

theorem gaussEquiv_apply (v : Fin 2 → ℤ) :
    (gaussEquiv K v : mixedSpace K) = mixedEmbedding K ((gaussCoord K v : 𝓞 K) : K) := rfl

/-- **`‖σ(d + c i)‖² = c² + d²`.** -/
theorem mixedInner_gaussEquiv (v : Fin 2 → ℤ) :
    mixedInner K (gaussEquiv K v : mixedSpace K) (gaussEquiv K v) =
      (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by
  have := isTotallyComplex_gaussian K
  rw [gaussEquiv_apply, mixedInner_self_eq_norm (finrank_gaussian K), norm_eq_norm,
    ← Algebra.coe_norm_int, norm_gaussCoord]
  push_cast
  exact abs_of_nonneg (by positivity)

/-- `n/2 = 1` for `ℚ(i)`. -/
theorem halfRank_gaussian : halfRank K = 1 := by
  rw [halfRank, finrank_gaussian K]
  norm_num

/-- **`covol(ℤ[i]) = 1`**: `2^{−r₂} √|d_K| = 2^{−1} · 2`. -/
theorem covolume_gaussLattice : ZLattice.covolume (E := mixedSpace K) (gaussLattice K) = 1 := by
  have := isTotallyComplex_gaussian K
  rw [gaussLattice, covolume_integerLattice, discr_gaussian K,
    nrComplexPlaces_eq_one (finrank_gaussian K),
    show |((-4 : ℤ) : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **`Z_{ℤ[i]}(s) = ∑_{(c, d) ≠ 0} (c² + d²)^{−s} = 4 ζ(s) L(s, χ₋₄)`** for real `s > 1`. -/
theorem epsteinZeta_gaussLattice {s : ℝ} (hs : 1 < s) :
    epsteinZeta (gaussLattice K) s = 4 * (riemannZeta s * chiFour.LFunction s) := by
  have hs0 : -s ≠ 0 := by linarith
  let g : gaussLattice K → ℝ := fun x ↦ mixedInner K x x ^ (-s)
  have hsupp : Function.support g ⊆ {x | x ≠ 0} := by
    intro x hx
    rintro rfl
    apply hx
    simp [g, mixedInner_self_eq_sum, Real.zero_rpow hs0]
  have h1 : epsteinZeta (gaussLattice K) s =
      ((∑' x : ({x | x ≠ 0} : Set (gaussLattice K)), g x : ℝ) : ℂ) := by
    rw [epsteinZeta_def, ofReal_tsum]
    refine tsum_congr fun x ↦ ?_
    simp only [g]
    rw [ofReal_cpow (mixedInner_self_nonneg K _), ofReal_neg]
  rw [h1, tsum_subtype_eq_of_support_subset hsupp, ← (gaussEquiv K).tsum_eq,
    ← tsum_sq_add_sq_rpow hs]
  congr 1
  refine tsum_congr fun v ↦ ?_
  simp only [g]
  rw [mixedInner_gaussEquiv]

/-- **`Z_{ℤ[i]}(s) = 4 ζ(s) L(s, χ₋₄)` for every `s ≠ 1`** (the continuation). -/
theorem epsteinCont_gaussLattice {s : ℂ} (hs : s ≠ 1) :
    epsteinCont (gaussLattice K) s = 4 * (riemannZeta s * chiFour.LFunction s) := by
  have hk : ((halfRank K : ℝ) : ℂ) = 1 := by rw [halfRank_gaussian K, ofReal_one]
  refine epsteinCont_eq_of_ofReal (gaussLattice K)
    (F := fun s ↦ 4 * (riemannZeta s * chiFour.LFunction s)) (fun w hw ↦ ?_) (fun t ht ↦ ?_)
    (by rwa [hk])
  · rw [hk] at hw
    exact ((differentiableAt_const 4).mul ((differentiableAt_riemannZeta hw).mul
      (DirichletCharacter.differentiable_LFunction chiFour_ne_one w))).differentiableWithinAt
  · rw [halfRank_gaussian K] at ht
    rw [epsteinCont_eq _ (by rw [halfRank_gaussian K, ofReal_re]; exact ht),
      epsteinZeta_gaussLattice K ht]

/-- **`Z_{ℤ[i]}(s) = 4 ζ_{ℚ(i)}(s)`** for `Re s > 1`: four units, one ideal per orbit. -/
theorem epsteinCont_gaussLattice_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    epsteinCont (gaussLattice K) s = 4 * dedekindZeta K s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [epsteinCont_gaussLattice K hs1, dedekindZeta_gaussian K hs]

/-- **The residue of `Z_{ℤ[i]}` at `s = 1` is `π`.** -/
theorem tendsto_epsteinCont_gaussLattice_residue :
    Tendsto (fun s : ℂ ↦ (s - 1) * epsteinCont (gaussLattice K) s) (𝓝[≠] 1) (𝓝 π) := by
  have h := tendsto_epsteinCont_residue (gaussLattice K)
  rw [covolume_gaussLattice K, halfRank_gaussian K] at h
  simpa [Gamma_one] using h

/-! ## The flux lattice `√c · ℤ[i]` -/

/-- **The flux lattice** `√c · ℤ[i]`, `c > 0`: its Euclidean form is `c (c₁² + c₂²)`. -/
noncomputable abbrev scaledGaussLattice (c : ℝ) (hc : 0 < c) : Submodule ℤ (mixedSpace K) :=
  scaleLattice (gaussLattice K) (√c) (Real.sqrt_ne_zero'.mpr hc)

/-- **`Z_flux(s) = c^{−s} · 4 ζ(s) L(s, χ₋₄)`** for every `s ≠ 1`. -/
theorem epsteinCont_scaledGaussLattice {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s ≠ 1) :
    epsteinCont (scaledGaussLattice K c hc) s =
      (c : ℂ) ^ (-s) * (4 * (riemannZeta s * chiFour.LFunction s)) := by
  have hk : s ≠ ((halfRank K : ℝ) : ℂ) := by rwa [halfRank_gaussian K, ofReal_one]
  rw [epsteinCont_scale _ _ _ hk, Real.sq_sqrt hc.le, epsteinCont_gaussLattice K hs]

/-- **The residue of `Z_flux` at `s = 1` is `π/c`.** -/
theorem tendsto_epsteinCont_scaledGaussLattice_residue {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℂ ↦ (s - 1) * epsteinCont (scaledGaussLattice K c hc) s) (𝓝[≠] 1)
      (𝓝 (π / c)) := by
  have h := tendsto_epsteinCont_scale_residue (gaussLattice K) (√c) (Real.sqrt_ne_zero'.mpr hc)
  rw [covolume_gaussLattice K, halfRank_gaussian K, Real.sq_sqrt hc.le, ofReal_one] at h
  convert h using 2
  rw [cpow_neg_one, cpow_one, Gamma_one]
  ring

end TauTrack.EpsteinZeta
