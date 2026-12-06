module

public import TauCeti.NumberTheory.LFunctions.Theta.Epstein
public import TauCeti.NumberTheory.LFunctions.Theta.Inversion
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic

/-!
# The Epstein zeta function of a lattice: continuation, functional equation and residue

Let `K` be a number field of degree `n` and `L` a full lattice in its mixed space
`ℝ^{r₁} × ℂ^{r₂} ≅ ℝⁿ`, with the Euclidean form `‖x‖² = mixedInner K x x` (each complex place
counted once). Every Euclidean lattice of rank `n` is isometric to such an `L` (take `K` totally
real of degree `n`). The Epstein zeta function is `Z_L(s) = ∑_{x ∈ L, x ≠ 0} ‖x‖^{−2s}`
(TauCeti's `epsteinZeta`), convergent for `Re s > n/2`.

* `epsteinFEPair L`: the radial theta series `θ_L(t) = ∑_{x ∈ L} e^{−π t ‖x‖²}` and that of the
  dual lattice, as an instance of Mathlib's `WeakFEPair`: weight `n/2`, root number
  `covol(L)⁻¹`, constant terms `1`. The functional equation `θ_L(1/t) = covol(L)⁻¹ t^{n/2}
  θ_{L^∨}(t)` is TauCeti's `latticeTheta_inv` (Poisson summation) on the diagonal.
* `completedEpstein_eq`: **`Λ_L(s) = π^{−s} Γ(s) Z_L(s)`** for `Re s > n/2`.
* `completedEpstein_sub`: **`Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`**.
* `tendsto_completedEpstein_residue`: the residue of `Λ_L` at `s = n/2` is `covol(L)⁻¹`.
* `epsteinCont L`: **the continuation of `Z_L` to `ℂ`**, holomorphic away from `s = n/2`
  (`differentiableAt_epsteinCont`), equal to the series for `Re s > n/2` (`epsteinCont_eq`).
* `tendsto_epsteinCont_residue`: **the residue of `Z_L` at `s = n/2` is
  `π^{n/2} / (Γ(n/2) covol(L))`**. In rank two this is `π / covol(L)`: the number of lattice
  points with `‖x‖² ≤ X` is `πX/covol(L) + o(X)`, and the residue is that area constant.
* `eq_of_ofReal_gt`, `epsteinCont_eq_of_ofReal`: an identity for real `t > n/2` holds for the
  continuation at every `s ≠ n/2` (identity theorem).
* `scaleLattice L a`, `epsteinZeta_scale`, `epsteinCont_scale`, `tendsto_epsteinCont_scale_residue`:
  **`Z_{aL}(s) = (a²)^{−s} Z_L(s)`** for the series and the continuation; the residue scales by
  `(a²)^{−n/2}`.
* `mixedInner_self_eq_norm`: in an imaginary quadratic field `‖x‖² = N(x)` on the mixed space.

The rank-two case with `L = ℤ z + ℤ` and `‖c z + d‖² = |c z + d|²/y` is the real-analytic
Eisenstein series of `Zeros/EisensteinFE.lean`; this file is the same argument (Riemann's second
proof) for every rank, on TauCeti's theta inversion.

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open Complex Filter Asymptotics Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions
open scoped Real Topology Classical

namespace TauTrack.EpsteinZeta

variable {K : Type*} [Field K] [NumberField K]

/-- The radial theta series `θ_L(t) = ∑_{x ∈ L} e^{−π t ‖x‖²}`: TauCeti's `latticeTheta` with
the same parameter `t` at every infinite place. -/
noncomputable def radialTheta (L : Submodule ℤ (mixedSpace K)) (t : ℝ) : ℂ :=
  latticeTheta L (fun _ ↦ t)

/-- The weight `n/2`, `n = [K : ℚ]`. -/
noncomputable def halfRank (K : Type*) [Field K] [NumberField K] : ℝ :=
  (Module.finrank ℚ K : ℝ) / 2

theorem halfRank_pos : 0 < halfRank K :=
  div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos

theorem archNorm_const (t : ℝ) :
    archNorm (fun _ : InfinitePlace K ↦ t) = t ^ Module.finrank ℚ K := by
  rw [archNorm_apply, Finset.prod_pow_eq_pow_sum, sum_mult_eq]

theorem finrank_lattice (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Module.finrank ℤ L = Module.finrank ℚ K := by
  rw [ZLattice.rank ℝ L, mixedEmbedding.finrank]

theorem continuousOn_radialTheta (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] :
    ContinuousOn (radialTheta L) (Ioi 0) := fun t ht ↦
  ((continuousAt_latticeTheta L (y₀ := fun _ ↦ t) (fun _ ↦ ht)).comp
    (continuous_pi fun _ ↦ continuous_id).continuousAt).continuousWithinAt

/-- `θ_L(t) − 1` decays faster than every power of `t`. -/
theorem isBigO_radialTheta_sub_one (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (r : ℝ) : (fun t ↦ radialTheta L t - 1) =O[atTop] (· ^ r) := by
  obtain ⟨c, hc, C, -, h⟩ := exists_norm_latticeTheta_sub_one_le L
  have h1 : (fun t ↦ radialTheta L t - 1) =O[atTop] fun t ↦ Real.exp (-c * t) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h t ht _ fun _ ↦ le_rfl
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO

/-- **Theta inversion on the diagonal**: `θ_L(1/x) = covol(L)⁻¹ x^{n/2} θ_{L^∨}(x)`. -/
theorem radialTheta_inv (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    {x : ℝ} (hx : 0 < x) :
    radialTheta L (1 / x) =
      ((ZLattice.covolume L : ℂ)⁻¹ * ((x ^ halfRank K : ℝ) : ℂ)) •
        radialTheta (mixedDual K L) x := by
  have h := latticeTheta_inv L (fun _ ↦ 1 / x) (fun _ ↦ one_div_pos.mpr hx)
  have hinv : (fun _ : InfinitePlace K ↦ 1 / x)⁻¹ = fun _ ↦ x := by
    funext w
    simp
  have hsq : (√(archNorm (fun _ : InfinitePlace K ↦ 1 / x)))⁻¹ = x ^ halfRank K := by
    rw [archNorm_const, one_div, inv_pow, Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le, halfRank]
    congr 1
    ring
  rw [radialTheta, radialTheta, h, hinv, hsq, smul_eq_mul]

/-- The radial theta series of `L` and of its dual as a `WeakFEPair`: weight `n/2`, root number
`covol(L)⁻¹`, constant terms `1`. -/
noncomputable def epsteinFEPair (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] : WeakFEPair ℂ where
  f := radialTheta L
  g := radialTheta (mixedDual K L)
  k := halfRank K
  ε := (ZLattice.covolume L : ℂ)⁻¹
  f₀ := 1
  g₀ := 1
  hf_int := (continuousOn_radialTheta L).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_radialTheta _).locallyIntegrableOn measurableSet_Ioi
  hk := halfRank_pos
  hε := inv_ne_zero (ofReal_ne_zero.mpr (ZLattice.covolume_pos L).ne')
  h_feq := fun _ hx ↦ radialTheta_inv L hx
  hf_top := isBigO_radialTheta_sub_one L
  hg_top := isBigO_radialTheta_sub_one _

variable (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The pair of the dual lattice is the symmetric pair (biduality and `covol(L^∨) = covol(L)⁻¹`). -/
theorem epsteinFEPair_symm : (epsteinFEPair L).symm = epsteinFEPair (mixedDual K L) := by
  unfold WeakFEPair.symm epsteinFEPair
  congr 1
  · rw [mixedDual_mixedDual]
  · rw [covolume_mixedDual, ofReal_inv]

/-- **The completed Epstein zeta function** `Λ_L(s)`, equal to `π^{−s} Γ(s) Z_L(s)` for
`Re s > n/2` and defined for every `s`. -/
noncomputable def completedEpstein (s : ℂ) : ℂ := (epsteinFEPair L).Λ s

/-- The entire function `Λ_L(s) + 1/s + covol(L)⁻¹/(n/2 − s)`. -/
noncomputable def completedEpstein₀ (s : ℂ) : ℂ := (epsteinFEPair L).Λ₀ s

/-- **`Λ_L(s) = π^{−s} Γ(s) Z_L(s)` for `Re s > n/2`.** -/
theorem completedEpstein_eq {s : ℂ} (hs : halfRank K < s.re) :
    completedEpstein L s = (π : ℂ) ^ (-s) * Gamma s * epsteinZeta L s := by
  have h := ((epsteinFEPair L).hasMellin (s := s) hs).2
  have hs' : (Module.finrank ℤ L : ℝ) / 2 < s.re := by rwa [finrank_lattice]
  rw [← radialMellin_eq_epsteinZeta L hs']
  exact h.symm

/-- **The functional equation `Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`.** -/
theorem completedEpstein_sub (s : ℂ) :
    completedEpstein L (halfRank K - s) =
      (ZLattice.covolume L : ℂ)⁻¹ * completedEpstein (mixedDual K L) s := by
  have h := (epsteinFEPair L).functional_equation s
  rw [epsteinFEPair_symm] at h
  exact h

theorem differentiable_completedEpstein₀ : Differentiable ℂ (completedEpstein₀ L) :=
  (epsteinFEPair L).differentiable_Λ₀

theorem completedEpstein_eq_sub (s : ℂ) :
    completedEpstein L s = completedEpstein₀ L s - 1 / s -
      (ZLattice.covolume L : ℂ)⁻¹ / (halfRank K - s) := by
  change (epsteinFEPair L).Λ₀ s - (1 / s) • (1 : ℂ) -
    ((ZLattice.covolume L : ℂ)⁻¹ / ((halfRank K : ℂ) - s)) • (1 : ℂ) = _
  simp [completedEpstein₀]

/-- The residue of `Λ_L` at `s = n/2` is `covol(L)⁻¹`. -/
theorem tendsto_completedEpstein_residue :
    Tendsto (fun s : ℂ ↦ (s - halfRank K) * completedEpstein L s) (𝓝[≠] (halfRank K : ℂ))
      (𝓝 (ZLattice.covolume L : ℂ)⁻¹) := by
  have h := (epsteinFEPair L).Λ_residue_k
  have hk : (epsteinFEPair L).k = halfRank K := rfl
  have hε : (epsteinFEPair L).ε = (ZLattice.covolume L : ℂ)⁻¹ := rfl
  have hg : (epsteinFEPair L).g₀ = 1 := rfl
  rw [hk, hε, hg, smul_eq_mul, mul_one] at h
  exact h

/-! ## The continuation of `Z_L` -/

/-- **The continuation of the Epstein zeta function** to `ℂ`:
`π^s (Λ₀(s)/Γ(s) − 1/Γ(s + 1) − covol(L)⁻¹/((n/2 − s) Γ(s)))`, which is `π^s Λ_L(s)/Γ(s)` away
from the poles of `Γ` (`1/Γ` is entire). -/
noncomputable def epsteinCont (s : ℂ) : ℂ :=
  (π : ℂ) ^ s * (completedEpstein₀ L s * (Gamma s)⁻¹ - (Gamma (s + 1))⁻¹ -
    (ZLattice.covolume L : ℂ)⁻¹ * (halfRank K - s)⁻¹ * (Gamma s)⁻¹)

theorem epsteinCont_eq_completed {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    epsteinCont L s = (π : ℂ) ^ s * completedEpstein L s * (Gamma s)⁻¹ := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  rw [epsteinCont, completedEpstein_eq_sub, Gamma_add_one s hs0, mul_inv]
  ring

/-- **The continuation is the Epstein series for `Re s > n/2`.** -/
theorem epsteinCont_eq {s : ℂ} (hs : halfRank K < s.re) :
    epsteinCont L s = epsteinZeta L s := by
  have hre : 0 < s.re := halfRank_pos.trans hs
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hre
  have hpole : ∀ m : ℕ, s ≠ -m := fun m h ↦ by
    have := congrArg re h
    simp only [neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hπ : (π : ℂ) ^ s * (π : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), add_neg_cancel, cpow_zero]
  rw [epsteinCont_eq_completed L hpole, completedEpstein_eq L hs,
    show (π : ℂ) ^ s * ((π : ℂ) ^ (-s) * Gamma s * epsteinZeta L s) * (Gamma s)⁻¹ =
      ((π : ℂ) ^ s * (π : ℂ) ^ (-s)) * (Gamma s * (Gamma s)⁻¹) * epsteinZeta L s by ring,
    hπ, mul_inv_cancel₀ hΓ, one_mul, one_mul]

/-- **`Z_L` is holomorphic away from `s = n/2`.** -/
theorem differentiableAt_epsteinCont {s : ℂ} (hs : s ≠ halfRank K) :
    DifferentiableAt ℂ (epsteinCont L) s := by
  have hπ : DifferentiableAt ℂ (fun s : ℂ ↦ (π : ℂ) ^ s) s :=
    (differentiableAt_id).const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hΓ : Differentiable ℂ fun s : ℂ ↦ (Gamma s)⁻¹ := differentiable_one_div_Gamma
  have hk : DifferentiableAt ℂ (fun s : ℂ ↦ ((halfRank K : ℂ) - s)⁻¹) s :=
    ((differentiableAt_const _).sub differentiableAt_id).inv (sub_ne_zero.mpr (Ne.symm hs))
  unfold epsteinCont
  refine hπ.mul (((((differentiable_completedEpstein₀ L) s).mul (hΓ s)).sub ?_).sub
    (((differentiableAt_const _).mul hk).mul (hΓ s)))
  exact (hΓ.comp (differentiable_id.add_const 1)) s

/-- **The residue of `Z_L` at `s = n/2` is `π^{n/2} / (Γ(n/2) covol(L))`.** -/
theorem tendsto_epsteinCont_residue :
    Tendsto (fun s : ℂ ↦ (s - halfRank K) * epsteinCont L s) (𝓝[≠] (halfRank K : ℂ))
      (𝓝 ((π : ℂ) ^ (halfRank K : ℂ) * (ZLattice.covolume L : ℂ)⁻¹ *
        (Gamma (halfRank K))⁻¹)) := by
  let h : ℂ → ℂ := fun s ↦ (π : ℂ) ^ s * ((s - halfRank K) *
    (completedEpstein₀ L s * (Gamma s)⁻¹ - (Gamma (s + 1))⁻¹) +
      (ZLattice.covolume L : ℂ)⁻¹ * (Gamma s)⁻¹)
  have hΓ : Continuous fun s : ℂ ↦ (Gamma s)⁻¹ := differentiable_one_div_Gamma.continuous
  have hcont : Continuous h := by
    refine (continuous_id.const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
      (((continuous_id.sub continuous_const).mul
        (((differentiable_completedEpstein₀ L).continuous.mul hΓ).sub
          (hΓ.comp (continuous_id.add continuous_const)))).add (continuous_const.mul hΓ))
  have hval : h (halfRank K) = (π : ℂ) ^ (halfRank K : ℂ) * (ZLattice.covolume L : ℂ)⁻¹ *
      (Gamma (halfRank K))⁻¹ := by
    simp only [h, sub_self, zero_mul, zero_add]
    ring
  rw [← hval]
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsk : (halfRank K : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have e : (s - halfRank K) * ((halfRank K : ℂ) - s)⁻¹ = -1 := by
    rw [show s - (halfRank K : ℂ) = -((halfRank K : ℂ) - s) by ring, neg_mul,
      mul_inv_cancel₀ hsk]
  simp only [h, epsteinCont]
  linear_combination ((π : ℂ) ^ s * (ZLattice.covolume L : ℂ)⁻¹ * (Gamma s)⁻¹) * e

/-! ## Identities by continuation -/

/-- **An identity for real `t > c` extends to every `s ≠ c`**, for two functions holomorphic
off `c` (the identity theorem on the connected set `ℂ ∖ {c}`). -/
theorem eq_of_ofReal_gt {c : ℝ} {f F : ℂ → ℂ} (hf : DifferentiableOn ℂ f {(c : ℂ)}ᶜ)
    (hF : DifferentiableOn ℂ F {(c : ℂ)}ᶜ) (h : ∀ t : ℝ, c < t → f t = F t) {s : ℂ}
    (hs : s ≠ c) : f s = F s := by
  have hopen : IsOpen ({(c : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({(c : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have hc1 : ((c + 1 : ℝ) : ℂ) ∈ ({(c : ℂ)}ᶜ : Set ℂ) := fun hmem ↦ by
    have := ofReal_injective (mem_singleton_iff.mp hmem)
    linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] ((c + 1 : ℝ) : ℂ), f w = F w := by
    have htend0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (c + 1)) (𝓝 ((c + 1 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (c + 1)) (𝓝[≠] ((c + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : c + 1 < t := ht
      intro hmem
      have := ofReal_injective (mem_singleton_iff.mp hmem)
      linarith
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (c + 1), f t = F t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : c + 1 < t := ht
      exact h t (by linarith)
    exact htend.frequently hev.frequently
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq (hF.analyticOnNhd hopen)
    hconn hc1 hfreq hs

/-- **Identities for `Z_L` by continuation**: a function holomorphic off `n/2` that agrees with
`Z_L` for real `t > n/2` agrees with its continuation everywhere off `n/2`. -/
theorem epsteinCont_eq_of_ofReal {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {(halfRank K : ℂ)}ᶜ)
    (h : ∀ t : ℝ, halfRank K < t → epsteinCont L t = F t) {s : ℂ} (hs : s ≠ halfRank K) :
    epsteinCont L s = F s :=
  eq_of_ofReal_gt (fun _ hw ↦ (differentiableAt_epsteinCont L hw).differentiableWithinAt) hF h hs

/-! ## Scaling -/

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- `‖a x‖² = a² ‖x‖²`. -/
theorem mixedInner_smul_self (a : ℝ) (x : mixedSpace K) :
    mixedInner K (a • x) (a • x) = a ^ 2 * mixedInner K x x := by
  rw [mixedInner_self_eq_sum, mixedInner_self_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [normAtPlace_smul, mul_pow, sq_abs]

/-- Multiplication by `a⁻¹` on the mixed space, `a ≠ 0`. -/
noncomputable def scaleEquiv (a : ℝ) (ha : a ≠ 0) : mixedSpace K ≃L[ℝ] mixedSpace K :=
  (LinearEquiv.smulOfNeZero ℝ (mixedSpace K) a⁻¹ (inv_ne_zero ha)).toContinuousLinearEquiv

theorem scaleEquiv_symm_apply (a : ℝ) (ha : a ≠ 0) (x : mixedSpace K) :
    (scaleEquiv a ha).toLinearEquiv.symm x = a • x := by
  rw [LinearEquiv.symm_apply_eq]
  simp [scaleEquiv, smul_smul, mul_inv_cancel₀ ha]

/-- **The rescaled lattice `a L`** (`a ≠ 0` real): the points `y` with `a⁻¹ y ∈ L`. -/
noncomputable def scaleLattice (a : ℝ) (ha : a ≠ 0) : Submodule ℤ (mixedSpace K) :=
  ZLattice.comap ℝ L (scaleEquiv a ha).toLinearMap

instance (a : ℝ) (ha : a ≠ 0) : DiscreteTopology (scaleLattice L a ha) := by
  unfold scaleLattice
  infer_instance

instance (a : ℝ) (ha : a ≠ 0) : IsZLattice ℝ (scaleLattice L a ha) := by
  unfold scaleLattice
  infer_instance

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **`Z_{aL}(s) = (a²)^{−s} Z_L(s)`**, as series (for every `s`). -/
theorem epsteinZeta_scale (a : ℝ) (ha : a ≠ 0) (s : ℂ) :
    epsteinZeta (scaleLattice L a ha) s = ((a ^ 2 : ℝ) : ℂ) ^ (-s) * epsteinZeta L s := by
  let e := ZLattice.comap_equiv ℝ L (scaleEquiv a ha).toLinearEquiv
  let e' : {x : L // x ≠ 0} ≃ {y : scaleLattice L a ha // y ≠ 0} :=
    e.toEquiv.subtypeEquiv fun _ ↦ e.map_ne_zero_iff.symm
  rw [epsteinZeta_def, epsteinZeta_def, ← tsum_mul_left]
  refine (e'.tsum_eq _).symm.trans (tsum_congr fun x ↦ ?_)
  have hx : (((e' x : scaleLattice L a ha)) : mixedSpace K) = a • ((x : L) : mixedSpace K) :=
    scaleEquiv_symm_apply a ha _
  rw [hx, mixedInner_smul_self, ofReal_mul,
    mul_cpow_ofReal_nonneg (sq_nonneg a) (mixedInner_self_nonneg K _)]

/-- **`Z_{aL}(s) = (a²)^{−s} Z_L(s)` for the continuations**, at every `s ≠ n/2`. -/
theorem epsteinCont_scale (a : ℝ) (ha : a ≠ 0) {s : ℂ} (hs : s ≠ halfRank K) :
    epsteinCont (scaleLattice L a ha) s = ((a ^ 2 : ℝ) : ℂ) ^ (-s) * epsteinCont L s := by
  have ha2 : ((a ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 ha)
  refine epsteinCont_eq_of_ofReal (scaleLattice L a ha)
    (F := fun s ↦ ((a ^ 2 : ℝ) : ℂ) ^ (-s) * epsteinCont L s) (fun w hw ↦ ?_) (fun t ht ↦ ?_) hs
  · exact ((differentiableAt_id.neg.const_cpow (Or.inl ha2)).mul
      (differentiableAt_epsteinCont L hw)).differentiableWithinAt
  · have ht' : halfRank K < (t : ℂ).re := by rwa [ofReal_re]
    rw [epsteinCont_eq _ ht', epsteinCont_eq _ ht', epsteinZeta_scale]

/-- **The residue of `Z_{aL}` at `n/2`** is `(a²)^{−n/2}` times that of `Z_L`. -/
theorem tendsto_epsteinCont_scale_residue (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun s : ℂ ↦ (s - halfRank K) * epsteinCont (scaleLattice L a ha) s)
      (𝓝[≠] (halfRank K : ℂ))
      (𝓝 (((a ^ 2 : ℝ) : ℂ) ^ (-(halfRank K : ℂ)) * ((π : ℂ) ^ (halfRank K : ℂ) *
        (ZLattice.covolume L : ℂ)⁻¹ * (Gamma (halfRank K))⁻¹))) := by
  have ha2 : ((a ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 ha)
  have hc : Tendsto (fun s : ℂ ↦ ((a ^ 2 : ℝ) : ℂ) ^ (-s)) (𝓝[≠] (halfRank K : ℂ))
      (𝓝 (((a ^ 2 : ℝ) : ℂ) ^ (-(halfRank K : ℂ)))) :=
    ((continuous_neg.const_cpow (Or.inl ha2)).tendsto _).mono_left nhdsWithin_le_nhds
  refine (hc.mul (tendsto_epsteinCont_residue L)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [epsteinCont_scale L a ha hs]
  ring

/-! ## Imaginary quadratic fields -/

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- An imaginary quadratic field has exactly one infinite place, and it is complex. -/
theorem nrComplexPlaces_eq_one [IsTotallyComplex K] (h2 : Module.finrank ℚ K = 2) :
    nrComplexPlaces K = 1 := by
  have h := IsTotallyComplex.finrank (K := K)
  omega

/-- **In an imaginary quadratic field `‖x‖² = N(x)`** on the whole mixed space: the single
complex place is counted once in the Euclidean form and twice in the norm. -/
theorem mixedInner_self_eq_norm [IsTotallyComplex K] (h2 : Module.finrank ℚ K = 2)
    (x : mixedSpace K) : mixedInner K x x = mixedEmbedding.norm x := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
      nrComplexPlaces_eq_one h2]
  obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have hu : (Finset.univ : Finset (InfinitePlace K)) = {w₀} := by
    ext w
    simp [hw₀ w]
  rw [mixedInner_self_eq_sum, mixedEmbedding.norm_apply, hu, Finset.sum_singleton,
    Finset.prod_singleton, (IsTotallyComplex.isComplex w₀).mult_eq_two]

end TauTrack.EpsteinZeta
