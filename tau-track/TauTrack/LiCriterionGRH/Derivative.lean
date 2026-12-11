module

public import TauTrack.LiCriterionGRH.Criterion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Xian-Jin Li's 1997 derivative formula for Li coefficients (S80, Stage L3)

This file establishes the exact bridge between the multiplicity-weighted spectral Li coefficients
`liCoeff ξ n = Σ_ρ m_ρ · Re (1 − (1 − 1/ρ)^n)` (from `LiCriterion.lean`) and Xian-Jin Li's (1997)
classical derivative formula at `s = 1`:

```
  λ_n(ξ) = Re ( (1 / (n − 1)!) · (d^n / ds^n)|_{s=1} [ s^(n − 1) · log (ξ(s) / ξ(1)) ] )
```

for every entire order-`≤ 1` completion `ξ : ℂ → ℂ` with `ξ(0) ≠ 0`, `ξ(1) ≠ 0`, zeros in the
closed critical strip `0 ≤ Re ρ ≤ 1`, and either self-dual (`m_{1−ρ} = m_ρ`) or conjugate-dual
(`m_{1−ρ̄} = m_ρ`) functional equation symmetry (the latter covering non-self-dual Dirichlet
`L(s, χ)` and ray class `L(s, ψ)`).

When `ξ(1) ∈ Complex.slitPlane`, the normalization `/ ξ(1)` drops out identically because
`deg (s^(n−1)) < n` annihilates any additive constant inside `log`. When moreover `ξ` is real on
`ℝ` with `0 < Re (ξ 1)` (as for `ζ` and Dedekind `ζ_K`), restricting to `ℝ` yields the pure
real-variable 1997 Li formula:

```
  λ_n(ξ) = (1 / (n − 1)!) · (d^n / dx^n)|_{x=1} [ x^(n − 1) · Real.log (Re (ξ x)) ].
```

The proof differentiates TauCeti's Hadamard partial-fraction expansion
`OrderLE.hasSumLocallyUniformlyOn_logDeriv_sub` term-by-term via `TendstoLocallyUniformlyOn.deriv`
at `s = 1`, handles the `k = 0` term from `OrderLE.re_logDeriv_eq_add_tsum_add_tsum`, and applies
the general Leibniz rule `iteratedDeriv_mul` to `s^(n − 1) · log (ξ(s) / ξ(1))` — requiring no
Möbius change of variables or contour integrals.

Classical: Xian-Jin Li (1997), Theorem 1; Bombieri–Lagarias (1999); Lagarias (2007).
-/

@[expose] public section

namespace TauTrack.LiCriterionGRH

open Complex Set Filter Topology TauCeti
open scoped ComplexConjugate

/-! ### Term-by-term differentiation of holomorphic local uniform limits -/

/-- If `f` is holomorphic on an open set `U`, then `iteratedDeriv k f` is holomorphic on `U`. -/
theorem differentiableOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

/-- Local uniform convergence of holomorphic functions on an open set `U` implies local uniform
convergence of all `k`-th iterated derivatives on `U`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι} {U : Set ℂ}
    (hU : IsOpen U) {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (ht : TendstoLocallyUniformlyOn F f φ U)
    (hdiff : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedDeriv k (F i)) (iteratedDeriv k f) φ U := by
  induction k with
  | zero =>
    simpa only [iteratedDeriv_zero] using ht
  | succ k ih =>
    have hdiff_k : ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv k (F i)) U :=
      hdiff.mono fun _ hi ↦ differentiableOn_iteratedDeriv hU hi k
    have h := ih.deriv hdiff_k hU
    simpa only [Function.comp_def, iteratedDeriv_succ] using h

/-- Exact `k`-th iterated derivative of `s ↦ (s - ρ)⁻¹` at any `z ≠ ρ`. -/
theorem iteratedDeriv_inv_sub (ρ : ℂ) (k : ℕ) :
    ∀ z : ℂ, z ≠ ρ →
      iteratedDeriv k (fun s : ℂ ↦ (s - ρ)⁻¹) z =
        (-1 : ℂ) ^ k * (k.factorial : ℂ) / (z - ρ) ^ (k + 1) := by
  induction k with
  | zero =>
    intro z _
    simp [one_div]
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hU : {w : ℂ | w ≠ ρ} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
    have heq : iteratedDeriv k (fun s : ℂ ↦ (s - ρ)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ((-1 : ℂ) ^ k * (k.factorial : ℂ)) * ((w - ρ) ^ (k + 1))⁻¹ := by
      filter_upwards [hU] with w hw
      rw [ih w hw, div_eq_mul_inv]
    rw [heq.deriv_eq]
    have hsub : HasDerivAt (fun w : ℂ ↦ w - ρ) 1 z := (hasDerivAt_id z).sub_const ρ
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - ρ) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k) z := by
      simpa only [mul_one, add_tsub_cancel_right] using hsub.fun_pow (k + 1)
    have hne : (z - ρ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hinv : HasDerivAt (fun w : ℂ ↦ ((w - ρ) ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k) / ((z - ρ) ^ (k + 1)) ^ 2) z :=
      hpow.inv hne
    have hmul := hinv.const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))
    rw [hmul.deriv]
    have hzn : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hzn]
    ring

/-- Finite-sum linearity of `iteratedDeriv k` for locally smooth functions. -/
private theorem iteratedDeriv_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z : ℂ}
    {k : ℕ} (h : ∀ i ∈ s, ContDiffAt ℂ k (f i) z) :
    iteratedDeriv k (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, iteratedDeriv k (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have ha_cd : ContDiffAt ℂ k (f a) z := h a (Finset.mem_insert_self a s)
    have hs_cd : ContDiffAt ℂ k (fun w ↦ ∑ i ∈ s, f i w) z :=
      ContDiffAt.sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hfun : (fun w ↦ ∑ i ∈ insert a s, f i w) = f a + (fun w ↦ ∑ i ∈ s, f i w) := by
      ext w; simp [Finset.sum_insert ha]
    rw [hfun, iteratedDeriv_add ha_cd hs_cd, Finset.sum_insert ha,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-! ### Bridge between `MeromorphicOn.divisor` and `analyticOrderNatAt` -/

/-- For an entire function `ξ` with `ξ 0 ≠ 0`, `analyticOrderAt ξ ρ ≠ ⊤` at every `ρ : ℂ`. -/
private theorem analyticOrderAt_ne_top_of_apply_zero_ne {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ0 : ξ 0 ≠ 0) (ρ : ℂ) : analyticOrderAt ξ ρ ≠ ⊤ := by
  have hm : MeromorphicOn ξ univ := fun z _ ↦ (hdiff.analyticAt z).meromorphicAt
  have htop0 : meromorphicOrderAt ξ 0 ≠ ⊤ := by
    rw [(hdiff.analyticAt 0).meromorphicOrderAt_eq,
      (hdiff.analyticAt 0).analyticOrderAt_eq_zero.mpr hξ0]
    simp
  have htop : meromorphicOrderAt ξ ρ ≠ ⊤ :=
    hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0)
      (mem_univ ρ) htop0
  rw [(hdiff.analyticAt ρ).meromorphicOrderAt_eq] at htop
  intro h
  rw [h] at htop
  exact htop rfl

/-- For an entire function `ξ` with `ξ 0 ≠ 0`, every zero has nonzero `analyticOrderNatAt`. -/
private theorem analyticOrderNatAt_ne_zero_of_apply_zero_ne {ξ : ℂ → ℂ}
    (hdiff : Differentiable ℂ ξ) (hξ0 : ξ 0 ≠ 0) {ρ : ℂ} (hρ : ξ ρ = 0) :
    analyticOrderNatAt ξ ρ ≠ 0 := by
  have hne0 : analyticOrderAt ξ ρ ≠ 0 := (hdiff.analyticAt ρ).analyticOrderAt_ne_zero.mpr hρ
  have hne_top : analyticOrderAt ξ ρ ≠ ⊤ := analyticOrderAt_ne_top_of_apply_zero_ne hdiff hξ0 ρ
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [analyticOrderNatAt, ← hm, ENat.toNat_natCast]
  intro hm0
  rw [hm0] at hm
  exact hne0 hm.symm

/-- For an entire function `ξ` with `ξ 0 ≠ 0`, the divisor value at `ρ` agrees with
`analyticOrderNatAt ξ ρ`. -/
theorem divisor_toNat_eq_analyticOrderNatAt {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ0 : ξ 0 ≠ 0) (ρ : ℂ) :
    ((MeromorphicOn.divisor ξ univ) ρ).toNat = analyticOrderNatAt ξ ρ := by
  have hmer : MeromorphicOn ξ univ := fun z _ ↦ (hdiff.analyticAt z).meromorphicAt
  rw [MeromorphicOn.divisor_apply hmer (mem_univ ρ), (hdiff.analyticAt ρ).meromorphicOrderAt_eq]
  have hne_top : analyticOrderAt ξ ρ ≠ ⊤ := analyticOrderAt_ne_top_of_apply_zero_ne hdiff hξ0 ρ
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
  simp only [analyticOrderNatAt, ← hm, ENat.map_natCast, WithTop.untop₀_coe, ENat.toNat_natCast,
    Int.toNat_natCast]

/-- For an entire function `ξ` with `ξ 0 ≠ 0`, `ρ` lies in the divisor support iff `ξ ρ = 0`. -/
theorem mem_divisor_support_iff_eq_zero {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ0 : ξ 0 ≠ 0) (ρ : ℂ) :
    ρ ∈ (MeromorphicOn.divisor ξ univ).support ↔ ξ ρ = 0 := by
  constructor
  · intro hmem
    exact (hdiff.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero hmem
  · intro hρ
    rw [Function.mem_support]
    have hpos : 0 < analyticOrderNatAt ξ ρ :=
      Nat.pos_of_ne_zero (analyticOrderNatAt_ne_zero_of_apply_zero_ne hdiff hξ0 hρ)
    rw [← divisor_toNat_eq_analyticOrderNatAt hdiff hξ0 ρ] at hpos
    omega

/-- Equivalence between the divisor support of an entire `ξ` (`ξ 0 ≠ 0`) and `{ρ // ξ ρ = 0}`. -/
private noncomputable def divisorSupportEquivZeros {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ0 : ξ 0 ≠ 0) : (MeromorphicOn.divisor ξ univ).support ≃ {ρ : ℂ // ξ ρ = 0} where
  toFun ρ := ⟨ρ.1, (mem_divisor_support_iff_eq_zero hdiff hξ0 ρ.1).mp ρ.2⟩
  invFun ρ := ⟨ρ.1, (mem_divisor_support_iff_eq_zero hdiff hξ0 ρ.1).mpr ρ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Higher derivatives of `logDeriv ξ` at `s = 1` from Hadamard's partial fractions -/

/-- **Higher Hadamard derivatives at `s = 1`**: for entire `ξ` of order `≤ 1` with `ξ 0 ≠ 0` and
`ξ 1 ≠ 0`, and every `k ≥ 1`,
`∑_ρ m_ρ · (−(−1 / (1 − ρ))^(k + 1))` converges to `(iteratedDeriv k (logDeriv ξ) 1) / k!`. -/
theorem hasSum_iteratedDeriv_logDeriv_div_factorial {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ) (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
        (analyticOrderNatAt ξ ρ.1 : ℂ) * (-((-1 / (1 - ρ.1)) ^ (k + 1))))
      (iteratedDeriv k (logDeriv ξ) 1 / (k.factorial : ℂ)) := by
  set U : Set ℂ := (MeromorphicOn.divisor ξ univ).supportᶜ
  have hU_eq : U = {z : ℂ | ξ z ≠ 0} := by
    ext z; simp [U, mem_divisor_support_iff_eq_zero hdiff hξ0]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact isOpen_ne.preimage hdiff.continuous
  have h1U : (1 : ℂ) ∈ U := by rw [hU_eq]; exact hξ1
  have hhas := hord.hasSumLocallyUniformlyOn_logDeriv_sub hdiff hξ0
  have hdiff_fin : ∀ F : Finset (MeromorphicOn.divisor ξ univ).support,
      DifferentiableOn ℂ (fun z ↦ ∑ ρ ∈ F,
        (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℂ) * (1 / (z - ρ.1) + 1 / ρ.1)) U := by
    intro F z hz
    refine (DifferentiableAt.fun_sum fun ρ _ ↦ ?_).differentiableWithinAt
    have hne : z - ρ.1 ≠ 0 := by
      intro h0
      have hzeq : z = ρ.1 := sub_eq_zero.mp h0
      exact hz (hzeq ▸ ρ.2)
    have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - ρ.1) z :=
      ((hasDerivAt_id z).sub_const ρ.1).differentiableAt
    exact ((((differentiableAt_const (1 : ℂ)).div hsub hne).add
      (differentiableAt_const _)).const_mul _)
  have htend_k := tendstoLocallyUniformlyOn_iteratedDeriv hU_open hhas
    (Eventually.of_forall hdiff_fin) k
  have hpt := htend_k.tendsto_at h1U
  have hconst_zero : ∀ c : ℂ, iteratedDeriv k (fun _ : ℂ ↦ c) 1 = 0 := fun c ↦ by
    rw [show k = (k - 1) + 1 by omega, iteratedDeriv_succ']
    simp [deriv_const']
  -- Simplify the limit: `iteratedDeriv k (logDeriv ξ - const) 1 = iteratedDeriv k (logDeriv ξ) 1`
  have hlog_cd : ContDiffAt ℂ k (logDeriv ξ) 1 := by
    have hlog_diff : DifferentiableOn ℂ (logDeriv ξ) U := by
      intro z hz
      have hne : ξ z ≠ 0 := by rwa [hU_eq] at hz
      exact (((hdiff.deriv).differentiableAt).div (hdiff z) hne).differentiableWithinAt
    exact (hlog_diff.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds h1U)
  have hlim_eq : iteratedDeriv k (fun z ↦ logDeriv ξ z - logDeriv ξ 0) 1 =
      iteratedDeriv k (logDeriv ξ) 1 := by
    have hsub : (fun z ↦ logDeriv ξ z - logDeriv ξ 0) =
        logDeriv ξ - fun _ ↦ logDeriv ξ 0 := rfl
    rw [hsub, iteratedDeriv_sub hlog_cd contDiffAt_const, hconst_zero, sub_zero]
  rw [hlim_eq] at hpt
  -- Simplify each finite sum's `k`-th derivative at `1`
  have hfin_eq : ∀ F : Finset (MeromorphicOn.divisor ξ univ).support,
      iteratedDeriv k (fun z ↦ ∑ ρ ∈ F,
          (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℂ) * (1 / (z - ρ.1) + 1 / ρ.1)) 1 =
        ∑ ρ ∈ F, (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℂ) *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (1 - ρ.1) ^ (k + 1)) := by
    intro F
    have hinv_diff_at : ∀ ρ : (MeromorphicOn.divisor ξ univ).support,
        DifferentiableOn ℂ (fun z : ℂ ↦ (z - ρ.1)⁻¹) {w | w ≠ ρ.1} := by
      intro ρ w hw
      exact (((hasDerivAt_id w).sub_const ρ.1).differentiableAt.inv
        (sub_ne_zero.mpr hw)).differentiableWithinAt
    have hterm_cd : ∀ ρ ∈ F, ContDiffAt ℂ k
        (fun z : ℂ ↦ (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℂ) *
          (1 / (z - ρ.1) + 1 / ρ.1)) 1 := by
      intro ρ _
      have hne : (1 : ℂ) ≠ ρ.1 := fun h0 ↦ h1U (h0 ▸ ρ.2)
      have hinv_cd : ContDiffAt ℂ k (fun z : ℂ ↦ 1 / (z - ρ.1)) 1 := by
        simpa only [one_div] using
          ((hinv_diff_at ρ).contDiffOn isOpen_ne).contDiffAt (isOpen_ne.mem_nhds hne)
      exact contDiffAt_const.mul (hinv_cd.add contDiffAt_const)
    rw [iteratedDeriv_finset_sum hterm_cd]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hne : (1 : ℂ) ≠ ρ.1 := fun h0 ↦ h1U (h0 ▸ ρ.2)
    have hinv_cd : ContDiffAt ℂ k (fun z : ℂ ↦ (z - ρ.1)⁻¹) 1 :=
      ((hinv_diff_at ρ).contDiffOn isOpen_ne).contDiffAt (isOpen_ne.mem_nhds hne)
    rw [iteratedDeriv_const_mul _ (by simpa only [one_div] using hinv_cd.add contDiffAt_const)]
    congr 1
    have hadd : (fun z : ℂ ↦ 1 / (z - ρ.1) + 1 / ρ.1) =
        (fun z : ℂ ↦ (z - ρ.1)⁻¹) + (fun _ ↦ 1 / ρ.1) := by ext z; simp [one_div]
    rw [hadd, iteratedDeriv_add hinv_cd contDiffAt_const, hconst_zero, add_zero,
      iteratedDeriv_inv_sub ρ.1 k 1 hne]
  have hhas_div : HasSum (fun ρ : (MeromorphicOn.divisor ξ univ).support ↦
      (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℂ) *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (1 - ρ.1) ^ (k + 1)))
      (iteratedDeriv k (logDeriv ξ) 1) := by
    change Tendsto _ atTop _
    simpa only [hfin_eq] using hpt
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hhas_scaled := hhas_div.div_const (k.factorial : ℂ)
  refine (divisorSupportEquivZeros hdiff hξ0).hasSum_iff.mp ?_
  refine hhas_scaled.congr_fun fun ρ ↦ ?_
  symm
  change (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℂ) *
      ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (1 - ρ.1) ^ (k + 1)) / (k.factorial : ℂ) =
    (analyticOrderNatAt ξ ρ.1 : ℂ) * (-((-1 / (1 - ρ.1)) ^ (k + 1)))
  rw [divisor_toNat_eq_analyticOrderNatAt hdiff hξ0 ρ.1]
  have h1ρ : (1 : ℂ) - ρ.1 ≠ 0 := sub_ne_zero.mpr fun h0 ↦ h1U (h0 ▸ ρ.2)
  rw [div_pow, pow_succ (-1 : ℂ) k]
  field_simp [hfact_ne, h1ρ]

/-! ### Functional-equation helpers for `(logDeriv ξ 1).re` and `k = 0` -/

/-- From a self-dual functional equation `ξ (1 − s) = c · ξ s` (`c ≠ 0`), we obtain
`logDeriv ξ 1 = −logDeriv ξ 0` and hence `(logDeriv ξ 1).re = −(logDeriv ξ 0).re`. -/
theorem re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub {ξ : ℂ → ℂ}
    (hdiff : Differentiable ℂ ξ) {c : ℂ} (hc : c ≠ 0)
    (hfe : ∀ s : ℂ, ξ (1 - s) = c * ξ s) :
    (logDeriv ξ 1).re = -(logDeriv ξ 0).re := by
  have h1 : HasDerivAt (fun s : ℂ ↦ ξ (1 - s)) (-deriv ξ 1) 0 := by
    have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
    have hcomp := ((hdiff (1 - 0)).hasDerivAt).comp (0 : ℂ) hsub
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun s : ℂ ↦ c * ξ s) (c * deriv ξ 0) 0 :=
    ((hdiff 0).hasDerivAt).const_mul c
  have hfun : (fun s : ℂ ↦ ξ (1 - s)) = fun s : ℂ ↦ c * ξ s := funext hfe
  rw [hfun] at h1
  have hderiv : -deriv ξ 1 = c * deriv ξ 0 := h1.unique h2
  have hval : ξ 1 = c * ξ 0 := by simpa using hfe 0
  have hld : logDeriv ξ 1 = -logDeriv ξ 0 := by
    simp only [logDeriv_apply, hval]
    have hd1 : deriv ξ 1 = -(c * deriv ξ 0) := by linear_combination -hderiv
    rw [hd1, neg_div, mul_div_mul_left _ _ hc]
  rw [hld, neg_re]

/-- From a conjugate-dual functional equation `ξ (1 − s) = ε · conj (ξ (conj s))` (`ε ≠ 0`),
differentiating along `ℝ` at `0` gives `(logDeriv ξ 1).re = −(logDeriv ξ 0).re`. -/
theorem re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub_conj {ξ : ℂ → ℂ}
    (hdiff : Differentiable ℂ ξ) {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ s : ℂ, ξ (1 - s) = ε * conj (ξ (conj s))) :
    (logDeriv ξ 1).re = -(logDeriv ξ 0).re := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ξ (1 - (t : ℂ))) (-deriv ξ 1) 0 := by
    have hc : HasDerivAt (fun s : ℂ ↦ ξ (1 - s)) (-deriv ξ 1) 0 := by
      have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 0 :=
        (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
      have hcomp := ((hdiff (1 - 0)).hasDerivAt).comp (0 : ℂ) hsub
      simpa [Function.comp_def] using hcomp
    simpa using hc.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ ↦ ε * conj (ξ (t : ℂ))) (ε * conj (deriv ξ 0)) 0 := by
    have hξr : HasDerivAt (fun t : ℝ ↦ ξ (t : ℂ)) (deriv ξ 0) 0 :=
      (hdiff 0).hasDerivAt.comp_ofReal
    have hconj : HasDerivAt (fun t : ℝ ↦ conj (ξ (t : ℂ))) (conj (deriv ξ 0)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hξr
    exact hconj.const_mul ε
  have hfun : (fun t : ℝ ↦ ξ (1 - (t : ℂ))) = fun t : ℝ ↦ ε * conj (ξ (t : ℂ)) := by
    ext t
    simpa only [Complex.conj_ofReal] using hfe (t : ℂ)
  rw [hfun] at h1
  have hderiv : -deriv ξ 1 = ε * conj (deriv ξ 0) := h1.unique h2
  have hval : ξ 1 = ε * conj (ξ 0) := by simpa using hfe 0
  have hld : logDeriv ξ 1 = -conj (logDeriv ξ 0) := by
    simp only [logDeriv_apply, hval]
    have hd1 : deriv ξ 1 = -(ε * conj (deriv ξ 0)) := by linear_combination -hderiv
    rw [hd1, neg_div, mul_div_mul_left _ _ hε, map_div₀]
  rw [hld, neg_re, conj_re]

/-- Zero-reflection equivalence `ρ ↦ 1 − ρ` on `{ρ // ξ ρ = 0}` under `m_{1 − ρ} = m_ρ`. -/
private noncomputable def zeroEquivOneSub {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ0 : ξ 0 ≠ 0) (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ) :
    {ρ : ℂ // ξ ρ = 0} ≃ {ρ : ℂ // ξ ρ = 0} :=
  have hmap : ∀ ρ : ℂ, ξ ρ = 0 → ξ (1 - ρ) = 0 := fun ρ hρ ↦ by
    have hm := analyticOrderNatAt_ne_zero_of_apply_zero_ne hdiff hξ0 hρ
    rw [← hsym ρ] at hm
    by_contra hne
    have h0 : analyticOrderAt ξ (1 - ρ) = 0 :=
      (hdiff.analyticAt _).analyticOrderAt_eq_zero.mpr hne
    exact hm (by simp [analyticOrderNatAt, h0])
  { toFun := fun ρ ↦ ⟨1 - ρ.1, hmap ρ.1 ρ.2⟩
    invFun := fun ρ ↦ ⟨1 - ρ.1, hmap ρ.1 ρ.2⟩
    left_inv := fun ρ ↦ Subtype.ext (by ring)
    right_inv := fun ρ ↦ Subtype.ext (by ring) }

/-- Conjugate zero-reflection equivalence `ρ ↦ 1 − ρ̄` on `{ρ // ξ ρ = 0}` under
`m_{1 − ρ̄} = m_ρ`. -/
private noncomputable def zeroEquivOneSubConj {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ0 : ξ 0 ≠ 0) (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - conj ρ) = analyticOrderNatAt ξ ρ) :
    {ρ : ℂ // ξ ρ = 0} ≃ {ρ : ℂ // ξ ρ = 0} :=
  have hmap : ∀ ρ : ℂ, ξ ρ = 0 → ξ (1 - conj ρ) = 0 := fun ρ hρ ↦ by
    have hm := analyticOrderNatAt_ne_zero_of_apply_zero_ne hdiff hξ0 hρ
    rw [← hsym ρ] at hm
    by_contra hne
    have h0 : analyticOrderAt ξ (1 - conj ρ) = 0 :=
      (hdiff.analyticAt _).analyticOrderAt_eq_zero.mpr hne
    exact hm (by simp [analyticOrderNatAt, h0])
  { toFun := fun ρ ↦ ⟨1 - conj ρ.1, hmap ρ.1 ρ.2⟩
    invFun := fun ρ ↦ ⟨1 - conj ρ.1, hmap ρ.1 ρ.2⟩
    left_inv := fun ρ ↦ Subtype.ext (by simp)
    right_inv := fun ρ ↦ Subtype.ext (by simp) }

/-- `liTerm (conj ρ) n = liTerm ρ n`. -/
theorem liTerm_conj (ρ : ℂ) (n : ℕ) : liTerm (conj ρ) n = liTerm ρ n := by
  unfold liTerm
  have h : (1 : ℂ) - (1 - 1 / conj ρ) ^ n = conj (1 - (1 - 1 / ρ) ^ n) := by
    simp [map_sub, map_pow, map_one]
  rw [h, conj_re]

/-- Generic `k = 0` identity for `(logDeriv ξ 1).re`: given `(logDeriv ξ 1).re = −(logDeriv ξ 0).re`
and symmetry of the `1 / (1 − ρ)` vs `1 / ρ` sums, `(logDeriv ξ 1).re = Σ_ρ m_ρ · Re (1 / (1 − ρ))`.
-/
private theorem re_logDeriv_one_eq_tsum_aux {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsum_sym :
      (∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re) =
        ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re) :
    (logDeriv ξ 1).re =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re := by
  have hsum_li1 : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re := by
    simpa only [liTerm, pow_one, sub_sub_cancel] using
      summable_liTerm hord hdiff (by norm_num) hstrip hξ0 1
  have hsum_div : Summable fun ρ : (MeromorphicOn.divisor ξ univ).support ↦
      (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℝ) * (1 / ρ.1).re := by
    refine ((divisorSupportEquivZeros hdiff hξ0).summable_iff.mpr hsum_li1).congr fun ρ ↦ ?_
    change (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re = _
    rw [divisor_toNat_eq_analyticOrderNatAt hdiff hξ0 ρ.1]
  have hre := hord.re_logDeriv_eq_add_tsum_add_tsum hdiff hξ0 hsum_div hξ1
  have htsum1 : (∑' ρ : (MeromorphicOn.divisor ξ univ).support,
        (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℝ) * (1 / (1 - ρ.1)).re) =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re := by
    rw [← (divisorSupportEquivZeros hdiff hξ0).tsum_eq]
    refine tsum_congr fun ρ ↦ ?_
    change (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℝ) * (1 / (1 - ρ.1)).re =
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re
    rw [divisor_toNat_eq_analyticOrderNatAt hdiff hξ0 ρ.1]
  have htsum2 : (∑' ρ : (MeromorphicOn.divisor ξ univ).support,
        (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℝ) * (1 / ρ.1).re) =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re := by
    rw [← (divisorSupportEquivZeros hdiff hξ0).tsum_eq]
    refine tsum_congr fun ρ ↦ ?_
    change (((MeromorphicOn.divisor ξ univ) ρ.1).toNat : ℝ) * (1 / ρ.1).re =
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re
    rw [divisor_toNat_eq_analyticOrderNatAt hdiff hξ0 ρ.1]
  rw [htsum1, htsum2, ← hsum_sym] at hre
  linarith

/-- Self-dual `k = 0` identity: `(logDeriv ξ 1).re = Σ_ρ m_ρ · Re (1 / (1 − ρ))`. -/
theorem re_logDeriv_one_eq_tsum_of_one_sub {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ) :
    (logDeriv ξ 1).re =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re := by
  refine re_logDeriv_one_eq_tsum_aux hord hdiff hstrip hξ0 hξ1 hre01 ?_
  rw [← (zeroEquivOneSub hdiff hξ0 hsym).tsum_eq]
  refine tsum_congr fun ρ ↦ ?_
  change (analyticOrderNatAt ξ (1 - ρ.1) : ℝ) * (1 / (1 - (1 - ρ.1))).re =
    (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re
  rw [hsym ρ.1, sub_sub_cancel]

/-- Conjugate-dual `k = 0` identity: `(logDeriv ξ 1).re = Σ_ρ m_ρ · Re (1 / (1 − ρ))`. -/
theorem re_logDeriv_one_eq_tsum_of_one_sub_conj {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - conj ρ) = analyticOrderNatAt ξ ρ) :
    (logDeriv ξ 1).re =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re := by
  refine re_logDeriv_one_eq_tsum_aux hord hdiff hstrip hξ0 hξ1 hre01 ?_
  rw [← (zeroEquivOneSubConj hdiff hξ0 hsym).tsum_eq]
  refine tsum_congr fun ρ ↦ ?_
  change (analyticOrderNatAt ξ (1 - conj ρ.1) : ℝ) * (1 / (1 - (1 - conj ρ.1))).re =
    (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re
  rw [hsym ρ.1, sub_sub_cancel]
  have h1 : (1 / conj ρ.1 : ℂ) = conj (1 / ρ.1) := by simp
  rw [h1, conj_re]

/-! ### Binomial combination: `liCoeff ξ n` as a finite sum of derivatives of `logDeriv ξ` -/

/-- Generic binomial identity linking `liCoeff ξ n` to `iteratedDeriv (m − 1) (logDeriv ξ) 1`. -/
private theorem liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_aux {ξ : ℂ → ℂ}
    (hord : OrderLE ξ 1) (hdiff : Differentiable ℂ ξ) (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre1 : (logDeriv ξ 1).re =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re)
    (hsum_inv1 : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re)
    {n : ℕ} (hn : 1 ≤ n)
    (hli_sym : liCoeff ξ n =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * liTerm (1 - ρ.1) n) :
    liCoeff ξ n =
      (∑ m ∈ Finset.Icc 1 n, (n.choose m : ℂ) *
        iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ)).re := by
  -- For each `m ∈ Finset.Icc 1 n`, identify the real part of the `m`-th summand as a `HasSum`
  let F : ℕ → {ρ : ℂ // ξ ρ = 0} → ℝ := fun m ρ ↦
    if m = 1 then (analyticOrderNatAt ξ ρ.1 : ℝ) * ((n : ℝ) * (1 / (1 - ρ.1)).re)
    else (analyticOrderNatAt ξ ρ.1 : ℝ) *
      (((n.choose m : ℂ) * (-((-1 / (1 - ρ.1)) ^ m))).re)
  have hhas_m : ∀ m ∈ Finset.Icc 1 n,
      HasSum (F m)
        (((n.choose m : ℂ) * iteratedDeriv (m - 1) (logDeriv ξ) 1 /
          ((m - 1).factorial : ℂ)).re) := by
    intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    by_cases hmeq : m = 1
    · subst hmeq
      simp only [F, ↓reduceIte, Nat.choose_one_right, Nat.sub_self, iteratedDeriv_zero,
        Nat.factorial_zero, Nat.cast_one, div_one]
      have hre_mul : ((n : ℂ) * logDeriv ξ 1).re = (n : ℝ) * (logDeriv ξ 1).re := by
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      rw [hre_mul, hre1]
      have hhs := (hsum_inv1.hasSum).mul_left (n : ℝ)
      refine hhs.congr_fun fun ρ ↦ ?_
      ring
    · have hk : 1 ≤ m - 1 := by omega
      have hkm : m - 1 + 1 = m := by omega
      have hhs_c := (hasSum_iteratedDeriv_logDeriv_div_factorial hord hdiff hξ0 hξ1 hk).mul_left
        (n.choose m : ℂ)
      have hhs_r := Complex.reCLM.hasSum hhs_c
      have hval : Complex.reCLM ((n.choose m : ℂ) *
          (iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ))) =
          ((n.choose m : ℂ) * iteratedDeriv (m - 1) (logDeriv ξ) 1 /
            ((m - 1).factorial : ℂ)).re := by
        simp only [Complex.reCLM_apply, mul_div_assoc]
      rw [hval] at hhs_r
      refine hhs_r.congr_fun fun ρ ↦ ?_
      simp only [F, hmeq, ↓reduceIte, Complex.reCLM_apply, hkm]
      have hre_nat : ((n.choose m : ℂ) * ((analyticOrderNatAt ξ ρ.1 : ℂ) *
          (-((-1 / (1 - ρ.1)) ^ m)))).re =
          (analyticOrderNatAt ξ ρ.1 : ℝ) *
            ((n.choose m : ℂ) * (-((-1 / (1 - ρ.1)) ^ m))).re := by
        have hswap : (n.choose m : ℂ) * ((analyticOrderNatAt ξ ρ.1 : ℂ) *
            (-((-1 / (1 - ρ.1)) ^ m))) =
            (analyticOrderNatAt ξ ρ.1 : ℂ) *
              ((n.choose m : ℂ) * (-((-1 / (1 - ρ.1)) ^ m))) := by ring
        rw [hswap, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact hre_nat.symm
  -- Sum the `HasSum` identities over `m ∈ Finset.Icc 1 n`
  have hhas_tot : HasSum (fun ρ : {ρ : ℂ // ξ ρ = 0} ↦ ∑ m ∈ Finset.Icc 1 n, F m ρ)
      (∑ m ∈ Finset.Icc 1 n, ((n.choose m : ℂ) *
        iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ)).re) :=
    hasSum_sum hhas_m
  -- Rewrite the inner finite sum as `m_ρ · liTerm (1 − ρ) n` via the binomial theorem
  have hinner : ∀ ρ : {ρ : ℂ // ξ ρ = 0},
      ∑ m ∈ Finset.Icc 1 n, F m ρ = (analyticOrderNatAt ξ ρ.1 : ℝ) * liTerm (1 - ρ.1) n := by
    intro ρ
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hF1 : F 1 ρ = (analyticOrderNatAt ξ ρ.1 : ℝ) * ((n : ℝ) * (1 / (1 - ρ.1)).re) := by
      simp [F]
    have hFtail : ∑ m ∈ Finset.Icc 2 n, F m ρ =
        (analyticOrderNatAt ξ ρ.1 : ℝ) *
          (∑ m ∈ Finset.Icc 2 n, ((n.choose m : ℂ) * (-((-1 / (1 - ρ.1)) ^ m))).re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : m ≠ 1 := by have := (Finset.mem_Icc.mp hm).1; omega
      simp [F, hm1]
    rw [hF1, hFtail, ← mul_add]
    congr 1
    -- Binomial theorem: `1 - (1 - 1 / w)^n = n / w - ∑_{m=2}^n C(n, m) (-1 / w)^m`
    set w : ℂ := 1 - ρ.1
    have hbinom : 1 - (1 - 1 / w) ^ n =
        (n : ℂ) * (1 / w) + ∑ m ∈ Finset.Icc 2 n, (n.choose m : ℂ) * (-((-1 / w) ^ m)) := by
      have hexp : (1 - 1 / w) ^ n =
          ∑ m ∈ Finset.range (n + 1), (-1 / w) ^ m * (n.choose m : ℂ) := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun m _ ↦ by simp [neg_div]
      have hrange : Finset.range (n + 1) = {0, 1} ∪ Finset.Icc 2 n := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 n) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        simp only [Finset.mem_Icc] at hm2
        omega
      rw [hexp, hrange, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
        Nat.choose_one_right]
      have hneg_sum : -(∑ m ∈ Finset.Icc 2 n, (-1 / w) ^ m * (n.choose m : ℂ)) =
          ∑ m ∈ Finset.Icc 2 n, (n.choose m : ℂ) * (-((-1 / w) ^ m)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      linear_combination hneg_sum
    rw [liTerm, hbinom, Complex.add_re, Complex.re_sum]
    congr 1
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rw [hli_sym, Complex.re_sum]
  exact (hhas_tot.congr_fun fun ρ ↦ (hinner ρ).symm).tsum_eq

/-- Self-dual binomial derivative formula for `liCoeff ξ n`. -/
theorem liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub {ξ : ℂ → ℂ}
    (hord : OrderLE ξ 1) (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff ξ n =
      (∑ m ∈ Finset.Icc 1 n, (n.choose m : ℂ) *
        iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ)).re := by
  have hre1 := re_logDeriv_one_eq_tsum_of_one_sub hord hdiff hstrip hξ0 hξ1 hre01 hsym
  have hsum_li1 : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re := by
    simpa only [liTerm, pow_one, sub_sub_cancel] using
      summable_liTerm hord hdiff (by norm_num) hstrip hξ0 1
  have hsum_inv1 : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re := by
    refine ((zeroEquivOneSub hdiff hξ0 hsym).summable_iff.mpr hsum_li1).congr fun ρ ↦ ?_
    change (analyticOrderNatAt ξ (1 - ρ.1) : ℝ) * (1 / (1 - ρ.1)).re = _
    rw [hsym ρ.1]
  have hli_sym : liCoeff ξ n =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * liTerm (1 - ρ.1) n := by
    rw [liCoeff, weightedLiCoeff, ← (zeroEquivOneSub hdiff hξ0 hsym).tsum_eq]
    refine tsum_congr fun ρ ↦ ?_
    change (analyticOrderNatAt ξ (1 - ρ.1) : ℝ) * liTerm (1 - ρ.1) n = _
    rw [hsym ρ.1]
  exact liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_aux hord hdiff hξ0 hξ1
    hre1 hsum_inv1 hn hli_sym

/-- Conjugate-dual binomial derivative formula for `liCoeff ξ n`. -/
theorem liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub_conj {ξ : ℂ → ℂ}
    (hord : OrderLE ξ 1) (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - conj ρ) = analyticOrderNatAt ξ ρ)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff ξ n =
      (∑ m ∈ Finset.Icc 1 n, (n.choose m : ℂ) *
        iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ)).re := by
  have hre1 := re_logDeriv_one_eq_tsum_of_one_sub_conj hord hdiff hstrip hξ0 hξ1 hre01 hsym
  have hsum_li1 : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / ρ.1).re := by
    simpa only [liTerm, pow_one, sub_sub_cancel] using
      summable_liTerm hord hdiff (by norm_num) hstrip hξ0 1
  have hsum_inv1 : Summable fun ρ : {ρ : ℂ // ξ ρ = 0} ↦
      (analyticOrderNatAt ξ ρ.1 : ℝ) * (1 / (1 - ρ.1)).re := by
    refine ((zeroEquivOneSubConj hdiff hξ0 hsym).summable_iff.mpr hsum_li1).congr fun ρ ↦ ?_
    change (analyticOrderNatAt ξ (1 - conj ρ.1) : ℝ) * (1 / (1 - conj ρ.1)).re = _
    rw [hsym ρ.1]
    have h1 : (1 / (1 - conj ρ.1) : ℂ) = conj (1 / (1 - ρ.1)) := by
      simp [map_sub, map_one]
    rw [h1, conj_re]
  have hli_sym : liCoeff ξ n =
      ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℝ) * liTerm (1 - ρ.1) n := by
    rw [liCoeff, weightedLiCoeff, ← (zeroEquivOneSubConj hdiff hξ0 hsym).tsum_eq]
    refine tsum_congr fun ρ ↦ ?_
    change (analyticOrderNatAt ξ (1 - conj ρ.1) : ℝ) * liTerm (1 - conj ρ.1) n = _
    rw [hsym ρ.1]
    have h1 : (1 : ℂ) - conj ρ.1 = conj (1 - ρ.1) := by simp
    rw [h1, liTerm_conj]
  exact liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_aux hord hdiff hξ0 hξ1
    hre1 hsum_inv1 hn hli_sym

/-! ### General Leibniz rule: Xian-Jin Li's 1997 `s^(n − 1) · log ξ(s)` formula -/

/-- Generic Leibniz identity: for any smooth `g` near `1` whose derivative agrees locally with
`logDeriv ξ`, `(iteratedDeriv n (s ↦ s^(n − 1) · g s) 1) / (n − 1)!` equals the binomial sum
`Σ_{m=1}^n C(n, m) · iteratedDeriv (m − 1) (logDeriv ξ) 1 / (m − 1)!`. -/
private theorem iteratedDeriv_pow_mul_eq_sum_of_deriv_eq {ξ g : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hg_cd : ContDiffAt ℂ n g 1) (hg_deriv : deriv g =ᶠ[𝓝 1] logDeriv ξ) :
    iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * g s) 1 / ((n - 1).factorial : ℂ) =
      ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℂ) *
        iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ) := by
  have hf_cd : ContDiffAt ℂ n (fun s : ℂ ↦ s ^ (n - 1)) 1 :=
    (contDiff_id.pow (n - 1)).contDiffAt
  have hmul : (fun s : ℂ ↦ s ^ (n - 1) * g s) = (fun s : ℂ ↦ s ^ (n - 1)) * g := rfl
  rw [hmul, iteratedDeriv_mul hf_cd hg_cd, Finset.sum_range_succ]
  -- The `i = n` term vanishes since `(n − 1).descFactorial n = 0`
  have hlast : iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1)) 1 = 0 := by
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
  rw [hlast, mul_zero, zero_mul, add_zero, Finset.sum_div]
  -- Reindex `i ∈ Finset.range n` via `m = n - i ∈ Finset.Icc 1 n`
  refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
  · intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    set m : ℕ := n - i
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by omega
    have hderiv_g : iteratedDeriv m g 1 = iteratedDeriv (m - 1) (logDeriv ξ) 1 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, iteratedDeriv_succ']
      exact hg_deriv.iteratedDeriv_eq (m - 1)
    rw [iteratedDeriv_pow, one_pow, mul_one, hderiv_g]
    have hch : n.choose i = n.choose m := by
      have hi_eq : i = n - m := by omega
      rw [hi_eq, Nat.choose_symm hmn]
    have hdesc : (m - 1).factorial * (n - 1).descFactorial i = (n - 1).factorial := by
      have hsub : n - 1 - i = m - 1 := by omega
      simpa only [hsub] using Nat.factorial_mul_descFactorial (show i ≤ n - 1 by omega)
    have hfact1 : ((n - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfact2 : ((m - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdesc_c : ((m - 1).factorial : ℂ) * ((n - 1).descFactorial i : ℂ) =
        ((n - 1).factorial : ℂ) := by exact_mod_cast hdesc
    rw [hch]
    field_simp [hfact1, hfact2]
    linear_combination (n.choose m : ℂ) * iteratedDeriv (m - 1) (logDeriv ξ) 1 * hdesc_c

/-- **Li's 1997 complex derivative identity (normalized `/ ξ 1`, valid for every `ξ 1 ≠ 0`)**:
`(1 / (n − 1)!) · (d^n / ds^n)|_{s=1} [ s^(n − 1) · log (ξ s / ξ 1) ]` equals the binomial sum
`Σ_{m=1}^n C(n, m) · iteratedDeriv (m − 1) (logDeriv ξ) 1 / (m − 1)!`. -/
theorem iteratedDeriv_pow_mul_log_div_eq_sum {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ1 : ξ 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (ξ s / ξ 1)) 1 /
        ((n - 1).factorial : ℂ) =
      ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℂ) *
        iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ) := by
  let V : Set ℂ := (fun s : ℂ ↦ ξ s / ξ 1) ⁻¹' Complex.slitPlane
  have hV_open : IsOpen V :=
    Complex.isOpen_slitPlane.preimage (hdiff.continuous.div_const _)
  have h1V : (1 : ℂ) ∈ V := by
    change ξ 1 / ξ 1 ∈ Complex.slitPlane
    rw [div_self hξ1]
    exact Complex.one_mem_slitPlane
  have hg_diff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.log (ξ s / ξ 1)) V := fun s hs ↦
    (by simpa only [Function.comp_def] using
      (Complex.differentiableAt_log hs).comp s ((hdiff s).div_const (ξ 1)) :
      DifferentiableAt ℂ (fun s : ℂ ↦ Complex.log (ξ s / ξ 1)) s).differentiableWithinAt
  have hg_cd : ContDiffAt ℂ n (fun s : ℂ ↦ Complex.log (ξ s / ξ 1)) 1 :=
    (hg_diff.contDiffOn hV_open).contDiffAt (hV_open.mem_nhds h1V)
  have hg_deriv : deriv (fun s : ℂ ↦ Complex.log (ξ s / ξ 1)) =ᶠ[𝓝 1] logDeriv ξ := by
    filter_upwards [hV_open.mem_nhds h1V] with s hs
    have hcomp : HasDerivAt (fun s : ℂ ↦ Complex.log (ξ s / ξ 1))
        ((ξ s / ξ 1)⁻¹ * (deriv ξ s / ξ 1)) s := by
      simpa only [Function.comp_def] using
        (Complex.hasDerivAt_log hs).comp s ((hdiff s).hasDerivAt.div_const (ξ 1))
    rw [hcomp.deriv, logDeriv_apply]
    have hξs : ξ s ≠ 0 := by
      intro h0
      simp [V, h0] at hs
    field_simp [hξ1, hξs]
  exact iteratedDeriv_pow_mul_eq_sum_of_deriv_eq hn hg_cd hg_deriv

/-- **Li's 1997 complex derivative identity (unnormalized `log (ξ s)`, whenever
`ξ 1 ∈ Complex.slitPlane`)**:
`(1 / (n − 1)!) · (d^n / ds^n)|_{s=1} [ s^(n − 1) · log (ξ s) ]` equals the binomial sum
`Σ_{m=1}^n C(n, m) · iteratedDeriv (m − 1) (logDeriv ξ) 1 / (m − 1)!`. -/
theorem iteratedDeriv_pow_mul_log_eq_sum {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hslit : ξ 1 ∈ Complex.slitPlane) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (ξ s)) 1 /
        ((n - 1).factorial : ℂ) =
      ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℂ) *
        iteratedDeriv (m - 1) (logDeriv ξ) 1 / ((m - 1).factorial : ℂ) := by
  let V : Set ℂ := ξ ⁻¹' Complex.slitPlane
  have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage hdiff.continuous
  have h1V : (1 : ℂ) ∈ V := hslit
  have hg_diff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.log (ξ s)) V := fun s hs ↦
    (by simpa only [Function.comp_def] using
      (Complex.differentiableAt_log hs).comp s (hdiff s) :
      DifferentiableAt ℂ (fun s : ℂ ↦ Complex.log (ξ s)) s).differentiableWithinAt
  have hg_cd : ContDiffAt ℂ n (fun s : ℂ ↦ Complex.log (ξ s)) 1 :=
    (hg_diff.contDiffOn hV_open).contDiffAt (hV_open.mem_nhds h1V)
  have hg_deriv : deriv (fun s : ℂ ↦ Complex.log (ξ s)) =ᶠ[𝓝 1] logDeriv ξ := by
    filter_upwards [hV_open.mem_nhds h1V] with s hs
    have hcomp : HasDerivAt (fun s : ℂ ↦ Complex.log (ξ s)) ((ξ s)⁻¹ * deriv ξ s) s := by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_log hs).comp s (hdiff s).hasDerivAt
    rw [hcomp.deriv, logDeriv_apply, inv_mul_eq_div]
  exact iteratedDeriv_pow_mul_eq_sum_of_deriv_eq hn hg_cd hg_deriv

/-! ### Packaged Li 1997 derivative formulas (complex and pure real) -/

/-- **Xian-Jin Li's 1997 formula (self-dual `m_{1−ρ} = m_ρ`, normalized `/ ξ 1`)**. -/
theorem liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff ξ n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (ξ s / ξ 1)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  rw [iteratedDeriv_pow_mul_log_div_eq_sum hdiff hξ1 hn]
  exact liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub
    hord hdiff hstrip hξ0 hξ1 hre01 hsym hn

/-- **Xian-Jin Li's 1997 formula (conjugate-dual `m_{1−ρ̄} = m_ρ`, normalized `/ ξ 1`)**:
valid for all non-self-dual Dirichlet `L(s, χ)` and ray class `L(s, ψ)`. -/
theorem liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub_conj {ξ : ℂ → ℂ}
    (hord : OrderLE ξ 1) (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1) (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - conj ρ) = analyticOrderNatAt ξ ρ)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff ξ n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (ξ s / ξ 1)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  rw [iteratedDeriv_pow_mul_log_div_eq_sum hdiff hξ1 hn]
  exact liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub_conj
    hord hdiff hstrip hξ0 hξ1 hre01 hsym hn

/-- **Xian-Jin Li's 1997 formula (self-dual, unnormalized `log (ξ s)` when `ξ 1 ∈ slitPlane`)**. -/
theorem liCoeff_eq_re_iteratedDeriv_pow_mul_log_of_one_sub {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (hslit : ξ 1 ∈ Complex.slitPlane)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff ξ n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (ξ s)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  have hξ1 : ξ 1 ≠ 0 := fun h0 ↦ Complex.zero_notMem_slitPlane (h0 ▸ hslit)
  rw [iteratedDeriv_pow_mul_log_eq_sum hdiff hslit hn]
  exact liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub
    hord hdiff hstrip hξ0 hξ1 hre01 hsym hn

/-- Restriction of iterated complex derivatives of a holomorphic function that is real on an open
real interval around `x₀`. -/
private theorem iteratedDeriv_ofReal_eq {F : ℂ → ℂ} {G : ℝ → ℝ} {x₀ r : ℝ}
    (hdiff : DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) r))
    (hreal : ∀ x : ℝ, dist x x₀ < r → F (x : ℂ) = (G x : ℂ)) (k : ℕ) :
    ∀ x : ℝ, dist x x₀ < r →
      iteratedDeriv k F (x : ℂ) = Complex.ofReal (iteratedDeriv k G x) := by
  induction k with
  | zero =>
    intro x hx
    simpa only [iteratedDeriv_zero] using hreal x hx
  | succ k ih =>
    intro x hx
    have hFk_diff : DifferentiableOn ℂ (iteratedDeriv k F) (Metric.ball (x₀ : ℂ) r) :=
      differentiableOn_iteratedDeriv Metric.isOpen_ball hdiff k
    have hx_ball : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      simpa [Real.dist_eq] using hx
    have hhasC : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F (x : ℂ)) (x : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (hFk_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt
    have hhasR : HasDerivAt (fun y : ℝ ↦ Complex.ofReal (iteratedDeriv k G y))
        (iteratedDeriv (k + 1) F (x : ℂ)) x := by
      refine hhasC.comp_ofReal.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact (ih y hy).symm
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hhasR
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hhasR
    have hre_eq : iteratedDeriv (k + 1) G x = (iteratedDeriv (k + 1) F (x : ℂ)).re := by
      rw [iteratedDeriv_succ]
      exact (by simpa [Function.comp_def] using hre :
        HasDerivAt (iteratedDeriv k G) (iteratedDeriv (k + 1) F (x : ℂ)).re x).deriv
    have him_eq : (iteratedDeriv (k + 1) F (x : ℂ)).im = 0 := by
      have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (iteratedDeriv (k + 1) F (x : ℂ)).im x := by
        simpa [Function.comp_def] using him
      exact h0.unique (hasDerivAt_const x (0 : ℝ))
    exact Complex.ext (by simp [hre_eq]) (by simp [him_eq])

/-- **Pure real-variable Xian-Jin Li 1997 Theorem 1**: when `ξ` is real on `ℝ` and
`0 < (ξ 1).re` (as for `ζ` and Dedekind `ζ_K`),
`liCoeff ξ n = (1 / (n − 1)!) · (d^n / dx^n)|_{x=1} [ x^(n − 1) · Real.log (Re (ξ x)) ]`. -/
theorem liCoeff_eq_iteratedDeriv_real_log_of_one_sub {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ) (hstrip : ∀ ρ, ξ ρ = 0 → ρ.re ∈ Icc 0 1)
    (hξ0 : ξ 0 ≠ 0) (hreal : ∀ x : ℝ, (ξ x).im = 0) (hpos1 : 0 < (ξ 1).re)
    (hre01 : (logDeriv ξ 1).re = -(logDeriv ξ 0).re)
    (hsym : ∀ ρ, analyticOrderNatAt ξ (1 - ρ) = analyticOrderNatAt ξ ρ)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff ξ n =
      iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (ξ x).re) 1 /
        ((n - 1).factorial : ℝ) := by
  have hslit1 : ξ 1 ∈ Complex.slitPlane := Or.inl hpos1
  let V : Set ℂ := ξ ⁻¹' Complex.slitPlane
  have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage hdiff.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open 1 hslit1
  set F : ℂ → ℂ := fun s ↦ s ^ (n - 1) * Complex.log (ξ s)
  set G : ℝ → ℝ := fun x ↦ x ^ (n - 1) * Real.log (ξ x).re
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (1 : ℂ) r) := by
    intro s hs
    have hlog : DifferentiableAt ℂ (fun w ↦ Complex.log (ξ w)) s :=
      (Complex.differentiableAt_log (hball hs)).comp s (hdiff s)
    exact ((differentiableAt_id.pow (n - 1)).mul hlog).differentiableWithinAt
  have hFG : ∀ x : ℝ, dist x 1 < r → F (x : ℂ) = (G x : ℂ) := by
    intro x hx
    have hxV : ξ (x : ℂ) ∈ Complex.slitPlane := by
      refine hball ?_
      rw [Metric.mem_ball, Complex.dist_eq, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl,
        ← Complex.ofReal_sub, Complex.norm_real]
      simpa [Real.dist_eq] using hx
    have hre_pos : 0 < (ξ (x : ℂ)).re := by
      rcases hxV with h | h
      · exact h
      · exact absurd (hreal x) h
    have hξ_eq : ξ (x : ℂ) = ((ξ (x : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [hreal x])
    simp only [F, G, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    conv_lhs => rw [hξ_eq]
    rw [Complex.ofReal_log hre_pos.le]
  have hderiv_eq := iteratedDeriv_ofReal_eq hF_diff hFG n 1 (by simpa using hr)
  rw [Complex.ofReal_one] at hderiv_eq
  rw [liCoeff_eq_re_iteratedDeriv_pow_mul_log_of_one_sub
    hord hdiff hstrip hξ0 hslit1 hre01 hsym hn]
  change (iteratedDeriv n F (1 : ℂ) / ((n - 1).factorial : ℂ)).re = _
  rw [hderiv_eq]
  have hcast : Complex.ofReal (iteratedDeriv n G 1) / ((n - 1).factorial : ℂ) =
      Complex.ofReal (iteratedDeriv n G 1 / ((n - 1).factorial : ℝ)) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

end TauTrack.LiCriterionGRH
