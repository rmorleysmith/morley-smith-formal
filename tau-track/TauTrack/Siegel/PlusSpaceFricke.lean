module

public import TauTrack.Siegel.PlusSpaceComponents

/-!
# The Fricke component of a plus cusp form

For `h ∈ S⁺_{k−½}(Γ₀(4N))` with `Φ(x) = h(x/4N)`, the `S`-law of the theta components forces
`Σ_μ F_μ(−1/σ) = 2N C(σ) F_0(σ)`. So the component `F_0` is determined by `h` at the cusp `0`:

  `F₀(σ) = h(−1/4Nσ) / (2N C(σ))`,   `C(σ) = σᵏ (−2Niσ)^{−1/2}`.

This file shows that `F₀` is a cusp form of period one: the `T`-law `F₀(σ + 1) = F₀(σ)` comes from
`γ = (−1 0; 4N −1) ∈ Γ₀(4N)` at the point `−1/4Nσ` and the branch identity
`(1 + i)√N C(x) C(σ) = C(σ + 1)` (`sFactorLevel_mul`), `x = −1/σ − 1`; holomorphy is that of `h` and
of `C`; decay at `i∞` is the cusp condition of `h` at `S`. Mathlib's `q`-expansion then gives
coefficients `a_m`, `a_0 = 0`, absolutely summable, and the family `b(4Nm) = a_m` (`frickeFamily`)
is the coefficient family of `F₀` in the variable `e(σ/4N)`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane Manifold

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

variable {N : ℕ} [NeZero N] {k : ℤ}

theorem gauss4N_one_ne_zero : gauss4N N 1 ≠ 0 := by
  rw [gauss4N_one]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine mul_ne_zero (fun h ↦ ?_) (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne')
  have := congrArg Complex.re h
  simp at this

theorem differentiableAt_sFactorLevel {σ : ℂ} (hσ : 0 < σ.im) :
    DifferentiableAt ℂ (sFactorLevel N k) σ := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  show DifferentiableAt ℂ (fun σ : ℂ ↦ σ ^ k / (-I * (2 * N * σ)) ^ (1 / 2 : ℂ)) σ
  refine (differentiableAt_id.zpow (Or.inl hσ0)).div ?_
    (PlusCuspFormLevel.cpow_ne_zero_level (N := N) hσ)
  exact (by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ -I * (2 * N * σ)) σ).cpow
    (differentiableAt_const _) (mem_slitPlane_iff.mpr (Or.inl (re_neg_I_mul_pos_level N hσ)))

/-- `‖C(σ)‖² · 2N‖σ‖ = ‖σ‖^{2k}`. -/
theorem norm_sFactorLevel_sq {σ : ℂ} (hσ : 0 < σ.im) :
    ‖sFactorLevel N k σ‖ ^ 2 * (2 * N * ‖σ‖) = ‖σ‖ ^ (2 * k) := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hA0 := PlusCuspFormLevel.cpow_ne_zero_level (N := N) hσ
  have sq_half : ((-I * (2 * N * σ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (2 * N * σ) := by
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have hA : ‖(-I * (2 * N * σ)) ^ (1 / 2 : ℂ)‖ ^ 2 = 2 * N * ‖σ‖ := by
    rw [← norm_pow, sq_half]
    simp
  have hA' : ‖(-I * (2 * N * σ)) ^ (1 / 2 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hA0
  unfold sFactorLevel
  rw [norm_div, div_pow, ← hA, div_mul_cancel₀ _ (pow_ne_zero 2 hA'), norm_zpow, ← zpow_natCast,
    ← zpow_mul]
  congr 1
  push_cast
  ring

variable (N) in
/-- The point `4Nσ ∈ ℍ`. -/
noncomputable def scaleFour (σ : ℍ) : ℍ :=
  ⟨4 * N * σ, by
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h : (4 * (N : ℂ) * σ).im = 4 * N * σ.im := by simp
    rw [h]
    have := σ.im_pos
    positivity⟩

theorem tendsto_scaleFour : Tendsto (scaleFour N) UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold UpperHalfPlane.atImInfty
  rw [tendsto_comap_iff]
  have : UpperHalfPlane.im ∘ scaleFour N = fun σ : ℍ ↦ 4 * N * σ.im := by
    funext σ
    simp [scaleFour]
  rw [this]
  exact tendsto_comap.const_mul_atTop (by positivity)

namespace PlusCuspFormLevel

variable (H : PlusCuspFormLevel N k)

/-- **The Fricke component** `F₀(σ) = h(−1/4Nσ) / (2N C(σ))`. -/
noncomputable def frickeComp (σ : ℂ) : ℂ :=
  qser H.coeff ((-1 / σ) / (4 * N)) / (2 * N * sFactorLevel N k σ)

/-- **The `T`-law of the Fricke component**: `F₀(σ + 1) = F₀(σ)`. -/
theorem frickeComp_add_one (hk : Even k) {σ : ℂ} (hσ : 0 < σ.im) :
    H.frickeComp (σ + 1) = H.frickeComp σ := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hσ1 : 0 < (σ + 1).im := by simpa using hσ
  have hσ10 : σ + 1 ≠ 0 := fun h ↦ by simp [h] at hσ1
  set x : ℂ := -1 / σ - 1 with hxdef
  have hx : 0 < x.im := by simpa [hxdef] using im_neg_inv_pos_level hσ
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have h : (-1 : ℤ) * (-1) - 4 * N * 0 = 1 := by ring
  have hT := H.transform (gammaLevel N h) (gammaLevel_mem N h) (wPoint N hx (-1))
  rw [coe_gammaLevel_smul N h hx] at hT
  have hw : ((wPoint N hx (-1) : ℍ) : ℂ) = (-1 / σ) / (4 * N) := by
    show (x + ((-(-1) : ℤ) : ℂ)) / (4 * N) = _
    rw [hxdef]
    push_cast
    ring
  have himg : (-1 / x + ((-1 : ℤ) : ℂ)) / (4 * N) = (-1 / (σ + 1)) / (4 * N) := by
    congr 1
    rw [hxdef]
    have : -1 / σ - 1 = -(σ + 1) / σ := by field_simp; ring
    rw [this]
    push_cast
    field_simp
    ring
  rw [hw, himg] at hT
  set j := thetaAutomorphy (gammaLevel N h) (wPoint N hx (-1)) with hjdef
  have hj0 : j ≠ 0 := thetaAutomorphy_ne_zero _ _
  have hjz := thetaAutomorphy_gammaLevel_zpow N hk h hx
  have hθ := cpow_eq_gauss4N_mul_thetaAutomorphy N h hx
  rw [← hjdef, neg_neg] at hθ
  rw [← hjdef] at hjz
  have hA0 := cpow_ne_zero_level (N := N) hx
  have hg := gauss4N_one_ne_zero (N := N)
  have hjk : j ^ (2 * k - 1) = sFactorLevel N k x * gauss4N N 1 := by
    apply mul_right_cancel₀ hj0
    rw [← zpow_add_one₀ hj0, sub_add_cancel, hjz]
    unfold sFactorLevel
    rw [hθ]
    field_simp
  have hC := sFactorLevel_mul N hk hσ1 hx hσ (by rw [hxdef]; field_simp; ring)
  have hCx := sFactorLevel_ne_zero (N := N) (k := k) hx
  have hCσ := sFactorLevel_ne_zero (N := N) (k := k) hσ
  unfold frickeComp
  rw [hT, hjk, ← hC]
  field_simp

/-- `‖F₀(σ)‖² = (4N)^{2k−1}/(2N) · ‖h(Sz)‖²/|z|^{2k−1}` at `z = 4Nσ`. -/
theorem norm_frickeComp_sq (σ : ℍ) :
    ‖H.frickeComp σ‖ ^ 2 = ((4 * N : ℝ) ^ (2 * k - 1) / (2 * N)) *
      normSlashSq k (qser H.coeff) ModularGroup.S (scaleFour N σ) := by
  have hσ := σ.im_pos
  have hσ0 : (σ : ℂ) ≠ 0 := σ.ne_zero
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hn : 0 < ‖(σ : ℂ)‖ := norm_pos_iff.mpr hσ0
  have hC := norm_sFactorLevel_sq (N := N) (k := k) hσ
  set z : ℍ := scaleFour N σ with hz
  have hSz : ((ModularGroup.S • z : ℍ) : ℂ) = (-1 / (σ : ℂ)) / (4 * N) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp only [hz, scaleFour, UpperHalfPlane.coe_mk]
    field_simp
  have hden : ‖(ModularGroup.S 1 0 : ℂ) * (z : ℂ) + ModularGroup.S 1 1‖ = 4 * N * ‖(σ : ℂ)‖ := by
    simp [ModularGroup.S, hz, scaleFour]
  unfold normSlashSq frickeComp
  rw [hSz, hden, norm_div, div_pow, norm_mul, norm_mul, mul_pow, mul_pow]
  set m := ‖(σ : ℂ)‖ ^ (2 * k - 1) with hm
  have hm0 : m ≠ 0 := zpow_ne_zero _ hn.ne'
  have h2k : ‖(σ : ℂ)‖ ^ (2 * k) = m * ‖(σ : ℂ)‖ := by
    rw [hm, ← zpow_add_one₀ hn.ne', sub_add_cancel]
  have hCs : ‖sFactorLevel N k σ‖ ^ 2 = m / (2 * N) := by
    have h1 : ‖sFactorLevel N k σ‖ ^ 2 * (2 * N) * ‖(σ : ℂ)‖ = m * ‖(σ : ℂ)‖ := by
      rw [← h2k, ← hC]; ring
    rw [eq_div_iff (by positivity)]
    exact mul_right_cancel₀ hn.ne' h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have hNn : ‖(N : ℂ)‖ = N := by simp
  rw [hCs, h2, hNn, mul_zpow, mul_zpow, ← hm]
  have h4 : (4 : ℝ) ^ (2 * k - 1) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h4' : (N : ℝ) ^ (2 * k - 1) ≠ 0 := zpow_ne_zero _ hN.ne'
  field_simp
  rw [mul_zpow]
  ring

theorem differentiableAt_frickeComp {σ : ℂ} (hσ : 0 < σ.im) :
    DifferentiableAt ℂ H.frickeComp σ := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h4 : 0 < ((-1 / σ) / (4 * N)).im := im_div_four_mul_pos N (im_neg_inv_pos_level hσ)
  have hD := differentiableOn_qser H.qsummable H.coeff_nonpos
  have hU : {τ : ℂ | 0 < τ.im} ∈ nhds ((-1 / σ) / (4 * N)) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h4
  have hg : DifferentiableAt ℂ (fun σ : ℂ ↦ (-1 / σ) / (4 * N)) σ :=
    ((differentiableAt_const _).div differentiableAt_id hσ0).div_const _
  have hq : DifferentiableAt ℂ (fun σ : ℂ ↦ qser H.coeff ((-1 / σ) / (4 * N))) σ :=
    DifferentiableAt.comp (g := qser H.coeff) (f := fun σ : ℂ ↦ (-1 / σ) / (4 * N)) σ
      (hD.differentiableAt hU) hg
  exact hq.div ((differentiableAt_sFactorLevel hσ).const_mul _)
    (mul_ne_zero (mul_ne_zero two_ne_zero hN) (sFactorLevel_ne_zero hσ))

theorem tendsto_frickeComp :
    Tendsto (fun σ : ℍ ↦ H.frickeComp σ) UpperHalfPlane.atImInfty (𝓝 0) := by
  have hS := (H.zero_at_cusps ModularGroup.S).comp (tendsto_scaleFour (N := N))
  have h2 : Tendsto (fun σ : ℍ ↦ ‖H.frickeComp σ‖ ^ 2) UpperHalfPlane.atImInfty (𝓝 0) := by
    simp_rw [H.norm_frickeComp_sq]
    simpa using hS.const_mul ((4 * N : ℝ) ^ (2 * k - 1) / (2 * N))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt

theorem mdifferentiable_frickeComp : MDiff (fun σ : ℍ ↦ H.frickeComp σ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hD : DifferentiableOn ℂ H.frickeComp {z : ℂ | 0 < z.im} :=
    fun z hz ↦ (H.differentiableAt_frickeComp hz).differentiableWithinAt
  refine hD.congr fun z hz ↦ ?_
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem periodic_frickeComp (hk : Even k) :
    Function.Periodic ((fun σ : ℍ ↦ H.frickeComp σ) ∘ UpperHalfPlane.ofComplex) ((1 : ℝ) : ℂ) := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  rw [add_comm]
  exact H.frickeComp_add_one hk τ.im_pos

/-- The `q`-expansion coefficients `a_m` of `F₀(σ) = Σ_m a_m e(mσ)`. -/
noncomputable def frickeCoeff (m : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (fun σ : ℍ ↦ H.frickeComp σ)).coeff m

theorem hasSum_frickeCoeff (hk : Even k) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ H.frickeCoeff m * cexp (2 * π * I * ((m : ℂ) * τ))) (H.frickeComp τ) := by
  have h := UpperHalfPlane.hasSum_qExpansion one_pos (H.periodic_frickeComp hk)
    H.mdifferentiable_frickeComp (UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty H.tendsto_frickeComp) τ
  convert h using 2 with m
  rw [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  unfold frickeCoeff
  congr 2
  push_cast
  ring

theorem frickeCoeff_zero (hk : Even k) : H.frickeCoeff 0 = 0 := by
  have hper := H.periodic_frickeComp hk
  have hbdd := UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty H.tendsto_frickeComp
  unfold frickeCoeff
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper H.mdifferentiable_frickeComp hbdd) hper]
  exact UpperHalfPlane.IsZeroAtImInfty.valueAtInfty_eq_zero H.tendsto_frickeComp

variable (N) in
theorem natMul_injective : Function.Injective (fun m : ℕ ↦ (4 * N * m : ℤ)) := by
  intro a b hab
  have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  exact_mod_cast mul_left_cancel₀ h4N hab

/-- The coefficient family of `F₀` in the variable `e(σ/4N)`: `b(4Nm) = a_m`, `m ≥ 1`. -/
noncomputable def frickeFamily (D : ℤ) : ℂ :=
  if 0 < D ∧ (4 * N : ℤ) ∣ D then H.frickeCoeff (D / (4 * N)).toNat else 0

theorem frickeFamily_natMul (hk : Even k) (m : ℕ) :
    H.frickeFamily (4 * N * m) = H.frickeCoeff m := by
  have h4N : (0 : ℤ) < 4 * N := by have := NeZero.ne N; positivity
  unfold frickeFamily
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [H.frickeCoeff_zero hk]
  · have hc : 0 < (4 * N * m : ℤ) ∧ (4 * N : ℤ) ∣ 4 * N * m := ⟨by positivity, dvd_mul_right _ _⟩
    simp only [hc, and_self, ↓reduceIte]
    rw [Int.mul_ediv_cancel_left _ h4N.ne']
    simp

theorem frickeFamily_nonpos : ∀ D ≤ 0, H.frickeFamily D = 0 := by
  intro D hD
  unfold frickeFamily
  have hc : ¬ (0 < D ∧ (4 * N : ℤ) ∣ D) := fun h ↦ by linarith [h.1]
  simp only [hc, ↓reduceIte]

theorem frickeFamily_eq_zero {D : ℤ} (h : ¬ (4 * N : ℤ) ∣ D) : H.frickeFamily D = 0 := by
  unfold frickeFamily
  have hc : ¬ (0 < D ∧ (4 * N : ℤ) ∣ D) := fun h' ↦ h h'.2
  simp only [hc, ↓reduceIte]

theorem frickeFamily_mem_range {D : ℤ} (hD : H.frickeFamily D ≠ 0) :
    D ∈ Set.range (fun m : ℕ ↦ (4 * N * m : ℤ)) := by
  unfold frickeFamily at hD
  split_ifs at hD with h
  · obtain ⟨hpos, l, hl⟩ := h
    have hl0 : 0 ≤ l := by
      have h4N : (0 : ℤ) < 4 * N := by have := NeZero.ne N; positivity
      nlinarith
    exact ⟨l.toNat, by simp [Int.toNat_of_nonneg hl0, hl]⟩
  · exact absurd rfl hD

theorem hasSum_frickeFamily (hk : Even k) {σ : ℂ} (hσ : 0 < σ.im) :
    HasSum (fun D : ℤ ↦ H.frickeFamily D * cexp (2 * π * I * (D * (σ / (4 * N)))))
      (H.frickeComp σ) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := H.hasSum_frickeCoeff hk ⟨σ, hσ⟩
  refine ((natMul_injective N).hasSum_iff fun D hD ↦ ?_).mp ?_
  · by_contra hne
    exact hD (H.frickeFamily_mem_range (left_ne_zero_of_mul hne))
  · convert h using 1
    funext m
    simp only [Function.comp_apply, H.frickeFamily_natMul hk]
    congr 2
    push_cast
    field_simp

theorem qsummable_frickeFamily (hk : Even k) : QSummable H.frickeFamily := by
  intro y hy
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set τ : ℍ := ⟨((4 * N * y : ℝ) : ℂ) * I, by simp; positivity⟩ with hτ
  have hs := summable_norm_iff.mpr (H.hasSum_frickeCoeff hk τ).summable
  refine ((natMul_injective N).summable_iff fun D hD ↦ ?_).mp ?_
  · by_contra hne
    exact hD (H.frickeFamily_mem_range (norm_ne_zero_iff.mp (left_ne_zero_of_mul hne)))
  · refine hs.congr fun m ↦ ?_
    simp only [Function.comp_apply, H.frickeFamily_natMul hk, norm_mul]
    congr 1
    rw [show 2 * π * I * ((m : ℂ) * τ) = 2 * π * I * (((m : ℤ) : ℂ) * τ) by push_cast; ring,
      norm_cexp_qn]
    congr 1
    simp [hτ]
    ring

theorem frickeComp_eq_qser (hk : Even k) {σ : ℂ} (hσ : 0 < σ.im) :
    H.frickeComp σ = qser H.frickeFamily (σ / (4 * N)) :=
  ((H.hasSum_frickeFamily hk hσ).tsum_eq).symm

end PlusCuspFormLevel

end TauTrack.Siegel.PlusSpace
