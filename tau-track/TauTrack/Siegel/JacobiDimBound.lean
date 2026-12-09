module

public import TauTrack.Siegel.KohnenTwelve
public import TauTrack.Siegel.JacobiDimTwelve

/-!
# `dim J^cusp_{k,1} ≤ dim S_k + dim S_{k+2}` in every weight

`JacobiDimOne.lean` and `JacobiDimTwelve.lean` proved `J^cusp_{10,1} = ℂ φ_{10,1}` and
`J^cusp_{12,1} = ℂ φ_{12,1}` through the Taylor development at `z = 0`: for a Jacobi cusp form
`f` of weight `k` and index 1 with coefficients `c(n, r) = d(4n − r²)`, `χ₀(τ) = f(τ, 0)` lies in
`S_k`, `χ₂(τ) = ∂²_z f(τ, 0)` lies in `S_{k+2}` once `χ₀ = 0` (`chi2_S`), and `χ₀ = χ₂ = 0` forces
`d = 0` (`d_eq_zero_of_AB`). This file runs the same argument in every weight.

* `levelOneDimM k`, `levelOneDimS k`: `⌊k/12⌋` or `⌊k/12⌋ + 1` according as `k ≡ 2 (mod 12)` or not,
  and one less (`dim M_k`, `dim S_k` for even `k ≥ 0`).
* `modularForm_eq_zero_of_dimM_le`: a level-one modular form of weight `k` vanishing to order
  `≥ levelOneDimM k` at `i∞` is zero. For `k ≢ 2` this is Mathlib's Sturm bound; for `k ≡ 2` it is
  one sharper, by division by `Δ` down to `M₂ = 0`.
* `qser_coeff_eq_zero_of_low`: a `q`-series with an `S`-law of weight `k` whose coefficients vanish
  up to `levelOneDimS k` is zero.
* **`jacobi_one_eq_zero_of_low`**: if the first `levelOneDimS k` coefficients of `χ₀` and the first
  `levelOneDimS (k + 2)` coefficients of `χ₂` vanish, then `d = 0`.
* **`finrank_jacobiCuspCoeffs_le`**: the coefficient functions of Jacobi cusp forms of weight `k`
  and index 1 form a finite-dimensional space of dimension `≤ levelOneDimS k + levelOneDimS (k+2)`.
* `levelOneDimS_add_eq_one_iff`: for even `k` the bound is `1` exactly at `k = 10, 12, 14`, and `0`
  exactly at `k ≤ 8` (`levelOneDimS_add_eq_zero_iff`).
* `jacobi_line_eq`: at `k = 10, 14` every Jacobi cusp form of index 1 is `d(3)` times a fixed `φ`
  with `c₀(3) = 1` (weight 12 is `jacobi_twelve_one_eq`, normalised by `d(4) + 2d(3)`).
* **`hecke_maassLiftOfCusp_eigen_of_line`**: in any weight, if the Jacobi cusp forms of index 1 form
  a line, the Maass lift of its generator is a Hecke eigenform at every prime (the first
  Fourier–Jacobi coefficient of `T(p)F` lies on the line, which is Kohnen's relation);
  `hecke_maassLiftOfCusp_line` gives the eigenvalue at `k = 10, 14`. `PhiFourteen.lean` applies it
  to `χ₁₄`.

Classical: Eichler–Zagier (1985), §3 (the Taylor development `J_{k,1} ↪ M_k ⊕ S_{k+2}`) and
Theorem 9.3 (equality); Maass (1979), Kohnen (1980) for the Hecke relation. Here only the
inequality, by our own coefficient argument; the equality `= dim S_k + dim S_{k+2} = dim S_{2k−2}` is
`JacobiDimEq.lean`. The lift of every newform of weight `2k − 2` is not formalised.
-/

@[expose] public section

open Complex ModularForm Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Siegel

/-! ## Level-one dimensions and the sharp vanishing order -/

/-- `dim M_k(SL₂(ℤ))` for even `k ≥ 0`: `⌊k/12⌋` if `k ≡ 2 (mod 12)`, else `⌊k/12⌋ + 1`. -/
def levelOneDimM (k : ℕ) : ℕ := if k % 12 = 2 then k / 12 else k / 12 + 1

/-- `dim S_k(SL₂(ℤ))` for even `k ≥ 0`. -/
def levelOneDimS (k : ℕ) : ℕ := levelOneDimM k - 1

/-- **A level-one modular form of weight `k` vanishing to order `levelOneDimM k` at `i∞` is
zero.** For `k ≢ 2 (mod 12)` this is Mathlib's `sturm_bound_levelOne_nat`; for `k ≡ 2` the bound
is one lower, by division by `Δ` down to `M₂ = 0`. -/
theorem modularForm_eq_zero_of_dimM_le {k : ℕ} {f : ModularForm 𝒮ℒ (k : ℤ)}
    (h : (levelOneDimM k : ℕ∞) ≤ (qExpansion 1 f).order) : f = 0 := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  by_cases hk : k % 12 = 2
  · simp only [levelOneDimM, hk, ↓reduceIte] at h
    rcases lt_or_ge k 12 with hk12 | hk12
    · obtain rfl : k = 2 := by omega
      exact rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f
    · have h1 : (1 : ℕ∞) ≤ (qExpansion 1 f).order :=
        le_trans (by exact_mod_cast (show 1 ≤ k / 12 by omega)) h
      have h0 : (qExpansion 1 f).coeff 0 = 0 :=
        PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by norm_num) h1)
      suffices CuspForm.discriminantEquiv (toCuspForm f h0) = 0 by
        simpa [CuspForm.discriminantEquiv.map_eq_zero_iff, DFunLike.ext_iff]
      rw [← mcast_eq_zero_iff (b := ↑(k - 12)) (by lia) rfl]
      refine ih (k - 12) (by lia) ?_
      have hsucc : k / 12 = (k - 12) / 12 + 1 := by lia
      have hM : levelOneDimM (k - 12) = (k - 12) / 12 := by
        simp only [levelOneDimM, show (k - 12) % 12 = 2 by omega, ↓reduceIte]
      rw [hM]
      rw [qExpansion_eq_qExpansion_discriminant_mul f h0, PowerSeries.order_mul,
        discriminant_qExpansion_order, add_comm, hsucc, Nat.cast_add, Nat.cast_one] at h
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top 1)).mp h
  · simp only [levelOneDimM, hk, ↓reduceIte] at h
    refine sturm_bound_levelOne_nat (lt_of_lt_of_le ?_ h)
    exact_mod_cast Nat.lt_succ_self _

/-! ## `q`-series -/

/-- The coefficients of a `q`-series that is a level-one modular form are its `q`-expansion. -/
theorem qser_coeff_eq_qExpansion {k : ℤ} {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0)
    (F : ModularForm 𝒮ℒ k) (hF : ∀ τ : ℂ, ∀ hτ : 0 < τ.im, F ⟨τ, hτ⟩ = qser b τ) (n : ℕ) :
    b n = (qExpansion 1 F).coeff n := by
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 F).coeff m with ha
  let b' : ℤ → ℂ := fun n ↦ if 0 ≤ n then a n.toNat else 0
  have hF' : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ b' n * cexp (2 * π * I * (n * τ))) (qser b τ) := by
    intro τ hτ
    have hq := ModularForm.hasSum_qExpansion F (h := 1) one_pos one_mem_strictPeriods_SL ⟨τ, hτ⟩
    rw [← hF τ hτ]
    have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ)) := Nat.cast_injective
    rw [← hinj.hasSum_iff]
    · convert hq using 1
      funext m
      show (if (0 : ℤ) ≤ (m : ℤ) then a (m : ℤ).toNat else 0) *
          cexp (2 * π * I * ((m : ℤ) * τ)) = a m * (Function.Periodic.qParam 1 τ) ^ m
      simp only [Nat.cast_nonneg, ↓reduceIte]
      rw [Int.toNat_natCast, Function.Periodic.qParam,
        ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    · intro x hx
      have : x < 0 := by
        by_contra h; push Not at h; exact hx ⟨x.toNat, by simp [h]⟩
      simp [b', not_le.mpr this]
  have hu : ∀ n, b n = b' n := coef_eq_of_hasSum_one (fun τ hτ ↦ hasSum_qser hb hb0 hτ) hF'
  rw [hu n]
  simp [b', a]

/-- **A `q`-series with an `S`-law of weight `k` whose coefficients vanish up to
`levelOneDimS k` is zero.** -/
theorem qser_coeff_eq_zero_of_low (k : ℕ) {b : ℤ → ℂ} (hb : QSummable b)
    (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → qser b (-1 / τ) = τ ^ (k : ℤ) * qser b τ)
    (hlow : ∀ n : ℤ, n ≤ levelOneDimS k → b n = 0) (n : ℤ) : b n = 0 := by
  set F : ModularForm 𝒮ℒ (k : ℤ) := (cuspFormOfQSeries k b hb hb0 hS : ModularForm 𝒮ℒ k)
  have hF : ∀ τ : ℂ, ∀ hτ : 0 < τ.im, F ⟨τ, hτ⟩ = qser b τ := fun τ hτ ↦ rfl
  have hc := qser_coeff_eq_qExpansion hb hb0 F hF
  have hF0 : F = 0 := by
    refine modularForm_eq_zero_of_dimM_le (PowerSeries.nat_le_order _ _ fun m hm ↦ ?_)
    rw [← hc m]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact hb0 0 le_rfl
    · exact hlow m (by unfold levelOneDimS; omega)
  rcases le_or_gt n 0 with hn | hn
  · exact hb0 n hn
  · lift n to ℕ using hn.le
    rw [hc n, hF0]
    simp [qExpansion_zero]

/-! ## The Taylor development in weight `k` -/

theorem im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
  have : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτ0
  rw [neg_div, neg_neg]; positivity

/-- **A Jacobi cusp form of weight `k` and index 1 is determined by `levelOneDimS k` coefficients
of `χ₀ = f(·, 0)` and `levelOneDimS (k + 2)` coefficients of `χ₂ = ∂²_z f(·, 0)`.** -/
theorem jacobi_one_eq_zero_of_low (k : ℕ) {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ (k : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)
    (hneg : ∀ N ≤ 0, d N = 0)
    (hA : ∀ n : ℤ, n ≤ levelOneDimS k → jAcoef d n = 0)
    (hB : ∀ n : ℤ, n ≤ levelOneDimS (k + 2) → jBcoef d n = 0) :
    ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = 0 := by
  have hA' : ∀ n, jAcoef d n = 0 := by
    refine qser_coeff_eq_zero_of_low k (chi_fiber0 hexp).1 (jAcoef_nonpos hneg)
      (fun τ hτ ↦ ?_) hA
    rw [← f_zero_eq_qser hexp hτ, ← f_zero_eq_qser hexp (im_neg_inv_pos hτ)]
    have := hS τ hτ 0
    simpa using this
  have h0 : ∀ τ : ℂ, 0 < τ.im → f τ 0 = 0 := by
    intro τ hτ
    rw [f_zero_eq_qser hexp hτ]
    unfold qser
    simp [hA']
  have hB' : ∀ n, jBcoef d n = 0 := by
    refine qser_coeff_eq_zero_of_low (k + 2) (chi_fiber2 hexp).1 (jBcoef_nonpos hneg)
      (fun τ hτ ↦ ?_) hB
    rw [← jH_zero_eq_qser hexp hτ, ← jH_zero_eq_qser hexp (im_neg_inv_pos hτ),
      chi2_S hexp hS h0 hτ]
    push_cast
    rfl
  exact d_eq_zero_of_AB hneg hA' hB'

/-! ## The coefficient space and its dimension -/

/-- `χ₀`'s `n`-th coefficient as a finite sum. -/
noncomputable def jAfin (d : ℤ → ℂ) (n : ℤ) : ℂ := ∑ r ∈ Finset.Icc (-(2 * n)) (2 * n), jc d n r

/-- `χ₂`'s `n`-th coefficient as a finite sum. -/
noncomputable def jBfin (d : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc (-(2 * n)) (2 * n), jc d n r * jW (n, r) * jW (n, r)

theorem jc_eq_zero_of_not_mem_Icc {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) {n r : ℤ}
    (hr : r ∉ Finset.Icc (-(2 * n)) (2 * n)) : jc d n r = 0 := by
  unfold jc
  apply hneg
  rw [Finset.mem_Icc, not_and_or] at hr
  rcases hr with h | h <;> push Not at h <;> nlinarith

theorem jAcoef_eq_jAfin {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (n : ℤ) :
    jAcoef d n = jAfin d n :=
  tsum_eq_sum fun _ hr ↦ jc_eq_zero_of_not_mem_Icc hneg hr

theorem jBcoef_eq_jBfin {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (n : ℤ) :
    jBcoef d n = jBfin d n :=
  tsum_eq_sum fun _ hr ↦ by rw [jc_eq_zero_of_not_mem_Icc hneg hr, zero_mul, zero_mul]

/-- **The coefficient functions of Jacobi cusp forms of weight `k` and index 1.** A function
`d : ℤ → ℂ` on discriminants, vanishing at `N ≤ 0` and off `N ≡ 0, 3 (mod 4)`, such that
`Σ d(4n − r²) qⁿζʳ` converges to a function with the `S`-law of weight `k` and index 1. Every
`JacobiForm k 1` with coefficients `d(4n − r²)`, `d(N) = 0` for `N ≤ 0`, gives one
(`discPart_mem_jacobiCuspCoeffs`). -/
def jacobiCuspCoeffs (k : ℤ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {d | (∀ N ≤ 0, d N = 0) ∧ DiscSupported d ∧ ∃ f : ℂ → ℂ → ℂ,
    (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (f τ z)) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, 0, fun _ _ _ ↦ by simp [jc, hasSum_zero],
    fun _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro d e ⟨hd0, hd4, f, hf, hfS⟩ ⟨he0, he4, g, hg, hgS⟩
    refine ⟨fun N hN ↦ by simp [hd0 N hN, he0 N hN], fun N hN ↦ by simp [hd4 N hN, he4 N hN],
      fun τ z ↦ f τ z + g τ z, fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
    · convert (hf τ hτ z).add (hg τ hτ z) using 1
      funext nr; simp [jc, add_mul]
    · beta_reduce; rw [hfS τ hτ z, hgS τ hτ z]; ring
  smul_mem' := by
    rintro c d ⟨hd0, hd4, f, hf, hfS⟩
    refine ⟨fun N hN ↦ by simp [hd0 N hN], fun N hN ↦ by simp [hd4 N hN],
      fun τ z ↦ c * f τ z, fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
    · convert (hf τ hτ z).mul_left c using 1
      funext nr; simp [jc, mul_assoc]
    · beta_reduce; rw [hfS τ hτ z]; ring

/-- The coefficient function of a Jacobi cusp form lies in `jacobiCuspCoeffs`. -/
theorem discPart_mem_jacobiCuspCoeffs {k : ℤ} (ψ : JacobiForm k 1) {c₀ : ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (ψ.toFun τ z))
    (hneg : ∀ N ≤ 0, c₀ N = 0) : discPart c₀ ∈ jacobiCuspCoeffs k :=
  ⟨discPart_neg hneg, discSupported_discPart c₀, ψ.toFun,
    fun τ hτ z ↦ by simpa only [jc_discPart] using hc τ hτ z,
    fun _ hτ z ↦ JacobiForm.S_law ψ hτ z⟩

/-- The Taylor coefficients: the first `a` coefficients of `χ₀` and the first `b` of `χ₂`. -/
noncomputable def jacobiTaylor (a b : ℕ) : (ℤ → ℂ) →ₗ[ℂ] (Fin a → ℂ) × (Fin b → ℂ) where
  toFun d := (fun i ↦ jAfin d (i + 1), fun j ↦ jBfin d (j + 1))
  map_add' d e := by
    ext i <;> simp [jAfin, jBfin, jc, Finset.sum_add_distrib, add_mul]
  map_smul' c d := by
    ext i <;> simp [jAfin, jBfin, jc, Finset.mul_sum, mul_assoc]

theorem jacobiTaylor_injective (k : ℕ) :
    Function.Injective
      ((jacobiTaylor (levelOneDimS k) (levelOneDimS (k + 2))).domRestrict
        (jacobiCuspCoeffs k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨d, hd0, hd4, f, hf, hfS⟩ hT
  have hT' := congrArg Prod.fst hT
  have hT'' := congrArg Prod.snd hT
  simp only [LinearMap.domRestrict_apply, jacobiTaylor, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero] at hT' hT''
  have hA : ∀ n : ℤ, n ≤ levelOneDimS k → jAcoef d n = 0 := by
    intro n hn
    rcases le_or_gt n 0 with h | h
    · exact jAcoef_nonpos hd0 n h
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
      have := congrFun hT' ⟨m, by omega⟩
      rw [jAcoef_eq_jAfin hd0]
      simpa using this
  have hB : ∀ n : ℤ, n ≤ levelOneDimS (k + 2) → jBcoef d n = 0 := by
    intro n hn
    rcases le_or_gt n 0 with h | h
    · exact jBcoef_nonpos hd0 n h
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
      have := congrFun hT'' ⟨m, by omega⟩
      rw [jBcoef_eq_jBfin hd0]
      simpa using this
  have h03 := jacobi_one_eq_zero_of_low k hf hfS hd0 hA hB
  ext N
  by_cases hN : N % 4 = 0 ∨ N % 4 = 3
  · exact h03 N hN
  · exact hd4 N (by omega)

instance (k : ℕ) : FiniteDimensional ℂ (jacobiCuspCoeffs k) :=
  Module.Finite.of_injective _ (jacobiTaylor_injective k)

/-- **`dim J^cusp_{k,1} ≤ dim S_k + dim S_{k+2}`**, on coefficient functions. -/
theorem finrank_jacobiCuspCoeffs_le (k : ℕ) :
    Module.finrank ℂ (jacobiCuspCoeffs k) ≤ levelOneDimS k + levelOneDimS (k + 2) := by
  have h := LinearMap.finrank_le_finrank_of_injective (jacobiTaylor_injective k)
  simpa [Module.finrank_prod, Module.finrank_fin_fun] using h

/-! ## Lines -/

/-- The bound is `1` exactly in weights `10, 12, 14` (among even `k`). -/
theorem levelOneDimS_add_eq_one_iff {k : ℕ} (hk : Even k) :
    levelOneDimS k + levelOneDimS (k + 2) = 1 ↔ k = 10 ∨ k = 12 ∨ k = 14 := by
  obtain ⟨j, rfl⟩ := hk
  unfold levelOneDimS levelOneDimM
  split_ifs <;> omega

/-- The bound is `0` exactly in weights `0, 2, 4, 6, 8` (among even `k`): `J^cusp_{k,1} = 0`. -/
theorem levelOneDimS_add_eq_zero_iff {k : ℕ} (hk : Even k) :
    levelOneDimS k + levelOneDimS (k + 2) = 0 ↔ k ≤ 8 := by
  obtain ⟨j, rfl⟩ := hk
  unfold levelOneDimS levelOneDimM
  split_ifs <;> omega

theorem jBcoef_one_eq_zero {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (h3 : d 3 = 0) :
    jBcoef d 1 = 0 := by
  unfold jBcoef
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  unfold jc
  rcases lt_trichotomy r 0 with h | rfl | h
  · rcases eq_or_lt_of_le (show r ≤ -1 by omega) with rfl | h'
    · norm_num [h3]
    · rw [hneg _ (by nlinarith), zero_mul, zero_mul]
  · simp [jW]
  · rcases eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | h'
    · norm_num [h3]
    · rw [hneg _ (by nlinarith), zero_mul, zero_mul]

/-- **In weights `k` with `dim S_k = 0` and `dim S_{k+2} = 1` (that is, `k = 10, 14`), a Jacobi cusp
form of index 1 with `d(3) = 0` vanishes.** -/
theorem jacobi_line_eq_zero {k : ℕ} (hk0 : levelOneDimS k = 0) (hk1 : levelOneDimS (k + 2) = 1)
    {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ (k : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)
    (hneg : ∀ N ≤ 0, d N = 0) (h3 : d 3 = 0) : ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = 0 := by
  refine jacobi_one_eq_zero_of_low k hexp hS hneg (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · exact jAcoef_nonpos hneg n (by rw [hk0] at hn; exact_mod_cast hn)
  · rw [hk1] at hn
    rcases le_or_gt n 0 with h | h
    · exact jBcoef_nonpos hneg n h
    · obtain rfl : n = 1 := by push_cast at hn; omega
      exact jBcoef_one_eq_zero hneg h3

/-- **The line**: in weights `10` and `14`, every Jacobi cusp form of index 1 is `d(3)` times a
fixed one `φ` with `c₀(3) = 1`. -/
theorem jacobi_line_eq {k : ℕ} (hk0 : levelOneDimS k = 0) (hk1 : levelOneDimS (k + 2) = 1)
    (φ : JacobiForm k 1) {c₀ : ℤ → ℂ}
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hc₀ : ∀ N ≤ 0, c₀ N = 0) (hc₃ : c₀ 3 = 1) (ψ : JacobiForm k 1) {d : ℤ → ℂ}
    (hd : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (ψ.toFun τ z))
    (hneg : ∀ N ≤ 0, d N = 0) : ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = d 3 * c₀ N := by
  intro N hN
  have h := jacobi_line_eq_zero hk0 hk1 (f := fun τ z ↦ ψ.toFun τ z - d 3 * φ.toFun τ z)
    (d := fun N ↦ d N - d 3 * c₀ N) (fun τ hτ z ↦ ?_) (fun τ hτ z ↦ ?_)
    (fun N hN ↦ by simp [hneg N hN, hc₀ N hN]) (by simp [hc₃]) N hN
  · exact sub_eq_zero.mp h
  · convert (hd τ hτ z).sub ((hφ τ hτ z).mul_left (d 3)) using 1
    funext nr
    simp only [jc]
    ring
  · show ψ.toFun (-1 / τ) (z / τ) - d 3 * φ.toFun (-1 / τ) (z / τ) =
      τ ^ (k : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) * (ψ.toFun τ z - d 3 * φ.toFun τ z)
    rw [JacobiForm.S_law ψ hτ, JacobiForm.S_law φ hτ]
    ring

/-! ## A line lifts to a Hecke eigenform -/

/-- Kohnen's `T(p²)` on `c` at `N`, plus `(p^{k−1} + p^{k−2}) c(N)`: by `heckeRHS_maassA_one`, the
coefficients of the first Fourier–Jacobi coefficient of `T(p)` of a Maass lift. -/
noncomputable def kohnenShift (k : ℤ) (c : ℤ → ℂ) (p : ℕ) (N : ℤ) : ℂ :=
  c ((p : ℤ) ^ 2 * N) + (kronDisc (-N) p : ℂ) * (p : ℂ) ^ (k - 2) * c N +
    (p : ℂ) ^ (2 * k - 3) * (if (p : ℤ) ^ 2 ∣ N then c (N / (p : ℤ) ^ 2) else 0) +
    ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) * c N

theorem kohnenShift_nonpos {k : ℤ} {c : ℤ → ℂ} (hz : ∀ N ≤ 0, c N = 0) (p : ℕ) :
    ∀ N ≤ 0, kohnenShift k c p N = 0 := by
  intro N hN
  have hp2 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := by positivity
  unfold kohnenShift
  rw [hz _ (mul_nonpos_of_nonneg_of_nonpos hp2 hN), hz N hN]
  split_ifs with h
  · rcases eq_or_lt_of_le hp2 with h0 | h0
    · rw [← h0, Int.ediv_zero, hz 0 le_rfl]; simp
    · rw [hz _ (Int.ediv_nonpos_of_nonpos_of_neg hN h0)]; simp
  · simp

/-- `kohnenShift` at `N = 3` for `c` with `c(3) = 1`: the Saito–Kurokawa eigenvalue
`c(3p²) + (−3/p) p^{k−2} + p^{k−2} + p^{k−1}`. -/
theorem kohnenShift_discPart_three {k : ℤ} {c : ℤ → ℂ} {p : ℕ} (hp : p.Prime) (hc₃ : c 3 = 1) :
    kohnenShift k (discPart c) p 3 = c ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ (k - 2) +
      (p : ℂ) ^ (k - 2) + (p : ℂ) ^ (k - 1) := by
  have h2 : 2 ≤ p := hp.two_le
  have hndvd : ¬ (p : ℤ) ^ 2 ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast h2
      nlinarith
    omega
  have hm : ((p : ℤ) ^ 2 * 3) % 4 = 0 ∨ ((p : ℤ) ^ 2 * 3) % 4 = 3 := by
    rcases sq_mod_four (p : ℤ) with h | h <;> omega
  unfold kohnenShift
  simp only [hndvd, ↓reduceIte, discPart, hm, show (3 : ℤ) % 4 = 3 by norm_num, or_true, ↓reduceIte, hc₃]
  ring

section Lift

variable {k : ℤ} {c₀ : ℤ → ℂ} (hk : 1 ≤ k) (hke : Even k) (hneg : ∀ N ≤ 0, c₀ N = 0)
  (φ : JacobiForm k 1)
  (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (φ.toFun τ z))

include hk hke hneg φ hφ in
/-- **The first Fourier–Jacobi coefficient of `T(p)` of a Maass lift**, in every weight. -/
theorem coeff_hecke_maassLiftOfCusp_one {p : ℕ} [NeZero p] (hp : p.Prime) (n r : ℤ) :
    (hecke k p (maassLiftOfCusp hk hke hneg φ hφ)).coeff (fjMatrix 1 n r) =
      jc (kohnenShift k (discPart c₀) p) n r := by
  have e : (hecke k p (maassLiftOfCusp hk hke hneg φ hφ)).coeff (fjMatrix 1 n r) =
      (hecke k p (maassLiftOfCusp hk hke hneg φ hφ)).coeff₂ (n, r, 1) := rfl
  rw [e, coeff₂_hecke_eq_heckeRHS hp,
    show (maassLiftOfCusp hk hke hneg φ hφ).coeff₂ = maassG k (discPart c₀) from
      funext (coeff₂_maassLiftOfCusp hk hke hneg φ hφ),
    heckeRHS_maassG_one hp _ _ (discPart_neg hneg),
    heckeRHS_maassA_one hp _ _ (discSupported_discPart _)]
  rfl

include hk hke hneg φ hφ in
/-- **A Maass lift from a line of Jacobi cusp forms is a Hecke eigenform**, in every weight: if every
Jacobi cusp form of weight `k` and index 1 is a multiple of `φ` on coefficients, then
`T(p)` of the lift of `φ` is `λ_p` times it, for every prime `p`. -/
theorem hecke_maassLiftOfCusp_eigen_of_line {p : ℕ} [NeZero p] (hp : p.Prime)
    (hline : ∀ (ψ : JacobiForm k 1) (d : ℤ → ℂ),
      (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
        HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
          (ψ.toFun τ z)) →
      (∀ N ≤ 0, d N = 0) → ∃ l : ℂ, ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = l * c₀ N) :
    ∃ l : ℂ, hecke k p (maassLiftOfCusp hk hke hneg φ hφ) =
      l • maassLiftOfCusp hk hke hneg φ hφ := by
  obtain ⟨l, hl⟩ := hline ((hecke k p (maassLiftOfCusp hk hke hneg φ hφ)).fourierJacobi 1)
    (kohnenShift k (discPart c₀) p) (fun τ hτ z ↦ by
      have h := hasSum_fjCoeff (hecke k p (maassLiftOfCusp hk hke hneg φ hφ)) 1 hτ z
      simp only [coeff_hecke_maassLiftOfCusp_one hk hke hneg φ hφ hp] at h
      exact h)
    (kohnenShift_nonpos (discPart_neg hneg) p)
  refine ⟨l, ?_⟩
  have hK : KohnenEigen p k (discPart c₀) (l - (p : ℂ) ^ (k - 1) - (p : ℂ) ^ (k - 2)) := by
    intro N hN
    have h := hl N hN
    have hd : discPart c₀ N = c₀ N := by unfold discPart; simp only [hN, ↓reduceIte]
    unfold kohnenShift at h
    rw [hd] at h ⊢
    linear_combination h
  rw [hecke_maassLiftOfCusp hp hk hke hneg φ hφ _ hK]
  congr 1
  ring

include hk hke hneg φ hφ in
/-- **In weights `10` and `14`, the Maass lift of `φ` with `c₀(3) = 1` is a Hecke eigenform with
eigenvalue `kohnenShift(3)`.** -/
theorem hecke_maassLiftOfCusp_line {k' : ℕ} (hkk : k = k') (hk0 : levelOneDimS k' = 0)
    (hk1 : levelOneDimS (k' + 2) = 1) (hc₃ : c₀ 3 = 1) {p : ℕ} [NeZero p] (hp : p.Prime) :
    hecke k p (maassLiftOfCusp hk hke hneg φ hφ) =
      kohnenShift k (discPart c₀) p 3 • maassLiftOfCusp hk hke hneg φ hφ := by
  subst hkk
  have hline : ∀ (ψ : JacobiForm k' 1) (d : ℤ → ℂ),
      (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
        HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
          (ψ.toFun τ z)) →
      (∀ N ≤ 0, d N = 0) → ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = d 3 * c₀ N :=
    fun ψ d hd hdn ↦ jacobi_line_eq hk0 hk1 φ hφ hneg hc₃ ψ hd hdn
  have h := hline ((hecke k' p (maassLiftOfCusp hk hke hneg φ hφ)).fourierJacobi 1)
    (kohnenShift k' (discPart c₀) p) (fun τ hτ z ↦ by
      have h := hasSum_fjCoeff (hecke k' p (maassLiftOfCusp hk hke hneg φ hφ)) 1 hτ z
      simp only [coeff_hecke_maassLiftOfCusp_one hk hke hneg φ hφ hp] at h
      exact h)
    (kohnenShift_nonpos (discPart_neg hneg) p)
  have hK : KohnenEigen p k' (discPart c₀)
      (kohnenShift k' (discPart c₀) p 3 - (p : ℂ) ^ ((k' : ℤ) - 1) - (p : ℂ) ^ ((k' : ℤ) - 2)) := by
    intro N hN
    have h' := h N hN
    have hd : discPart c₀ N = c₀ N := by unfold discPart; simp only [hN, ↓reduceIte]
    generalize kohnenShift k' (discPart c₀) p 3 = K at h' ⊢
    unfold kohnenShift at h'
    rw [hd] at h' ⊢
    linear_combination h'
  rw [hecke_maassLiftOfCusp hp hk hke hneg φ hφ _ hK]
  congr 1
  ring

end Lift

end TauTrack.Siegel
