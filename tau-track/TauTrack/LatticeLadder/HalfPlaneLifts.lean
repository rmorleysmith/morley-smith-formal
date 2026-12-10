module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.E8
public import TauTrack.CMCurves.KunnethTrace27Form
public import TauTrack.LatticeLadder.CubicSystem
public import TauTrack.LatticeLadder.AtIEtaForm
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# From `ℤ⟦X⟧` to the half-plane: `E₄` through `Θ_{A₂}`

An identity between power series in `ℤ⟦X⟧` becomes an identity of functions on the upper half-plane
once both sides are `q`-expansions of modular forms of one weight on one group: a modular form with
`q`-expansion zero is zero (Mathlib's `ModularForm.qExpansion_eq_zero_iff`), and `q`-expansions
respect sums, scalar multiples, products and powers (`ModularForm.qExpansion_sub`, `_smul`, `_mul`,
`_pow`).

Here this is applied to `eisFour_eq` (`LatticeLadder/CubicSystem.lean`): `E₄ = 9Θ⁴ − Θ·(3Θ(x³) − Θ)³` with
`Θ = thetaHex`, an identity of the Borweins' cubic theory (`E₄ = a(9a³ − 8b³)`, `2b = 3a(q³) − a`).

* `thetaA2Nine`, `thetaA2ThreeNine`: TauCeti's `Θ_{A₂}` (Hecke–Schoeneberg, `ThetaSeries/A2.lean`)
  and `Θ_{A₂}(3z)` as modular forms of weight 1 on `Γ₁(9)`.
* `cubicE4`: the modular form `9Θ⁴ − Θ·(3Θ(3z) − Θ)³` of weight 4 on `Γ₁(9)`, and
  `qExpansion_cubicE4`: its `q`-expansion is `eisFour`.
* `E₄_eq_cubicE4`, **`E₄_eq_thetaA2`: for every `z` in the half-plane,
  `E₄(z) = 9·Θ_{A₂}(z)⁴ − Θ_{A₂}(z)·(3·Θ_{A₂}(3z) − Θ_{A₂}(z))³`.**
* `thetaE8_eq_thetaA2`: the same for the theta series of the root lattice `E₈`, by TauCeti's
  `thetaSeries_realModel_typeE₈RootLattice` (`Θ_{E₈} = E₄`). So the theta series of `E₈` is written
  through the theta series of `A₂` alone, with no use of `Δ`.

The `q`-expansions used: `EisensteinSeries.E_qExpansion_coeff` (Mathlib) for `E₄`,
`qExpansion_thetaA2_coeff` (S54, from TauCeti's representation numbers) for `Θ_{A₂}`,
`ModularForm.qExpansion_levelRaise_coeff` (TauCeti) for `Θ_{A₂}(3z)`.

The second part does the same for two series of weight ½, by evaluating on the disc with the
library's `Rep` (a series represents a function on `‖q‖ < 1`; products and `x ↦ xᵏ` are respected,
`Rep.euler` is Euler's product):

* `rep_phi`, `phiFun_qParam`: `φ = Σ_{m ∈ ℤ} x^{m²}` at `q = e^{2πiτ}` is Mathlib's `jacobiTheta (2τ)`.
* **`jacobiTheta_mul_eta`, `jacobiTheta_eq_eta_quotient`: `ϑ(2τ) = η(2τ)⁵/(η(τ)²η(4τ)²)`** on the
  half-plane, from `phi_mul_pent` (`LatticeLadder/AtIEtaForm.lean`).
* **`jacobiTheta_add_one_mul_eta`: `ϑ(2τ + 1)·η(2τ) = η(τ)²`** (Gauss), from `pent_sq_eq_thetaS`:
  `Σ(−1)^m q^{m²}` is `φ` at `−q = e^{2πi(τ + 1/2)}`.

Items 4, 2 and (for the function `jacobiTheta`, not yet for `siegelTheta` of the lattice `ℤ`) 1 of
the "Missing" list of the Siegel–eta sheet (`docs/batches/S54-progress.md`). The identities themselves are
classical (Jacobi, Gauss; the cubic theta functions are the Borweins' and Garvan's).

Batch S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open TauCeti TauCeti.IntegralLattice TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts

/-- `Θ_{A₂}` as a modular form of weight 1 on `Γ₁(9)`. -/
noncomputable def thetaA2Nine : ModularForm ((Gamma1 9).map (mapGL ℝ)) 1 :=
  ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (M := 3) (N := 9) (by decide))
    thetaFormRealModelTypeARootLatticeTwo

/-- `Θ_{A₂}(3z)` as a modular form of weight 1 on `Γ₁(9)`. -/
noncomputable def thetaA2ThreeNine : ModularForm ((Gamma1 9).map (mapGL ℝ)) 1 :=
  ModularForm.levelRaise 3 (Gamma1_map_le_conjAct_scaleGL_of_dvd (M := 3) (N := 9) (by decide))
    thetaFormRealModelTypeARootLatticeTwo

theorem thetaA2Nine_apply (z : ℍ) :
    thetaA2Nine z = thetaFormRealModelTypeARootLatticeTwo z := rfl

theorem thetaA2ThreeNine_apply (z : ℍ) :
    thetaA2ThreeNine z = thetaFormRealModelTypeARootLatticeTwo (scaleGL 3 • z) :=
  ModularForm.levelRaise_apply _ _ z

theorem qExpansion_thetaA2Nine :
    qExpansion 1 thetaA2Nine = PowerSeries.map (Int.castRingHom ℂ) thetaHex := by
  ext m
  rw [coeff_map]
  exact qExpansion_thetaA2_coeff m

theorem qExpansion_thetaA2ThreeNine :
    qExpansion 1 thetaA2ThreeNine =
      PowerSeries.map (Int.castRingHom ℂ) (expand 3 three_ne_zero thetaHex) := by
  ext n
  rw [thetaA2ThreeNine, ModularForm.qExpansion_levelRaise_coeff
    (TauCeti.one_mem_strictPeriods_Gamma1_map 3), coeff_map, coeff_expand]
  split_ifs with h
  · exact qExpansion_thetaA2_coeff _
  · simp

/-- The `q`-expansion of Mathlib's `E₄` is `eisFour = 1 + 240·Σσ₃(n)xⁿ`. -/
theorem qExpansion_E₄ :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) eisFour := by
  have hb : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    norm_num
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide), coeff_map, eisFour, map_add,
    coeff_one, coeff_C_mul, coeff_sigma3S]
  split_ifs with h
  · subst h
    simp
  · rw [hb, ArithmeticFunction.sigma_apply]
    push_cast
    norm_num

/-- `E₄` regarded on `Γ₁(9)`. -/
noncomputable def E₄Nine : ModularForm ((Gamma1 9).map (mapGL ℝ)) 4 :=
  ModularForm.restrict (Subgroup.map_le_range _ _) E₄

/-- `3Θ(3z) − Θ(z)`, twice the cubic theta function `b`, of weight 1 on `Γ₁(9)`. -/
noncomputable def twoB : ModularForm ((Gamma1 9).map (mapGL ℝ)) 1 :=
  (3 : ℂ) • thetaA2ThreeNine - thetaA2Nine

/-- `Θ⁴`, of weight 4 on `Γ₁(9)`. -/
noncomputable def thetaPowFour : ModularForm ((Gamma1 9).map (mapGL ℝ)) 4 :=
  (thetaA2Nine.pow 4).mcast (by norm_num)

/-- `Θ·(3Θ(3z) − Θ)³`, of weight 4 on `Γ₁(9)`. -/
noncomputable def thetaTwoBCube : ModularForm ((Gamma1 9).map (mapGL ℝ)) 4 :=
  (thetaA2Nine.mul (twoB.pow 3)).mcast (by norm_num)

/-- The modular form `9Θ⁴ − Θ·(3Θ(3z) − Θ)³` of weight 4 on `Γ₁(9)`. -/
noncomputable def cubicE4 : ModularForm ((Gamma1 9).map (mapGL ℝ)) 4 :=
  (9 : ℂ) • thetaPowFour - thetaTwoBCube

theorem cubicE4_apply (z : ℍ) :
    cubicE4 z = 9 * thetaA2Nine z ^ 4 -
      thetaA2Nine z * (3 * thetaA2ThreeNine z - thetaA2Nine z) ^ 3 := by
  show (9 : ℂ) • (thetaA2Nine.pow 4) z - (thetaA2Nine.mul (twoB.pow 3)) z = _
  rw [ModularForm.coe_pow, ModularForm.coe_mul, ModularForm.coe_pow]
  rfl

private theorem hΓ9 : (1 : ℝ) ∈ ((Gamma1 9).map (mapGL ℝ)).strictPeriods :=
  TauCeti.one_mem_strictPeriods_Gamma1_map 9

theorem qExpansion_twoB :
    qExpansion 1 twoB = (3 : ℂ) • qExpansion 1 thetaA2ThreeNine - qExpansion 1 thetaA2Nine := by
  have h := ModularForm.qExpansion_sub one_pos hΓ9 ((3 : ℂ) • thetaA2ThreeNine) thetaA2Nine
  have hs : qExpansion 1 ((3 : ℂ) • thetaA2ThreeNine : ModularForm ((Gamma1 9).map (mapGL ℝ)) 1) =
      (3 : ℂ) • qExpansion 1 thetaA2ThreeNine :=
    ModularForm.qExpansion_smul one_pos hΓ9 3 thetaA2ThreeNine
  rw [hs] at h
  exact h

theorem qExpansion_thetaPowFour :
    qExpansion 1 thetaPowFour = qExpansion 1 thetaA2Nine ^ 4 :=
  ModularForm.qExpansion_pow one_pos hΓ9 thetaA2Nine 4

theorem qExpansion_thetaTwoBCube :
    qExpansion 1 thetaTwoBCube = qExpansion 1 thetaA2Nine * qExpansion 1 twoB ^ 3 := by
  have := ModularForm.qExpansion_mul one_pos hΓ9 thetaA2Nine (twoB.pow 3)
  rw [ModularForm.qExpansion_pow one_pos hΓ9] at this
  exact this

/-- **The `q`-expansion of `9Θ⁴ − Θ·(3Θ(3z) − Θ)³` is `eisFour`.** -/
theorem qExpansion_cubicE4 :
    qExpansion 1 cubicE4 = PowerSeries.map (Int.castRingHom ℂ) eisFour := by
  have h := ModularForm.qExpansion_sub one_pos hΓ9 ((9 : ℂ) • thetaPowFour) thetaTwoBCube
  have hs : qExpansion 1 ((9 : ℂ) • thetaPowFour : ModularForm ((Gamma1 9).map (mapGL ℝ)) 4) =
      (9 : ℂ) • qExpansion 1 thetaPowFour :=
    ModularForm.qExpansion_smul one_pos hΓ9 9 thetaPowFour
  rw [hs, qExpansion_thetaPowFour, qExpansion_thetaTwoBCube, qExpansion_twoB,
    qExpansion_thetaA2Nine, qExpansion_thetaA2ThreeNine] at h
  have key := congrArg (PowerSeries.map (Int.castRingHom ℂ)) eisFour_eq
  simp only [map_sub, map_mul, map_pow, map_ofNat] at key
  rw [key]
  refine h.trans ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, map_ofNat, map_ofNat]

/-- **`E₄ = 9Θ⁴ − Θ·(3Θ(3z) − Θ)³` as modular forms on `Γ₁(9)`.** -/
theorem E₄_eq_cubicE4 : E₄Nine = cubicE4 := by
  rw [← sub_eq_zero, ← ModularForm.qExpansion_eq_zero_iff one_pos hΓ9]
  have h := ModularForm.qExpansion_sub one_pos hΓ9 E₄Nine cubicE4
  have hE : qExpansion 1 E₄Nine = qExpansion 1 E₄ := rfl
  rw [hE, qExpansion_E₄, qExpansion_cubicE4, sub_self] at h
  exact h

/-- **`E₄` through `Θ_{A₂}` on the half-plane**: for every `z`,
`E₄(z) = 9·Θ(z)⁴ − Θ(z)·(3·Θ(3z) − Θ(z))³` with `Θ = Θ_{A₂}`. -/
theorem E₄_eq_thetaA2 (z : ℍ) :
    E₄ z = 9 * thetaFormRealModelTypeARootLatticeTwo z ^ 4 -
      thetaFormRealModelTypeARootLatticeTwo z *
        (3 * thetaFormRealModelTypeARootLatticeTwo (scaleGL 3 • z) -
          thetaFormRealModelTypeARootLatticeTwo z) ^ 3 := by
  have h := congrArg (fun f : ModularForm ((Gamma1 9).map (mapGL ℝ)) 4 ↦ f z) E₄_eq_cubicE4
  simp only [cubicE4_apply, thetaA2Nine_apply, thetaA2ThreeNine_apply] at h
  exact h

/-- **The theta series of `E₈` through the theta series of `A₂`**: for every `z`,
`Θ_{E₈}(z) = 9·Θ_{A₂}(z)⁴ − Θ_{A₂}(z)·(3·Θ_{A₂}(3z) − Θ_{A₂}(z))³`. -/
theorem thetaE8_eq_thetaA2 (z : ℍ) :
    ZLattice.thetaSeries (typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice) z =
      9 * ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)) z ^ 4 -
        ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)) z *
          (3 * ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2))
              (scaleGL 3 • z) -
            ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2))
              z) ^ 3 := by
  rw [thetaSeries_realModel_typeE₈RootLattice, ← coe_thetaFormRealModelTypeARootLatticeTwo]
  exact E₄_eq_thetaA2 z

/-! ## The unsigned theta series of `ℤ` as an eta quotient -/

section Unsigned

open Complex Function TauTrack TauTrack.EtaQuotients
open scoped Real

/-- The coefficients of `φ = Σ_{m ∈ ℤ} x^{m²}`: 1 at 0, 2 at a positive square, 0 elsewhere. -/
theorem coeff_phi (n : ℕ) :
    coeff n phi = if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have h := congrArg (coeff n) rescale_phi
  rw [coeff_rescale, ← thetaSigned_eq, thetaSigned, coeff_mk] at h
  have h' : coeff n phi = (-1) ^ n *
      (if n = 0 then (1 : ℤ) else if IsSquare n then 2 * (-1) ^ Nat.sqrt n else 0) := by
    rw [← h, ← mul_assoc, ← mul_pow]
    norm_num
  rw [h']
  split_ifs with h0 hs
  · subst h0
    simp
  · obtain ⟨s, rfl⟩ := hs
    rw [Nat.sqrt_eq]
    have he : (-1 : ℤ) ^ (s * s) * (2 * (-1) ^ s) = 2 * (-1) ^ (s * (s + 1)) := by
      rw [mul_add_one, pow_add]
      ring
    rw [he, (Nat.even_mul_succ_self s).neg_one_pow, mul_one]
  · simp

theorem norm_coeff_phi_le (n : ℕ) : ‖((coeff n phi : ℤ) : ℂ)‖ ≤ 2 := by
  rw [coeff_phi]
  split_ifs <;> norm_num

/-- The sum of `φ` on the disc. -/
noncomputable def phiFun (q : ℂ) : ℂ := ∑' n : ℕ, ((coeff n phi : ℤ) : ℂ) * q ^ n

theorem rep_phi : Rep phi phiFun := by
  intro q hq
  refine ⟨?_, rfl⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_phi_le n) (pow_nonneg (norm_nonneg _) _)

/-- `φ(q)·E(q)²·E(q⁴)² = E(q²)⁵` on the disc, `E(q) = ∏(1 − qⁿ)`: `phi_mul_pent` evaluated. -/
theorem phiFun_mul_euler {q : ℂ} (hq : ‖q‖ < 1) :
    phiFun q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) ^ 2 =
      (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 5 := by
  have h1 := ((rep_phi.mul (Rep.euler.pow two_ne_zero)).mul
    ((rep_expand Rep.euler 4 (by norm_num)).pow two_ne_zero)) q hq
  have h2 := ((rep_expand Rep.euler 2 two_ne_zero).pow (by norm_num : (5 : ℕ) ≠ 0)) q hq
  rw [phi_mul_pent] at h1
  exact h1.2.symm.trans h2.2

set_option linter.deprecated false in
/-- At `q = e^{2πiτ}` the sum of `φ` is Mathlib's Jacobi theta function at `2τ`:
`Σ_{m ∈ ℤ} q^{m²} = Σ_{m ∈ ℤ} e^{πi m²·2τ}`. -/
theorem phiFun_qParam (τ : ℍ) :
    phiFun (Periodic.qParam 1 (τ : ℂ)) = jacobiTheta (2 * (τ : ℂ)) := by
  set q := Periodic.qParam 1 (τ : ℂ) with hqdef
  have him : 0 < (2 * (τ : ℂ)).im := by
    have := τ.im_pos
    simpa using this
  have hJ := (hasSum_nat_jacobiTheta him).mul_left 2
  have hterm : ∀ n : ℕ, cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * (2 * (τ : ℂ))) = q ^ ((n + 1) ^ 2) := by
    intro n
    rw [hqdef, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    simp only [div_one]
    ring
  let f₁ : ℕ → ℂ := fun N ↦ if N = 0 then 0 else ((coeff N phi : ℤ) : ℂ) * q ^ N
  have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) ^ 2) := by
    intro a b h
    have := Nat.pow_left_injective (n := 2) (by norm_num) h
    omega
  have hf₁ : HasSum f₁ (jacobiTheta (2 * (τ : ℂ)) - 1) := by
    have hz : ∀ N ∉ Set.range (fun k : ℕ ↦ (k + 1) ^ 2), f₁ N = 0 := by
      intro N hN
      simp only [f₁]
      split_ifs with h0
      · rfl
      · rw [coeff_phi, if_neg h0, if_neg, Int.cast_zero, zero_mul]
        rintro ⟨s, rfl⟩
        apply hN
        refine ⟨s - 1, ?_⟩
        have hs : s ≠ 0 := by
          rintro rfl
          exact h0 rfl
        show (s - 1 + 1) ^ 2 = s * s
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)]
        ring
    rw [← hinj.hasSum_iff hz]
    convert hJ using 1
    · ext k
      simp only [Function.comp, f₁]
      rw [if_neg (by positivity : (k + 1) ^ 2 ≠ 0), coeff_phi,
        if_neg (by positivity : (k + 1) ^ 2 ≠ 0), if_pos ⟨k + 1, by ring⟩, hterm]
      push_cast
      ring
    · ring
  have hf₀ : HasSum (fun N : ℕ ↦ if N = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  have htot := hf₀.add hf₁
  have hfun : (fun N : ℕ ↦ (if N = 0 then (1 : ℂ) else 0) + f₁ N) =
      fun N ↦ ((coeff N phi : ℤ) : ℂ) * q ^ N := by
    ext N
    simp only [f₁]
    split_ifs with h0
    · subst h0
      simp [coeff_phi]
    · simp
  rw [hfun] at htot
  rw [phiFun, htot.tsum_eq]
  ring

/-- **The unsigned theta series of `ℤ` and the eta function**: for `τ` in the half-plane,
`ϑ(2τ)·η(τ)²·η(4τ)² = η(2τ)⁵`, where `ϑ(2τ) = Σ_{m ∈ ℤ} q^{m²}`, `q = e^{2πiτ}`. -/
theorem jacobiTheta_mul_eta (τ : ℍ) :
    jacobiTheta (2 * (τ : ℂ)) * η (τ : ℂ) ^ 2 * η (4 * (τ : ℂ)) ^ 2 = η (2 * (τ : ℂ)) ^ 5 := by
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  have key := phiFun_mul_euler hq
  rw [phiFun_qParam] at key
  have h1 : ∀ n : ℕ, eta_q n (τ : ℂ) = Periodic.qParam 1 (τ : ℂ) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
  have h3 : ∀ (d : ℕ) (n : ℕ), eta_q n ((d : ℂ) * (τ : ℂ)) =
      (Periodic.qParam 1 (τ : ℂ) ^ d) ^ (n + 1) := by
    intro d n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 := h3 2
  have h4 := h3 4
  push_cast at h2 h4
  have hpar : Periodic.qParam 24 (2 * (τ : ℂ)) ^ 5 =
      Periodic.qParam 24 (τ : ℂ) ^ 2 * Periodic.qParam 24 (4 * (τ : ℂ)) ^ 2 := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, h1, h2, h4]
  linear_combination (Periodic.qParam 24 (τ : ℂ) ^ 2 * Periodic.qParam 24 (4 * (τ : ℂ)) ^ 2) * key -
    (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 2) ^ (n + 1))) ^ 5 * hpar

/-- The same as a quotient: `Σ_{m ∈ ℤ} q^{m²} = η(2τ)⁵/(η(τ)²·η(4τ)²)`. -/
theorem jacobiTheta_eq_eta_quotient (τ : ℍ) :
    jacobiTheta (2 * (τ : ℂ)) = η (2 * (τ : ℂ)) ^ 5 / (η (τ : ℂ) ^ 2 * η (4 * (τ : ℂ)) ^ 2) := by
  have h1 : η (τ : ℂ) ≠ 0 := eta_ne_zero τ.im_pos
  have h4 : η (4 * (τ : ℂ)) ≠ 0 := eta_ne_zero (by
    show 0 < (4 * (τ : ℂ)).im
    have := τ.im_pos
    simpa using this)
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h4)), ← jacobiTheta_mul_eta]
  ring

/-! ### The signed theta series: Gauss's identity on the half-plane -/

/-- `θ = Σ(−1)^m x^{m²}` represents `q ↦ φ(−q)` on the disc. -/
theorem rep_thetaS_neg : Rep thetaS (fun q ↦ phiFun (-q)) := by
  intro q hq
  have hterm : ∀ n, ((coeff n thetaS : ℤ) : ℂ) * q ^ n = ((coeff n phi : ℤ) : ℂ) * (-q) ^ n := by
    intro n
    rw [← rescale_phi, coeff_rescale, neg_pow]
    push_cast
    ring
  obtain ⟨s, e⟩ := rep_phi (-q) (by rwa [_root_.norm_neg])
  simp only [hterm]
  exact ⟨s, e⟩

/-- Gauss: `E(q²)·φ(−q) = E(q)²` on the disc: `pent_sq_eq_thetaS` evaluated. -/
theorem euler_sq_mul_phiFun_neg {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * phiFun (-q) = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 := by
  have h1 := ((rep_expand Rep.euler 2 two_ne_zero).mul rep_thetaS_neg) q hq
  have h2 := (Rep.euler.pow two_ne_zero) q hq
  rw [← pent_sq_eq_thetaS] at h1
  exact h1.2.symm.trans h2.2

/-- **The signed theta series of `ℤ` and the eta function** (Gauss): for `τ` in the half-plane,
`ϑ(2τ + 1)·η(2τ) = η(τ)²`, where `ϑ(2τ + 1) = Σ_{m ∈ ℤ} (−1)^m q^{m²}`, `q = e^{2πiτ}`. -/
theorem jacobiTheta_add_one_mul_eta (τ : ℍ) :
    jacobiTheta (2 * (τ : ℂ) + 1) * η (2 * (τ : ℂ)) = η (τ : ℂ) ^ 2 := by
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  have him : 0 < ((τ : ℂ) + 1 / 2).im := by
    have := τ.im_pos
    simpa using this
  have hneg : Periodic.qParam 1 ((τ : ℂ) + 1 / 2) = -Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one]
    rw [show 2 * (π : ℂ) * Complex.I * ((τ : ℂ) + 1 / 2) =
      2 * π * Complex.I * τ + π * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hp := phiFun_qParam (UpperHalfPlane.mk ((τ : ℂ) + 1 / 2) him)
  rw [UpperHalfPlane.coe_mk, hneg, show 2 * ((τ : ℂ) + 1 / 2) = 2 * τ + 1 by ring] at hp
  have key := euler_sq_mul_phiFun_neg hq
  rw [hp] at key
  have h1 : ∀ n : ℕ, eta_q n (τ : ℂ) = Periodic.qParam 1 (τ : ℂ) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
  have h2 : ∀ n : ℕ, eta_q n (2 * (τ : ℂ)) = (Periodic.qParam 1 (τ : ℂ) ^ 2) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hpar : Periodic.qParam 24 (2 * (τ : ℂ)) = Periodic.qParam 24 (τ : ℂ) ^ 2 := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, h1, h2, hpar]
  linear_combination (Periodic.qParam 24 (τ : ℂ) ^ 2) * key

end Unsigned

end TauTrack.LatticeLadder
