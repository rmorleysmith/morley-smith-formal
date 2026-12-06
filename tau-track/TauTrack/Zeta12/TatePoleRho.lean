import TauTrack.GaussianSurface.TatePole
import TauTrack.BirchSwinnertonDyerCM.CentralValue27Fermat
import TauTrack.Zeros.OddDerivative
import TauTrack.ExteriorBridge.SmallPowers
import TauTrack.Zeta12.GaloisRho

/-!
# The pole for `E_ρ × E_ρ`: order 3 over `ℚ`, order 4 over `ℚ(√−3)`

`GaussianSurface/TatePole.lean` with `χ₋₃` in place of `χ₋₄`. At every prime `p ≠ 3` the Euler factor of
`H²(E_ρ × E_ρ)` is `(1 − pX)³(1 − χ₋₃(p)pX)(1 − c_pX + χ₋₃(p)p²X²)` (`h2CharPoly_curve27`), with
`c_p` the coefficients of the weight-3 cusp form `η(3z)²η(9z)²Θ_{A₂}(3z)` on `Γ₁(27)`. So up to the
factor at `3`,

  `L(H², s) = ζ(s − 1)³ · L(χ₋₃, s − 1) · L(η(3z)²η(9z)²Θ_{A₂}(3z), s)`.

## Positivity on the imaginary axis

* `thetaA2Three_imagAxis`: `Θ_{A₂}(3it) = Σ r(m)e^{−2πmt}` with `r(m) ≥ 0` the representation
  numbers of `x² + xy + y²` (scaled by 3) and `r(0) = 1`; so it is a positive real number.
* `eta27HexForm_imagAxis`: `η(3it)²η(9it)²Θ_{A₂}(3it) = (Re η(3it))²(Re η(9it))²·Θ_{A₂}(3it) > 0`.
* `L_eta27HexForm_ofReal_pos`: **`L(η(3z)²η(9z)²Θ_{A₂}(3z), σ) > 0` for every real `σ > 0`**, by
  S62's `L_ofReal_pos_of_imagAxis` (the Mellin integral of a positive function).

## The poles

* `hasPoleOfOrder_zeta_pow_mul_chiThree`: `ζ(s)^a L(χ₋₃, s)^b` has a pole of order `a` at `s = 1`.
* `hasPoleOfOrder_LH2Rho`: **`ζ(s − 1)³ L(χ₋₃, s − 1) L(f, s)` has a pole of order exactly `3` at
  `s = 2`**, the rank of the Galois-invariant classes over `ℚ` (`finrank_galoisInvRho_primesNotThree`).
* `tate_shape_eisenstein`: **over `ℚ(√−3)`, `ζ_{ℚ(√−3)}(s − 1)⁴ L(f, s)²` has a pole of order
  exactly `4`**, the rank of `NS(E_ρ × E_ρ)`, all of which is invariant at the split primes
  (`finrank_galoisInvRho_splitRho`).

As in S62, the identification of these products with `L(H², s)` over `ℚ` and over `ℚ(√−3)` is the
Euler-factor computation (`h2CharPoly_curve27`) plus the reading of the base change; the
Dirichlet-series identity over all `n` is not restated here. In each theorem the pole order and the
rank are proved separately and are logically independent; neither is used to prove the other.

Credits: Hecke (the CM form), Deuring, Tate (1965). ZETA12 task 1.
-/

open Complex MeasureTheory Set PowerSeries
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.Zeta12

open TauTrack TauTrack.HodgeOnPowers TauTrack.ParityDescent TauTrack.EtaQuotients TauTrack.ExteriorBridge TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder TauTrack.GaussianSurface TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

/-! ### `Θ_{A₂}(3z)` on the imaginary axis -/

/-- The coefficients of `Θ_{A₂}(3z)`: `r(m/3)` when `3 ∣ m`, else `0`. -/
noncomputable def thetaRhoCoeff (m : ℕ) : ℤ := (expand 3 (by norm_num) thetaHex).coeff m

theorem thetaRhoCoeff_nonneg (m : ℕ) : 0 ≤ thetaRhoCoeff m := by
  rw [thetaRhoCoeff, coeff_expand]
  split_ifs
  · exact coeff_thetaHex_nonneg _
  · exact le_rfl

theorem thetaRhoCoeff_zero : thetaRhoCoeff 0 = 1 := by
  rw [thetaRhoCoeff, coeff_expand, ite_eq_left (dvd_zero 3), Nat.zero_div, coeff_zero_thetaHex]

/-- `q = e^{2πi(it)} = e^{−2πt}` on the imaginary axis. -/
theorem qParam_imagAxis {t : ℝ} (ht : 0 < t) :
    Function.Periodic.qParam 1 ((ofComplex (I * t) : ℍ) : ℂ) = (Real.exp (-2 * π * t) : ℂ) := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht), Function.Periodic.qParam, ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The real `q`-series of `Θ_{A₂}(3it)`. -/
noncomputable def thetaRhoReal (t : ℝ) : ℝ :=
  ∑' m : ℕ, (thetaRhoCoeff m : ℝ) * Real.exp (-2 * π * t) ^ m

theorem hasSum_thetaA2Three_imagAxis {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (((thetaRhoCoeff m : ℝ) * Real.exp (-2 * π * t) ^ m : ℝ) : ℂ))
      (thetaA2Three (ofComplex (I * t))) := by
  have h := ModularForm.hasSum_qExpansion (f := thetaA2Three) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 27) (ofComplex (I * t))
  rw [qParam_imagAxis ht] at h
  convert h using 2 with m
  rw [qExpansion_thetaA2Three_coeff, thetaRhoCoeff]
  push_cast
  rfl

/-- **`Θ_{A₂}(3it)` is the real number `Σ r(m) e^{−2πmt}`.** -/
theorem thetaA2Three_imagAxis {t : ℝ} (ht : 0 < t) :
    thetaA2Three (ofComplex (I * t)) = (thetaRhoReal t : ℂ) := by
  have h := hasSum_thetaA2Three_imagAxis ht
  have hs := Complex.summable_ofReal.mp h.summable
  rw [← h.tsum_eq, thetaRhoReal, ofReal_tsum]

/-- **`Θ_{A₂}(3it) > 0`**: a series of nonnegative terms with constant term `1`. -/
theorem thetaRhoReal_pos {t : ℝ} (ht : 0 < t) : 0 < thetaRhoReal t := by
  have hs := Complex.summable_ofReal.mp (hasSum_thetaA2Three_imagAxis ht).summable
  refine hs.tsum_pos (fun m ↦ mul_nonneg (by exact_mod_cast thetaRhoCoeff_nonneg m)
    (pow_nonneg (Real.exp_pos _).le _)) 0 ?_
  simp [thetaRhoCoeff_zero]

/-! ### The cusp form on the imaginary axis -/

theorem eta_re_sq_pos {y : ℝ} (hy : 0 < y) : 0 < (ModularForm.eta (I * (y : ℂ))).re ^ 2 := by
  have hne : ModularForm.eta (I * (y : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using hy)
  have hre : (ModularForm.eta (I * (y : ℂ))).re ≠ 0 := fun h ↦
    hne (by rw [← eta_I_mul_re hy, h, ofReal_zero])
  exact Even.pow_pos (by decide) hre

/-- The real value of `η(3z)²η(9z)²Θ_{A₂}(3z)` at `z = it`. -/
noncomputable def eta27HexReal (t : ℝ) : ℝ :=
  (ModularForm.eta (I * ((3 * t : ℝ) : ℂ))).re ^ 2 *
    (ModularForm.eta (I * ((9 * t : ℝ) : ℂ))).re ^ 2 * thetaRhoReal t

theorem eta27HexForm_imagAxis {t : ℝ} (ht : 0 < t) :
    eta27HexForm (ofComplex (I * t)) = (eta27HexReal t : ℂ) := by
  have h3 : (0 : ℝ) < 3 * t := by positivity
  have h9 : (0 : ℝ) < 9 * t := by positivity
  have hsplit : eta27HexForm (ofComplex (I * t)) =
      eta27Form (ofComplex (I * t)) * thetaA2Three (ofComplex (I * t)) := rfl
  have e3 : (3 : ℂ) * (I * t) = I * ((3 * t : ℝ) : ℂ) := by push_cast; ring
  have e9 : (9 : ℂ) * (I * t) = I * ((9 * t : ℝ) : ℂ) := by push_cast; ring
  rw [hsplit, thetaA2Three_imagAxis ht, eta27Form_apply,
    ofComplex_apply_of_im_pos (by simpa using ht)]
  rw [e3, e9, ← eta_I_mul_re h3, ← eta_I_mul_re h9, eta27HexReal]
  push_cast
  ring

theorem eta27HexReal_pos {t : ℝ} (ht : 0 < t) : 0 < eta27HexReal t :=
  mul_pos (mul_pos (eta_re_sq_pos (by positivity)) (eta_re_sq_pos (by positivity)))
    (thetaRhoReal_pos ht)

/-- **`L(η(3z)²η(9z)²Θ_{A₂}(3z), σ) > 0` for every real `σ > 0`.** -/
theorem L_eta27HexForm_ofReal_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm σ = r :=
  L_ofReal_pos_of_imagAxis _ eta27HexForm _ (fun _ ht ↦ eta27HexForm_imagAxis ht)
    (fun _ ht ↦ eta27HexReal_pos ht) hσ

theorem L_eta27HexForm_two_ne_zero :
    ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm 2 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := L_eta27HexForm_ofReal_pos (σ := 2) (by norm_num)
  have : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [this] at h
  rw [h]; exact_mod_cast hr.ne'

/-- **The central value** `L(η(3z)²η(9z)²Θ_{A₂}(3z), 3/2) ≠ 0`, by the same positivity. -/
theorem L_eta27HexForm_central_ne_zero :
    ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm (3 / 2) ≠ 0 := by
  obtain ⟨r, hr, h⟩ := L_eta27HexForm_ofReal_pos (σ := 3 / 2) (by norm_num)
  have : (((3 / 2 : ℝ)) : ℂ) = 3 / 2 := by push_cast; ring
  rw [this] at h
  rw [h]; exact_mod_cast hr.ne'

/-! ### The poles -/

open TauTrack.TatePoles Filter Topology in
/-- `ζ(s)^a L(χ₋₃, s)^b` has a pole of order exactly `a` at `s = 1`. -/
theorem hasPoleOfOrder_zeta_pow_mul_chiThree (a b : ℕ) :
    HasPoleOfOrder (fun s ↦ riemannZeta s ^ a * chiThree.LFunction s ^ b) 1 a := by
  refine ⟨chiThree.LFunction 1 ^ b,
    pow_ne_zero _ (DirichletCharacter.LFunction_apply_one_ne_zero chiThree_ne_one), ?_⟩
  have hL : Tendsto (fun s ↦ chiThree.LFunction s ^ b) (𝓝[≠] 1) (𝓝 (chiThree.LFunction 1 ^ b)) :=
    (((DirichletCharacter.differentiable_LFunction chiThree_ne_one).continuous.tendsto 1).pow
      b).mono_left nhdsWithin_le_nhds
  have hz := riemannZeta_residue_one.pow a
  rw [one_pow] at hz
  refine ((hz.mul hL).congr' (Eventually.of_forall fun s ↦ ?_)).trans (by rw [one_mul])
  show ((s - 1) * riemannZeta s) ^ a * chiThree.LFunction s ^ b =
    (s - 1) ^ a * (riemannZeta s ^ a * chiThree.LFunction s ^ b)
  rw [mul_pow]
  ring

/-- **The `L`-function of `H²(E_ρ × E_ρ)`, continued** (up to the factor at `3`), *defined* as the
product `ζ(s − 1)³ · L(χ₋₃, s − 1) · L(η(3z)²η(9z)²Θ_{A₂}(3z), s)`. That it is `L(H², s)` rests on
the Euler factors `h2CharPoly_curve27`; the Dirichlet-series identity is not restated here. -/
noncomputable def LH2Rho (s : ℂ) : ℂ :=
  riemannZeta (s - 1) ^ 3 * chiThree.LFunction (s - 1) *
    ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s

open TauTrack.TatePoles Filter Topology in
/-- **The shape of Tate's conjecture for `E_ρ × E_ρ` over `ℚ`**: a pole of order exactly `3` at
`s = 2`. The three curves `E × 0`, `0 × E`, `Δ` give `ζ(s − 1)³`; the graph of `ρ` gives
`L(χ₋₃, s − 1)`, finite and nonzero at `s = 2`; and `L(f, 2) > 0` because `f(it) > 0`. The pole
order is analytic content (the two nonvanishings). The second conjunct, that `3` is the rank of the
classes fixed by the model Frobenius at every `p ≠ 3`, is an independent count; the theorem is that
the two agree. -/
theorem hasPoleOfOrder_LH2Rho :
    HasPoleOfOrder LH2Rho 2 3 ∧ Module.finrank ℤ (galoisInvRho primesNotThree) = 3 := by
  refine ⟨?_, finrank_galoisInvRho_primesNotThree⟩
  have halg : HasPoleOfOrder (fun s ↦ riemannZeta (s - 1) ^ 3 * chiThree.LFunction (s - 1)) 2 3 := by
    have h := (hasPoleOfOrder_zeta_pow_mul_chiThree 3 1).comp_sub 1
    simp only [pow_one] at h
    convert h using 2
    norm_num
  obtain ⟨c, hc, ht⟩ := halg
  refine ⟨c * ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm 2,
    mul_ne_zero hc L_eta27HexForm_two_ne_zero, ?_⟩
  have hL : Tendsto (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm) (𝓝[≠] 2)
      (𝓝 (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm 2)) :=
    ((CuspForm.differentiable_L _ _).continuous.tendsto 2).mono_left nhdsWithin_le_nhds
  refine (ht.mul hL).congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [LH2Rho]
  ring

open TauTrack.TatePoles Filter Topology in
/-- **Over `ℚ(√−3)`: order `4`, the rank of `NS`.** After base change all four curves are defined
(Frobenius is trivial on `NS` at the split primes), and the `L`-function of `H²` becomes
`ζ_{ℚ(√−3)}(s − 1)⁴ · L(f, s)²` with `ζ_{ℚ(√−3)} = ζ · L(χ₋₃)` (that reading is not formalised;
`IdealSumRho.lean` gives the product as ideal sums). Its pole at `s = 2` has order exactly `4`; the
rank conjunct is an independent count in the model (trivial Frobenius at split primes). -/
theorem tate_shape_eisenstein :
    HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) 2 4 ∧
      Module.finrank ℤ (galoisInvRho splitRho) = 4 := by
  refine ⟨?_, finrank_galoisInvRho_splitRho⟩
  have halg : HasPoleOfOrder
      (fun s ↦ riemannZeta (s - 1) ^ 4 * chiThree.LFunction (s - 1) ^ 4) 2 4 := by
    have h := (hasPoleOfOrder_zeta_pow_mul_chiThree 4 4).comp_sub 1
    convert h using 2
    norm_num
  obtain ⟨c, hc, ht⟩ := halg
  refine ⟨c * ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm 2 ^ 2,
    mul_ne_zero hc (pow_ne_zero _ L_eta27HexForm_two_ne_zero), ?_⟩
  have hL : Tendsto (fun s ↦ ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2)
      (𝓝[≠] 2) (𝓝 (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm 2 ^ 2)) :=
    (((CuspForm.differentiable_L _ _).continuous.tendsto 2).pow 2).mono_left nhdsWithin_le_nhds
  refine (ht.mul hL).congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [mul_pow]
  ring

end TauTrack.Zeta12
