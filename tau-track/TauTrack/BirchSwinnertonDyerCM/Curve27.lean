module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauTrack.CMCurves.Eta27Form
public import TauTrack.BirchSwinnertonDyerCM.Curve27Local

/-!
# The Birch and Swinnerton-Dyer conjecture for 27a3 (`y² + y = x³`), from five named inputs

`E : y² + y = x³` over `ℚ` (Cremona 27a3, LMFDB 27.a4) and `f = η(3z)²η(9z)²` (`eta27Form`, S54).
TauCeti states the conjecture (`WeierstrassCurve.BirchSwinnertonDyer`) for every analytic
continuation of the Dirichlet series of `E` to a connected open set containing `s = 1`.

**Proved in Lean and used here, with no input:**
* the rank of `E(ℚ)` is 0 (S52 `finrank_point_curve27a3`);
* the torsion subgroup has order 3 (`card_torsion_curve27`, `BirchSwinnertonDyerCM/Curve27Local.lean`);
* the Tamagawa product is 1 (`tamagawaProduct_curve27`, `BirchSwinnertonDyerCM/Curve27Local.lean`; Kodaira symbol `II` at 3);
* for every prime `p`, the trace of Frobenius of `E` over `𝔽_p` is the `p`-th coefficient of `f`
  (S54 `frobeniusTrace_curve27_eq_coeff`, with no modularity theorem).

**The inputs** (`BSDInputs27`), none proved here:
* `eulerFactors : EulerFactors27`: the coefficients of Mathlib's Euler product `E.LFunction` at
  prime powers are those of the local factors `1/(1 − a_p T + pT²)` (`p ≠ 3`, `a_p` the trace of
  Frobenius of `y² + y = x³` over `𝔽_p`) and `1` (`p = 3`, additive reduction). A statement about
  the curve and Mathlib's definition only. Listing of 28 Nov 2026: for
  `ArithmeticFunction.eulerProduct` Mathlib has `tendsTo_eulerProduct_of_tendsTo`,
  `isMultiplicative_eulerProduct`, `tendsTo_eulerProduct_ofPowerSeries`, none of which gives a
  value at an `n`; an octo query on Mathlib ("coefficient of the Euler product of arithmetic
  functions at a prime power …") returned `WeierstrassCurve.localEulerFactor`,
  `tendsTo_eulerProduct_ofPowerSeries`, `IsMultiplicative.eulerProduct_hasProd` as nearest; TauCeti
  has the local side (`localPolynomial_eq_of_hasGoodReduction`,
  `natCard_point_reduction_baseChange_adicCompletion`) and, for functions on ideals,
  `normCoeff_eq_eulerProduct` (`ArithmeticDirichletSeries/EulerProduct/Basic.lean`), not the
  coefficient of `WeierstrassCurve.LFunction` at a prime power.
* `hecke : Hecke27`: the coefficients of `η(3z)²η(9z)²` are multiplicative on coprime indices and
  satisfy `c(p^{e+2}) = c(p)c(p^{e+1}) − p·c(p^e)` for `p ≠ 3` (`f` is a Hecke eigenform; `c(3^e) = 0`
  is proved). A statement about the series only; checked by `scripts/numerics/s56_bsd27.py` (H).
* `realPeriod`: `Ω = √3·Γ(1/3)³/(2π)`, the real period of the minimal model (an elliptic integral).
* `centralValue`: `L(f, 1) = √3·Γ(1/3)³/(18π)` (for a form with complex multiplication by `ℤ[ω]`
  the central value is an Eisenstein–Kronecker value of the hexagonal lattice).
* `sha`: the Shafarevich–Tate group is trivial (source recorded in `docs/batches/S56-progress.md`: Rubin's
  theorem for curves with complex multiplication; not read).

`realPeriod` and `centralValue` together say `Ω = 9·L(f, 1)`, which with torsion 3, Tamagawa
product 1 and `Ш` trivial is the leading-coefficient clause. They are stated apart, one about the
curve and one about the form, each with its closed value; both are checked to 18 digits or more by
the script, (P) and (L).

**What Lean supplies:**
* `LFunction_eq_coeff`: under `eulerFactors` and `hecke`, **`E.LFunction n = c(n)` for every `n`**
  (modularity in the coefficient form TauCeti's statement needs): two multiplicative functions that
  agree on prime powers, where the agreement at `p` is the S54 theorem.
* `eulerFactors27_of_modularity`: conversely, the coefficient identity and `hecke` give
  `eulerFactors`; so the two inputs together are equivalent to the single input `modularity` of
  S48's `BSDInputs11`, with `hecke`.
* `isContinuation_apply_one`: every continuation of `L(E, s)` has the value `L(f, 1)` at `s = 1`.
* `bsdQuotient_eq`: the Birch–Swinnerton-Dyer quotient is `Ω·1·1·1/3² = L(f, 1)`.
* `birchSwinnertonDyer_27a3`: **the inputs imply `WeierstrassCurve.BirchSwinnertonDyer` for 27a3.**

The shape is that of S48 `BirchSwinnertonDyer/Curve11.lean`. S56 stage 6 (the unpublished plan of S56).
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti PowerSeries
open scoped Real ModularForm ArithmeticFunction

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.BirchSwinnertonDyer TauTrack.ParityDescent TauTrack.EtaQuotients TauTrack.CMCurves

/-! ### The form -/

/-- `L(f, s)` for `f = η(3z)²η(9z)²`: Mathlib's entire `L`-function of the cusp form. -/
noncomputable def Lf27 (s : ℂ) : ℂ := ModularForm.L (by norm_num : (0 : ℤ) < 2) eta27Form s

theorem differentiable_Lf27 : Differentiable ℂ Lf27 :=
  CuspForm.differentiable_L _ eta27Form

/-- On `Re s > 2` the Dirichlet series of the coefficients of `f` is `L(f, s)`. -/
theorem LSeries_eta27 {s : ℂ} (hs : 2 < s.re) :
    Lf27 s = LSeries (fun n => ((coeff n eta27Series : ℤ) : ℂ)) s := by
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 2) eta27Form
    (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  rw [Lf27, ← h]
  congr 1
  funext n
  exact qExpansion_eta27Form_coeff n

/-! ### The coefficients of `η(3z)²η(9z)²` as an arithmetic function -/

theorem coeff_eta27Series_zero : coeff 0 eta27Series = 0 :=
  coeff_eta27Series_of_mod_three (N := 0) (by norm_num)

theorem coeff_eta27Series_three_pow (e : ℕ) : coeff (3 ^ (e + 1)) eta27Series = 0 :=
  coeff_eta27Series_of_mod_three (by rw [pow_succ]; omega)

/-- The coefficients of `η(3z)²η(9z)²`. -/
noncomputable def c27 : ArithmeticFunction ℤ :=
  ⟨fun n ↦ coeff n eta27Series, coeff_eta27Series_zero⟩

theorem c27_apply (n : ℕ) : c27 n = coeff n eta27Series := rfl

/-! ### The inputs -/

/-- **Input, curve side**: the coefficients of Mathlib's Euler product for `y² + y = x³` at prime
powers. For `p ≠ 3` the local factor is `1/(1 − a_p T + pT²)`, with `a_p` the trace of Frobenius of
the curve over `𝔽_p`; at 3 the reduction is additive and the local factor is 1. -/
structure EulerFactors27 : Prop where
  /-- The coefficient at a good prime is the trace of Frobenius. -/
  good_one : ∀ (p : ℕ) [Fact p.Prime], p ≠ 3 →
    E27Q.LFunction p = (curve27 (ZMod p)).frobeniusTrace
  /-- The recurrence of the local factor `1/(1 − a_p T + pT²)`. -/
  good : ∀ (p : ℕ) [Fact p.Prime], p ≠ 3 → ∀ e : ℕ,
    E27Q.LFunction (p ^ (e + 2)) =
      (curve27 (ZMod p)).frobeniusTrace * E27Q.LFunction (p ^ (e + 1)) - p * E27Q.LFunction (p ^ e)
  /-- Additive reduction at 3: the local factor is 1. -/
  bad : ∀ e : ℕ, E27Q.LFunction (3 ^ (e + 1)) = 0

/-- **Input, form side**: `η(3z)²η(9z)²` is a Hecke eigenform. -/
structure Hecke27 : Prop where
  /-- The coefficients are multiplicative on coprime indices. -/
  mul : ∀ m n : ℕ, m.Coprime n →
    coeff (m * n) eta27Series = coeff m eta27Series * coeff n eta27Series
  /-- The Hecke recurrence at a prime `p ≠ 3`. -/
  recur : ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ e : ℕ,
    coeff (p ^ (e + 2)) eta27Series =
      coeff p eta27Series * coeff (p ^ (e + 1)) eta27Series - p * coeff (p ^ e) eta27Series

/-- Under `Hecke27`, `c(1) = 1`: `c(7) = −1` (S54) and `c(7) = c(1)·c(7)`. -/
theorem Hecke27.coeff_one (h : Hecke27) : coeff 1 eta27Series = 1 := by
  have h7 := h.mul 1 7 (by norm_num)
  rw [one_mul, coeff_eta27Series_small.1] at h7
  linarith

theorem Hecke27.isMultiplicative (h : Hecke27) : c27.IsMultiplicative :=
  ⟨h.coeff_one, fun {m n} hmn ↦ h.mul m n hmn⟩

/-- **Modularity in the coefficient form**: under the two inputs, `E.LFunction n` is the `n`-th
coefficient of `η(3z)²η(9z)²`, for every `n`. The agreement at the primes is S54's
`frobeniusTrace_curve27_eq_coeff`. -/
theorem LFunction_eq_coeff (hE : EulerFactors27) (hH : Hecke27) (n : ℕ) :
    E27Q.LFunction n = coeff n eta27Series := by
  have key : E27Q.LFunction = c27 := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      E27Q.isMultiplicative_LFunction _ hH.isMultiplicative]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases h3 : p = 3
    · subst h3
      cases i with
      | zero => rw [pow_zero, E27Q.isMultiplicative_LFunction.map_one, hH.isMultiplicative.map_one]
      | succ e => rw [hE.bad e, c27_apply, coeff_eta27Series_three_pow]
    · induction i using Nat.twoStepInduction with
      | zero => rw [pow_zero, E27Q.isMultiplicative_LFunction.map_one, hH.isMultiplicative.map_one]
      | one => rw [pow_one, hE.good_one p h3, c27_apply, frobeniusTrace_curve27_eq_coeff]
      | more e ih0 ih1 =>
        rw [hE.good p h3 e, ih0, ih1, c27_apply, c27_apply, c27_apply, hH.recur p hp h3 e,
          frobeniusTrace_curve27_eq_coeff]
  rw [key, c27_apply]

/-- Conversely: the coefficient identity and `Hecke27` give `EulerFactors27`. So `EulerFactors27`
asks no more than S48's input `modularity` does (given `Hecke27`). -/
theorem eulerFactors27_of_modularity (hmod : ∀ n : ℕ, E27Q.LFunction n = coeff n eta27Series)
    (hH : Hecke27) : EulerFactors27 where
  good_one p _ _ := by rw [hmod, frobeniusTrace_curve27_eq_coeff]
  good p hp h3 e := by
    rw [hmod, hmod, hmod, hH.recur p hp.out h3 e, frobeniusTrace_curve27_eq_coeff]
  bad e := by rw [hmod, coeff_eta27Series_three_pow]

/-- **The inputs** from which the Birch and Swinnerton-Dyer conjecture for 27a3 follows. None is
proved here. Rank, torsion, Tamagawa numbers and the traces at the primes are not inputs. -/
structure BSDInputs27 : Prop where
  /-- Curve side: the prime-power coefficients of Mathlib's Euler product. -/
  eulerFactors : EulerFactors27
  /-- Form side: `η(3z)²η(9z)²` is a Hecke eigenform. -/
  hecke : Hecke27
  /-- **The real period** of the minimal model: `Ω = √3·Γ(1/3)³/(2π)`. -/
  realPeriod : E27Q.minimalRealPeriod = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * π)
  /-- **The central value**: `L(f, 1) = √3·Γ(1/3)³/(18π)`. -/
  centralValue : Lf27 1 = ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (18 * π) : ℝ) : ℂ)
  /-- **The Shafarevich–Tate group is trivial.** -/
  sha : Nat.card E27Q.sha = 1

/-! ### The conjecture from the inputs -/

/-- Under the inputs, **every continuation of `L(E, s)` agrees with `L(f, s)` on its domain.** -/
theorem isContinuation_eqOn (h : BSDInputs27) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E27Q.LFunction) F U) : Set.EqOn F Lf27 U := by
  refine eqOn_of_differentiable_of_eq_on_lt_re hF differentiable_Lf27 (c := 2) fun {s} hs => ?_
  rw [LSeries_eta27 hs]
  congr 1
  funext n
  simp [LFunction_eq_coeff h.eulerFactors h.hecke n]

/-- Under the inputs, **every continuation of `L(E, s)` has the value `L(f, 1)` at `s = 1`.** -/
theorem isContinuation_apply_one (h : BSDInputs27) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E27Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) : F 1 = Lf27 1 :=
  isContinuation_eqOn h hF h₁

/-- Under `centralValue`, `L(f, 1) ≠ 0`. -/
theorem Lf27_one_ne_zero (h : BSDInputs27) : Lf27 1 ≠ 0 := by
  rw [h.centralValue]
  have hpos : (0 : ℝ) < Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (18 * π) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 3)) (by positivity)
  exact_mod_cast hpos.ne'

set_option linter.concreteInstances false in
/-- Under the inputs, **the Birch–Swinnerton-Dyer quotient is `Ω·1·1·1/3² = L(f, 1)`.** -/
theorem bsdQuotient_eq (h : BSDInputs27) [Finite E27Q.sha] : (E27Q.bsdQuotient : ℂ) = Lf27 1 := by
  have hreg : E27Q.toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero (W := E27Q.toAffine) ?_
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E27Q.toAffine.Point)
    rw [finrank_point_curve27a3] at hle
    exact Nat.le_zero.1 hle
  rw [bsdQuotient_def, hreg, h.sha, tamagawaProduct_curve27, card_torsion_curve27, h.realPeriod,
    h.centralValue]
  congr 1
  push_cast
  ring

/-- **The Birch and Swinnerton-Dyer conjecture for 27a3, from the five inputs**, in TauCeti's form:
for every continuation of `L(E, s)` to a connected open set containing `1`, the order of vanishing
at `1` is the rank (0, proved in S52), and the leading coefficient is the Birch–Swinnerton-Dyer
quotient. -/
theorem birchSwinnertonDyer_27a3 (h : BSDInputs27) : E27Q.BirchSwinnertonDyer where
  analyticOrderAt_eq_finrank := by
    intro F U hF h₁
    rw [finrank_point_curve27a3, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero,
      isContinuation_apply_one h hF h₁]
    exact Lf27_one_ne_zero h
  leadingCoeff_eq_bsdQuotient := by
    intro _ F U hF h₁
    have h0 : analyticOrderAt F 1 = 0 := by
      rw [(hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, isContinuation_apply_one h hF h₁]
      exact Lf27_one_ne_zero h
    have h0' : analyticOrderNatAt F 1 = 0 := by
      rw [analyticOrderNatAt, h0]
      rfl
    rw [h0', iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      isContinuation_apply_one h hF h₁, bsdQuotient_eq h]

end TauTrack.BirchSwinnertonDyerCM
