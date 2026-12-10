module

public import TauTrack.ExplicitFormula.DedekindOrigin
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Origin
import Mathlib.Tactic

/-!
# `L′/L(s, χ)` at the origin (S75)

Let `χ ≠ 1` be a primitive Dirichlet character of conductor `N`, let `a` be `0` for even and
`1` for odd `χ`, and let `ξ_χ(s) = N^{s/2} Γ_ℝ(s + a) L(s, χ)` be its entire completion
(`(dirichletData χ hχ).entireCompletion`). The functional equation `ξ_χ(1 − s) = W(χ) ξ_χ̄(s)`
and the conjugation `ξ_χ̄(s̄) = conj ξ_χ(s)` reflect the logarithmic derivative across the
critical line, `ξ_χ′/ξ_χ(1 − s̄) = −conj (ξ_χ′/ξ_χ(s))`; at `s = 1` the root number has gone
and only a conjugate is left:

  `ξ_χ′/ξ_χ(0) = −conj (ξ_χ′/ξ_χ(1))` (`logDeriv_dirichletXi_zero`).

Both ends are read off the factorisation of `ξ_χ`. At `s = 1` nothing vanishes
(`L(1, χ) ≠ 0`), so `ξ_χ′/ξ_χ(1) = ½ log N + Γ_ℝ′/Γ_ℝ(1 + a) + L′/L(1, χ)`
(`logDeriv_dirichletXi_one`). At `s = 0` an even `χ` has a trivial zero of `L` against the
pole of `Γ_ℝ(s)`, and TauCeti's `DirichletCharacter.logDerivFinitePart_LFunction_zero` gives
`FP_{s=0} L′/L = ξ_χ′/ξ_χ(0) − ½ log N − Γ_ℝ′/Γ_ℝ(δ)`, with `δ = 2` for even and `δ = 1` for
odd `χ` (`χ.gammaPoleOffset`). In both parities `{1 + a, δ} = {1, 2}`, and with
`Γ_ℝ′/Γ_ℝ(1) = −½(γ + log π) − log 2`, `Γ_ℝ′/Γ_ℝ(2) = −½(γ + log π)` the two gamma terms add
up to the real number `−(γ + log π) − log 2`. Hence

  `FP_{s=0} L′/L(s, χ) = −conj (L′/L(1, χ)) + γ − log (N / 2π)`
  (`logDerivFinitePart_LFunction_zero_eq`),

the same formula for even and odd `χ`. The order of `L(s, χ)` at the origin is `δ − 1`
(`untop₀_meromorphicOrderAt_LFunction_zero_real`).

The finite part on the left is the constant `b(χ)` of the explicit formula for `ψ(x, χ)`; for a
real character the conjugate drops and `b(χ) = −L′/L(1, χ) + γ − log (N / 2π)`, the Dirichlet
analogue of `ζ′(0)/ζ(0) = log 2π` (`logDerivFinitePart_dedekindZetaC_zero` for `K = ℚ`).

Classical: Dirichlet (1837) for `L(s, χ)` and `L(1, χ) ≠ 0`. See Davenport, *Multiplicative
Number Theory*, ch. 9 (the functional equation), ch. 12 (the product for `ξ(s, χ)`) and ch. 19
(the explicit formula for `ψ(x, χ)`, with `b(χ)`).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex ComplexConjugate TauCeti TauCeti.LFunctions

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-! ### The archimedean values at `1` and at `δ` -/

omit [NeZero N] in
/-- `Γ_ℝ′/Γ_ℝ(1 + a)`, the gamma term of `ξ_χ′/ξ_χ` at `s = 1`, is real. -/
theorem conj_logDeriv_gammaFactor_one :
    conj (logDeriv χ.gammaFactor 1) = logDeriv χ.gammaFactor 1 := by
  have hγπ : -((Real.eulerMascheroniConstant : ℂ) + Real.log Real.pi) / 2 =
      ((-(Real.eulerMascheroniConstant + Real.log Real.pi) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rcases χ.even_or_odd with he | ho
  · rw [he.logDeriv_gammaFactor, logDeriv_Gammaℝ_one_eq, hγπ, ← ofReal_sub, conj_ofReal]
  · rw [ho.logDeriv_gammaFactor, one_add_one_eq_two, logDeriv_Gammaℝ_two_eq, hγπ, conj_ofReal]

omit [NeZero N] in
/-- In both parities `{1 + a, δ} = {1, 2}`, so
`Γ_ℝ′/Γ_ℝ(1 + a) + Γ_ℝ′/Γ_ℝ(δ) = −(γ + log π) − log 2`. -/
theorem logDeriv_gammaFactor_one_add_logDeriv_Gammaℝ_gammaPoleOffset :
    logDeriv χ.gammaFactor 1 + logDeriv Gammaℝ χ.gammaPoleOffset =
      -((Real.eulerMascheroniConstant : ℂ) + Real.log Real.pi) - Real.log 2 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.logDeriv_gammaFactor, χ.gammaPoleOffset_of_even he, ofReal_ofNat,
      logDeriv_Gammaℝ_one_eq, logDeriv_Gammaℝ_two_eq]
    ring
  · rw [ho.logDeriv_gammaFactor, χ.gammaPoleOffset_of_odd ho, ofReal_one, one_add_one_eq_two,
      logDeriv_Gammaℝ_one_eq, logDeriv_Gammaℝ_two_eq]
    ring

/-! ### `ξ_χ′/ξ_χ` at the ends of the strip -/

/-- **The functional equation of `ξ_χ′/ξ_χ` at the ends of the strip**:
`ξ_χ′/ξ_χ(0) = −conj (ξ_χ′/ξ_χ(1))`. -/
theorem logDeriv_dirichletXi_zero (hχ : χ.IsPrimitive) :
    logDeriv (dirichletData χ hχ).entireCompletion 0 =
      -conj (logDeriv (dirichletData χ hχ).entireCompletion 1) := by
  simpa using logDeriv_dirichletData_entireCompletion_one_sub_conj χ hχ 1

/-- **`ξ_χ′/ξ_χ` at `1`**: `½ log N + Γ_ℝ′/Γ_ℝ(1 + a) + L′/L(1, χ)`, since `L(1, χ) ≠ 0`. -/
theorem logDeriv_dirichletXi_one (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    logDeriv (dirichletData χ hχ).entireCompletion 1 =
      (Real.log N : ℂ) / 2 + logDeriv χ.gammaFactor 1 + logDeriv χ.LFunction 1 :=
  logDeriv_dirichletData_entireCompletion χ hχ hne
    (DirichletCharacter.LFunction_apply_one_ne_zero hne)

/-! ### The origin -/

/-- The order of `L(s, χ)` at the origin, as a real number, is `δ − 1`: `1` for even and `0`
for odd `χ`. -/
theorem untop₀_meromorphicOrderAt_LFunction_zero_real (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    ((meromorphicOrderAt χ.LFunction 0).untop₀ : ℝ) = χ.gammaPoleOffset - 1 := by
  have h := χ.untop₀_meromorphicOrderAt_LFunction_zero hχ hne
  exact_mod_cast h

/-- **The constant term of `L′/L(s, χ)` at `s = 0`**: for a primitive `χ ≠ 1` of conductor `N`,
of either parity, `FP_{s=0} L′/L(s, χ) = −conj (L′/L(1, χ)) + γ − log (N / 2π)`. -/
theorem logDerivFinitePart_LFunction_zero_eq (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    logDerivFinitePart χ.LFunction 0 =
      -conj (logDeriv χ.LFunction 1) + (Real.eulerMascheroniConstant : ℂ) -
        (Real.log (N / (2 * Real.pi)) : ℂ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hlog : (Real.log (N / (2 * Real.pi)) : ℂ) =
      Real.log N - Real.log 2 - Real.log Real.pi := by
    rw [Real.log_div hN (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      Real.log_mul two_ne_zero Real.pi_ne_zero]
    push_cast
    ring
  have hG := logDeriv_gammaFactor_one_add_logDeriv_Gammaℝ_gammaPoleOffset χ
  rw [χ.logDerivFinitePart_LFunction_zero hχ hne, logDeriv_dirichletXi_zero χ hχ,
    logDeriv_dirichletXi_one χ hχ hne, hlog]
  simp only [map_add, map_div₀, conj_ofReal, map_ofNat, conj_logDeriv_gammaFactor_one]
  linear_combination (-1 : ℂ) * hG

end TauTrack.ExplicitFormula
