module

public import TauTrack.LatticeLadder.AtIEulerProduct
public import TauTrack.LatticeLadder.RungForms

/-!
# The `L`-functions of the rungs at `i` as Euler products

With `rungICoeff j n = c_j(n) = rungI j n / 2` (`LatticeLadder/AtIEulerProduct.lean`): the
`L`-functions of the cusp forms of the first, second and fourth rung at `i`
(`LatticeLadder/RungForms.lean`, Mathlib's `ModularForm.L`) are the products over the primes of
the local series `Σ_e c_j(pᵉ)·p^{−es}`, on the half-planes where Mathlib's `CuspForm.hasSum_L`
gives the Dirichlet series:

* `L(η(4z)²η(8z)², s)` on `Re s > 2` (`j = 1`, weight 2);
* `L(η(4z)⁶, s)` on `Re s > 5/2` (`j = 2`, weight 3);
* `L(η(4z)¹⁴/η(8z)⁴, s)` on `Re s > 7/2` (`j = 4`, weight 5).

Each is `eulerProduct_of_hasSum` applied to the Dirichlet series of the form. The local series are
determined by `rungFun_split_pow`, `rungFun_inert_even`, `rungFun_inert_odd`, `rungFun_two_pow`
(`LatticeLadder/AtIEulerFactors.lean`).

This module imports both the cusp forms and the Euler factors. Lake used to abort on it with a stack
overflow while it replayed the warnings of the imported modules; `allowNonModules = true` in the
lakefile removes those warnings (`scripts/build_tau_track.sh` also sets
`LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`). S56 stage 4(d).
-/

@[expose] public section

open Complex ModularForm CongruenceSubgroup

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves

/-- **`L(η(4z)²η(8z)², s)` is the Euler product of the first rung at `i`**, on `Re s > 2`. -/
theorem L_eta32Form_eulerProduct {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' e, LSeries.term (rungICoeff 1) s (p ^ e))
      (ModularForm.L (by norm_num : (0 : ℤ) < 2) eta32Form s) :=
  eulerProduct_of_hasSum 1
    (hasSum_L_of_two_mul eta32Form _ _ two_mul_qExpansion_eta32Form_coeff (by push_cast; linarith))

/-- **`L(η(4z)⁶, s)` is the Euler product of the second rung at `i`**, on `Re s > 5/2`. -/
theorem L_eta16Form_eulerProduct {s : ℂ} (hs : 5 / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' e, LSeries.term (rungICoeff 2) s (p ^ e))
      (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta16Form s) :=
  eulerProduct_of_hasSum 2 (hasSum_L_rungI_two hs)

/-- **`L(η(4z)¹⁴/η(8z)⁴, s)` is the Euler product of the fourth rung at `i`**, on `Re s > 7/2`. -/
theorem L_eta32FourForm_eulerProduct {s : ℂ} (hs : 7 / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' e, LSeries.term (rungICoeff 4) s (p ^ e))
      (ModularForm.L (by norm_num : (0 : ℤ) < 5) eta32FourForm s) :=
  eulerProduct_of_hasSum 4 (hasSum_L_rungI_four hs)

end TauTrack.LatticeLadder
