module

public import TauTrack.Siegel.JacobiVForm
public import TauTrack.Siegel.CuspForm
public import TauTrack.Siegel.JacobiUnique
import Mathlib.Tactic

/-!
# The Maass relation

Write `A(n, r, m) = a(2n r; r 2m)` for the Fourier coefficients of a Siegel modular form `F` of
degree two and weight `k`. `F` satisfies the **Maass relation** (`SiegelModularForm.IsMaass`) if

  `A(n, r, m) = ∑_{a ∣ (n, r, m)} a^{k−1} A(nm/a², r/a, 1)`   for all `m ≥ 1`,

that is, if the coefficients of `φ_m` are obtained from those of `φ_1` by `V_m` on coefficients
(`coefV`).

* `coefV_one`: `V_1` is the identity on coefficients, so the relation is empty for `m = 1`.
* `maassSubmodule`: the forms with the Maass relation are a subspace (the Maass space, or
  Spezialschar).
* `SiegelModularForm.IsMaass.fourierJacobi_eq`: **for such a form, `φ_m = V_m φ_1`** as functions,
  for every `m ≥ 1`.
* `SiegelModularForm.isMaass_iff_fourierJacobi`: and conversely; the Maass relation says exactly
  that `φ_m = V_m φ_1` for all `m ≥ 1`.

Source for the definition of `V_l`, its coefficient formula and the Maass relation: G. van der
Geer, *Siegel modular forms*, arXiv:math/0605346, §21 (read 15 Nov 2026).

Batch S5 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-- `V_1` is the identity on coefficients. -/
theorem coefV_one (c : ℤ → ℤ → ℂ) (n r : ℤ) : coefV k 1 c n r = c n r := by
  simp [coefV]

theorem coefV_add (l : ℕ) (c c' : ℤ → ℤ → ℂ) (n r : ℤ) :
    coefV k l (fun n r => c n r + c' n r) n r = coefV k l c n r + coefV k l c' n r := by
  unfold coefV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

theorem coefV_smul (l : ℕ) (x : ℂ) (c : ℤ → ℤ → ℂ) (n r : ℤ) :
    coefV k l (fun n r => x * c n r) n r = x * coefV k l c n r := by
  unfold coefV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- **The Maass relation**: `A(n, r, l) = ∑_{a ∣ (n, r, l)} a^{k−1} A(nl/a², r/a, 1)` for all
`l ≥ 1`. -/
def SiegelModularForm.IsMaass (F : SiegelModularForm (Fin 2) k) : Prop :=
  ∀ l : ℕ, 0 < l → ∀ n r : ℤ,
    F.coeff (fjMatrix l n r) = coefV k l (fun n r => F.coeff (fjMatrix 1 n r)) n r

/-- **The Maass space** (Spezialschar) of weight `k`. -/
def maassSubmodule (k : ℤ) : Submodule ℂ (SiegelModularForm (Fin 2) k) where
  carrier := {F | F.IsMaass}
  zero_mem' := by
    intro l _ n r
    simp [SiegelModularForm.coeff_zero, coefV]
  add_mem' := by
    intro F G hF hG l hl n r
    rw [SiegelModularForm.coeff_add, hF l hl, hG l hl, ← coefV_add]
    simp only [SiegelModularForm.coeff_add]
  smul_mem' := by
    intro x F hF l hl n r
    rw [SiegelModularForm.coeff_smul, hF l hl, ← coefV_smul]
    simp only [SiegelModularForm.coeff_smul]

theorem mem_maassSubmodule {F : SiegelModularForm (Fin 2) k} :
    F ∈ maassSubmodule k ↔ F.IsMaass := Iff.rfl

/-- **For a form with the Maass relation, `φ_l = V_l φ_1`.** -/
theorem SiegelModularForm.IsMaass.fourierJacobi_eq {F : SiegelModularForm (Fin 2) k}
    (hF : F.IsMaass) {l : ℕ} (hl : 0 < l) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (F.fourierJacobi l).toFun τ z = ((F.fourierJacobi 1).V l hl).toFun τ z := by
  have h1 := hasSum_fjCoeff F l hτ z
  have h2 : HasSum (fun nr : ℤ × ℤ => coefV k l (fun n r => F.coeff (fjMatrix 1 n r)) nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (jacobiV k l (F.fourierJacobi 1).toFun τ z) :=
    hasSum_jacobiV (fun τ hτ z => hasSum_fjCoeff F 1 hτ z) hl hτ z
  rw [SiegelModularForm.fourierJacobi_apply, JacobiForm.V_apply]
  refine h1.unique ?_
  convert h2 using 1
  funext nr
  rw [hF l hl]

/-- **The Maass relation says exactly that `φ_l = V_l φ_1` for all `l ≥ 1`.** -/
theorem SiegelModularForm.isMaass_iff_fourierJacobi (F : SiegelModularForm (Fin 2) k) :
    F.IsMaass ↔ ∀ (l : ℕ) (hl : 0 < l) (τ : ℂ), 0 < τ.im → ∀ z : ℂ,
      (F.fourierJacobi l).toFun τ z = ((F.fourierJacobi 1).V l hl).toFun τ z := by
  refine ⟨fun hF l hl τ hτ z => hF.fourierJacobi_eq hl hτ z, fun hyp l hl n r => ?_⟩
  have hA : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun nr : ℤ × ℤ =>
      F.coeff (fjMatrix l nr.1 nr.2) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (fjCoeff F (2 * (l : ℤ)) τ z) := fun τ hτ z => hasSum_fjCoeff F l hτ z
  refine coef_eq_of_hasSum_two (c := fun n r => F.coeff (fjMatrix l n r))
    (c' := coefV k l (fun n r => F.coeff (fjMatrix 1 n r))) hA (fun τ hτ z => ?_) n r
  have h2 : HasSum (fun nr : ℤ × ℤ => coefV k l (fun n r => F.coeff (fjMatrix 1 n r)) nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (jacobiV k l (F.fourierJacobi 1).toFun τ z) :=
    hasSum_jacobiV (fun τ hτ z => hasSum_fjCoeff F 1 hτ z) hl hτ z
  have e := hyp l hl τ hτ z
  rw [SiegelModularForm.fourierJacobi_apply, JacobiForm.V_apply] at e
  rw [← e] at h2
  exact h2

end TauTrack.Siegel
