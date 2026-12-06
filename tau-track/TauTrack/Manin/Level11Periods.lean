module

public import TauTrack.Manin.Level11Bilinear
public import TauTrack.Manin.Level11Integrality
public import TauTrack.RankinSelberg.SymSquare11
import Mathlib.Tactic

/-!
# Three `L`-values of the level-11 newform and the two loops of its torus

Let `f = η(z)² η(11z)²` and `Λ_f = ℤ·5I₀ + ℤ·w` its period lattice, `I₀ = iκ`, `Re w > 0`. The
results of `Manin/` and `RankinSelberg/` attach one `L`-value to each loop and one to the area:

* the real loop `5I₀`: `L(f, 1) = 2πκ` (`L_eta11Form_one`);
* the other loop `w`: `|L(f ⊗ χ₋₃, 1)| = 4π Re w / √3`, `χ₋₃` the character mod 3
  (`norm_twistL_three`, `re_x_three_pos`);
* the area `5κ Re w = ⟨f, f⟩` (`peterssonInnerCosets_eta11Form`, the Riemann bilinear relation),
  and `L(Sym² f, s) → 8π³⟨f, f⟩/11` as `s → 2⁺` (`tendsto_LSeries_symSq11`).

Together (`tendsto_LSeries_symSq11_eq_periods`, `tendsto_LSeries_symSq11_eq_L_values`):

  `L(Sym² f, 2) = (40π³/11) κ Re w = (5√3 π/11) · L(f, 1) · |L(f ⊗ χ₋₃, 1)|`,

the symmetric-square value at the edge of the critical strip as the product of the two central
values. Numerically `1.0575992…` on each side (`L(f, 1) = 0.25384186…`,
`|L(f ⊗ χ₋₃, 1)| = 1.68449633…`).

This is an instance of the classical factorization of `⟨f, f⟩` through the periods `Ω⁺ Ω⁻`; here
every factor is proved.

Part of S36(c) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace TauTrack.Manin

/-- **The symmetric-square value through the periods**:
`L(Sym² f, s) → (40π³/11) κ Re w` as `s → 2⁺`. -/
theorem tendsto_LSeries_symSq11_eq_periods :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((40 * π ^ 3 / 11) * κ * (x 3).re : ℝ) : ℂ)) := by
  have h := RankinSelberg.tendsto_LSeries_symSq11
  rw [peterssonInnerCosets_eta11Form, Complex.ofReal_re] at h
  convert h using 3
  ring

/-- **`L(Sym² f, 2) = (5√3π/11) L(f, 1) |L(f ⊗ χ₋₃, 1)|`**, for the nontrivial character `ψ`
mod 3, with Mathlib's `L` of `f` and of TauCeti's twist `f ⊗ ψ`. -/
theorem tendsto_LSeries_symSq11_eq_L_values (ψ : DirichletCharacter ℂ 3) (hψ : ψ ≠ 1) :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((5 * √3 * π / 11) * ‖ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form 1‖ *
        ‖ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm ψ) 1‖ : ℝ) : ℂ)) := by
  convert tendsto_LSeries_symSq11_eq_periods using 3
  rw [← twistL_eq_L, norm_twistL_three ψ hψ, L_eta11Form_one, abs_of_pos re_x_three_pos]
  have hκ := κ_pos
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [show (2 * π * κ : ℂ) = ((2 * π * κ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

end TauTrack.Manin
