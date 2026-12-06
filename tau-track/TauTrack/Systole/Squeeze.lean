module

public import TauTrack.Systole.Extrema
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Tactic

/-!
# The squeeze: the systole goes to `0` at the cusp, as `2π / log(1/|q|)`

The cusp of the modular curve is approached as `Im τ → ∞` (Mathlib's filter `atImInfty`). There the shortest
closed geodesic of the torus, the class `1`, is pinched: its squared length `1/Im τ` tends to `0`, and the torus
degenerates to the nodal cubic (the Tate curve at `q = 0`; `scripts/numerics/systole_squeeze.py`).

* `sys_le_inv_im`: `sys τ ≤ 1/Im τ` everywhere (the vector `1`).
* `tendsto_sys_atImInfty`: **`sys → 0` at the cusp**.
* `tendsto_sys_up`: along the unit-speed geodesic `up s = i eˢ` to the cusp, `sys = e^{−s} → 0`.
* `sys_lt_iff`: `sys τ < ε` iff the representative of `τ` in the fundamental domain has `Im > 1/ε`: small
  systole means close to the cusp, and nothing else (the infimum `0` is not attained, `sys_pos`).
* `sys_eq_neg_two_pi_div_log_norm_q`: **on `𝒟`, `sys τ = 2π / log(1/|q|)`** with `q = e^{2πiτ}`, the Tate
  parameter. The torus pinches as `q → 0`, and the systole goes to `0` only logarithmically in `|q|`.

S45 stage 5(a) (`docs/batches/S45-progress.md`).
-/

@[expose] public section

namespace TauTrack.Systole

open UpperHalfPlane ModularGroup Complex Filter Topology
open scoped MatrixGroups Modular Real

theorem sys_le_inv_im (τ : ℍ) : sys τ ≤ τ.im⁻¹ := by
  calc sys τ ≤ lengthSq τ (1, 0) := sys_le τ (by simp)
    _ = τ.im⁻¹ := by simp [lengthSq]

/-- **The systole goes to `0` at the cusp.** -/
theorem tendsto_sys_atImInfty : Tendsto sys atImInfty (𝓝 0) := by
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have h1 : Tendsto (fun τ : ℍ ↦ τ.im⁻¹) atImInfty (𝓝 0) := tendsto_inv_atTop_zero.comp him
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 sys_nonneg sys_le_inv_im

/-- Along the geodesic `up s = i eˢ` to the cusp the systole is `e^{−s}` (`s ≥ 0`), which tends to `0`. -/
theorem tendsto_sys_up : Tendsto (fun s ↦ sys (up s)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [sys_up, abs_of_nonneg hs]

/-- **Small systole means close to the cusp**: `sys τ < ε` iff the representative in `𝒟` has `Im > 1/ε`. -/
theorem sys_lt_iff {τ : ℍ} {g : SL(2, ℤ)} (hg : g • τ ∈ 𝒟) {ε : ℝ} (hε : 0 < ε) :
    sys τ < ε ↔ ε⁻¹ < (g • τ).im := by
  rw [sys_eq_inv_im_smul hg, one_div]
  exact inv_lt_comm₀ (g • τ).im_pos hε

/-- **The systole in terms of the Tate parameter** `q = e^{2πiτ}`: on `𝒟`, `sys τ = 2π / log(1/|q|)`. -/
theorem sys_eq_neg_two_pi_div_log_norm_q {τ : ℍ} (hτ : τ ∈ 𝒟) :
    sys τ = -(2 * π) / Real.log ‖Complex.exp (2 * π * Complex.I * τ)‖ := by
  rw [sys_eq_inv_im_of_mem_fd hτ, Complex.norm_exp]
  have hre : (2 * π * Complex.I * (τ : ℂ)).re = -(2 * π * τ.im) := by
    simp [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_im]
  rw [hre, Real.log_exp]
  have hy := τ.im_pos
  have hpi := Real.pi_pos
  field_simp

end TauTrack.Systole
