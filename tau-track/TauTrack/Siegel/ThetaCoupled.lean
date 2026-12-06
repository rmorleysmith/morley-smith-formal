module

public import TauTrack.Siegel.Theta
import Mathlib.Tactic

/-!
# The theta series in degree two: two variables and a coupling

Write a point of `ℍ₂` as `Z = (τ z; z τ')`. The theta series of a lattice `L` in degree two is a
sum over pairs `(u, v)` of lattice vectors, and

  `tr(G(u, v) Z) = ‖u‖² τ + 2 ⟪u, v⟫ z + ‖v‖² τ'`.

So `τ` carries the first vector, `τ'` the second, and `z` their inner product. Summing over `u`
first:

  `Θ⁽²⁾(τ, z, τ') = ∑_{v ∈ L} e^{πi ‖v‖² τ'} · ϑ_L(τ; z, v)`,

with `ϑ_L(τ; z, v) = ∑_{u ∈ L} e^{πi ‖u‖² τ + 2πi ⟪u, v⟫ z}` the Jacobi theta function of the
lattice (`jacobiThetaL`).

* `thetaTerm_two`: the term of the series in these coordinates.
* `siegelTheta_two`: the decomposition above.
* `jacobiThetaL_zero`: at `z = 0` the inner sum does not depend on `v`; this is the product
  formula `Θ⁽²⁾(diag(τ, τ')) = Θ(τ) Θ(τ')`.
* `jacobiThetaL_add_one`: `ϑ(τ; z + 1, v) = ϑ(τ; z, v)` when `⟪u, v⟫ ∈ ℤ` for all `u ∈ L`.
* `jacobiThetaL_add_tau`: `ϑ(τ; z + τ, v) = e^{−πi ‖v‖² (τ + 2z)} ϑ(τ; z, v)` for `v ∈ L`.

The last two are the elliptic transformation laws of a Jacobi form of index `‖v‖²/2`. The terms
with `‖v‖² = 2m` add up to the `m`-th Fourier–Jacobi coefficient of the theta series.

Batch S17(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real RealInnerProductSpace

namespace TauTrack.Siegel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Jacobi theta function of a lattice:
`ϑ_L(τ; z, v) = ∑_{u ∈ L} exp(πi ‖u‖² τ + 2πi ⟪u, v⟫ z)`. -/
noncomputable def jacobiThetaL (L : Submodule ℤ E) (τ z : ℂ) (v : E) : ℂ :=
  ∑' u : L, cexp (π * I * (‖(u : E)‖ ^ 2 * τ + 2 * ⟪(u : E), v⟫ * z))

/-- The term of the degree-two theta series at the pair `(u, v)`:
`exp(πi (‖u‖² τ + 2 ⟪u, v⟫ z + ‖v‖² τ'))`, split as the `v`-part times the `u`-part. -/
theorem thetaTerm_two {L : Submodule ℤ E} (u v : L) (τ z τ' : ℂ) :
    thetaTerm ![u, v] !![τ, z; z, τ'] =
      cexp (π * I * (‖(v : E)‖ ^ 2 * τ')) *
        cexp (π * I * (‖(u : E)‖ ^ 2 * τ + 2 * ⟪(u : E), (v : E)⟫ * z)) := by
  rw [thetaTerm, ← Complex.exp_add, ← mul_add]
  congr 2
  have h01 : ⟪(v : E), (u : E)⟫ = ⟪(u : E), (v : E)⟫ := real_inner_comm _ _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cx, Matrix.map_apply,
    gramL_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, real_inner_self_eq_norm_sq, h01]
  push_cast
  ring

/-- **The degree-two theta series as a sum over the second vector**:
`Θ⁽²⁾(τ, z, τ') = ∑_v e^{πi ‖v‖² τ'} ϑ_L(τ; z, v)`. -/
theorem siegelTheta_two [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {τ z τ' : ℂ}
    (hZ : ((!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im).PosDef) :
    siegelTheta L !![τ, z; z, τ'] =
      ∑' v : L, cexp (π * I * (‖(v : E)‖ ^ 2 * τ')) * jacobiThetaL L τ z v := by
  have hs := summable_thetaTerm L hZ
  let e : L × L ≃ (Fin 2 → L) := (Equiv.prodComm L L).trans (finTwoArrowEquiv L).symm
  have hs' : Summable fun p : L × L => thetaTerm (e p) !![τ, z; z, τ'] :=
    hs.comp_injective e.injective
  unfold siegelTheta jacobiThetaL
  rw [← e.tsum_eq, hs'.tsum_prod]
  refine tsum_congr fun v => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun u => thetaTerm_two u v τ z τ'

/-- Without coupling the inner sum does not see the second vector. -/
theorem jacobiThetaL_zero (L : Submodule ℤ E) (τ : ℂ) (v : E) :
    jacobiThetaL L τ 0 v = ∑' u : L, cexp (π * I * (‖(u : E)‖ ^ 2 * τ)) := by
  unfold jacobiThetaL
  simp

/-- **Periodicity in the coupling variable**: `ϑ(τ; z + 1, v) = ϑ(τ; z, v)` when all inner
products `⟪u, v⟫`, `u ∈ L`, are integers. -/
theorem jacobiThetaL_add_one (L : Submodule ℤ E) (τ z : ℂ) {v : E}
    (hv : ∀ u : L, ∃ k : ℤ, ⟪(u : E), v⟫ = k) :
    jacobiThetaL L τ (z + 1) v = jacobiThetaL L τ z v := by
  unfold jacobiThetaL
  refine tsum_congr fun u => ?_
  obtain ⟨k, hk⟩ := hv u
  have h : π * I * (‖(u : E)‖ ^ 2 * τ + 2 * ⟪(u : E), v⟫ * (z + 1)) =
      π * I * (‖(u : E)‖ ^ 2 * τ + 2 * ⟪(u : E), v⟫ * z) + k * (2 * π * I) := by
    rw [hk]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The second elliptic law**: `ϑ(τ; z + τ, v) = e^{−πi ‖v‖² (τ + 2z)} ϑ(τ; z, v)` for
`v ∈ L`. With the periodicity this is the transformation law of a Jacobi form of index
`‖v‖²/2` under `z ↦ z + λτ + μ`. -/
theorem jacobiThetaL_add_tau (L : Submodule ℤ E) (τ z : ℂ) (v : L) :
    jacobiThetaL L τ (z + τ) v =
      cexp (-(π * I * ‖(v : E)‖ ^ 2 * (τ + 2 * z))) * jacobiThetaL L τ z v := by
  unfold jacobiThetaL
  rw [← tsum_mul_left,
    ← (Equiv.addRight v).tsum_eq (fun u : L => cexp (-(π * I * ‖(v : E)‖ ^ 2 * (τ + 2 * z))) *
      cexp (π * I * (‖(u : E)‖ ^ 2 * τ + 2 * ⟪(u : E), (v : E)⟫ * z)))]
  refine tsum_congr fun u => ?_
  have h1 : ‖((u + v : L) : E)‖ ^ 2 =
      ‖(u : E)‖ ^ 2 + 2 * ⟪(u : E), (v : E)⟫ + ‖(v : E)‖ ^ 2 := by
    rw [Submodule.coe_add, norm_add_sq_real]
  have h2 : ⟪((u + v : L) : E), (v : E)⟫ = ⟪(u : E), (v : E)⟫ + ‖(v : E)‖ ^ 2 := by
    rw [Submodule.coe_add, inner_add_left, real_inner_self_eq_norm_sq]
  have h1c : ((‖((u + v : L) : E)‖ : ℝ) : ℂ) ^ 2 =
      ((‖(u : E)‖ : ℝ) : ℂ) ^ 2 + 2 * ((⟪(u : E), (v : E)⟫ : ℝ) : ℂ) +
        ((‖(v : E)‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast h1
  have h2c : ((⟪((u + v : L) : E), (v : E)⟫ : ℝ) : ℂ) =
      ((⟪(u : E), (v : E)⟫ : ℝ) : ℂ) + ((‖(v : E)‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast h2
  rw [Equiv.coe_addRight, ← Complex.exp_add, h1c, h2c]
  congr 1
  ring

end TauTrack.Siegel
