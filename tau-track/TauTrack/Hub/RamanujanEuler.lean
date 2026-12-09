module

public import TauTrack.Hub.ConductorTower
public import TauTrack.Hub.TauFromCurves
public import TauTrack.Dedekind.Ramanujan
public import TauTrack.CauchyDirichlet.EigenSeries

/-!
# Hub: the Euler factors, Cohen's tower as `μχ ⋆ σ₁`, and Ramanujan's conjecture as local RH

* `cohenAF χ = (μ·χ) ⋆ σ₁` has Bell series `(1 − χ(p)X)/((1 − X)(1 − pX))`
  (`bellSeries_cohenAF`). Its values at prime powers are Cohen's local factor,
  `σ₁(p^a) − χ(p)σ₁(p^{a−1})` (`cohenAF_prime_pow`). This is the tower of `Hub/ConductorTower.lean`
  as a Dirichlet series: `Σ cohenAF(n) n^{−s} = ζ(s)ζ(s − 1)/L(s, χ)`.
* `ramanujan_iff_local_rh`: **Ramanujan's conjecture at `p`, `τ(p)² ≤ 4p¹¹`, holds if and only if
  both roots of the Euler factor `X² − τ(p)X + p¹¹` lie on `|α|² = p¹¹`.** This is
  `rh_genus_one_iff` with `q = p¹¹`, the same pencil as Hasse's bound for an elliptic curve. The
  Euler factor is the one of `tau_eq_eulerProduct` (Mordell): `Σ τ(n)n^{−s} = ∏_p (1 − τ(p)p^{−s} +
  p^{11−2s})^{−1}`.
* `ramanujan_two`, `ramanujan_three`: the bound at `p = 2, 3`, from TauCeti's coefficients.

Deligne (1974) proved Ramanujan's conjecture for every `p`, by reducing it to the Weil conjectures
for a Kuga–Sato variety. That proof is not in Mathlib or TauCeti (grep of both, 30 Nov 2026, for
`Deligne`, `ramanujan`, `p ^ 11`). Ramanujan's conjecture is a local statement, one Euler factor at a
time. It is a different statement from the Riemann hypothesis for `L(Δ, s)`, whose zeros would lie on
`Re s = 6`; that one is open.

**What the curve count says** (`Hub/TauFromCurves.lean`). `−τ(p) − 1 = Σ_{E/𝔽_p} P₁₂(a_E, p)/#Aut(E)`
with `P₁₂(a, p) = p⁵·U₁₀(a/2√p)`. Hasse gives `|U₁₀| ≤ 11` on every curve, and the weights sum to
`p`, so the count gives `|τ(p) + 1| ≤ 11p⁶` with no cancellation. Ramanujan's bound `2p^{11/2}` is
exactly square-root cancellation in the sum of `U₁₀(cos θ_E)` over the `p` curves. That cancellation is
the vertical Sato–Tate law (Birch, Katz), and its source is Deligne's theorem. Our identities restate
the conjecture as this cancellation; they do not prove it.
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack.Hub

local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)
local notation "ζC" => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

/-- Cohen's tower as an arithmetic function: `(μ·χ) ⋆ σ₁`. -/
noncomputable def cohenAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  pmul μC (charAF χ) * sigmaC 1

theorem bellSeries_pmul_moebius_charAF {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    bellSeries p (pmul μC (charAF χ)) = 1 - PowerSeries.C (χ p) * X := by
  ext j
  have hj : charAF χ (p ^ j) = χ p ^ j := by
    have := congrArg (PowerSeries.coeff j) (bellSeries_charAF χ hp)
    simpa [coeff_bellSeries, geomSeries] using this
  rw [coeff_bellSeries, pmul_apply, intCoe_apply, hj, map_sub, coeff_one, coeff_C_mul, coeff_X]
  rcases j with _ | _ | j
  · simp
  · simp [moebius_apply_prime hp]
  · rw [moebius_apply_prime_pow hp (by omega)]
    simp

/-- **The Bell series of `(μ·χ) ⋆ σ₁`** is `(1 − χ(p)X)·(1 + X + X² + ⋯)(1 + pX + p²X² + ⋯)`. -/
theorem bellSeries_cohenAF {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    bellSeries p (cohenAF χ) =
      (1 - PowerSeries.C (χ p) * X) * (geomSeries 1 * geomSeries (p : ℂ)) := by
  rw [cohenAF, bellSeries_mul hp, bellSeries_pmul_moebius_charAF χ hp, sigmaC, bellSeries_mul hp, bellSeries_zeta hp,
    bellSeries_powC hp, Complex.cpow_one]

/-- **`(μ·χ) ⋆ σ₁` is Cohen's local factor at prime powers**:
`((μ·χ) ⋆ σ₁)(p^a) = σ₁(p^a) − χ(p)σ₁(p^{a−1})`. -/
theorem cohenAF_prime_pow {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    cohenAF χ (p ^ a) = Siegel.sigP p (a + 1) - χ p * Siegel.sigP p a := by
  have hD : ((1 - X) * (1 - PowerSeries.C (p : ℂ) * X) : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  have h1 := cohen_bellSeries (p : ℂ) (χ p)
  have h2 : bellSeries p (cohenAF χ) * ((1 - X) * (1 - PowerSeries.C (p : ℂ) * X)) =
      1 - PowerSeries.C (χ p) * X := by
    rw [bellSeries_cohenAF χ hp]
    have g1 := geomSeries_mul (1 : ℂ)
    have g2 := geomSeries_mul (p : ℂ)
    simp only [map_one, one_mul] at g1
    calc (1 - PowerSeries.C (χ p) * X) * (geomSeries 1 * geomSeries (p : ℂ)) *
          ((1 - X) * (1 - PowerSeries.C (p : ℂ) * X))
        = (1 - PowerSeries.C (χ p) * X) * ((geomSeries 1 * (1 - X)) *
            (geomSeries (p : ℂ) * (1 - PowerSeries.C (p : ℂ) * X))) := by ring
      _ = _ := by rw [g1, g2, mul_one, mul_one]
  have h := mul_right_cancel₀ hD (h2.trans h1.symm)
  have := congrArg (PowerSeries.coeff a) h
  rwa [coeff_bellSeries, coeff_mk] at this

/-! ### Ramanujan's conjecture as the Riemann hypothesis for one Euler factor -/

/-- **Ramanujan's conjecture at `p` is local RH**: `τ(p)² ≤ 4p¹¹` if and only if every root of
`X² − τ(p)X + p¹¹` has `|α|² = p¹¹`. -/
theorem ramanujan_iff_local_rh (p : ℕ) :
    (ramanujanTau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 ↔
      ∀ α : ℂ, α ^ 2 - ((ramanujanTau p : ℝ) : ℂ) * α + (((p : ℝ) ^ 11 : ℝ) : ℂ) = 0 →
        Complex.normSq α = (p : ℝ) ^ 11 :=
  rh_genus_one_iff

theorem ramanujanTau_two : ramanujanTau 2 = -24 := by
  have h : (ramanujanTau 2 : ℂ) = -24 := by
    rw [← ramanujanTau_spec, ← TauCeti.ModularForm.discriminant_qExpansion_coeff_two]
  exact_mod_cast h

theorem ramanujanTau_three : ramanujanTau 3 = 252 := by
  have h : (ramanujanTau 3 : ℂ) = 252 := by
    rw [← ramanujanTau_spec, ← TauCeti.ModularForm.discriminant_qExpansion_coeff_three]
  exact_mod_cast h

theorem ramanujan_two : (ramanujanTau 2 : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ 11 := by
  rw [ramanujanTau_two]; norm_num

theorem ramanujan_three : (ramanujanTau 3 : ℝ) ^ 2 ≤ 4 * (3 : ℝ) ^ 11 := by
  rw [ramanujanTau_three]; norm_num

end TauTrack.Hub
