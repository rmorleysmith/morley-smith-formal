module

public import TauTrack.HodgeOnPowers.ProductIntersection
public import TauTrack.SiegelEisenstein.LagrangianEpstein
public import TauTrack.HodgeStructures.SymplecticOrthogonal
public import TauTrack.SingularSeries.PluckerRootCount

/-!
# Hub: one quadratic lattice, its null cone, and a linear form that looks at it

The geometric layer under the tree. Each strand has a quadratic lattice and counts or sums over its
null vectors, seen through one linear form:

| strand | quadratic lattice | null vectors | seen by |
|---|---|---|---|
| Siegel Eisenstein, genus two (S41, S62) | `ω^⊥ ⊂ Λ²ℤ⁴`, `(3, 2)` | Lagrangian planes (`nullCone_lagrangian`) | `det(CZ + D)` |
| its Fourier coefficient (S65) | `(b, c, x)`, `bc − x²` | rank-one forms `(1, t², t)` (`vero_null`) | `T`: `ℓ_T(1, t², t) = nt² + rt + m` (`linT_vero`) |
| Hodge on `E × E` (S43, S51) | `NS(E × E)`, `(1, 3)` | the four curves (`fourCurves_null`) | the Galois character, the Gram form |
| `ℤ⁴` itself | the spinor of `ω^⊥` (`Sp(4) ≅ Spin(3, 2)`) | | `pf` and `ω` are `Sp(4)`-invariant (`spinor_pf`, `spinor_omega`) |

## The four curves and the Frobenius pencil

For `α ∈ End(E)` with trace `t` and degree `n`, the four curves `E × 0`, `0 × E`, `Δ`, `Γ_α` are null,
and their Gram determinant is (`det_gram_four`)

  `det = t² − 4n`,

the discriminant of `α`'s characteristic polynomial `X² − tX + n`. That is S65's `discT (1, t, n)`
(`det_gram_four_eq_discT`): the four-curve lattice of `α` has the discriminant of the genus-two
Fourier index `T_α = (1, t, n)`. The form `T_α` is the norm form `N(x + yα) = x² + txy + ny²` of `ℤ[α]`.

* `α = i` gives `−4` (S51 `det_gram_fourCurves`), and `α = ρ` gives `−3` (`det_gram_fourCurves_rho`).
* `α = −1 + 2i`, the Frobenius of `y² = x³ − x` at `5` (trace `a₅ = −2`, degree `5`), gives
  `−16 = a₅² − 4·5` (`det_gram_frob5`).
* **The Hodge index theorem gives Hasse's bound** (`trace_sq_lt`, `det_gram_four_neg`). The degree form
  is positive on `Hom` (S51 `degree_pos`). Evaluating it at `t − 2α` gives `4n − t² > 0` for every
  `α ∉ ℤ`. So the Gram determinant of the four curves is negative.

Hasse's bound `|a_p| < 2√p` is classical (Hasse 1933). Its proof through the positivity of the degree
form, i.e. the Hodge index theorem or Castelnuovo–Severi on `E × E`, is Weil's (1948; Silverman,
*AEC* V.1.1). What is ours:
- the author's four curves read as null vectors;
- their Gram determinant equals the discriminant of the Siegel index `(1, t, n)`, whose coefficient is
  Cohen's `H(k − 1, 4n − t²)` (S65 §3).

At `k = 2`, `H(4p − a²)` counts the curves over `𝔽_p` with trace `a` (Deuring 1941).

## The line and the conic

In genus one the configuration is a line meeting a conic (`line_meets_conic`). The line is `ℓ_T = 0`
and the conic is the rank-one forms `bc = x²`. For odd `p ∤ n` they meet in `1 + χ(Δ)` points over
`𝔽_p`:
- secant: two points, `χ = 1`;
- tangent: one point, `p ∣ Δ`;
- missing: no points, `χ = −1`.

S65 climbs this count to every `p^K` (`plSum_rootCount`), and Kaufhold's `β` is the depth of the
tangency.
-/

@[expose] public section

namespace TauTrack.Hub

/-! ### Lagrangians and the spinor -/

/-- The Plücker point of every Lagrangian of `Sp(4, ℤ)` is null for the `(3, 2)` form. -/
alias nullCone_lagrangian := TauTrack.Siegel.q32_pt5

/-- `Sp(4)` preserves the Pfaffian form on `Λ²` (the spinor squares to the vector). -/
alias spinor_pf := TauTrack.HodgeStructures.Wedge.pf_act_of_isSp

/-- `Sp(4)` fixes `ω`, so it acts on `ω^⊥`, of signature `(2, 3)` (`neg_pf_perpBasis`). -/
alias spinor_omega := TauTrack.HodgeStructures.Wedge.act_omega

alias spinor_signature := TauTrack.HodgeStructures.Wedge.neg_pf_perpBasis

/-! ### The four curves -/

open TauTrack.HodgeOnPowers TauTrack.HodgeStructures TauTrack.CyclesOnTori

/-- The fibres and every graph are null in `NS(E × E′)`. -/
theorem fourCurves_null (v : Fin 4 → ℤ) :
    inter classEx0 classEx0 = 0 ∧ inter class0xE class0xE = 0 ∧
      inter (graphClass v) (graphClass v) = 0 :=
  ⟨inter_classEx0_self, inter_class0xE_self, inter_graphClass_self v⟩

/-- The trace of `α`: `v 0 + v 3`. -/
def traceV (v : Fin 4 → ℤ) : ℤ := v 0 + v 3

theorem gram_four (v : Fin 4 → ℤ) :
    TauTrack.HodgeOnPowers.gram ![classEx0, class0xE, graphClass ![1, 0, 0, 1], graphClass v] =
      !![0, 1, 1, degree v; 1, 0, 1, 1; 1, 1, 0, degree (![1, 0, 0, 1] - v);
        degree v, 1, degree (![1, 0, 0, 1] - v), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauTrack.HodgeOnPowers.gram, inter_classEx0_self, inter_class0xE_self, inter_classEx0_class0xE,
      inter_comm class0xE classEx0, inter_classEx0_graphClass, inter_class0xE_graphClass,
      inter_comm (graphClass _) classEx0, inter_comm (graphClass _) class0xE, inter_graphClass,
      inter_graphClass_self] <;>
    simp [degree] <;> ring

/-- **The four curves of `α` have Gram determinant `t² − 4n`**, the discriminant of `X² − tX + n`. -/
theorem det_gram_four (v : Fin 4 → ℤ) :
    (TauTrack.HodgeOnPowers.gram ![classEx0, class0xE, graphClass ![1, 0, 0, 1], graphClass v]).det =
      traceV v ^ 2 - 4 * degree v := by
  rw [gram_four, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.succAbove, degree, traceV]
  ring

/-- **The same number is the discriminant of the Siegel index `T_α = (1, t, n)`.** -/
theorem det_gram_four_eq_discT (v : Fin 4 → ℤ) :
    (TauTrack.HodgeOnPowers.gram ![classEx0, class0xE, graphClass ![1, 0, 0, 1], graphClass v]).det =
      TauTrack.Siegel.discT (1, traceV v, degree v) := by
  rw [det_gram_four, TauTrack.Siegel.discT]; ring

theorem one_mem_homLattice (τ : ℂ) : ![1, 0, 0, 1] ∈ homLattice τ τ := by
  rw [mem_homLattice]; simp

/-- **Hasse's bound from the Hodge index theorem.** For `α ∈ End(E_τ)` not in `ℤ`,
`t² < 4n`: the degree of `t − 2α` is `4n − t² > 0`. -/
theorem trace_sq_lt {τ : ℂ} (hτ : 0 < τ.im) {v : Fin 4 → ℤ} (hv : v ∈ homLattice τ τ)
    (hns : ¬ (v 1 = 0 ∧ v 2 = 0 ∧ v 0 = v 3)) : traceV v ^ 2 < 4 * degree v := by
  set w : Fin 4 → ℤ := ![v 3 - v 0, -2 * v 1, -2 * v 2, v 0 - v 3] with hw
  have hw' : w = traceV v • ![1, 0, 0, 1] - (2 : ℤ) • v := by
    funext i; fin_cases i <;> simp [hw, traceV] <;> ring
  have hwm : w ∈ homLattice τ τ := by
    rw [hw']
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_homLattice τ)) (Submodule.smul_mem _ _ hv)
  have hw0 : w ≠ 0 := by
    intro h0
    apply hns
    have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
    simp [hw] at e0 e1 e2
    refine ⟨e1, e2, by omega⟩
  have hpos := degree_pos hτ hτ hwm hw0
  have : degree w = 4 * degree v - traceV v ^ 2 := by
    simp [hw, degree, traceV]; ring
  omega

/-- **The Gram determinant of the four curves is negative** for `α ∉ ℤ`. -/
theorem det_gram_four_neg {τ : ℂ} (hτ : 0 < τ.im) {v : Fin 4 → ℤ} (hv : v ∈ homLattice τ τ)
    (hns : ¬ (v 1 = 0 ∧ v 2 = 0 ∧ v 0 = v 3)) :
    (TauTrack.HodgeOnPowers.gram ![classEx0, class0xE, graphClass ![1, 0, 0, 1], graphClass v]).det < 0 := by
  rw [det_gram_four]; have := trace_sq_lt hτ hv hns; omega

/-! ### Instances: `ρ` and a Frobenius -/

/-- `ρ = e^{2πi/3}`. -/
noncomputable def rho : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem rho_sq : rho ^ 2 = -1 - rho := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [rho, pow_two] <;> nlinarith [h3]

theorem rho_mem : ![0, 1, -1, -1] ∈ homLattice rho rho := by
  rw [mem_homLattice]
  norm_num
  linear_combination rho_sq

/-- **`α = ρ`: Gram determinant `−3`.** -/
theorem det_gram_fourCurves_rho :
    (TauTrack.HodgeOnPowers.gram ![classEx0, class0xE, graphClass ![1, 0, 0, 1], graphClass ![0, 1, -1, -1]]).det = -3 := by
  rw [det_gram_four]; decide

/-- The Frobenius of `y² = x³ − x` at `5` is `−1 + 2i`: an endomorphism of `E_i`. -/
theorem frob5_mem : ![-1, 2, -2, -1] ∈ homLattice Complex.I Complex.I := by
  rw [mem_homLattice]
  norm_num
  ring_nf
  simp [Complex.I_sq]
  ring

/-- **The Frobenius at `5`: Gram determinant `−16 = a₅² − 4·5`, `a₅ = −2`.** -/
theorem det_gram_frob5 :
    (TauTrack.HodgeOnPowers.gram ![classEx0, class0xE, graphClass ![1, 0, 0, 1], graphClass ![-1, 2, -2, -1]]).det = -16 ∧
      TauTrack.Siegel.discT (1, -2, 5) = -16 := by
  refine ⟨?_, by decide⟩
  rw [det_gram_four]; decide

/-! ### The line and the conic -/

open TauTrack.Siegel

/-- The Veronese point `(1, t², t)` is on the cone `bc = x²`. -/
theorem vero_null (t : ℤ) : coneF 1 (t ^ 2) t = 0 := by simp [coneF]

/-- `T` restricted to the conic is the genus-one form `nt² + rt + m`. -/
theorem linT_vero (T : ℤ × ℤ × ℤ) (t : ℤ) :
    linT T 1 (t ^ 2) t = T.1 * t ^ 2 + T.2.1 * t + T.2.2 := by
  simp [linT]; ring

/-- **A line meets the conic in `1 + χ(Δ)` points** over `𝔽_p` (odd `p`, `p ∤ n`). -/
theorem line_meets_conic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (T : ℤ × ℤ × ℤ)
    (hn : ¬ (p : ℤ) ∣ T.1) :
    (rootCount T p : ℤ) = 1 + quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) := by
  classical
  have h := rootCount_eq_sqrtCount T hp2 hn (le_refl 1)
  simp only [pow_one] at h
  rw [h, sqrtCount]
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hq := quadraticChar_card_sqrts hc ((discT T : ℤ) : ZMod p)
  have e : (Finset.univ.filter fun z : ZMod p ↦ z ^ 2 = ((T.2.1 ^ 2 - 4 * T.1 * T.2.2 : ℤ) : ZMod p)) =
      {x : ZMod p | x ^ 2 = ((discT T : ℤ) : ZMod p)}.toFinset := by
    ext z; simp [discT]
  rw [e, hq]; ring

end TauTrack.Hub
