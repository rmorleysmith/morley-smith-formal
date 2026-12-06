module

public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauTrack.ElevenFunctionalEquation.CentralValue
public import TauTrack.LevelEleven.Basic
public import TauTrack.BirchSwinnertonDyer.Torsion11
public import TauTrack.BirchSwinnertonDyer.Tamagawa11
import Mathlib.Tactic

/-!
# The Birch and Swinnerton-Dyer conjecture for 11a1, from four named inputs

Superseded by `BirchSwinnertonDyer/Curve11ThreeInputs.lean`: the field `rank` is now a theorem, and the field
`maninConstant` is the leading-coefficient clause of the conclusion (finding F2 of `docs/batches/S51-inputs.md`).

`E : y² + y = x³ − x² − 10x − 20` (Cremona 11a1; TauCeti's `curve11a2`, the LMFDB label), over `ℚ`, and
`f = η(z)²η(11z)²` (`eta11Form`). TauCeti states the conjecture (`WeierstrassCurve.BirchSwinnertonDyer`) for every
analytic continuation of the Dirichlet series of `E` to a connected open set containing `s = 1`. Here it is derived
for this curve from four inputs, each a named field of `BSDInputs11`:

* `modularity`: the Dirichlet coefficients of `L(E, s)` are the coefficients of `f`;
* `maninConstant`: the real period of the minimal model is `5·L(f, 1)`, the real period of the lattice of
  `2πi·f(z)dz` (the Manin constant is 1);
* `rank`: `E(ℚ)` has rank 0;
* `sha`: the Shafarevich–Tate group is trivial.

The torsion subgroup has order 5 by `card_torsion_curve11a2` (stage 12(b)) and the Tamagawa product is 5 by
`tamagawaProduct_curve11a2_eq_five` (stages 12(c), 12(d)); both were inputs in stage 12(a).

What Lean supplies:

* `eqOn_of_differentiable_of_eq_on_lt_re`: a continuation of a Dirichlet series agrees, on its domain, with any
  entire function that equals the series on some right half-plane.
* `isContinuation_apply_one`: under `modularity`, **every continuation of `L(E, s)` has the value `L(f, 1)` at
  `s = 1`**, where `L(f, s)` is Mathlib's entire `ModularForm.L` (through TauCeti's comparison of the Dirichlet series
  of a cusp form with `ModularForm.L`).
* `Lf_one_ne_zero`: `L(f, 1) ≠ 0` (it is `2π∫₀^∞ f(iy)dy > 0`, `ElevenFunctionalEquation/CentralValue.lean`).
* `bsdQuotient_eq`: under the other three inputs the Birch–Swinnerton-Dyer quotient is `Ω·1·1·5/5² = Ω/5 = L(f, 1)`
  (the regulator is 1 in rank 0, TauCeti; the torsion order is 5, `BirchSwinnertonDyer/Torsion11.lean`; the Tamagawa product is 5,
  `BirchSwinnertonDyer/Tamagawa11.lean`).
* `birchSwinnertonDyer_11a1`: **the inputs imply `WeierstrassCurve.BirchSwinnertonDyer` for 11a1.**

Nothing here proves any of the four inputs. S48 stages 12(a)–12(d) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples
open scoped Real ModularForm

namespace TauTrack.BirchSwinnertonDyer

/-! ### Continuations and entire functions -/

/-- A continuation of a Dirichlet series agrees, on its domain, with any entire function that equals the series on
some right half-plane. -/
theorem eqOn_of_differentiable_of_eq_on_lt_re {a : ℕ → ℂ} {F G : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn a F U) (hG : Differentiable ℂ G) {c : ℝ}
    (hGa : ∀ {s : ℂ}, c < s.re → G s = LSeries a s) : Set.EqOn F G U := by
  have hfin := hF.abscissaOfAbsConv_lt_top
  have hE : LSeries.HasEntireExtension a := LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re hfin hG hGa
  obtain ⟨G₀, hG₀, hG₀a⟩ := hE.exists_extension
  -- `G₀ = G`: two entire functions that agree on a right half-plane
  obtain ⟨σ, hσ, -⟩ := EReal.exists_between_coe_real hfin
  have hGG : G₀ = G := by
    have h1 : AnalyticOnNhd ℂ G₀ Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hG₀
    have h2 : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hG
    set z₀ : ℂ := ((max σ c + 1 : ℝ) : ℂ) with hz₀
    have hev : G₀ =ᶠ[nhds z₀] G := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z : ℂ | (max σ c : ℝ) < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_,
          fun z hz => ?_⟩
      · simp only [Set.mem_ofPred_eq, hz₀, Complex.ofReal_re]
        linarith
      · have hz1 : σ < z.re := lt_of_le_of_lt (le_max_left σ c) hz
        have hz2 : c < z.re := lt_of_le_of_lt (le_max_right σ c) hz
        rw [hG₀a (lt_trans hσ (by exact_mod_cast hz1)), hGa hz2]
    funext z
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ z₀) hev (Set.mem_univ z)
  subst hGG
  have hcont : LSeries.IsContinuationOn a G₀ Set.univ :=
    ⟨isOpen_univ, isPreconnected_univ, Complex.analyticOnNhd_univ_iff_differentiable.mpr hG₀,
      ⟨σ, Set.mem_univ _, by simpa using hσ⟩, fun s _ hs => hG₀a hs⟩
  exact hF.eqOn_of_subset hcont (Set.subset_univ U)

/-! ### The curve and the form -/

/-- **11a1 over `ℚ`**: `y² + y = x³ − x² − 10x − 20`. -/
noncomputable abbrev E11Q : WeierstrassCurve ℚ := curve11a2.baseChange ℚ

/-- `L(f, s)` for `f = η(z)²η(11z)²`: Mathlib's entire `L`-function of the cusp form. -/
noncomputable def Lf (s : ℂ) : ℂ := ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form s

theorem differentiable_Lf : Differentiable ℂ Lf :=
  CuspForm.differentiable_L _ eta11Form

/-- `L(f, 1) ≠ 0`: it is `2π∫₀^∞ f(iy)dy`, and `f` is positive on the imaginary axis. -/
theorem Lf_one_ne_zero : Lf 1 ≠ 0 := by
  rw [Lf, L_one_eq_two_pi_integral]
  exact_mod_cast L_one_pos.ne'

/-- On `Re s > 2` the Dirichlet series of the coefficients of `f` is `L(f, s)`. -/
theorem LSeries_newform11 {s : ℂ} (hs : 2 < s.re) :
    Lf s = LSeries (fun n => (newform11 n : ℂ)) s := by
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 2) eta11Form
    (s := s) (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma0, Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  rw [Lf, ← h]
  congr 1
  funext n
  exact newform11_spec n

/-! ### The inputs -/

/-- **The inputs** from which the Birch and Swinnerton-Dyer conjecture for 11a1 follows. None is proved here. -/
structure BSDInputs11 : Prop where
  /-- **Modularity**: the Dirichlet coefficients of `L(E, s)` are the coefficients of `f = η(z)²η(11z)²`. -/
  modularity : ∀ n : ℕ, E11Q.LFunction n = newform11 n
  /-- **Manin constant 1**: the real period of the minimal model is `5·L(f, 1)`. -/
  maninConstant : (E11Q.minimalRealPeriod : ℂ) = 5 * Lf 1
  /-- **Rank 0.** -/
  rank : Module.finrank ℤ E11Q.toAffine.Point = 0
  /-- **The Shafarevich–Tate group is trivial.** -/
  sha : Nat.card E11Q.sha = 1

/-- Under modularity, **every continuation of `L(E, s)` agrees with `L(f, s)` on its domain.** -/
theorem isContinuation_eqOn (h : BSDInputs11) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E11Q.LFunction) F U) : Set.EqOn F Lf U := by
  refine eqOn_of_differentiable_of_eq_on_lt_re hF differentiable_Lf (c := 2) fun {s} hs => ?_
  rw [LSeries_newform11 hs]
  congr 1
  funext n
  simp [h.modularity n]

/-- Under modularity, **every continuation of `L(E, s)` has the value `L(f, 1)` at `s = 1`.** -/
theorem isContinuation_apply_one (h : BSDInputs11) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E11Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) : F 1 = Lf 1 :=
  isContinuation_eqOn h hF h₁

set_option linter.concreteInstances false in
/-- Under the inputs, **the Birch–Swinnerton-Dyer quotient is `Ω·1·1·5/5² = L(f, 1)`.** The finiteness instance is
the one TauCeti's statement supplies. -/
theorem bsdQuotient_eq (h : BSDInputs11) [Finite E11Q.sha] : (E11Q.bsdQuotient : ℂ) = Lf 1 := by
  have hreg : E11Q.toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero (W := E11Q.toAffine) ?_
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E11Q.toAffine.Point)
    rw [h.rank] at hle
    exact Nat.le_zero.1 hle
  rw [bsdQuotient_def, hreg, h.sha, tamagawaProduct_curve11a2_eq_five, card_torsion_curve11a2]
  push_cast
  rw [h.maninConstant]
  ring

/-- **The Birch and Swinnerton-Dyer conjecture for 11a1, from the four inputs**, in TauCeti's form: for every
continuation of `L(E, s)` to a connected open set containing `1`, the order of vanishing at `1` is the rank, and
the leading coefficient is the Birch–Swinnerton-Dyer quotient. -/
theorem birchSwinnertonDyer_11a1 (h : BSDInputs11) : E11Q.BirchSwinnertonDyer where
  analyticOrderAt_eq_finrank := by
    intro F U hF h₁
    rw [h.rank, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero,
      isContinuation_apply_one h hF h₁]
    exact Lf_one_ne_zero
  leadingCoeff_eq_bsdQuotient := by
    intro _ F U hF h₁
    have h0 : analyticOrderAt F 1 = 0 := by
      rw [(hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, isContinuation_apply_one h hF h₁]
      exact Lf_one_ne_zero
    have h0' : analyticOrderNatAt F 1 = 0 := by
      rw [analyticOrderNatAt, h0]
      rfl
    rw [h0', iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      isContinuation_apply_one h hF h₁, bsdQuotient_eq h]

end TauTrack.BirchSwinnertonDyer
