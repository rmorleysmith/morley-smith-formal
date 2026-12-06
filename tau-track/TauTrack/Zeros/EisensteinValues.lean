module

public import TauTrack.Zeros.EisensteinFE
public import TauTrack.Zeros.OddDerivative
import Mathlib.Tactic

/-!
# The continued Eisenstein series at `i` and `ρ`

The continuation `eisensteinCont z s` of `E*(z, s)` (`EisensteinFE.lean`) is holomorphic for
`s ≠ 1`, so an identity proved for real `s > 1` extends to every `s ≠ 1`
(`eisensteinCont_eq_of_ofReal`). Applied to the two product formulas:

* `eisensteinCont_I`: **`E*(i, s) = 4 ζ(s) L(s, χ₄)` for every `s ≠ 1`**.
* `eisensteinCont_ρ`: **`E*(ρ, s) = 6 (√3/2)^s ζ(s) L(s, χ₋₃)` for every `s ≠ 1`**.

The three facts about `E*(z, s)` that hold for every `z` then give values of `L`:

* from `E*(z, 0) = −1` and `ζ(0) = −1/2`: **`L(0, χ₄) = 1/2`** (`LFunction_chiFour_zero`) and
  **`L(0, χ₋₃) = 1/3`** (`LFunction_chiThree_zero`);
* from the residue `π` at `s = 1`: `L(1, χ₄) = π/4` (`LFunction_chiFour_one_of_residue`) and
  `L(1, χ₋₃) = π/(3√3)` (`LFunction_chiThree_one_of_residue`), a second proof of the values
  in `ClassNumberValues.lean`, which there come from the class number formula;
* from `Λ(z, 1 − s) = Λ(z, s)`: the functional equation of `ζ(s) L(s, χ₄)`, the Dedekind zeta
  function of `ℚ(i)` (`completed_zeta_mul_chiFour_one_sub`), and of `ζ(s) L(s, χ₋₃)`
  (`completedEisenstein_ρ`, with `completedEisenstein_one_sub`).

The values at `0` are `2h/w` for the fields `ℚ(i)` (`w = 4`) and `ℚ(√−3)` (`w = 6`), both of
class number `h = 1`.

Batch S27(a) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane Filter Set
open scoped Real Topology

namespace TauTrack

/-- **An identity for real `s > 1` extends to every `s ≠ 1`.** -/
theorem eisensteinCont_eq_of_ofReal (z : ℍ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {1}ᶜ)
    (h : ∀ s : ℝ, 1 < s → eisensteinCont z s = F s) {s : ℂ} (hs : s ≠ 1) :
    eisensteinCont z s = F s := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have hE : DifferentiableOn ℂ (eisensteinCont z) {1}ᶜ := fun w hw =>
    (differentiableAt_eisensteinCont z hw).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), eisensteinCont z w = F w := by
    have htend0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 2) (𝓝 2) := by
      have h := Complex.continuous_ofReal.tendsto 2
      exact_mod_cast h.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 2) (𝓝[≠] 2) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h2t : (2 : ℝ) < t := ht
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have : t = 2 := by exact_mod_cast h
      linarith
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 2, eisensteinCont z t = F t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h2t : (2 : ℝ) < t := ht
      exact h t (by linarith)
    exact htend.frequently hev.frequently
  exact (hE.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq (hF.analyticOnNhd hopen)
    hconn h2 hfreq hs

/-! ## The point `i` -/

/-- **`E*(i, s) = 4 ζ(s) L(s, χ₄)` for every `s ≠ 1`.** -/
theorem eisensteinCont_I {s : ℂ} (hs : s ≠ 1) :
    eisensteinCont I s = 4 * (riemannZeta s * chiFour.LFunction s) := by
  refine eisensteinCont_eq_of_ofReal I (F := fun s => 4 * (riemannZeta s * chiFour.LFunction s))
    (fun w hw => ?_) (fun t ht => ?_) hs
  · exact ((differentiableAt_const 4).mul ((differentiableAt_riemannZeta hw).mul
      (DirichletCharacter.differentiable_LFunction chiFour_ne_one w))).differentiableWithinAt
  · rw [eisensteinCont_ofReal I ht, realEisenstein_I_eq ht]

/-- **`L(0, χ₄) = 1/2`**, from `E*(i, 0) = −1` and `ζ(0) = −1/2`. -/
theorem LFunction_chiFour_zero : chiFour.LFunction 0 = 1 / 2 := by
  have h := eisensteinCont_I (s := 0) (by norm_num)
  rw [eisensteinCont_zero, riemannZeta_zero] at h
  linear_combination (1 / 2 : ℂ) * h

/-- `L(1, χ₄) = π/4` from the residue `π` of `E*(i, s)` at `s = 1`. -/
theorem LFunction_chiFour_one_of_residue : chiFour.LFunction 1 = (π : ℂ) / 4 := by
  have h1 := tendsto_eisensteinCont_residue I
  have hL : Tendsto chiFour.LFunction (𝓝[≠] 1) (𝓝 (chiFour.LFunction 1)) :=
    ((DirichletCharacter.differentiable_LFunction chiFour_ne_one).continuous.tendsto 1).mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℂ => (s - 1) * eisensteinCont I s) (𝓝[≠] 1)
      (𝓝 (4 * (1 * chiFour.LFunction 1))) := by
    refine ((riemannZeta_residue_one.mul hL).const_mul 4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [eisensteinCont_I hs]
    ring
  have h := tendsto_nhds_unique h1 h2
  linear_combination -(1 / 4 : ℂ) * h

/-- **`Λ(i, s) = π^{−s} Γ(s) · 4 ζ(s) L(s, χ₄)`** away from `s = 1` and the poles of `Γ`. -/
theorem completedEisenstein_I {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (hs1 : s ≠ 1) :
    completedEisenstein I s =
      (π : ℂ) ^ (-s) * Complex.Gamma s * (4 * (riemannZeta s * chiFour.LFunction s)) := by
  rw [completedEisenstein_eq_cont I hs, eisensteinCont_I hs1]

/-- **The functional equation of `ζ(s) L(s, χ₄)`**, the Dedekind zeta function of `ℚ(i)`:
`π^{−s} Γ(s) ζ(s) L(s, χ₄)` is invariant under `s ↦ 1 − s` (for `s` not an integer). -/
theorem completed_zeta_mul_chiFour_one_sub {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m)
    (hs' : ∀ m : ℕ, 1 - s ≠ -m) :
    (π : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        (riemannZeta (1 - s) * chiFour.LFunction (1 - s)) =
      (π : ℂ) ^ (-s) * Complex.Gamma s * (riemannZeta s * chiFour.LFunction s) := by
  have hs1 : s ≠ 1 := by
    intro h
    have := hs' 0
    simp [h] at this
  have hs0 : 1 - s ≠ 1 := by
    intro h
    have := hs 0
    have h0 : s = 0 := by linear_combination -h
    simp [h0] at this
  have h := completedEisenstein_one_sub I s
  rw [completedEisenstein_I hs hs1, completedEisenstein_I hs' hs0] at h
  linear_combination (1 / 4 : ℂ) * h

/-! ## The point `ρ` -/

/-- **`E*(ρ, s) = 6 (√3/2)^s ζ(s) L(s, χ₋₃)` for every `s ≠ 1`.** -/
theorem eisensteinCont_ρ {s : ℂ} (hs : s ≠ 1) :
    eisensteinCont ρ s =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ s * (6 * (riemannZeta s * chiThree.LFunction s)) := by
  have h0 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    exact_mod_cast this.ne'
  refine eisensteinCont_eq_of_ofReal ρ
    (F := fun s => ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ s * (6 * (riemannZeta s * chiThree.LFunction s)))
    (fun w hw => ?_) (fun t ht => ?_) hs
  · exact ((differentiableAt_id.const_cpow (Or.inl h0)).mul ((differentiableAt_const 6).mul
      ((differentiableAt_riemannZeta hw).mul
        (DirichletCharacter.differentiable_LFunction chiThree_ne_one w)))).differentiableWithinAt
  · rw [eisensteinCont_ofReal ρ ht, realEisenstein_ρ_eq ht,
      Complex.ofReal_cpow (by positivity)]

/-- **`L(0, χ₋₃) = 1/3`**, from `E*(ρ, 0) = −1` and `ζ(0) = −1/2`. -/
theorem LFunction_chiThree_zero : chiThree.LFunction 0 = 1 / 3 := by
  have h := eisensteinCont_ρ (s := 0) (by norm_num)
  rw [eisensteinCont_zero, riemannZeta_zero, Complex.cpow_zero] at h
  linear_combination (1 / 3 : ℂ) * h

/-- `L(1, χ₋₃) = π/(3√3)` from the residue `π` of `E*(ρ, s)` at `s = 1`. -/
theorem LFunction_chiThree_one_of_residue :
    chiThree.LFunction 1 = (π : ℂ) / (3 * (Real.sqrt 3 : ℂ)) := by
  have h0 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 3 := by positivity
    exact_mod_cast this.ne'
  have h1 := tendsto_eisensteinCont_residue ρ
  have hL : Tendsto chiThree.LFunction (𝓝[≠] 1) (𝓝 (chiThree.LFunction 1)) :=
    ((DirichletCharacter.differentiable_LFunction chiThree_ne_one).continuous.tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hc : Tendsto (fun s : ℂ => ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ s) (𝓝[≠] 1)
      (𝓝 (((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ (1 : ℂ))) :=
    ((continuous_id.const_cpow (Or.inl h0)).tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℂ => (s - 1) * eisensteinCont ρ s) (𝓝[≠] 1)
      (𝓝 (((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ (1 : ℂ) * (6 * (1 * chiThree.LFunction 1)))) := by
    refine (hc.mul ((riemannZeta_residue_one.mul hL).const_mul 6)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [eisensteinCont_ρ hs]
    ring
  have h := tendsto_nhds_unique h1 h2
  rw [Complex.cpow_one] at h
  push_cast at h
  rw [eq_div_iff (mul_ne_zero (by norm_num) h3)]
  linear_combination -h

/-- **`Λ(ρ, s) = π^{−s} Γ(s) · 6 (√3/2)^s ζ(s) L(s, χ₋₃)`** away from `s = 1` and the poles of
`Γ`. -/
theorem completedEisenstein_ρ {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (hs1 : s ≠ 1) :
    completedEisenstein ρ s = (π : ℂ) ^ (-s) * Complex.Gamma s *
      (((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ s * (6 * (riemannZeta s * chiThree.LFunction s))) := by
  rw [completedEisenstein_eq_cont ρ hs, eisensteinCont_ρ hs1]

end TauTrack
