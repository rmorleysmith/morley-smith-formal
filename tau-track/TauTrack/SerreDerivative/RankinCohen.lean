module

public import TauTrack.SerreDerivative.Hessian
import Mathlib.Tactic

/-!
# The first Rankin–Cohen bracket

For `f` of weight `k` and `g` of weight `l`,

  `[f, g]₁ = k · f · Dg − l · g · Df`.

Neither `Df` nor `Dg` is modular, but the combination is.

* `D_slash_of_invariant`: if `f ∣[k] γ = f` then
  `(Df) ∣[k+2] γ = Df + k · κ_γ · f`, with `κ_γ(z) = (2πi)⁻¹ c/(cz + d)`; this is how `D` fails to
  preserve modularity (Mathlib's `normalizedDerivOfComplex_SL_slash`, rearranged).
* `rankinCohenFun_slash`: **`[f, g]₁ ∣[k+l+2] γ = [f, g]₁`**: the two error terms
  `k l κ f g` cancel.
* `rankinCohenOne f g`: **`[f, g]₁` as a cusp form of weight `k + l + 2`** for `SL(2, ℤ)`.
* `rankinCohenFun_antisymm`: `[g, f]₁ = −[f, g]₁`.
* `rankinCohenOne_E₄_E₆`: **`[E₄, E₆]₁ = −3456 Δ`**.

The bracket is classical (Rankin 1956, Cohen 1975; Zagier 1994 for the algebraic structure);
references cited from memory, not checked against the sources.

Batch S23(b) (`docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped Real Manifold MatrixGroups

namespace TauTrack

/-- `[f, g]₁ = k f Dg − l g Df` as a function. -/
noncomputable def rankinCohenFun (k l : ℤ) (f g : ℍ → ℂ) : ℍ → ℂ :=
  (k : ℂ) • (f * D g) - (l : ℂ) • (g * D f)

theorem rankinCohenFun_apply (k l : ℤ) (f g : ℍ → ℂ) (z : ℍ) :
    rankinCohenFun k l f g z = k * (f z * D g z) - l * (g z * D f z) := rfl

/-- `[g, f]₁ = −[f, g]₁`. -/
theorem rankinCohenFun_antisymm (k l : ℤ) (f g : ℍ → ℂ) :
    rankinCohenFun l k g f = -rankinCohenFun k l f g := by
  funext z
  simp only [rankinCohenFun_apply, Pi.neg_apply]
  ring

theorem smul_slash_SL (K : ℤ) (c : ℂ) (P : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (c • P) ∣[K] γ = c • P ∣[K] γ := by
  funext z
  simp only [SL_slash_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- How `D` fails to commute with the slash action on an invariant function:
`(Df) ∣[k+2] γ = Df + k κ_γ f`, `κ_γ(z) = (2πi)⁻¹ c/(cz + d)`. -/
theorem D_slash_of_invariant {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) {γ : SL(2, ℤ)}
    (h : f ∣[k] γ = f) :
    D f ∣[k + 2] γ = D f + fun z : ℍ =>
      (k : ℂ) * (2 * π * Complex.I)⁻¹ * (γ 1 0 / denom γ z) * f z := by
  have h1 := normalizedDerivOfComplex_SL_slash (k := k) hf (γ := γ)
  rw [h] at h1
  funext z
  have h2 := congrFun h1 z
  simp only [Pi.sub_apply, Pi.add_apply] at h2 ⊢
  rw [h2]
  ring

/-- **The first Rankin–Cohen bracket is invariant of weight `k + l + 2`.** -/
theorem rankinCohenFun_slash {k l : ℤ} {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    {γ : SL(2, ℤ)} (hfγ : f ∣[k] γ = f) (hgγ : g ∣[l] γ = g) :
    rankinCohenFun k l f g ∣[k + l + 2] γ = rankinCohenFun k l f g := by
  have e1 : (f * D g) ∣[k + l + 2] γ = f ∣[k] γ * (D g ∣[l + 2] γ) := by
    rw [show k + l + 2 = k + (l + 2) by ring]
    exact mul_slash_SL2 k (l + 2) γ f (D g)
  have e2 : (g * D f) ∣[k + l + 2] γ = g ∣[l] γ * (D f ∣[k + 2] γ) := by
    rw [show k + l + 2 = l + (k + 2) by ring]
    exact mul_slash_SL2 l (k + 2) γ g (D f)
  unfold rankinCohenFun
  rw [SlashAction.sub_slash, smul_slash_SL, smul_slash_SL, e1, e2, hfγ, hgγ,
    D_slash_of_invariant hf hfγ, D_slash_of_invariant hg hgγ]
  funext z
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem mdifferentiable_rankinCohenFun {k l : ℤ} {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    MDiff (rankinCohenFun k l f g) :=
  ((hf.mul (normalizedDerivOfComplex_mdifferentiable hg)).const_smul _).sub
    ((hg.mul (normalizedDerivOfComplex_mdifferentiable hf)).const_smul _)

theorem isZeroAtImInfty_rankinCohenFun {k l : ℤ} {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hfb : IsBoundedAtImInfty f) (hgb : IsBoundedAtImInfty g) :
    IsZeroAtImInfty (rankinCohenFun k l f g) := by
  have h1 : IsZeroAtImInfty (f * D g) :=
    hfb.mul_zeroAtFilter (isZeroAtImInfty_normalizedDerivOfComplex hg hgb)
  have h2 : IsZeroAtImInfty (g * D f) :=
    hgb.mul_zeroAtFilter (isZeroAtImInfty_normalizedDerivOfComplex hf hfb)
  have h3 := (h1.smul (k : ℂ)).add (h2.smul (l : ℂ)).neg
  rw [← sub_eq_add_neg] at h3
  exact h3

theorem rankinCohenFun_slash_modularForm {k l : ℤ} (f : ModularForm 𝒮ℒ k)
    (g : ModularForm 𝒮ℒ l) (γ : SL(2, ℤ)) :
    rankinCohenFun k l (⇑f) (⇑g) ∣[k + l + 2] γ = rankinCohenFun k l (⇑f) (⇑g) :=
  rankinCohenFun_slash (f := ⇑f) (g := ⇑g) f.holo' g.holo'
    (SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩)
    (SlashInvariantFormClass.slash_action_eq g _ ⟨γ, rfl⟩)

/-- **`[f, g]₁ = k f Dg − l g Df` as a cusp form of weight `k + l + 2`** for `SL(2, ℤ)`. -/
noncomputable def rankinCohenOne {k l : ℤ} (f : ModularForm 𝒮ℒ k) (g : ModularForm 𝒮ℒ l) :
    CuspForm 𝒮ℒ (k + l + 2) where
  toFun := rankinCohenFun k l (⇑f) (⇑g)
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact rankinCohenFun_slash_modularForm f g γ
  holo' := mdifferentiable_rankinCohenFun (f := ⇑f) (g := ⇑g) f.holo' g.holo'
  zero_at_cusps' := by
    intro c hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    have h := rankinCohenFun_slash_modularForm f g γ
    rw [h]
    exact isZeroAtImInfty_rankinCohenFun (f := ⇑f) (g := ⇑g) f.holo' g.holo'
      (ModularFormClass.bdd_at_infty f) (ModularFormClass.bdd_at_infty g)

theorem rankinCohenOne_apply {k l : ℤ} (f : ModularForm 𝒮ℒ k) (g : ModularForm 𝒮ℒ l) (z : ℍ) :
    rankinCohenOne f g z = k * (f z * D (⇑g) z) - l * (g z * D (⇑f) z) := rfl

/-- **`[E₄, E₆]₁ = −3456 Δ`.** -/
theorem rankinCohenOne_E₄_E₆ (z : ℍ) : rankinCohenOne E₄ E₆ z = -3456 * discriminant z := by
  rw [rankinCohenOne_apply, D_E₄_apply, D_E₆_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
  push_cast
  ring

end TauTrack
