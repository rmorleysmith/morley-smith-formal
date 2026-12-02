module

public import TauTrack.Haberland.Formula
import Mathlib.Tactic

/-!
# Positivity of the period pairing (the second Hodge–Riemann relation)

For a level-one cusp form `f` of weight `k = w + 2`, `w` even, with period polynomial `r_f`
(TauCeti's `periodPolynomial`), Haberland's formula with `g = f` gives

**`i^{w+1} {r_f, r̄_f} = 6 · 2^{w+1} ⟨f, f⟩`**   (`I_pow_mul_bracket_self`),

where `⟨f, f⟩ = ∫_𝒟 |f|² yᵏ dμ` is TauCeti's Petersson product over the fundamental domain and
`r̄_f` has conjugated coefficients. Since the Petersson norm of a nonzero cusp form is positive
(TauCeti's `CuspForm.peterssonInnerFd_definite`),

**`0 < i^{w+1} {r_f, r̄_f}`** for `f ≠ 0`   (`hodgeRiemann_pos`),

in the order on `ℂ` (so the left side is also real). This is the second Hodge–Riemann relation
for the Hodge structure of `Cohomology/HodgeStructure.lean`, in TauCeti's convention
(`TauCeti.Hodge.IsPolarization.positive`: `0 < i^{p−q} Q x x̄` on `H^{p,q}`, here
`p − q = k − 1 = w + 1`), with `Q` the bracket.

Part of S31(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex
open UpperHalfPlane hiding I
open TauCeti TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate ComplexOrder

namespace TauTrack.Haberland

variable {k : ℤ} {w : ℕ}

/-- **The period pairing of `r_f` with its conjugate is the Petersson norm.** -/
theorem I_pow_mul_bracket_self (hk : k = w + 2) (hw : Even w) (f : CuspForm 𝒮ℒ k) :
    I ^ (w + 1) * bracket ℂ w (periodPolynomial hk f) (binaryConj w (periodPolynomial hk f)) =
      6 * 2 ^ (w + 1) * UpperHalfPlane.peterssonInner k ModularGroup.fd f f := by
  subst hk
  have h := haberland hw f f
  set N := UpperHalfPlane.peterssonInner ((w : ℤ) + 2) ModularGroup.fd f f with hN
  have hNc : conj N = N := by
    rw [hN, peterssonInner_self_eq_ofReal, conj_ofReal]
  have h2 : bracket ℂ w (binaryConj w (periodPolynomial rfl f)) (periodPolynomial rfl f) =
      6 * (2 * I) ^ (w + 1) * N := by
    have h3 := congrArg conj h
    rw [conj_conj] at h3
    rw [← h3, map_mul, map_mul, map_pow, hNc]
    simp [map_ofNat]
  rw [bracket_antisymm hw, h2]
  have hodd : Odd (w + 1) := hw.add_one
  have hI : I ^ (w + 1) * (2 * I) ^ (w + 1) = -(2 ^ (w + 1)) := by
    rw [← mul_pow, show I * (2 * I) = -2 by rw [mul_left_comm, I_mul_I]; ring, hodd.neg_pow]
  linear_combination (-6 * N) * hI

/-- The Petersson norm of a nonzero cusp form is a positive real number. -/
theorem peterssonInner_self_pos {f : CuspForm 𝒮ℒ k} (hf : f ≠ 0) :
    0 < UpperHalfPlane.peterssonInner k ModularGroup.fd f f := by
  have hne : CuspForm.peterssonInnerFd f f ≠ 0 :=
    fun h ↦ hf (CuspForm.peterssonInnerFd_definite f h)
  rw [CuspForm.peterssonInnerFd_def] at hne
  rw [peterssonInner_self_eq_ofReal] at hne ⊢
  refine Complex.zero_lt_real.mpr (lt_of_le_of_ne ?_ fun h ↦ hne (by rw [← h, ofReal_zero]))
  exact MeasureTheory.setIntegral_nonneg_of_ae_restrict <| MeasureTheory.ae_of_all _ fun τ ↦
    mul_nonneg (normSq_nonneg _) (zpow_nonneg (UpperHalfPlane.im_pos τ).le _)

/-- **The second Hodge–Riemann relation for period polynomials**: `0 < i^{w+1} {r_f, r̄_f}` for
every nonzero cusp form `f`. -/
theorem hodgeRiemann_pos (hk : k = w + 2) (hw : Even w) {f : CuspForm 𝒮ℒ k} (hf : f ≠ 0) :
    0 < I ^ (w + 1) *
      bracket ℂ w (periodPolynomial hk f) (binaryConj w (periodPolynomial hk f)) := by
  rw [I_pow_mul_bracket_self hk hw]
  exact mul_pos (by norm_num) (peterssonInner_self_pos hf)

end TauTrack.Haberland
