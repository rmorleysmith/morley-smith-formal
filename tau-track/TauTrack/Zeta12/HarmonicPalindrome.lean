module

public import Mathlib
public import TauTrack.Zeta12.FermatQuotientInvariants

/-!
# The harmonic volume of `y¹² = x(1 − x)²`: the palindrome and the pairs

S68, construction sheet `docs/CS-GKS-TRIPLE.md`, step C3 (harmonic volume). For a curve
`C^N_{a,b} : y^N = xᵃ(1 − x)ᵇ` with base point over `x = 0`, the Abel–Jacobi image of the
Gross–Kudla–Schoen (or Ceresa) cycle on a triple `{u, v, w}` with `u + v + w = 0` and `u, v`
holomorphic is the class of the iterated integral `∫_κ ω_u ω_v` over a loop `κ` made of two lifts
of `[0, 1]`. Up to `ℚ(ζ_N)` and the period lattice it is the real number

`R_{uv} = ∫∫_{0<s<t<1} f_u(s) f_v(t) ds dt / (∫ f_u · ∫ f_v)`,
`f_u(x) = x^{⟨ua/N⟩ − 1}(1 − x)^{⟨ub/N⟩ − 1}`,

and `R_{uv} ∉ ℚ(ζ_N)` makes the cycle non-torsion modulo algebraic equivalence
(`scripts/numerics/zeta12_harmonic_volume.py`, which gives the derivation and the numerics).

**The palindrome** (`Palindrome`). Reading an iterated integral backwards is the iterated integral
in the opposite order (`iter_reverse`). The shuffle relation (`shuffle`) adds the two orders up to
the product of the single integrals. So when the Möbius map `x ↦ 1 − x` preserves both integrands,
the iterated integral is a palindrome and equals half the product (`iter_palindrome`): `R = 1/2`,
and the harmonic volume is torsion. This is what happens on the hyperelliptic `C^12_{1,1}` (`a = b`).
The statements are for continuous integrands, which is enough to show the mechanism. The actual
`f_u` have integrable singularities at `0` and `1`.

**The pairs** (`Pairs`). On `y¹² = x(1 − x)²`, for each pair of holomorphic characters `u, v` the
third character `−(u + v)` is either outside `H¹`, so the value is forced into `ℚ(ζ₁₂)`
(`forcedPairs_one_two`), or in `H¹` and distinct from `u, v`, so the value is a coordinate of the
cycle in the piece `P` (`pPairs_one_two`). No unit permutes `(1, 2, 9)` except the identity
(`no_moebius_one_two`), so no Möbius map of `0, 1, ∞` lifts and the palindrome is broken. On the
Picard curve `y¹² = x(1 − x)³` there is no `P` pair (`pPairs_one_three`).
-/

@[expose] public section

namespace TauTrack.Zeta12.HarmonicPalindrome

open intervalIntegral

section Palindrome

/-- The iterated integral `∫_{0<s<t<1} f(s) g(t) ds dt` along `[0, 1]`. -/
noncomputable def iter (f g : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, f s) * g t

variable {f g : ℝ → ℝ}

theorem hasDerivAt_primitive (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (f t) t :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _)
    hf.continuousAt

theorem continuous_primitive (hf : Continuous f) :
    Continuous fun t ↦ ∫ s in (0 : ℝ)..t, f s :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_primitive hf t).continuousAt

/-- **Shuffle**: the two orders add up to the product. -/
theorem shuffle (hf : Continuous f) (hg : Continuous g) :
    iter f g + iter g f = (∫ t in (0 : ℝ)..1, f t) * ∫ t in (0 : ℝ)..1, g t := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (∫ s in (0 : ℝ)..t, f s) * ∫ s in (0 : ℝ)..t, g s)
        (f t * (∫ s in (0 : ℝ)..t, g s) + (∫ s in (0 : ℝ)..t, f s) * g t) t :=
    fun t _ ↦ (hasDerivAt_primitive hf t).mul (hasDerivAt_primitive hg t)
  have hF := continuous_primitive hf
  have hG := continuous_primitive hg
  have hint : IntervalIntegrable
      (fun t ↦ f t * (∫ s in (0 : ℝ)..t, g s) + (∫ s in (0 : ℝ)..t, f s) * g t)
      MeasureTheory.volume 0 1 :=
    ((hf.mul hG).add (hF.mul hg)).intervalIntegrable _ _
  have key := integral_eq_sub_of_hasDerivAt hd hint
  simp only [integral_same, mul_zero, sub_zero] at key
  have hA : IntervalIntegrable (fun t ↦ f t * ∫ s in (0 : ℝ)..t, g s) MeasureTheory.volume 0 1 :=
    (hf.mul hG).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t ↦ (∫ s in (0 : ℝ)..t, f s) * g t) MeasureTheory.volume 0 1 :=
    (hF.mul hg).intervalIntegrable _ _
  rw [integral_add hA hB] at key
  have e : (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, g s) * f t) =
      ∫ t in (0 : ℝ)..1, f t * ∫ s in (0 : ℝ)..t, g s :=
    integral_congr fun t _ ↦ mul_comm _ _
  rw [iter, iter, e, ← key]
  ring

/-- **Reading backwards**: under `x ↦ 1 − x` the iterated integral is the one in the opposite
order. -/
theorem iter_reverse (hf : Continuous f) (hg : Continuous g) :
    iter (fun x ↦ f (1 - x)) (fun x ↦ g (1 - x)) = iter g f := by
  have hF := continuous_primitive hf
  have inner : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, f (1 - s)) =
      (∫ s in (0 : ℝ)..1, f s) - ∫ s in (0 : ℝ)..(1 - t), f s := by
    intro t
    rw [integral_comp_sub_left (fun s ↦ f s) 1, sub_zero,
      integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have step : iter (fun x ↦ f (1 - x)) (fun x ↦ g (1 - x)) =
      ∫ x in (0 : ℝ)..1, ((∫ s in (0 : ℝ)..1, f s) - ∫ s in (0 : ℝ)..x, f s) * g x := by
    rw [iter]
    simp_rw [inner]
    rw [integral_comp_sub_left
      (fun x ↦ ((∫ s in (0 : ℝ)..1, f s) - ∫ s in (0 : ℝ)..x, f s) * g x) 1]
    simp
  rw [step]
  have hA : IntervalIntegrable (fun x ↦ (∫ s in (0 : ℝ)..1, f s) * g x) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x ↦ (∫ s in (0 : ℝ)..x, f s) * g x) MeasureTheory.volume 0 1 :=
    (hF.mul hg).intervalIntegrable _ _
  simp_rw [sub_mul]
  rw [integral_sub hA hB, integral_const_mul]
  have hs := shuffle hf hg
  rw [iter, iter] at hs
  rw [iter]
  linarith

/-- **The palindrome**: if `x ↦ 1 − x` preserves both integrands, the iterated integral is half the
product, so `R = 1/2`. -/
theorem iter_palindrome (hf : Continuous f) (hg : Continuous g)
    (hf1 : ∀ x, f (1 - x) = f x) (hg1 : ∀ x, g (1 - x) = g x) :
    iter f g = (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) / 2 := by
  have hr := iter_reverse hf hg
  simp only [hf1, hg1] at hr
  have hs := shuffle hf hg
  rw [← hr] at hs
  linarith

end Palindrome

section Pairs

open TauTrack.Zeta12.FermatQuotientInvariants

/-- Pairs of holomorphic characters whose third character `−(u + v)` is not in `H¹`: the iterated
integral is forced into `ℚ(ζ₁₂)`. -/
def forcedPairs (a b : ZMod 12) : Finset (Finset (ZMod 12)) :=
  ((Hol a b).powersetCard 2).filter fun T ↦ -T.sum id ∉ H1 a b

/-- Pairs whose third character is in `H¹` and new: a coordinate of the cycle in an invariant
triple. -/
def pPairs (a b : ZMod 12) : Finset (Finset (ZMod 12)) :=
  ((Hol a b).powersetCard 2).filter fun T ↦ -T.sum id ∈ H1 a b ∧ -T.sum id ∉ T

theorem hol_one_two : Hol 1 2 = {1, 2, 3, 7} := by decide

theorem pPairs_one_two : pPairs 1 2 = {{1, 2}, {2, 3}, {2, 7}, {3, 7}} := by decide

theorem forcedPairs_one_two : forcedPairs 1 2 = {{1, 3}, {1, 7}} := by decide

set_option maxRecDepth 100000 in
/-- Each `P` pair completes to one of the invariant triples of `inv3_one_two`. -/
theorem pPairs_complete : ∀ T ∈ pPairs 1 2, insert (-T.sum id) T ∈ inv3 1 2 := by
  rw [pPairs_one_two, inv3_one_two]; decide

set_option maxRecDepth 100000 in
/-- The pairs `{2, 3}, {2, 7}, {3, 7}` complete to the all-holomorphic triple `{2, 3, 7}` (type
`(3, 0)`); `{1, 2}` completes to `{1, 2, 9}`, with `9 = −3` antiholomorphic (type `(2, 1)`). -/
theorem pPairs_types :
    (∀ T ∈ ({{2, 3}, {2, 7}, {3, 7}} : Finset (Finset (ZMod 12))), -T.sum id ∈ Hol 1 2) ∧
      -((({1, 2} : Finset (ZMod 12))).sum id) ∉ Hol 1 2 := by
  decide

/-- The Picard curve has no `P` pair (its only candidate `{2, 5}` completes to `{2, 5, 5}`). -/
theorem pPairs_one_three : pPairs 1 3 = ∅ := by decide

/-- **No Möbius map lifts** to `y¹² = x(1 − x)²`: the only unit carrying the exponents
`(1, 2, 9)` to a permutation of themselves is `1`, which fixes each of them. -/
theorem no_moebius_one_two :
    ∀ t ∈ ({1, 5, 7, 11} : Finset (ZMod 12)),
      ({t * 1, t * 2, t * 9} : Multiset (ZMod 12)) = {1, 2, 9} → t = 1 := by
  decide

end Pairs

end TauTrack.Zeta12.HarmonicPalindrome
