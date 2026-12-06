module

public import TauTrack.HeckeCharacters.GaussPowerL
public import TauTrack.HeckeCharacters.GaussianPsi
import Mathlib.Tactic

/-!
# `L(ψ², s)` is `L(χ₄, s)` with the Euler factor at `1 + i` removed

`ψ(α) = λ(α) α²` is the Hecke character of `ℚ(i)` behind `η(4z)⁶` (S41, `psiGauss`). Its square is
`α⁴` on the Gaussian integers prime to `1 + i` and `0` on the multiples of `1 + i`. Summing over
the lattice:

* `gaussIntEquiv`: Mathlib's `GaussianInt` is the lattice `gaussLat ⊂ ℂ`.
* `range_mulOnePlusI`: the multiples of `1 + i` are the `a + bi` with `a + b` even.
* `psiGauss_sq`: `ψ(α)² = α⁴` if `a + b` is odd, `0` if it is even.
* `gaussLTerm_mulOnePlusI`: `((1 + i)α)⁴ / |(1 + i)α|^{2s} = −4 · 2^{−s} · α⁴ / |α|^{2s}`.
* `psiSqL_eq`: **`∑_α ψ(α)² / |α|^{2s} = (1 + 4 · 2^{−s}) Z₄(s)`** for `Re s > 3`; in terms of
  L-functions, `L(ψ², s) = (1 + 4 · 2^{−s}) L(χ₄, s)`.
* `completedPsiSqL`, `differentiable_completedPsiSqL`, `completedPsiSqL_eq`: the function
  `(1 + 4 · 2^{−s}) Λ₄(s)` is entire and equals `π^{−s} Γ(s) ∑_α ψ(α)² / |α|^{2s}` for `Re s > 3`.
  So `L(ψ², s)` continues to the whole plane. `completedPsiSqL_sub` is its functional equation,
  which carries the two Euler factors because `ψ²` is not primitive.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex GaussianInt Set TauTrack.HeckeCharacters
open scoped Real

local notation "ℤ[i]" => GaussianInt

namespace TauTrack.HeckeCharacters

/-! ## Gaussian integers as the lattice -/

/-- Mathlib's Gaussian integers are the points of the lattice `gaussLat ⊂ ℂ`. -/
noncomputable def gaussIntEquiv : ℤ[i] ≃ gaussLat :=
  Equiv.ofBijective (fun g ↦ ⟨(g : ℂ), mem_gaussLat.mpr ⟨g.re, g.im, toComplex_def g⟩⟩)
    ⟨fun _ _ hgh ↦ toComplex_inj.mp (congrArg Subtype.val hgh), fun ℓ ↦ by
      obtain ⟨a, b, hab⟩ := mem_gaussLat.mp ℓ.2
      exact ⟨⟨a, b⟩, Subtype.ext (by rw [hab]; exact toComplex_def' a b)⟩⟩

/-- The term of `Z_n(s)`. -/
noncomputable def gaussLTerm (n : ℕ) (s : ℂ) (z : ℂ) : ℂ :=
  z ^ n / (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ s

theorem gaussL_eq_tsum_gaussInt (n : ℕ) (s : ℂ) :
    gaussL n s = ∑' g : ℤ[i], gaussLTerm n s (g : ℂ) := by
  rw [gaussL, ← gaussIntEquiv.tsum_eq]
  rfl

theorem summable_gaussLTerm {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : (n : ℝ) / 2 + 1 < s.re) :
    Summable fun g : ℤ[i] ↦ gaussLTerm n s (g : ℂ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := (hasSum_mellin_gaussTheta hn hs).summable
  have hπ : (π : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ ofReal_ne_zero.mpr Real.pi_ne_zero h.1
  have hc : (π : ℂ) ^ (-s) * Gamma s ≠ 0 :=
    mul_ne_zero hπ (Gamma_ne_zero_of_re_pos (by linarith))
  have h2 : Summable fun ℓ : gaussLat ↦ gaussLTerm n s (ℓ : ℂ) := by
    refine (h.mul_left ((π : ℂ) ^ (-s) * Gamma s)⁻¹).congr fun ℓ ↦ ?_
    rw [gaussLTerm, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact gaussIntEquiv.summable_iff.mpr h2

/-! ## Multiples of `1 + i` -/

/-- Multiplication by `1 + i`. -/
def mulOnePlusI (h : ℤ[i]) : ℤ[i] := (⟨1, 1⟩ : ℤ[i]) * h

theorem mulOnePlusI_injective : Function.Injective mulOnePlusI :=
  mul_right_injective₀ (by decide : (⟨1, 1⟩ : ℤ[i]) ≠ 0)

/-- The Gaussian integers `a + bi` with `a + b` even. -/
def evenSet : Set ℤ[i] := {g | ((g.re : ZMod 2) + (g.im : ZMod 2)) = 0}

instance : DecidablePred (· ∈ evenSet) := fun g ↦
  inferInstanceAs (Decidable (((g.re : ZMod 2) + (g.im : ZMod 2)) = 0))

theorem range_mulOnePlusI : Set.range mulOnePlusI = evenSet := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    change (((mulOnePlusI h).re : ℤ) : ZMod 2) + (((mulOnePlusI h).im : ℤ) : ZMod 2) = 0
    simp only [mulOnePlusI, Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    linear_combination (h.re : ZMod 2) * h2
  · intro hg
    have hz : (((g.re + g.im : ℤ)) : ZMod 2) = 0 := by
      push_cast
      exact hg
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    refine ⟨⟨k, k - g.re⟩, Zsqrtd.ext ?_ ?_⟩
    · simp only [mulOnePlusI, Zsqrtd.re_mul]
      ring
    · simp only [mulOnePlusI, Zsqrtd.im_mul]
      push_cast at hk
      linarith

theorem signTable_sq : ∀ a b : ZMod 2,
    signTable a b ^ 2 = if a + b = 0 then 0 else 1 := by decide

/-- **`ψ(α)² = α⁴` if `α` is prime to `1 + i`, and `0` otherwise.** -/
theorem psiGauss_sq (g : ℤ[i]) :
    psiGauss g ^ 2 = if g ∈ evenSet then 0 else (g : ℂ) ^ 4 := by
  have h := signTable_sq g.re g.im
  rw [psiGauss_apply, mul_pow, ← pow_mul]
  have hs : ((gaussSign g : ℤ) : ℂ) ^ 2 = if g ∈ evenSet then 0 else 1 := by
    rw [← Int.cast_pow]
    change (((signTable g.re g.im) ^ 2 : ℤ) : ℂ) = _
    rw [h]
    by_cases hg : g ∈ evenSet
    · have hg' : ((g.re : ZMod 2) + (g.im : ZMod 2)) = 0 := hg
      rw [ite_eq_left hg, ite_eq_left hg', Int.cast_zero]
    · have hg' : ¬ ((g.re : ZMod 2) + (g.im : ZMod 2)) = 0 := hg
      rw [ite_eq_right hg, ite_eq_right hg', Int.cast_one]
  rw [hs]
  split_ifs <;> simp

theorem toComplex_mulOnePlusI (h : ℤ[i]) : ((mulOnePlusI h : ℤ[i]) : ℂ) = (1 + I) * (h : ℂ) := by
  rw [mulOnePlusI, toComplex_mul, toComplex_def']
  push_cast
  ring

/-- `((1 + i)α)⁴ / |(1 + i)α|^{2s} = −4 · 2^{−s} · α⁴ / |α|^{2s}`. -/
theorem gaussLTerm_mulOnePlusI (s : ℂ) (h : ℤ[i]) :
    gaussLTerm 4 s ((mulOnePlusI h : ℤ[i]) : ℂ) =
      -4 * (2 : ℂ) ^ (-s) * gaussLTerm 4 s (h : ℂ) := by
  have h4 : (1 + I) ^ 4 = -4 := by
    have h2 : (1 + I) ^ 2 = 2 * I := by
      linear_combination I_sq
    calc (1 + I) ^ 4 = ((1 + I) ^ 2) ^ 2 := by ring
      _ = (2 * I) ^ 2 := by rw [h2]
      _ = -4 := by linear_combination 4 * I_sq
  have hn : ‖(1 + I) * (h : ℂ)‖ ^ 2 = 2 * ‖(h : ℂ)‖ ^ 2 := by
    have h1 : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, normSq_apply]
      norm_num
    rw [norm_mul, mul_pow, h1]
  rw [toComplex_mulOnePlusI, gaussLTerm, gaussLTerm, hn, mul_pow, h4, ofReal_mul,
    mul_cpow_ofReal_nonneg (by norm_num) (by positivity), ofReal_ofNat, cpow_neg, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

/-! ## The lattice sum of `ψ²` -/

/-- `∑_α ψ(α)² / |α|^{2s}`, which is `4 L(ψ², s)`. -/
noncomputable def psiSqL (s : ℂ) : ℂ :=
  ∑' g : ℤ[i], psiGauss g ^ 2 / (((‖(g : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ s

/-- **`L(ψ², s) = (1 + 4 · 2^{−s}) L(χ₄, s)`**, as lattice sums, for `Re s > 3`. -/
theorem psiSqL_eq {s : ℂ} (hs : 3 < s.re) :
    psiSqL s = (1 + 4 * (2 : ℂ) ^ (-s)) * gaussL 4 s := by
  have hs' : ((4 : ℕ) : ℝ) / 2 + 1 < s.re := by
    norm_num
    exact hs
  set f : ℤ[i] → ℂ := fun g ↦ gaussLTerm 4 s (g : ℂ) with hf
  have hsum : Summable f := summable_gaussLTerm (by norm_num) hs'
  -- the terms of `ψ²` are those of `Z₄` off the multiples of `1 + i`
  have hterm : ∀ g : ℤ[i], psiGauss g ^ 2 / (((‖(g : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ s =
      evenSetᶜ.indicator f g := by
    intro g
    rw [psiGauss_sq]
    by_cases hg : g ∈ evenSet
    · rw [ite_eq_left hg, zero_div, Set.indicator_of_notMem (by simpa using hg)]
    · rw [ite_eq_right hg, Set.indicator_of_mem (by simpa using hg)]
      rfl
  -- the multiples of `1 + i` contribute `−4 · 2^{−s}` times the whole sum
  have heven : ∑' g : ℤ[i], evenSet.indicator f g = -4 * (2 : ℂ) ^ (-s) * ∑' g : ℤ[i], f g := by
    have hsupp : Function.support (evenSet.indicator f) ⊆ Set.range mulOnePlusI := by
      rw [range_mulOnePlusI]
      exact Set.support_indicator_subset
    rw [← mulOnePlusI_injective.tsum_eq hsupp, ← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    have hmem : mulOnePlusI h ∈ evenSet := by
      rw [← range_mulOnePlusI]
      exact ⟨h, rfl⟩
    rw [Set.indicator_of_mem hmem]
    exact gaussLTerm_mulOnePlusI s h
  have hsplit : ∑' g : ℤ[i], f g =
      ∑' g : ℤ[i], evenSet.indicator f g + ∑' g : ℤ[i], evenSetᶜ.indicator f g := by
    rw [← (hsum.indicator evenSet).tsum_add (hsum.indicator evenSetᶜ)]
    refine tsum_congr fun g ↦ ?_
    rw [← Pi.add_apply, Set.indicator_self_add_compl]
  have hL : gaussL 4 s = ∑' g : ℤ[i], f g := gaussL_eq_tsum_gaussInt 4 s
  rw [psiSqL, tsum_congr hterm, hL]
  linear_combination -hsplit - heven

/-- **The completed function `(1 + 4 · 2^{−s}) Λ₄(s)`.** -/
noncomputable def completedPsiSqL (s : ℂ) : ℂ :=
  (1 + 4 * (2 : ℂ) ^ (-s)) * completedGaussL 4 (by norm_num) s

/-- **It is entire.** -/
theorem differentiable_completedPsiSqL : Differentiable ℂ completedPsiSqL := by
  unfold completedPsiSqL
  have h2 : Differentiable ℂ fun s : ℂ ↦ (2 : ℂ) ^ (-s) := fun s ↦
    (differentiableAt_id.neg).const_cpow (Or.inl (by norm_num))
  exact ((differentiable_const _).add ((differentiable_const _).mul h2)).mul
    (differentiable_completedGaussL 4 (by norm_num))

/-- **`π^{−s} Γ(s) ∑ ψ(α)²/|α|^{2s} = (1 + 4 · 2^{−s}) Λ₄(s)` for `Re s > 3`**: the right side
continues `L(ψ², s)` to the plane. -/
theorem completedPsiSqL_eq {s : ℂ} (hs : 3 < s.re) :
    completedPsiSqL s = (π : ℂ) ^ (-s) * Gamma s * psiSqL s := by
  have hs' : ((4 : ℕ) : ℝ) / 2 + 1 < s.re := by
    norm_num
    exact hs
  rw [completedPsiSqL, completedGaussL_eq (by norm_num) hs', psiSqL_eq hs]
  ring

/-- The functional equation of the imprimitive `L(ψ², s)`: both Euler factors appear. -/
theorem completedPsiSqL_sub (s : ℂ) :
    completedPsiSqL (5 - s) * (1 + 4 * (2 : ℂ) ^ (-s)) =
      completedPsiSqL s * (1 + 4 * (2 : ℂ) ^ (-(5 - s))) := by
  rw [completedPsiSqL, completedPsiSqL, completedGaussL_four_sub]
  ring

end TauTrack.HeckeCharacters
