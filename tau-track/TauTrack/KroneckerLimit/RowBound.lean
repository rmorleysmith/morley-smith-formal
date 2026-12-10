module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Kronecker's limit formula, fourth piece: one row of the torus against its integral

For `s > 1/2` one row `{cz + d : d ∈ ℤ}` of the lattice `ℤ + ℤz` contributes `Σ_d |cz + d|^{−2s}` to the
Epstein zeta function. With `u = c·Re z` and `a = c·Im z` this is the sum over `ℤ` of

`rowFun s u a t = ((t + u)² + a²)^{−s}`.

The function is a single bump: it increases up to its peak `a^{−2s}` at `t = −u` and decreases after it.
A sum of a single bump over the integers differs from its integral by at most twice the peak. The integral
itself is a Beta value. So, for every row,

`Σ_d ((d + u)² + a²)^{−s} = a^{1−2s}·B(½, s − ½) + R`,   `|R| ≤ 2·a^{−2s}`.

For the row `c` of the torus `a = c·y`, so the error is `O(c^{−2s})` and summable over the rows, while
the main terms add up to `y^{1−2s}·B(½, s − ½)·ζ(2s − 1)`, the pole. This is step 2 of CS-K.

* `rowFun`: `((t + u)² + a²)^{−s}`.
* `integral_rowFun`: **`∫ ((t + u)² + a²)^{−s} dt = a^{1−2s}·B(½, s − ½)`** (TauCeti's
  `integral_one_add_sq_div_rpow`).
* `summable_rowFun`: the row is summable over `ℤ` for `s > 1/2`.
* `abs_tsum_rowFun_sub_integral_le`: **`|Σ_d rowFun s u a d − ∫ rowFun s u a| ≤ 2·a^{−2s}`**.

S54 strand K, step 2 of CS-K (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open MeasureTheory Set Filter

namespace TauTrack.KroneckerLimit

/-- One row of the lattice as a function of the column: `((t + u)² + a²)^{−s}`. -/
noncomputable def rowFun (s u a t : ℝ) : ℝ := ((t + u) ^ 2 + a ^ 2) ^ (-s)

variable {s u a : ℝ}

theorem rowFun_pos (ha : 0 < a) (t : ℝ) : 0 < rowFun s u a t :=
  Real.rpow_pos_of_pos (by positivity) _

theorem sq_rpow_neg (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ (-s) = a ^ (-(2 * s)) := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  norm_num

/-- The peak of the row is `a^{−2s}`. -/
theorem rowFun_le (ha : 0 < a) (hs : 0 ≤ s) (t : ℝ) : rowFun s u a t ≤ a ^ (-(2 * s)) := by
  rw [rowFun, ← sq_rpow_neg ha.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (t + u)])
    (by linarith)

/-- To the right of its peak the row decreases. -/
theorem rowFun_antitoneOn (ha : 0 < a) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    AntitoneOn (rowFun s u a) (Ici 0) := by
  intro t₁ h₁ t₂ _ h
  simp only [mem_Ici] at h₁
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have : (t₁ + u) ^ 2 ≤ (t₂ + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

theorem rowFun_eq (ha : 0 < a) (t : ℝ) :
    rowFun s u a t = (a ^ 2) ^ (-s) * (1 + (t + u) ^ 2 / a ^ 2) ^ (-s) := by
  rw [rowFun, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem integrable_rowFun (ha : 0 < a) (hs : 1 / 2 < s) : Integrable (rowFun s u a) := by
  have h := ((TauCeti.integrable_one_add_sq_div_rpow (ν := a ^ 2) (by positivity) hs).comp_add_right
    u).const_mul ((a ^ 2) ^ (-s))
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  simp only [rowFun_eq ha]

/-- **The integral of a row is a Beta value**: `∫ ((t + u)² + a²)^{−s} dt = a^{1−2s}·B(½, s − ½)`. -/
theorem integral_rowFun (ha : 0 < a) (hs : 1 / 2 < s) :
    ∫ t, rowFun s u a t = a ^ (1 - 2 * s) * ProbabilityTheory.beta (1 / 2) (s - 1 / 2) := by
  simp_rw [rowFun_eq ha]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2 / a ^ 2) ^ (-s)) u,
    TauCeti.integral_one_add_sq_div_rpow (by positivity) hs, Real.sqrt_sq ha.le,
    sq_rpow_neg ha.le, ← mul_assoc]
  congr 1
  rw [show (1 - 2 * s) = -(2 * s) + 1 by ring, Real.rpow_add ha, Real.rpow_one]

/-- Translation of a half-line integral. -/
theorem setIntegral_Ioi_comp_add_right (f : ℝ → ℝ) (b c : ℝ) :
    ∫ x in Ioi b, f (x + c) = ∫ x in Ioi (b + c), f x := by
  have A : MeasurableEmbedding fun x : ℝ ↦ x + c :=
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have h := MeasurableEmbedding.setIntegral_map (μ := volume) A f (Ioi (b + c))
  rw [Measure.IsAddRightInvariant.map_add_right_eq_self] at h
  rw [h, Set.preimage_add_const_Ioi, add_sub_cancel_right]

/-- The row with its peak in `[−1, 0]`: summable, and within `2·a^{−2s}` of its integral. -/
theorem rowFun_core (ha : 0 < a) (hs : 1 / 2 < s) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Summable (fun d : ℤ ↦ rowFun s v a d) ∧
      |∑' d : ℤ, rowFun s v a d - ∫ t, rowFun s v a t| ≤ 2 * a ^ (-(2 * s)) := by
  have hs0 : 0 ≤ s := by linarith
  set g := rowFun s v a with hg
  set f₂ := rowFun s (1 - v) a with hf₂
  set M := a ^ (-(2 * s))
  have hf₂g : ∀ t : ℝ, f₂ t = g (-(t + 1)) := by
    intro t; simp only [hf₂, hg, rowFun]; congr 2; ring
  -- the two halves, each decreasing from `0`
  have anti₁ : AntitoneOn g (Ici 0) := rowFun_antitoneOn ha hs0 hv0
  have anti₂ : AntitoneOn f₂ (Ici 0) := rowFun_antitoneOn ha hs0 (by linarith)
  have int₁ : IntegrableOn g (Ioi 0) := (integrable_rowFun ha hs).integrableOn
  have int₂ : IntegrableOn f₂ (Ioi 0) := (integrable_rowFun ha hs).integrableOn
  have nn₁ : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t _ ↦ (rowFun_pos ha t).le
  have nn₂ : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f₂ t := fun t _ ↦ (rowFun_pos ha t).le
  have sum₁ := anti₁.summable_of_integrableOn_Ioi_zero int₁ nn₁
  have sum₂ := anti₂.summable_of_integrableOn_Ioi_zero int₂ nn₂
  -- the sum over `ℤ` is the sum of the two halves
  have hsum : HasSum (fun d : ℤ ↦ g d) ((∑' n : ℕ, g n) + ∑' n : ℕ, f₂ n) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa using sum₁.hasSum
    · convert sum₂.hasSum using 1
      funext n
      rw [hf₂g]; push_cast; ring_nf
  -- the integral over `ℝ` is the integral of the two halves plus the middle piece `[−1, 0]`
  have hint : ∫ t, g t = (∫ t in Ioi 0, g t) + (∫ t in Ioi 0, f₂ t) + ∫ t in (-1)..0, g t := by
    have hI := integrable_rowFun (s := s) (u := v) ha hs
    have h1 := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (b := 0) hI.integrableOn hI.integrableOn
    have h2 := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (a := -1) (b := 0)
      hI.integrableOn hI.integrableOn
    have h3 : ∫ t in Ioi 0, f₂ t = ∫ t in Iic (-1), g t := by
      simp_rw [hf₂g]
      rw [setIntegral_Ioi_comp_add_right (fun x ↦ g (-x)) 0 1, zero_add,
        integral_comp_neg_Ioi]
    rw [← h1, h3]
    linarith
  -- the estimates
  have hM : ∀ t, g t ≤ M := fun t ↦ rowFun_le ha hs0 t
  have hM₂ : ∀ t, f₂ t ≤ M := fun t ↦ rowFun_le ha hs0 t
  have lo₁ := anti₁.integral_le_tsum sum₁ nn₁
  have lo₂ := anti₂.integral_le_tsum sum₂ nn₂
  have hi₁ := anti₁.tsum_le_integral int₁ nn₁
  have hi₂ := anti₂.tsum_le_integral int₂ nn₂
  have mid₀ : 0 ≤ ∫ t in (-1 : ℝ)..0, g t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ (rowFun_pos ha t).le
  have mid₁ : ∫ t in (-1 : ℝ)..0, g t ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 0) (C := M)
      (f := g) (fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (rowFun_pos ha t)]; exact hM t)
    rw [Real.norm_eq_abs] at h
    norm_num at h
    exact (le_abs_self _).trans h
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, hint, abs_le]
  have := hM 0
  have := hM₂ 0
  constructor <;> linarith

/-- **The row is summable over `ℤ`.** -/
theorem summable_rowFun (ha : 0 < a) (hs : 1 / 2 < s) (u : ℝ) :
    Summable (fun d : ℤ ↦ rowFun s u a d) := by
  have h := (rowFun_core (s := s) ha hs (Int.fract_nonneg u) (Int.fract_lt_one u).le).1
  have h' := h.comp_injective (add_left_injective ⌊u⌋)
  refine h'.congr fun d ↦ ?_
  simp only [Function.comp_apply, rowFun]
  push_cast
  congr 2
  rw [Int.fract]
  ring

/-- **A row against its integral**: `|Σ_d ((d + u)² + a²)^{−s} − ∫ ((t + u)² + a²)^{−s} dt| ≤ 2·a^{−2s}`. -/
theorem abs_tsum_rowFun_sub_integral_le (ha : 0 < a) (hs : 1 / 2 < s) (u : ℝ) :
    |∑' d : ℤ, rowFun s u a d - ∫ t, rowFun s u a t| ≤ 2 * a ^ (-(2 * s)) := by
  have h := (rowFun_core (s := s) ha hs (Int.fract_nonneg u) (Int.fract_lt_one u).le).2
  have hshift : ∀ t : ℝ, rowFun s u a t = rowFun s (Int.fract u) a (t + ⌊u⌋) := by
    intro t
    simp only [rowFun]
    congr 2
    rw [Int.fract]
    ring
  have hsum : ∑' d : ℤ, rowFun s u a d = ∑' d : ℤ, rowFun s (Int.fract u) a d := by
    rw [← (Equiv.addRight ⌊u⌋).tsum_eq (fun d : ℤ ↦ rowFun s (Int.fract u) a d)]
    apply tsum_congr
    intro d
    rw [hshift]
    simp
  have hint : ∫ t, rowFun s u a t = ∫ t, rowFun s (Int.fract u) a t := by
    simp_rw [hshift]
    exact integral_add_right_eq_self (μ := volume) (fun t ↦ rowFun s (Int.fract u) a t) _
  rw [hsum, hint]
  exact h

end TauTrack.KroneckerLimit
