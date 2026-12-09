module

public import TauTrack.CMCurves.Modularity27
public import TauTrack.CMCurves.Modularity32
public import TauTrack.EisensteinLine.Table
public import TauTrack.EisensteinLine.Supersingular
public import TauCeti.NumberTheory.ModularForms.EllipticPoints
import Mathlib.Tactic.NormNum.Prime

/-!
# The CM points are zeros of `E_{p−1}` at the inert primes, where the trace of Frobenius vanishes

A level-one modular form of weight `k` satisfies `f(−1/z) = zᵏ f(z)` and `f(z + 1) = f(z)`. At the
fixed point `i` of `S` this reads `f(i) = iᵏ f(i)`, at the fixed point `ρ` of `S·T` it reads
`f(ρ) = (ρ + 1)ᵏ f(ρ)`. So `f(i) = 0` unless `4 ∣ k`, and `f(ρ) = 0` unless `6 ∣ k`. These are
TauCeti's `TauCeti.ModularForm.apply_I_eq_zero_of_not_dvd` and `apply_ρ_eq_zero_of_not_dvd`
(`TauCeti/NumberTheory/ModularForms/EllipticPoints.lean`; Serre, *A Course in Arithmetic*, VII.3).
The file reads those lemmas at the weight `k = p − 1` and sets them beside the point counts of
S54.

* `levelOne_apply_ρ_eq_zero`, `levelOne_apply_I_eq_zero`: the two lemmas at level one, with the
  hypotheses `¬ 3 ∣ k` and `¬ 4 ∣ k`.
* `E_pred_ρ_of_mod_three`: **for a prime `p ≥ 5` with `p ≡ 2 (mod 3)`, `E_{p−1}(ρ) = 0`**
  (`p − 1 ≡ 1 (mod 3)`).
* `E_pred_I_of_mod_four`: **for a prime `p ≥ 5` with `p ≡ 3 (mod 4)`, `E_{p−1}(i) = 0`**
  (`p − 1 ≡ 2 (mod 4)`).
* `cm_zero_rho`: for such a `p`, at once: `j(ρ) = 0`, `E_{p−1}(ρ) = 0`, the trace of Frobenius of
  `y² + y = x³` over `𝔽_p` is `0` (S54, `frobeniusTrace_curve27_of_not_dvd`), and the `p`-th
  coefficient of `η(3z)²η(9z)²` is `0`.
* `cm_zero_I`: the same at `i`: `j(i) = 1728`, `E_{p−1}(i) = 0`, the trace of `y² = x³ − x` over
  `𝔽_p` is `0` (TauCeti's `frobeniusTrace_eq_zero_of_b₂_eq_zero_of_b₆_eq_zero`, through S54's
  `frobeniusTrace_curve32_eq_coeff`), and the `p`-th coefficient of `η(4z)²η(8z)²` is `0`.

One congruence on `p` governs both sides: the weight `p − 1` forces the analytic zero at the CM
point, and the same residue of `p` makes the prime inert in `ℚ(ρ)`, resp. `ℚ(i)`, where the trace
vanishes.

**Against S55's tables** (`EisensteinLine/Table.lean`, `EisensteinLine/Supersingular.lean`):

* `table_seventeen`: `E₁₆(ρ) = 0`, `j(ρ) = 0` is the factor `j = 0` of `j_of_E_sixteen_eq_zero`,
  `y² = x³ + 1` has `17` affine points over `𝔽₁₇` (S55), and `y² + y = x³` has trace `0` there.
* `table_nineteen`: `E₁₈(i) = 0`, `j(i) = 1728`, `y² = x³ + x` has `19` affine points over `𝔽₁₉`
  (S55), and `y² = x³ − x` has trace `0` there.
* `table_twentyThree`: both, at `p = 23`.
* `table_thirteen`: `E₁₂(ρ) ≠ 0` and `E₁₂(i) ≠ 0` (`13 ≡ 1` modulo `3` and modulo `4`): by
  `j_of_E_twelve_eq_zero` a zero of `E₁₂` has `691·j = 432000`, and `j(ρ) = 0`, `j(i) = 1728`
  do not satisfy it.

**What is not here.** Supersingularity and the Hasse invariant are not defined. "Supersingular"
enters only through S55's tables (curves with `p + 1` points) and through `a_p = 0`. The classical
link is Deuring's theorem: a curve with complex multiplication by an order of `K` has supersingular
reduction at `p` exactly when `p` does not split in `K`; and Deligne's theorem that `E_{p−1}`
reduces modulo `p` to the Hasse invariant (Serre, *Congruences et formes modulaires*, Sém. Bourbaki
416, 1972). Both are by hand here.

S56, bridge 5 of the entry of 28 Nov 2026 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries PowerSeries ModularGroup
open scoped MatrixGroups

namespace TauTrack.EisensteinLine

open TauTrack.CMCurves TauTrack.EisensteinLine TauCeti.ModularForm

/-! ### The elliptic points at level one -/

/-- A level-one form of weight `k` vanishes at `ρ` unless `3 ∣ k` (TauCeti's
`apply_ρ_eq_zero_of_not_dvd`, which has `6 ∣ k`). -/
theorem levelOne_apply_ρ_eq_zero {k : ℤ} (f : ModularForm 𝒮ℒ k) (hk : ¬ (3 : ℤ) ∣ k) : f ρ = 0 :=
  apply_ρ_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨S * T, rfl⟩ f fun h ↦ hk (dvd_trans (by norm_num) h)

/-- A level-one form of weight `k` vanishes at `i` unless `4 ∣ k` (TauCeti's
`apply_I_eq_zero_of_not_dvd`). -/
theorem levelOne_apply_I_eq_zero {k : ℤ} (f : ModularForm 𝒮ℒ k) (hk : ¬ (4 : ℤ) ∣ k) : f I = 0 :=
  apply_I_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨S, rfl⟩ f hk

/-! ### `E_{p−1}` at the CM points -/

/-- **`E_{p−1}(ρ) = 0` for a prime `p ≥ 5` with `p ≡ 2 (mod 3)`.** -/
theorem E_pred_ρ_of_mod_three {p : ℕ} (h5 : 5 ≤ p) (h3 : p % 3 = 2) :
    (E (k := p - 1) (by omega) : ModularForm 𝒮ℒ ((p - 1 : ℕ) : ℤ)) ρ = 0 :=
  levelOne_apply_ρ_eq_zero _ (by omega)

/-- **`E_{p−1}(i) = 0` for a prime `p ≥ 5` with `p ≡ 3 (mod 4)`.** -/
theorem E_pred_I_of_mod_four {p : ℕ} (h5 : 5 ≤ p) (h4 : p % 4 = 3) :
    (E (k := p - 1) (by omega) : ModularForm 𝒮ℒ ((p - 1 : ℕ) : ℤ)) I = 0 :=
  levelOne_apply_I_eq_zero _ (by omega)

/-- `j(ρ) = 0`. -/
theorem j_ρ : j ρ = 0 := (j_eq_zero_iff ρ).mpr E₄_ρ

/-- `j(i) = 1728`. -/
theorem j_I : j I = 1728 := (j_eq_1728_iff I).mpr E₆_I

/-! ### The analytic zero and the vanishing trace -/

/-- The trace of `y² + y = x³` at a prime `p ≡ 2 (mod 3)` is `0` (S54). -/
theorem frobeniusTrace_curve27_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) :
    (curve27 (ZMod p)).frobeniusTrace = 0 := by
  rw [frobeniusTrace_curve27_eq_coeff, coeff_eta27Series_of_mod_three (by omega)]

/-- The trace of `y² = x³ − x` at a prime `p ≡ 3 (mod 4)` is `0` (TauCeti, through S54). -/
theorem frobeniusTrace_curve32_inert (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 3) :
    (curve32 (ZMod p)).frobeniusTrace = 0 := by
  rw [frobeniusTrace_curve32_eq_coeff, coeff_eta32Series_of_mod_four (by omega)]

/-- **At `ρ`.** For a prime `p ≥ 5` with `p ≡ 2 (mod 3)`: `j(ρ) = 0`, `E_{p−1}` vanishes at `ρ`,
the curve `y² + y = x³` has trace `0` over `𝔽_p`, and the `p`-th coefficient of `η(3z)²η(9z)²`
is `0`. -/
theorem cm_zero_rho (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h3 : p % 3 = 2) :
    j ρ = 0 ∧ (E (k := p - 1) (by omega) : ModularForm 𝒮ℒ ((p - 1 : ℕ) : ℤ)) ρ = 0 ∧
      (curve27 (ZMod p)).frobeniusTrace = 0 ∧ coeff p eta27Series = 0 :=
  ⟨j_ρ, E_pred_ρ_of_mod_three h5 h3, frobeniusTrace_curve27_inert p h3,
    coeff_eta27Series_of_mod_three (by omega)⟩

/-- **At `i`.** For a prime `p ≥ 5` with `p ≡ 3 (mod 4)`: `j(i) = 1728`, `E_{p−1}` vanishes at
`i`, the curve `y² = x³ − x` has trace `0` over `𝔽_p`, and the `p`-th coefficient of
`η(4z)²η(8z)²` is `0`. -/
theorem cm_zero_I (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h4 : p % 4 = 3) :
    j I = 1728 ∧ (E (k := p - 1) (by omega) : ModularForm 𝒮ℒ ((p - 1 : ℕ) : ℤ)) I = 0 ∧
      (curve32 (ZMod p)).frobeniusTrace = 0 ∧ coeff p eta32Series = 0 :=
  ⟨j_I, E_pred_I_of_mod_four h5 h4, frobeniusTrace_curve32_inert p h4,
    coeff_eta32Series_of_mod_four (by omega)⟩

/-! ### Against S55's tables -/

local instance fact17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance fact19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `p = 17 ≡ 2 (mod 3)`: `ρ` is the zero of `E₁₆` with `j = 0` (the first factor of
`j_of_E_sixteen_eq_zero`); `y² = x³ + 1` has `17` affine points over `𝔽₁₇`
(`jZero_pointCount_seventeen`), and `y² + y = x³` has trace `0` there. -/
theorem table_seventeen :
    (E (by norm_num : 3 ≤ 16) : ModularForm 𝒮ℒ 16) ρ = 0 ∧ j ρ = 0 ∧
      affineCount 17 0 1 = 17 ∧ (curve27 (ZMod 17)).frobeniusTrace = 0 :=
  ⟨levelOne_apply_ρ_eq_zero _ (by norm_num), j_ρ, jZero_pointCount_seventeen.2.1,
    frobeniusTrace_curve27_inert 17 (by norm_num)⟩

/-- `p = 19 ≡ 3 (mod 4)`: `i` is the zero of `E₁₈` with `j = 1728` (the first factor of
`j_of_E_eighteen_eq_zero`); `y² = x³ + x` has `19` affine points over `𝔽₁₉`
(`jZero_pointCount_nineteen`), and `y² = x³ − x` has trace `0` there. -/
theorem table_nineteen :
    (E (by norm_num : 3 ≤ 18) : ModularForm 𝒮ℒ 18) I = 0 ∧ j I = 1728 ∧
      affineCount 19 1 0 = 19 ∧ (curve32 (ZMod 19)).frobeniusTrace = 0 :=
  ⟨levelOne_apply_I_eq_zero _ (by norm_num), j_I, jZero_pointCount_nineteen.2.1,
    frobeniusTrace_curve32_inert 19 (by norm_num)⟩

/-- `p = 23`, which is `2 (mod 3)` and `3 (mod 4)`: both `ρ` and `i` are zeros of `E₂₂` (the
factors `j = 0` and `j = 1728` of `j_of_E_twentyTwo_eq_zero`); `y² = x³ + 1` and `y² = x³ + x`
have `23` affine points over `𝔽₂₃` (`jZero_pointCount_twentyThree`), and both CM curves have trace
`0` there. -/
theorem table_twentyThree :
    (E (by norm_num : 3 ≤ 22) : ModularForm 𝒮ℒ 22) ρ = 0 ∧
      (E (by norm_num : 3 ≤ 22) : ModularForm 𝒮ℒ 22) I = 0 ∧
      affineCount 23 0 1 = 23 ∧ affineCount 23 1 0 = 23 ∧
      (curve27 (ZMod 23)).frobeniusTrace = 0 ∧ (curve32 (ZMod 23)).frobeniusTrace = 0 :=
  ⟨levelOne_apply_ρ_eq_zero _ (by norm_num), levelOne_apply_I_eq_zero _ (by norm_num),
    jZero_pointCount_twentyThree.1, jZero_pointCount_twentyThree.2.2.1,
    frobeniusTrace_curve27_inert 23 (by norm_num), frobeniusTrace_curve32_inert 23 (by norm_num)⟩

/-- `p = 13`, which is `1` modulo `3` and modulo `4`: neither CM point is a zero of `E₁₂`. A zero
of `E₁₂` has `691·j = 432000` (`j_of_E_twelve_eq_zero`); `j(ρ) = 0` and `j(i) = 1728` do not. -/
theorem table_thirteen :
    (E (by norm_num : 3 ≤ 12) : ModularForm 𝒮ℒ 12) ρ ≠ 0 ∧
      (E (by norm_num : 3 ≤ 12) : ModularForm 𝒮ℒ 12) I ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := j_of_E_twelve_eq_zero h
    rw [j_ρ] at this
    norm_num at this
  · have := j_of_E_twelve_eq_zero h
    rw [j_I] at this
    norm_num at this

end TauTrack.EisensteinLine
