module

public import TauTrack.CauchyDirichlet.EigenSeries
public import TauCeti.NumberTheory.LSeries.Totient
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.Analysis.Complex.Periodic

/-!
# Entries of the Tamagawa dictionary (`docs/TAMAGAWA-DICTIONARY.md` §8)

* `cuspForm_two_levelOne_eq_zero`: **`S₂(SL₂(ℤ)) = 0`**, from Mathlib's level-one dimension formula
  (`CuspForm.rank_eq_zero_of_weight_lt_twelve`). On the curve side this is Tate's theorem that no
  elliptic curve over `ℚ` has good reduction everywhere.
* `bellSeries_totientAF`: **`(1 − pX)·Σ_k φ(p^k)X^k = 1 − X`**: `φ` has Euler factors of degree one, the local
  form of `Σ φ(n)n^{−s} = ζ(s − 1)/ζ(s)` (TauCeti's `LSeries_totient`).
* `euler_factors_totient_tau`: beside it, the degree-two factor `1 − τ(p)X + p¹¹X²` of Ramanujan's `τ`
  (the corpus's `bellSeries_tauAF`, Mordell 1917).
* The cusp as `𝔾_m`: `qParam_add` (**`q` is a homomorphism `(ℂ, +) → ℂ^×`**), `qParam_eq_qParam_iff`
  (**kernel `hℤ`**), `exists_qParam_eq` (**onto `ℂ^×`**), `qParam_image_halfPlane` (**`{Im z > A}` maps
  onto the punctured disc `0 < |q| < e^{−2πA/h}`**).
-/

@[expose] public section

open Complex UpperHalfPlane ModularForm PowerSeries
open scoped Real MatrixGroups

namespace TauTrack.Hub.Tamagawa

/-! ### Level one carries no weight-two form -/

/-- **`dim S₂(SL₂(ℤ)) = 0`**, from Mathlib's level-one dimension formula. -/
theorem cuspForm_two_levelOne_eq_zero (f : CuspForm 𝒮ℒ 2) : f = 0 :=
  rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)) f

/-! ### Euler factors of degree one and two -/

/-- Euler's `φ` as an arithmetic function. -/
noncomputable def totientAF : ArithmeticFunction ℂ := ⟨fun n => (n.totient : ℂ), by simp⟩

/-- **`φ` has an Euler factor of degree one**: `(1 − pX)·Σ_k φ(p^k)X^k = 1 − X`, the local form of
`Σ φ(n)n^{−s} = ζ(s − 1)/ζ(s)` (TauCeti's `LSeries_totient`). -/
theorem bellSeries_totientAF {p : ℕ} (hp : p.Prime) :
    (1 - C (p : ℂ) * X) * TauTrack.bellSeries p totientAF = 1 - X := by
  ext k
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, map_sub, coeff_one, coeff_X]
  rcases k with _ | k
  · rw [coeff_zero_X_mul, TauTrack.coeff_bellSeries]
    simp [totientAF]
  · rw [coeff_succ_X_mul, TauTrack.coeff_bellSeries, TauTrack.coeff_bellSeries]
    rcases k with _ | k
    · simp [totientAF, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    · simp only [totientAF, ArithmeticFunction.coe_mk, Nat.totient_prime_pow_succ hp,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
      simp
      ring

/-- **Degree one beside degree two**: `φ` has local factor `(1 − X)/(1 − pX)`, while Ramanujan's `τ` has
`1/(1 − τ(p)X + p¹¹X²)` (`bellSeries_tauAF`, Mordell). -/
theorem euler_factors_totient_tau {p : ℕ} (hp : p.Prime) :
    (1 - C (p : ℂ) * X) * TauTrack.bellSeries p totientAF = 1 - X ∧
      TauTrack.bellSeries p TauTrack.CauchyDirichlet.tauAF *
        TauTrack.heckePoly (TauTrack.CauchyDirichlet.tauAF p) ((p : ℂ) ^ 11) = 1 :=
  ⟨bellSeries_totientAF hp, TauTrack.CauchyDirichlet.bellSeries_tauAF hp⟩

/-! ### The cusp is `𝔾_m`: the `q`-coordinate -/

open Function.Periodic

/-- **`q` is a homomorphism `(ℂ, +) → ℂ^×`**: `q(z + w) = q(z)q(w)`. -/
theorem qParam_add (h : ℝ) (z w : ℂ) : qParam h (z + w) = qParam h z * qParam h w := by
  simp only [qParam, ← Complex.exp_add]
  congr 1
  ring

/-- **Its kernel is `hℤ`**: `q(z) = q(w)` exactly when `z − w ∈ hℤ`. -/
theorem qParam_eq_qParam_iff {h : ℝ} (hh : h ≠ 0) {z w : ℂ} :
    qParam h z = qParam h w ↔ ∃ n : ℤ, z = w + n * h := by
  rw [qParam, qParam, Complex.exp_eq_exp_iff_exists_int]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn
    linear_combination hn
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp

/-- **It is onto `ℂ^×`.** -/
theorem exists_qParam_eq {h : ℝ} (hh : h ≠ 0) {q : ℂ} (hq : q ≠ 0) : ∃ z, qParam h z = q :=
  ⟨invQParam h q, qParam_right_inv hh hq⟩

/-- **A cusp neighbourhood is a punctured disc**: `q` maps `{Im z > A}` onto
`{0 < |q| < e^{−2πA/h}}`. -/
theorem qParam_image_halfPlane {h : ℝ} (hh : 0 < h) (A : ℝ) :
    qParam h '' {z | A < z.im} = {q | q ≠ 0 ∧ ‖q‖ < Real.exp (-2 * π * A / h)} := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨qParam_ne_zero z, (norm_qParam_lt_iff hh A z).2 hz⟩
  · rintro ⟨hq, hlt⟩
    refine ⟨invQParam h q, ?_, qParam_right_inv hh.ne' hq⟩
    show A < (invQParam h q).im
    rw [← norm_qParam_lt_iff hh, qParam_right_inv hh.ne' hq]
    exact hlt

end TauTrack.Hub.Tamagawa
