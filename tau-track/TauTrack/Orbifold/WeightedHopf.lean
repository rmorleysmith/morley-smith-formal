module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# `(E₄, E₆)`: the upper half-plane in `ℂ² ∖ {a³ = b²}`, and `j` as a weighted Hopf coordinate

The pair `z ↦ (E₄(z), E₆(z))` maps the upper half-plane to `ℂ²`. The scalars `c ∈ ℂ^×` act on
`ℂ²` with weights `(4, 6)`: `c · (a, b) = (c⁴a, c⁶b)`. Restricted to the circle `|c| = 1` and to
the sphere `S³ ⊂ ℂ²`, this is a weighted Hopf (Seifert) fibration; its base is the weighted
projective line `ℙ(4, 6)`, and `1728 a³/(a³ − b²)` is a coordinate on it away from the curve
`a³ = b²`. That curve meets `S³` in the trefoil knot.

* `E₄_cube_ne_E₆_sq`: **`E₄(z)³ ≠ E₆(z)²`**: the image misses the curve `a³ = b²`, because
  `E₄³ − E₆² = 1728Δ` and `Δ` has no zero (Mathlib). In particular `(E₄, E₆)` never vanishes
  (`E₄_E₆_ne_zero`).
* `E₄_smul`, `E₆_smul`: **`(E₄, E₆)(γz) = (cz + d) · (E₄, E₆)(z)`** for the weighted action: an
  element of `SL(2, ℤ)` moves the point along its fibre.
* `j_eq_j_iff_cross`: `j(z) = j(w) ⟺ E₄(z)³E₆(w)² = E₄(w)³E₆(z)²`.
* `j_eq_j_iff`: **`j(z) = j(w)` if and only if `(E₄, E₆)(w) = c · (E₄, E₆)(z)` for some
  `c ≠ 0`**: `j` (TauCeti's `E₄³/Δ`) is exactly the coordinate of the weighted Hopf quotient.

Not proved: that `j(z) = j(w)` forces `w ∈ SL(2, ℤ) · z` (the injectivity of `j` on the orbifold);
the identification of `SL(2, ℤ)\SL(2, ℝ)` with the complement of the trefoil (roadmap S30(h)).

Batch S30(h), first part (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.Orbifold

/-- **`E₄(z)³ ≠ E₆(z)²`**: the point `(E₄(z), E₆(z))` is off the curve `a³ = b²`. -/
theorem E₄_cube_ne_E₆_sq (z : ℍ) : E₄ z ^ 3 ≠ E₆ z ^ 2 := by
  intro h
  have hΔ := discriminant_ne_zero z
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, sub_self, zero_div] at hΔ
  exact hΔ rfl

/-- `(E₄, E₆)` has no common zero. -/
theorem E₄_E₆_ne_zero (z : ℍ) : (E₄ z, E₆ z) ≠ (0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  apply E₄_cube_ne_E₆_sq z
  rw [h.1, h.2]
  norm_num

/-- `E₄(γz) = (cz + d)⁴ E₄(z)`. -/
theorem E₄_smul (γ : SL(2, ℤ)) (z : ℍ) :
    E₄ (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 4 * E₄ z := by
  have hγ : mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn' E₄ hγ z
  have hA : γ • z = (mapGL ℝ γ) • z := rfl
  rw [hA, h]
  simp [mapGL_coe_matrix]

/-- `E₆(γz) = (cz + d)⁶ E₆(z)`. -/
theorem E₆_smul (γ : SL(2, ℤ)) (z : ℍ) :
    E₆ (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 6 * E₆ z := by
  have hγ : mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn' E₆ hγ z
  have hA : γ • z = (mapGL ℝ γ) • z := rfl
  rw [hA, h]
  simp [mapGL_coe_matrix]

/-- `j(z) = j(w)` iff `E₄(z)³E₆(w)² = E₄(w)³E₆(z)²`. -/
theorem j_eq_j_iff_cross (z w : ℍ) :
    TauCeti.ModularForm.j z = TauCeti.ModularForm.j w ↔
      E₄ z ^ 3 * E₆ w ^ 2 = E₄ w ^ 3 * E₆ z ^ 2 := by
  have hz : E₄ z ^ 3 - E₆ z ^ 2 ≠ 0 := sub_ne_zero.mpr (E₄_cube_ne_E₆_sq z)
  have hw : E₄ w ^ 3 - E₆ w ^ 2 ≠ 0 := sub_ne_zero.mpr (E₄_cube_ne_E₆_sq w)
  rw [TauCeti.ModularForm.j_apply, TauCeti.ModularForm.j_apply,
    discriminant_eq_E₄_cube_sub_E₆_sq, discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div,
    div_div_eq_mul_div, div_eq_div_iff hz hw]
  constructor
  · intro h
    linear_combination (-1 / 1728 : ℂ) * h
  · intro h
    linear_combination (-1728 : ℂ) * h

theorem pow_eq_zero_of {x : ℂ} {n : ℕ} (h : x ^ n = 0) : x = 0 := pow_eq_zero_iff'.mp h |>.1

/-- **`j` is the coordinate of the weighted Hopf quotient**: `j(z) = j(w)` iff
`(E₄(w), E₆(w)) = (c⁴E₄(z), c⁶E₆(z))` for some `c ≠ 0`. -/
theorem j_eq_j_iff (z w : ℍ) :
    TauCeti.ModularForm.j z = TauCeti.ModularForm.j w ↔
      ∃ c : ℂ, c ≠ 0 ∧ E₄ w = c ^ 4 * E₄ z ∧ E₆ w = c ^ 6 * E₆ z := by
  rw [j_eq_j_iff_cross]
  have hz := E₄_cube_ne_E₆_sq z
  have hw := E₄_cube_ne_E₆_sq w
  set a := E₄ z
  set b := E₆ z
  set a' := E₄ w
  set b' := E₆ w
  constructor
  · intro h
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        rintro hb
        apply hz
        rw [ha, hb]
        norm_num
      have ha' : a' = 0 := by
        have h0 : a' ^ 3 * b ^ 2 = 0 := by rw [← h, ha]; ring
        exact pow_eq_zero_of ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hb))
      have hb' : b' ≠ 0 := by
        rintro hb'
        apply hw
        rw [ha', hb']
        norm_num
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b' / b) (by norm_num : 0 < 6)
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow (by norm_num)] at hc
        exact hb' ((div_eq_zero_iff.mp hc.symm).resolve_right hb)
      refine ⟨c, hc0, ?_, ?_⟩
      · rw [ha, ha', mul_zero]
      · rw [hc]
        field_simp
    · by_cases hb : b = 0
      · have hb' : b' = 0 := by
          have h0 : a ^ 3 * b' ^ 2 = 0 := by rw [h, hb]; ring
          exact pow_eq_zero_of ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 ha))
        have ha' : a' ≠ 0 := by
          rintro ha'
          apply hw
          rw [ha', hb']
          norm_num
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a' / a) (by norm_num : 0 < 4)
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_pow (by norm_num)] at hc
          exact ha' ((div_eq_zero_iff.mp hc.symm).resolve_right ha)
        refine ⟨c, hc0, ?_, ?_⟩
        · rw [hc]
          field_simp
        · rw [hb, hb', mul_zero]
      · have ha' : a' ≠ 0 := by
          rintro ha'
          have h0 : a ^ 3 * b' ^ 2 = 0 := by rw [h, ha']; ring
          have hb' : b' = 0 :=
            pow_eq_zero_of ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 ha))
          apply hw
          rw [ha', hb']
          norm_num
        have hb' : b' ≠ 0 := by
          rintro hb'
          have h0 : a' ^ 3 * b ^ 2 = 0 := by rw [← h, hb']; ring
          exact (mul_ne_zero (pow_ne_zero 3 ha') (pow_ne_zero 2 hb)) h0
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b' * a / (a' * b)) (by norm_num : 0 < 2)
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_pow (by norm_num)] at hc
          exact (mul_ne_zero hb' ha) ((div_eq_zero_iff.mp hc.symm).resolve_right
            (mul_ne_zero ha' hb))
        refine ⟨c, hc0, ?_, ?_⟩
        · have e : c ^ 4 = (c ^ 2) ^ 2 := by ring
          rw [e, hc]
          field_simp
          linear_combination -h
        · have e : c ^ 6 = (c ^ 2) ^ 3 := by ring
          rw [e, hc]
          field_simp
          linear_combination -h
  · rintro ⟨c, -, h1, h2⟩
    rw [h1, h2]
    ring

end TauTrack.Orbifold
