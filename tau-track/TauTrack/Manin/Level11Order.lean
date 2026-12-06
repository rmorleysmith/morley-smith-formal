module

public import TauTrack.Manin.Level11
import Mathlib.Tactic

/-!
# The class of the cusp `0` of `X₀(11)` in `ℂ/Λ_f` has order exactly 5

Let `f(z) = η(z)² η(11z)²` (`eta11Form`), `I₀ = ∫₀^{i∞} f(z) dz` and `Λ_f` the period group of
`f` over `Γ₀(11)` (`periodLattice11`). `Level11.lean` proves `5 I₀ ∈ Λ_f`. This file proves that
no smaller multiple is a period:

**Theorem** (`int_mul_mem_periodLattice11_iff`, `addOrderOf_cuspIntegral_zero_infty`). For
`k ∈ ℤ`, `k I₀ ∈ Λ_f ↔ 5 ∣ k`. So `I₀` has order exactly 5 in `ℂ / Λ_f`.

**Corollary** (`five_dvd_one_add_sub`). For every prime `p ≠ 11`, `5 ∣ 1 + p − a(p)`. This is a
second proof of the congruence `a(p) ≡ 1 + p (mod 5)`, from the geometry of `X₀(11)`: Manin's
relation puts `(1 + p − a(p)) I₀` in `Λ_f`, and the theorem forces 5 to divide the multiplier.
Its only arithmetic input is `a(2) = −2` and the Hecke recursion.

## The proof

*The Manin symbols.* For `g ∈ SL(2, ℤ)` let `sym g = ∫_{g0}^{g∞} f(z) dz`. It depends only on
the coset `Γ₀(11) g`, so on the bottom row `(c : d)` of `g` in `ℙ¹(𝔽₁₁)`
(`sym_eq_of_dvd_sub`); `x j` is the symbol of `(0 −1; 1 j)`, row `(1 : j)`. The twelve symbols
satisfy

* the two-term relations `x j + x j' = 0` for `j j' ≡ −1` (`x_two_term`), from reversing the
  path;
* the three-term relations for the triangles `{g0, g∞, g1}` (`x_three_term`), from additivity;
* the Hecke relation `x 6 = ∫₀^{1/2} f = 5 I₀` (Manin's relation at `p = 2`);
* the **reflection** `conj (sym g) = −sym (ε g ε)`, `ε = diag(−1, 1)` (`conj_sym`). It holds
  because `f` has real coefficients: `η(−z̄) = conj η(z)` (`eta_neg_conj`). It is complex
  conjugation acting on the loops (the real structure, `F_∞`).

Solving (`x_values`): `x 1 = x 10 = 0`, `x 5 = x 6 = 5 I₀`, `x 2 = x 9 = −5 I₀`, and with
`w = x 3`: `x 7 = −w`, `x 4 = 5 I₀ + w`, `x 8 = −5 I₀ − w`, `conj w = 5 I₀ + w`. Taking imaginary
parts, with `κ = Im I₀ = L(f, 1)/(2π) > 0`: every `Im (x j)`, `1 ≤ j ≤ 10`, is an integer
multiple of `5κ/2` (`im_x_mem`), while `Im (x 0) = −κ`.

*Manin's trick.* By induction on `|c|` (continued fractions), the path from `i∞` to `g∞` is a
chain of symbols. Tracking imaginary parts modulo `(5κ/2) ℤ`: `Im ∫_{i∞}^{g∞} f ≡ τ(c)`, where
`τ(c) = 0` if `11 ∣ c` (the cusp `g∞` is `Γ₀(11)`-equivalent to `∞`) and `τ(c) = −κ` otherwise
(equivalent to `0`) (`im_cuspIntegral_infty_mem`). For `γ ∈ Γ₀(11)`, `11 ∣ c`, so every period
has `Im ∈ (5κ/2) ℤ` (`im_mem_of_mem_periodLattice11`). If `k I₀ ∈ Λ_f` then `kκ ∈ (5κ/2) ℤ`, so
`5 ∣ 2k`, so `5 ∣ k`.

No numerics enter.

**The period group** (`periodLattice11_eq`). The same induction with no correction term shows
that every integral of `f(z) dz` between two cusps lies in `ℤ I₀ + ℤ w`
(`cuspIntegral_mem_relPeriods`, a general form of the trick is `manin_trick`). Combined with the
imaginary parts:

`Λ_f = ℤ · 5I₀ + ℤ · w`,   `5I₀ = ∫₀^{1/2} f`,   `w = ∫_{−1/3}^0 f`,

both explicit periods. Numerically (`scripts/numerics/level11_symbols.py`)
`5 I₀ = 0.2020009345943163960… i` and `w = 0.2321778756503574855… − 0.1010004672971581980… i`.
That `Λ_f` is a lattice, i.e. `Re w ≠ 0`, is not proved in this file (it is in
`Manin/Level11Lattice.lean`, `re_x_three_ne_zero`): it needs either certified numerics or
the Riemann bilinear relation (`Im (conj(5I₀) w) = −5κ Re w` against the Petersson norm).

Geometrically (with `ℂ/Λ_f ≅ X₀(11)`, not proved): the cusps `0` and `∞` are distinct points of
the torus and differ by a point of order exactly 5, which is the rational 5-torsion point of
the curve 11a1 (Mazur's cuspidal subgroup, from memory).

## References

* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66; English translation Math. USSR-Izv. **6** (1972), 19–64. The
  symbols, the two- and three-term relations, and the continued-fraction argument.
* J. E. Cremona, *Algorithms for modular elliptic curves*, 2nd ed., Cambridge, 1997, §2.1–2.2
  (from memory): the `±` (star) involution on modular symbols.
* B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS **47** (1977) (from
  memory): the cuspidal subgroup of `J₀(N)` for prime `N` has order the numerator of
  `(N − 1)/12`, which is 5 for `N = 11`.

Part of S35 in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate

namespace TauTrack.Manin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## Explicit matrices and their action on cusps -/

section Matrices

/-- The element `(a b; c d)` of `SL(2, ℤ)`. -/
def mk2 (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

variable {a b c d : ℤ} {h : a * d - b * c = 1}

@[simp] theorem mk2_00 : mk2 a b c d h 0 0 = a := rfl
@[simp] theorem mk2_01 : mk2 a b c d h 0 1 = b := rfl
@[simp] theorem mk2_10 : mk2 a b c d h 1 0 = c := rfl
@[simp] theorem mk2_11 : mk2 a b c d h 1 1 = d := rfl

theorem mapGL_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    (mapGL ℚ g : GL (Fin 2) ℚ) i j = (g i j : ℚ) := by
  simp [mapGL_coe_matrix]

theorem mapGL_smul_infty' (g : SL(2, ℤ)) :
    mapGL ℚ g • (∞ : OnePoint ℚ) =
      if g 1 0 = 0 then ∞ else (((g 0 0 : ℚ) / g 1 0 : ℚ) : OnePoint ℚ) := by
  rw [smul_infty_eq_ite, mapGL_apply, mapGL_apply]
  simp

theorem mapGL_smul_zero' (g : SL(2, ℤ)) :
    mapGL ℚ g • 𝟎 = if g 1 1 = 0 then ∞ else (((g 0 1 : ℚ) / g 1 1 : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite, mapGL_apply, mapGL_apply, mapGL_apply, mapGL_apply]
  simp

end Matrices

/-! ## Manin symbols -/

section Symbols

/-- **The Manin symbol** of `g ∈ SL(2, ℤ)`: `∫_{g0}^{g∞} f(z) dz`. -/
noncomputable def sym (g : SL(2, ℤ)) : ℂ :=
  cuspIntegral eta11Form (mapGL ℚ g • 𝟎) (mapGL ℚ g • ∞)

theorem sym_one : sym 1 = cuspIntegral eta11Form 𝟎 ∞ := by
  simp [sym]

/-- The symbol depends only on the coset `Γ₀(11) g`. -/
theorem sym_mul_left {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (g : SL(2, ℤ)) :
    sym (γ * g) = sym g := by
  rw [sym, map_mul, mul_smul, mul_smul, cuspIntegral_mapGL_smul hγ]
  rfl

theorem sym_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) : sym γ = cuspIntegral eta11Form 𝟎 ∞ := by
  rw [← mul_one γ, sym_mul_left hγ, sym_one]

/-- The matrix `(0 −1; 1 j)`, with bottom row `(1 : j)`. -/
def M (j : ℤ) : SL(2, ℤ) := mk2 0 (-1) 1 j (by ring)

/-- The Manin symbol `x j = ∫_{−1/j}^{0} f(z) dz` of the row `(1 : j)`. -/
noncomputable def x (j : ℤ) : ℂ := sym (M j)

/-- **The symbol of a coset**: if `c j ≡ d (mod 11)` for the bottom row `(c, d)` of `g`, then
`g ∈ Γ₀(11) (0 −1; 1 j)` and `sym g = x j`. -/
theorem sym_eq_of_dvd_sub (g : SL(2, ℤ)) (j : ℤ) (h : (11 : ℤ) ∣ g 1 0 * j - g 1 1) :
    sym g = x j := by
  set N : SL(2, ℤ) := mk2 j 1 (-1) 0 (by ring)
  have hNM : N * M j = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [N, M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hmem : g * N ∈ Gamma0 11 := by
    rw [Gamma0_mem]
    have e : ((g * N) 1 0 : ℤ) = g 1 0 * j - g 1 1 := by
      simp [N, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [e]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by exact_mod_cast h)
  rw [x, ← sym_mul_left hmem (M j), mul_assoc, hNM, mul_one]

/-- **Reversal**: if `g'` swaps the cusps of `g`, `sym g' = −sym g`. -/
theorem sym_eq_neg {g g' : SL(2, ℤ)} (h0 : mapGL ℚ g' • 𝟎 = mapGL ℚ g • ∞)
    (h1 : mapGL ℚ g' • ∞ = mapGL ℚ g • 𝟎) : sym g' = -sym g := by
  rw [sym, sym, h0, h1, cuspIntegral_symm]

/-- **Triangles**: the symbols around an ideal triangle add up to `0`. -/
theorem sym_add_add {g₁ g₂ g₃ : SL(2, ℤ)} (h1 : mapGL ℚ g₃ • 𝟎 = mapGL ℚ g₁ • ∞)
    (h2 : mapGL ℚ g₂ • 𝟎 = mapGL ℚ g₃ • ∞) (h3 : mapGL ℚ g₁ • 𝟎 = mapGL ℚ g₂ • ∞) :
    sym g₁ + sym g₂ + sym g₃ = 0 := by
  rw [sym, sym, sym, h1, h2, h3]
  have e1 := cuspIntegral_add_adjacent' eta11Form (mapGL ℚ g₃ • ∞) (mapGL ℚ g₂ • ∞)
    (mapGL ℚ g₁ • ∞)
  have e2 := cuspIntegral_add_adjacent' eta11Form (mapGL ℚ g₃ • ∞) (mapGL ℚ g₁ • ∞)
    (mapGL ℚ g₃ • ∞)
  rw [cuspIntegral_same] at e2
  linear_combination e1 + e2

/-- **The two-term relation** `x j + x j' = 0` for `j j' ≡ −1 (mod 11)`: the symbol of
`(0 −1; 1 j) S = (−1 0; j −1)` is the reversed path. -/
theorem x_two_term (j j' : ℤ) (h : (11 : ℤ) ∣ j * j' + 1) : x j' = -x j := by
  set g' : SL(2, ℤ) := mk2 (-1) 0 j (-1) (by ring)
  rw [← sym_eq_of_dvd_sub g' j' (by simpa [g'] using h), x]
  refine sym_eq_neg ?_ ?_ <;> simp [mapGL_smul_infty', mapGL_smul_zero', g', M]

/-- **The three-term relation** for the triangle `{g0, g∞, g1}` with `g = (0 −1; 1 j)`: the
other two sides are the symbols of `(−1 1; j −1−j)` and `(1 0; −1−j 1)`. -/
theorem sym_three_term (j : ℤ) :
    x j + sym (mk2 (-1) 1 j (-1 - j) (by ring)) + sym (mk2 1 0 (-1 - j) 1 (by ring)) = 0 := by
  refine sym_add_add ?_ ?_ ?_ <;> simp [mapGL_smul_infty', mapGL_smul_zero', M]

theorem x_three_term (j j₂ j₃ : ℤ) (h₂ : (11 : ℤ) ∣ j * j₂ + 1 + j)
    (h₃ : (11 : ℤ) ∣ (-1 - j) * j₃ - 1) : x j + x j₂ + x j₃ = 0 := by
  have h₂' : (11 : ℤ) ∣ (mk2 (-1) 1 j (-1 - j) (by ring)) 1 0 * j₂ -
      (mk2 (-1) 1 j (-1 - j) (by ring)) 1 1 := by
    rw [mk2_10, mk2_11]
    convert h₂ using 1
    ring
  rw [← sym_eq_of_dvd_sub _ j₂ h₂', ← sym_eq_of_dvd_sub (mk2 1 0 (-1 - j) 1 (by ring)) j₃
    (by simpa using h₃)]
  exact sym_three_term j

theorem x_zero : x 0 = -cuspIntegral eta11Form 𝟎 ∞ := by
  rw [x, sym, mapGL_smul_infty', mapGL_smul_zero']
  simp only [M, mk2_10, mk2_11, mk2_00, ite_true, one_ne_zero, ite_false]
  rw [cuspIntegral_symm]
  simp

/-- **The Hecke relation** `x 6 = 5 I₀`: the row `(2 : 1) = (1 : 6)`, and `(1 0; 2 1)` is the
path from `0` to `1/2`. -/
theorem x_six : x 6 = 5 * cuspIntegral eta11Form 𝟎 ∞ := by
  rw [← sym_eq_of_dvd_sub (mk2 1 0 2 1 (by ring)) 6 (by norm_num), five_mul_cuspIntegral,
    ← cuspIntegral_smul_self gamma0Eleven_mem 𝟎, gamma0Eleven_smul_zero, sym,
    mapGL_smul_infty', mapGL_smul_zero']
  norm_num

end Symbols

/-! ## The reflection `z ↦ −z̄` -/

section Reflection

open ModularForm in
/-- `η(−z̄) = conj η(z)`: `η` has real coefficients. -/
theorem eta_neg_conj (z : ℍ) : η (-conj (z : ℂ)) = conj (η z) := by
  have hq : cexp (2 * π * I * -conj (z : ℂ)) = conj (cexp (2 * π * I * z)) := by
    rw [← exp_conj]
    congr 1
    simp [map_mul, conj_ofReal, map_ofNat]
  have h24 : Function.Periodic.qParam 24 (-conj (z : ℂ)) =
      conj (Function.Periodic.qParam 24 (z : ℂ)) := by
    simp only [Function.Periodic.qParam]
    rw [← exp_conj]
    congr 1
    simp [map_mul, map_div₀, conj_ofReal, map_ofNat]
  simp only [ModularForm.eta, eta_q_eq_pow, hq, h24, map_mul]
  rw [(multipliable_one_sub_pow (norm_exp_two_pi_I_lt_one z)).map_tprod (starRingEnd ℂ)
    continuous_conj]
  congr 1
  refine tprod_congr fun n ↦ ?_
  rw [map_sub, map_one, map_pow]

/-- `f(−z̄) = conj f(z)` for `f = η(z)² η(11z)²`. -/
theorem eta11Form_neg_conj {z w : ℍ} (hw : (w : ℂ) = -conj (z : ℂ)) :
    eta11Form w = conj (eta11Form z) := by
  rw [eta11Form_apply, eta11Form_apply, map_mul, map_pow, map_pow, hw, eta_neg_conj]
  congr 2
  have h11 : (11 : ℂ) * -conj (z : ℂ) = -conj ((11 * z : ℂ)) := by
    simp [map_mul, map_ofNat]
  have hz11 : 0 < (11 * (z : ℂ)).im := by simpa using z.im_pos
  rw [h11]
  exact eta_neg_conj ⟨11 * z, hz11⟩

/-- The reflection `(a b; c d) ↦ (a −b; −c d)`: conjugation by `diag(−1, 1)`. -/
def refl (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h⟩

@[simp] theorem refl_00 (g : SL(2, ℤ)) : refl g 0 0 = g 0 0 := rfl
@[simp] theorem refl_01 (g : SL(2, ℤ)) : refl g 0 1 = -g 0 1 := rfl
@[simp] theorem refl_10 (g : SL(2, ℤ)) : refl g 1 0 = -g 1 0 := rfl
@[simp] theorem refl_11 (g : SL(2, ℤ)) : refl g 1 1 = g 1 1 := rfl

/-- On the imaginary axis the reflected integrand is the conjugate one. -/
theorem slash_refl_I_mul (g : SL(2, ℤ)) {t : ℝ} (ht : 0 < t) :
    resToImagAxis (⇑eta11Form ∣[(2 : ℤ)] (mapGL ℚ (refl g) : GL (Fin 2) ℚ)) t =
      conj (resToImagAxis (⇑eta11Form ∣[(2 : ℤ)] (mapGL ℚ g : GL (Fin 2) ℚ)) t) := by
  rw [resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht, ModularForm.rat_slash_mapGL,
    ModularForm.rat_slash_mapGL]
  set τ : ℍ := ⟨I * t, by simpa using ht⟩
  have hτ : (τ : ℂ) = I * t := rfl
  have key : ∀ γ : SL(2, ℤ), (⇑eta11Form ∣[(2 : ℤ)] (mapGL ℝ γ : GL (Fin 2) ℝ)) τ =
      eta11Form (γ • τ) * (((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) := fun γ ↦
    (ModularForm.SL_slash_apply (k := 2) _ γ τ).trans rfl
  rw [key, key, map_mul, map_zpow₀]
  congr 1
  · apply eta11Form_neg_conj
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, map_div₀, ← neg_div]
    simp only [hτ, refl_00, refl_01, refl_10, refl_11, algebraMap_int_eq, eq_intCast,
      ofReal_intCast, Int.cast_neg, map_add, map_mul, map_intCast, conj_I, conj_ofReal]
    congr 1 <;> push_cast <;> ring
  · congr 1
    simp only [hτ, refl_10, refl_11, map_add, map_mul, map_intCast, conj_I, conj_ofReal]
    push_cast
    ring

/-- **The reflection of a symbol**: `conj (sym g) = −sym (ε g ε)`. Complex conjugation, acting
on paths between cusps by `z ↦ −z̄`, preserves `f(z) dz` up to conjugation. -/
theorem conj_sym (g : SL(2, ℤ)) : conj (sym g) = -sym (refl g) := by
  rw [sym, sym, cuspIntegral_smul_zero_smul_infty _ (det_mapGL_pos g),
    cuspIntegral_smul_zero_smul_infty _ (det_mapGL_pos _),
    Matrix.GeneralLinearGroup.geodesicIntegral_def,
    Matrix.GeneralLinearGroup.geodesicIntegral_def, map_mul, conj_I, ← integral_conj,
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ (slash_refl_I_mul g ht).symm]
  ring

end Reflection

/-! ## The values of the symbols -/

section Values

/-- `κ = Im ∫₀^{i∞} f(z) dz = L(f, 1)/(2π)`. -/
noncomputable def κ : ℝ := (cuspIntegral eta11Form 𝟎 ∞).im

theorem κ_pos : 0 < κ := by
  have h := cuspIntegral_zero_infty_eq_L
  rw [L_one_eq_two_pi_integral] at h
  set r : ℝ := 2 * π * ∫ t in Ioi (0 : ℝ), (resToImagAxis eta11Form t).re
  have hr : 0 < r := L_one_pos
  have e : ((r : ℂ) / (-2 * π * I)).im = r / (2 * π) := by
    rw [div_im]
    simp [normSq_apply]
    field_simp
  rw [κ, h, e]
  positivity

/-- `I₀ = ∫₀^{i∞} f(z) dz` is purely imaginary. -/
theorem re_cuspIntegral_zero_infty : (cuspIntegral eta11Form 𝟎 ∞).re = 0 := by
  rw [cuspIntegral_zero_infty_eq_L, L_one_eq_two_pi_integral, div_re]
  simp

/-- The subgroup `(5κ/2) ℤ ⊆ ℝ`. -/
noncomputable def A : AddSubgroup ℝ := AddSubgroup.zmultiples (5 * κ / 2)

theorem int_mul_mem_A (n : ℤ) {y : ℝ} (hy : y = n * (5 * κ / 2)) : y ∈ A :=
  AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by rw [hy, zsmul_eq_mul]⟩

/-- **The twelve Manin symbols**, solved from the two- and three-term relations, the Hecke
relation and the reflection. -/
theorem x_values :
    x 0 = -cuspIntegral eta11Form 𝟎 ∞ ∧ x 1 = 0 ∧ x 10 = 0 ∧
      x 5 = 5 * cuspIntegral eta11Form 𝟎 ∞ ∧ x 6 = 5 * cuspIntegral eta11Form 𝟎 ∞ ∧
      x 2 = -5 * cuspIntegral eta11Form 𝟎 ∞ ∧ x 9 = -5 * cuspIntegral eta11Form 𝟎 ∞ ∧
      x 7 = -x 3 ∧ x 4 = 5 * cuspIntegral eta11Form 𝟎 ∞ + x 3 ∧
      x 8 = -5 * cuspIntegral eta11Form 𝟎 ∞ - x 3 ∧
      conj (x 3) = 5 * cuspIntegral eta11Form 𝟎 ∞ + x 3 := by
  set I₀ := cuspIntegral eta11Form 𝟎 ∞
  have e0 := x_zero
  -- the triangle `{0, i∞, 1}`: `x 0 + I₀ + x 10 = 0`
  have t0 := sym_three_term 0
  rw [sym_of_mem (by rw [Gamma0_mem]; simp),
    sym_eq_of_dvd_sub _ 10 (by norm_num)] at t0
  have e10 : x 10 = 0 := by linear_combination t0 - e0
  have e1 : x 1 = 0 := by linear_combination x_two_term 1 10 (by norm_num) - e10
  have e6 := x_six
  have e9 : x 9 = -5 * I₀ := by linear_combination x_two_term 6 9 (by norm_num) - e6
  have e5 : x 5 = 5 * I₀ := by
    linear_combination x_three_term 1 9 5 (by norm_num) (by norm_num) - e1 - e9
  have e2 : x 2 = -5 * I₀ := by linear_combination x_two_term 2 5 (by norm_num) - e5
  have e7 : x 7 = -x 3 := x_two_term 3 7 (by norm_num)
  have e4 : x 4 = 5 * I₀ + x 3 := by
    linear_combination x_three_term 2 4 7 (by norm_num) (by norm_num) - e2 - e7
  have e8 : x 8 = -5 * I₀ - x 3 := by linear_combination x_two_term 4 8 (by norm_num) - e4
  have hc : conj (x 3) = -x 8 := by
    rw [x, conj_sym, ← sym_eq_of_dvd_sub (refl (M 3)) 8 (by norm_num [M])]
  refine ⟨e0, e1, e10, e5, e6, e2, e9, e7, e4, e8, ?_⟩
  rw [hc, e8]
  ring

/-- `Im (x 3) = −5κ/2`, from `conj w = 5 I₀ + w`. -/
theorem im_x_three : (x 3).im = -(5 * κ / 2) := by
  have h := congrArg Complex.im (x_values.2.2.2.2.2.2.2.2.2.2)
  simp only [conj_im, add_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at h
  rw [κ]
  linarith

/-- **Every symbol `x j`, `1 ≤ j ≤ 10`, has imaginary part in `(5κ/2) ℤ`.** -/
theorem im_x_mem {j : ℕ} (h1 : 1 ≤ j) (h10 : j ≤ 10) : (x j).im ∈ A := by
  obtain ⟨-, e1, e10, e5, e6, e2, e9, e7, e4, e8, -⟩ := x_values
  have h3 := im_x_three
  have hk : (cuspIntegral eta11Form 𝟎 ∞).im = κ := rfl
  generalize cuspIntegral eta11Form 𝟎 ∞ = I₀ at *
  interval_cases j <;> push_cast
  · exact int_mul_mem_A 0 (by rw [e1]; simp)
  · exact int_mul_mem_A (-2) (by rw [e2]; simp [hk]; ring)
  · exact int_mul_mem_A (-1) (by rw [h3]; ring)
  · exact int_mul_mem_A 1 (by rw [e4]; simp [hk, h3]; ring)
  · exact int_mul_mem_A 2 (by rw [e5]; simp [hk]; ring)
  · exact int_mul_mem_A 2 (by rw [e6]; simp [hk]; ring)
  · exact int_mul_mem_A 1 (by rw [e7, neg_im, h3]; ring)
  · exact int_mul_mem_A (-1) (by rw [e8]; simp [hk, h3]; ring)
  · exact int_mul_mem_A (-2) (by rw [e9]; simp [hk]; ring)
  · exact int_mul_mem_A 0 (by rw [e10]; simp)

end Values

/-! ## Manin's trick: imaginary parts of the periods -/

section Trick

/-- `τ c = 0` if `11 ∣ c` (the cusp is equivalent to `∞`), `−κ` otherwise (equivalent to `0`). -/
noncomputable def τ (c : ℤ) : ℝ := if (11 : ℤ) ∣ c then 0 else -κ

theorem mem_Gamma0_of_dvd {g : SL(2, ℤ)} (hc : (11 : ℤ) ∣ g 1 0) : g ∈ Gamma0 11 := by
  rw [Gamma0_mem]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by exact_mod_cast hc)

/-- **The coset of `g`**: if `11 ∤ c`, the symbol of `g` is `x j` with `j ≡ d c⁻¹ (mod 11)`, and
`j = 0` exactly when `11 ∣ d`. -/
theorem exists_sym_eq_x (g : SL(2, ℤ)) (hc : ¬ (11 : ℤ) ∣ g 1 0) :
    ∃ j : ℕ, j < 11 ∧ sym g = x j ∧ (j = 0 ↔ (11 : ℤ) ∣ g 1 1) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hcz : ((g 1 0 : ℤ) : ZMod 11) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hc
  set j : ℕ := (((g 1 1 : ℤ) : ZMod 11) * ((g 1 0 : ℤ) : ZMod 11)⁻¹).val with hj
  have hjz : ((j : ℤ) : ZMod 11) = ((g 1 1 : ℤ) : ZMod 11) * ((g 1 0 : ℤ) : ZMod 11)⁻¹ := by
    rw [Int.cast_natCast, hj, ZMod.natCast_zmod_val]
  have hdvd : (11 : ℤ) ∣ g 1 0 * j - g 1 1 := by
    have h0 : (((g 1 0 * j - g 1 1 : ℤ)) : ZMod 11) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, hjz, mul_comm ((g 1 1 : ℤ) : ZMod 11), ← mul_assoc,
        mul_inv_cancel₀ hcz, one_mul, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp h0
  refine ⟨j, ZMod.val_lt _, sym_eq_of_dvd_sub g j hdvd, ?_⟩
  rw [hj, ZMod.val_eq_zero, mul_eq_zero, inv_eq_zero, or_iff_left hcz,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

/-- **Every symbol**: `Im (sym g) ≡ τ(c) − τ(d) (mod (5κ/2) ℤ)` for the bottom row `(c, d)`. -/
theorem im_sym_mem (g : SL(2, ℤ)) : (sym g).im - (τ (g 1 0) - τ (g 1 1)) ∈ A := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  by_cases hc : (11 : ℤ) ∣ g 1 0
  · have hd : ¬ (11 : ℤ) ∣ g 1 1 := by
      intro hd
      have : (11 : ℤ) ∣ 1 := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hc _)
      norm_num at this
    rw [sym_of_mem (mem_Gamma0_of_dvd hc), τ, τ]
    simp only [hc, hd, ite_true, ite_false]
    exact int_mul_mem_A 0 (by rw [κ]; ring)
  · obtain ⟨j, hj11, hs, hj0⟩ := exists_sym_eq_x g hc
    rw [hs, τ, τ]
    simp only [hc, ite_false]
    by_cases h0 : j = 0
    · simp only [hj0.mp h0, ite_true]
      rw [h0, Nat.cast_zero, x_values.1, neg_im]
      exact int_mul_mem_A 0 (by rw [κ]; ring)
    · have hd : ¬ (11 : ℤ) ∣ g 1 1 := fun h ↦ h0 (hj0.mpr h)
      simp only [hd, ite_false]
      rw [sub_neg_eq_add, neg_add_cancel, sub_zero]
      exact im_x_mem (Nat.one_le_iff_ne_zero.mpr h0) (Nat.le_of_lt_succ hj11)

/-- **Manin's trick**, in general form: if every symbol satisfies `sym g − (t c − t d) ∈ H` for
its bottom row `(c, d)`, and `t 0 = 0`, then `∫_{i∞}^{g∞} f(z) dz − t c ∈ H` for every `g`. By
induction on `|c|`: `g (1 k; 0 1)` has bottom row `(c, d mod c)` and the same `g∞`, and
`g (1 k; 0 1) S` has bottom row `(d mod c, −c)` and sends `∞` to `g (1 k; 0 1) 0`. -/
theorem manin_trick (H : AddSubgroup ℂ) (t : ℤ → ℂ) (ht0 : t 0 = 0)
    (hsym : ∀ g : SL(2, ℤ), sym g - (t (g 1 0) - t (g 1 1)) ∈ H) (g : SL(2, ℤ)) :
    cuspIntegral eta11Form ∞ (mapGL ℚ g • ∞) - t (g 1 0) ∈ H := by
  suffices key : ∀ (n : ℕ) (g : SL(2, ℤ)), (g 1 0).natAbs = n →
      cuspIntegral eta11Form ∞ (mapGL ℚ g • ∞) - t (g 1 0) ∈ H from key _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn
  by_cases hc : g 1 0 = 0
  · rw [mapGL_smul_infty', hc, ht0]
    simp
  have hT : ∀ k : ℤ, (g * mk2 1 k 0 1 (by ring)) 1 0 = g 1 0 ∧
      (g * mk2 1 k 0 1 (by ring)) 1 1 = g 1 0 * k + g 1 1 := fun k ↦ by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  set g' : SL(2, ℤ) := g * mk2 1 (-(g 1 1 / g 1 0)) 0 1 (by ring) with hg'
  have hg'10 : g' 1 0 = g 1 0 := (hT _).1
  have hg'11 : g' 1 1 = g 1 1 % g 1 0 := by
    rw [(hT _).2, Int.emod_def]
    ring
  set g'' : SL(2, ℤ) := g' * M 0 with hg''
  have hg''10 : g'' 1 0 = g' 1 1 := by
    simp [hg'', M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hg'inf : mapGL ℚ g' • (∞ : OnePoint ℚ) = mapGL ℚ g • ∞ := by
    rw [hg', map_mul, mul_smul, mapGL_smul_infty' (mk2 1 _ 0 1 _)]
    simp
  have hg''inf : mapGL ℚ g'' • (∞ : OnePoint ℚ) = mapGL ℚ g' • 𝟎 := by
    rw [hg'', map_mul, mul_smul, mapGL_smul_infty' (M 0)]
    simp [M]
  have hlt : (g 1 1 % g 1 0).natAbs < n := by
    have h1 := Int.emod_nonneg (g 1 1) hc
    have h2 := Int.emod_lt (g 1 1) hc
    rw [← hn]
    omega
  have ih' := ih _ hlt g'' (by rw [hg''10, hg'11])
  have hs := hsym g'
  have hsplit := cuspIntegral_add_adjacent' eta11Form ∞ (mapGL ℚ g' • 𝟎) (mapGL ℚ g' • ∞)
  rw [hg''inf, hg''10, hg'11] at ih'
  rw [hg'10, hg'11] at hs
  rw [← hg'inf, ← hsplit]
  have := add_mem ih' hs
  rw [sym] at this
  convert this using 1
  ring

/-- **Manin's trick for imaginary parts**: `Im ∫_{i∞}^{g∞} f(z) dz ≡ τ(c) (mod (5κ/2) ℤ)`. -/
theorem im_cuspIntegral_infty_mem (g : SL(2, ℤ)) :
    (cuspIntegral eta11Form ∞ (mapGL ℚ g • ∞)).im - τ (g 1 0) ∈ A := by
  have h := manin_trick (A.comap imAddGroupHom) (fun c ↦ (τ c : ℂ) * I)
    (by simp [τ]) (fun g ↦ by
      rw [AddSubgroup.mem_comap, coe_imAddGroupHom]
      simpa using im_sym_mem g) g
  rw [AddSubgroup.mem_comap, coe_imAddGroupHom] at h
  simpa using h

/-- **The imaginary part of every period lies in `(5κ/2) ℤ`.** -/
theorem im_mem_of_mem_periodLattice11 {z : ℂ} (hz : z ∈ periodLattice11) : z.im ∈ A := by
  obtain ⟨γ, hγ, rfl⟩ := hz
  have h := im_cuspIntegral_infty_mem γ
  have hc : (11 : ℤ) ∣ γ 1 0 := by
    have := Gamma0_mem.mp hγ
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp this
  rw [τ] at h
  simpa only [hc, ite_true, sub_zero, period11] using h

end Trick

/-! ## The order of the cusp -/

section Order

/-- **`k I₀` is a period if and only if `5 ∣ k`.** -/
theorem int_mul_mem_periodLattice11_iff (k : ℤ) :
    (k : ℂ) * cuspIntegral eta11Form 𝟎 ∞ ∈ periodLattice11 ↔ 5 ∣ k := by
  constructor
  · intro hk
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (im_mem_of_mem_periodLattice11 hk)
    rw [zsmul_eq_mul, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at hn
    have hκ : (cuspIntegral eta11Form 𝟎 ∞).im = κ := rfl
    rw [hκ] at hn
    have h52 : ((n * 5 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      have := κ_pos
      field_simp at hn ⊢
      nlinarith [hn]
    have h' : n * 5 = 2 * k := by exact_mod_cast h52
    omega
  · rintro ⟨m, rfl⟩
    have h := period11_mem gamma0Eleven_mem
    rw [← five_mul_cuspIntegral] at h
    have := periodLattice11.zsmul_mem h m
    rw [zsmul_eq_mul] at this
    convert this using 1
    push_cast
    ring

/-- **`∫₀^{i∞} f(z) dz` is not a period.** -/
theorem cuspIntegral_zero_infty_not_mem : cuspIntegral eta11Form 𝟎 ∞ ∉ periodLattice11 := by
  intro h
  have := (int_mul_mem_periodLattice11_iff 1).mp (by simpa using h)
  norm_num at this

/-- **The cusp `0` has order exactly 5**: the image of `∫₀^{i∞} f(z) dz` in `ℂ / Λ_f`. -/
theorem addOrderOf_cuspIntegral_zero_infty :
    addOrderOf (QuotientAddGroup.mk (s := periodLattice11) (cuspIntegral eta11Form 𝟎 ∞)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply addOrderOf_eq_prime
  · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul]
    exact_mod_cast (int_mul_mem_periodLattice11_iff 5).mpr dvd_rfl
  · rw [Ne, QuotientAddGroup.eq_zero_iff]
    exact cuspIntegral_zero_infty_not_mem

/-- **The congruence `a(p) ≡ 1 + p (mod 5)` from the geometry of `X₀(11)`**: Manin's relation
puts `(1 + p − a(p)) I₀` in `Λ_f`, and only multiples of 5 do that. -/
theorem five_dvd_one_add_sub {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) :
    (5 : ℤ) ∣ 1 + p - newform11 p := by
  rw [← int_mul_mem_periodLattice11_iff]
  convert manin_mem_periodLattice11 hp hp11 using 2
  push_cast
  ring

end Order

/-! ## The period group: `Λ_f = ℤ · 5I₀ + ℤ · w` -/

section Group

/-- The group `ℤ I₀ + ℤ w` generated by `I₀ = ∫₀^{i∞} f` and `w = x 3 = ∫_{−1/3}^0 f`: it
contains every integral of `f(z) dz` between cusps (`cuspIntegral_mem_relPeriods`). -/
noncomputable def relPeriods : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (cuspIntegral eta11Form 𝟎 ∞) ⊔ AddSubgroup.zmultiples (x 3)

theorem int_mul_add_mem_relPeriods (a b : ℤ) :
    (a : ℂ) * cuspIntegral eta11Form 𝟎 ∞ + b * x 3 ∈ relPeriods :=
  add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr ⟨a, by
      rw [zsmul_eq_mul]⟩))
    (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr ⟨b, by rw [zsmul_eq_mul]⟩))

theorem mem_relPeriods_iff {z : ℂ} :
    z ∈ relPeriods ↔ ∃ a b : ℤ, z = a * cuspIntegral eta11Form 𝟎 ∞ + b * x 3 := by
  constructor
  · intro hz
    obtain ⟨y, hy, y', hy', rfl⟩ := AddSubgroup.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy'
    exact ⟨a, b, by rw [zsmul_eq_mul, zsmul_eq_mul]⟩
  · rintro ⟨a, b, rfl⟩
    exact int_mul_add_mem_relPeriods a b

theorem sym_mem_relPeriods (g : SL(2, ℤ)) : sym g ∈ relPeriods := by
  obtain ⟨e0, e1, e10, e5, e6, e2, e9, e7, e4, e8, -⟩ := x_values
  by_cases hc : (11 : ℤ) ∣ g 1 0
  · rw [sym_of_mem (mem_Gamma0_of_dvd hc)]
    simpa using int_mul_add_mem_relPeriods 1 0
  obtain ⟨j, hj, hs, -⟩ := exists_sym_eq_x g hc
  rw [hs]
  have key : ∀ (y : ℂ) (a b : ℤ), y = a * cuspIntegral eta11Form 𝟎 ∞ + b * x 3 →
      y ∈ relPeriods := fun y a b h ↦ h ▸ int_mul_add_mem_relPeriods a b
  interval_cases j <;> push_cast
  · exact key _ (-1) 0 (by rw [e0]; push_cast; ring)
  · exact key _ 0 0 (by rw [e1]; push_cast; ring)
  · exact key _ (-5) 0 (by rw [e2]; push_cast; ring)
  · exact key _ 0 1 (by push_cast; ring)
  · exact key _ 5 1 (by rw [e4]; push_cast; ring)
  · exact key _ 5 0 (by rw [e5]; push_cast; ring)
  · exact key _ 5 0 (by rw [e6]; push_cast; ring)
  · exact key _ 0 (-1) (by rw [e7]; push_cast; ring)
  · exact key _ (-5) (-1) (by rw [e8]; push_cast; ring)
  · exact key _ (-5) 0 (by rw [e9]; push_cast; ring)
  · exact key _ 0 0 (by rw [e10]; push_cast; ring)

/-- **Every integral of `f(z) dz` between cusps lies in `ℤ I₀ + ℤ w`.** -/
theorem cuspIntegral_mem_relPeriods (α β : OnePoint ℚ) :
    cuspIntegral eta11Form α β ∈ relPeriods := by
  have hV (γ : OnePoint ℚ) : cuspIntegral eta11Form ∞ γ ∈ relPeriods := by
    obtain ⟨g, rfl⟩ := OnePoint.exists_mem_SL2 ℤ γ
    simpa using manin_trick relPeriods (fun _ ↦ 0) rfl
      (fun g ↦ by simpa using sym_mem_relPeriods g) g
  have h := cuspIntegral_add_adjacent' eta11Form α ∞ β
  rw [cuspIntegral_symm] at h
  rw [← h]
  exact add_mem (neg_mem (hV α)) (hV β)

theorem five_mul_mem_periodLattice11 : 5 * cuspIntegral eta11Form 𝟎 ∞ ∈ periodLattice11 := by
  rw [five_mul_cuspIntegral]
  exact period11_mem gamma0Eleven_mem

/-- `w = x 3 = ∫_{−1/3}^0 f` is a period: `−1/3 = γ 0` with `γ = (4 −1; −11 3) ∈ Γ₀(11)`. -/
theorem x_three_mem : x 3 ∈ periodLattice11 := by
  set γ : SL(2, ℤ) := mk2 4 (-1) (-11) 3 (by norm_num)
  have hγ : γ ∈ Gamma0 11 := mem_Gamma0_of_dvd (by simp [γ])
  have h := cuspIntegral_smul_self hγ 𝟎
  have h0 : mapGL ℚ γ • 𝟎 = mapGL ℚ (M 3) • 𝟎 := by simp [mapGL_smul_zero', γ, M]
  have hinf : mapGL ℚ (M 3) • ∞ = 𝟎 := by simp [mapGL_smul_infty', M]
  have hx : x 3 = -period11 γ := by
    rw [x, sym, hinf, ← h0, ← h, cuspIntegral_symm]
  rw [hx]
  exact neg_mem (period11_mem hγ)

/-- **The period group of `f` is `ℤ · 5I₀ + ℤ · w`**, with `5I₀ = ∫₀^{1/2} f` (the period of
`(6 1; 11 2)`) and `w = ∫_{−1/3}^0 f` (the period of `(4 −1; −11 3)`, up to sign). -/
theorem periodLattice11_eq : periodLattice11 =
    AddSubgroup.zmultiples (5 * cuspIntegral eta11Form 𝟎 ∞) ⊔ AddSubgroup.zmultiples (x 3) := by
  apply le_antisymm
  · rintro z ⟨γ, hγ, rfl⟩
    obtain ⟨a, b, hab⟩ := mem_relPeriods_iff.mp (cuspIntegral_mem_relPeriods ∞ (mapGL ℚ γ • ∞))
    have him := im_mem_of_mem_periodLattice11 (period11_mem hγ)
    rw [period11, hab] at him
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp him
    have h3 := im_x_three
    have hk : (cuspIntegral eta11Form 𝟎 ∞).im = κ := rfl
    rw [zsmul_eq_mul, add_im, mul_im, mul_im, intCast_re, intCast_im, intCast_re, intCast_im, hk,
      h3] at hn
    have hκ := κ_pos
    have h2 : ((2 * a : ℤ) : ℝ) = ((5 * (n + b) : ℤ) : ℝ) := by
      push_cast
      have : (2 * a - 5 * (n + b) : ℝ) * κ = 0 := by linear_combination -2 * hn
      have := (mul_eq_zero.mp this).resolve_right hκ.ne'
      linarith
    have h2' : 2 * a = 5 * (n + b) := by exact_mod_cast h2
    obtain ⟨c, rfl⟩ : (5 : ℤ) ∣ a := by omega
    rw [period11, hab]
    refine add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr ⟨c, ?_⟩))
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr ⟨b, by rw [zsmul_eq_mul]⟩))
    rw [zsmul_eq_mul]
    push_cast
    ring
  · exact sup_le (AddSubgroup.zmultiples_le.mpr five_mul_mem_periodLattice11)
      (AddSubgroup.zmultiples_le.mpr x_three_mem)

end Group

end TauTrack.Manin
