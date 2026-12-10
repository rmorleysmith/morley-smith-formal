module

public import TauTrack.SiegelEisenstein.LagrangianSplit

/-!
# The non-split part of genus two at `diag(z, w)`, and the coupling `τ`

A Lagrangian `L ⊂ ℚ⁴ = V₁ ⊕ V₂` either meets `V₁` in a line, and then splits as `L₁ ⊕ L₂`
(`SiegelEisenstein/LagrangianSplit.lean`), or meets neither plane and is the **graph of a map `V₁ → V₂`**, which must
reverse the symplectic form: a Hecke correspondence between `E_z` and `E_w`. In Plücker coordinates
`a = p₀₁, b = p₀₃, c = −p₁₂, d = p₂₃, x = p₀₂ = −p₁₃` (`plA`, …, `plX`), the second case is `x ≠ 0`.

## The non-split term as a distance

* `j_diagZ`: `det(CZ + D) = azw + bz + cw + d` at `Z = diag(z, w)`.
* `plA_mul_plD_sub`: **`ad − bc = −x²`** (the Plücker relation plus isotropy). So the Möbius map
  `g = (b d; a c)` has determinant `x²`: for `x ≠ 0` it is a Hecke correspondence of degree `x²`.
* `j_diagZ_factor`: `det(CZ + D) = (az + c)(w + g·z)`; `im_corr`: `Im(g·z) = x² Im z/|az + c|²`.
* `height_nonsplit`: **`det Im(γ · diag(z, w)) = 1/(4x² cosh²(ρ(w, −\overline{g·z})/2))`**, with `ρ`
  the hyperbolic distance (Mathlib's `dist` on `ℍ`). Each non-split term is a function of the
  distance from `w` to the mirror image of `g·z`: it peaks on the Hecke curve `w = −\overline{g·z}`,
  where `E_z × E_w` acquires the graph of an isogeny as an extra Hodge class.

## The coupling `τ`

* `j_coupled`, `j_coupled'`: at `Z = (z τ; τ w)`,
  **`det(CZ + D) = a(zw − τ²) + bz + cw + d − 2xτ`**. The off-diagonal entry pairs only with `x`.
* `heat_correction`, `heat_correction_lagrangian`: for `F = det(CZ + D)^{−k}` (the term of the
  holomorphic Siegel Eisenstein series of weight `k`), at `τ = 0`
  **`½ ∂_τ² F − (1/k) ∂_z ∂_w F = (k + 1)(2k − 1) x² det(CZ + D)^{−k−2}`**. The split terms (`x = 0`)
  drop out of this corrected second Taylor coefficient, and each non-split term is weighted by
  `x²`, the degree of its correspondence. `deriv_tau_lagrangian`: the first coefficient is
  `2kx · det(CZ + D)^{−k−1}`, again zero on split terms.

This is the per-term shape of the Taylor (Witt–Eichler–Zagier) expansion of a Siegel modular form
in `τ` and of the pullback formulas of Garrett and Böcherer and of Ibukiyama's differential-operator
version: summed over Lagrangians, the `τ^{2ν}` coefficient (corrected) is a sum over Hecke
correspondences weighted by `x^{2ν}`, which shifts the symmetric-square `L`-value.

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only; one Lagrangian at a time.
* The sum over Lagrangians of the corrected coefficient: done in `SiegelEisenstein/LagrangianNonSplitSum.lean`
  (`hasSum_heat`, weight `k > 6`).
* The grouping of non-split Lagrangians by Hecke double coset: done in `SiegelEisenstein/LagrangianHecke.lean`
  (`nonsplit_orbit`, `heckeM_surj`: for each `x ≠ 0` one `SL(2, ℤ) × SL(2, ℤ)`-orbit, Hecke matrices
  = the primitive matrices of determinant `x²`).
* Not shown: the spectral side (the Petersson pairing of the kernel with an eigenform and
  `Σ λ_f(n²) n^{−s} = L(Sym² f, s)/ζ(2s)`, the Garrett–Böcherer pullback). Hard; TauCeti's
  Petersson product, Hecke operators and eigenbasis and the corpus's `RankinSelberg/` are the
  inputs to use.
-/

@[expose] public section

open Matrix UpperHalfPlane Filter Topology
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.Siegel

open DegreeOne

/-- The Plücker coordinates in entries: `p_{ij}` of the `2 × 4` bottom block `(C D)`. -/
theorem pl2_entries (γ : symplecticGroup (Fin 2) ℤ) :
    let C := fun r k ↦ γ.1 (Sum.inr r) (Sum.inl k)
    let D := fun r k ↦ γ.1 (Sum.inr r) (Sum.inr k)
    pl2 γ 0 1 (by decide) = C 0 0 * C 1 1 - C 0 1 * C 1 0 ∧
    pl2 γ 0 2 (by decide) = C 0 0 * D 1 0 - D 0 0 * C 1 0 ∧
    pl2 γ 0 3 (by decide) = C 0 0 * D 1 1 - D 0 1 * C 1 0 ∧
    pl2 γ 1 2 (by decide) = C 0 1 * D 1 0 - D 0 0 * C 1 1 ∧
    pl2 γ 1 3 (by decide) = C 0 1 * D 1 1 - D 0 1 * C 1 1 ∧
    pl2 γ 2 3 (by decide) = D 0 0 * D 1 1 - D 0 1 * D 1 0 := by
  have e0 : eSum 2 0 = Sum.inl 0 := rfl
  have e1 : eSum 2 1 = Sum.inl 1 := rfl
  have e2 : eSum 2 2 = Sum.inr 0 := rfl
  have e3 : eSum 2 3 = Sum.inr 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [pl2_eq _ (by decide)]
    simp [pairMinor_eq, e0, e1, e2, e3, gMat, toBlocks₂₁, toBlocks₂₂]

/-- **The coupled automorphy factor**: at `Z = (z τ; τ w)`,
`det(CZ + D) = a(zw − τ²) + bz + cw + d − 2xτ` with `a = p₀₁, b = p₀₃, c = −p₁₂, d = p₂₃` and
`x = p₀₂`. The coupling `τ` pairs only with `x`, the coordinate that vanishes on split Lagrangians. -/
theorem j_coupled (γ : symplecticGroup (Fin 2) ℤ) (z τ w : ℂ) :
    j (ofInt γ).1 !![z, τ; τ, w] =
      pl2 γ 0 1 (by decide) * (z * w - τ ^ 2) + pl2 γ 0 3 (by decide) * z
        - pl2 γ 1 2 (by decide) * w + pl2 γ 2 3 (by decide) - 2 * pl2 γ 0 2 (by decide) * τ := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pl2_entries γ
  have hiso := pl2_isotropic γ
  rw [h02, h13] at hiso
  have hiso' : ((γ.1 (Sum.inr 0) (Sum.inl 0) * γ.1 (Sum.inr 1) (Sum.inr 0) -
      γ.1 (Sum.inr 0) (Sum.inr 0) * γ.1 (Sum.inr 1) (Sum.inl 0) +
      (γ.1 (Sum.inr 0) (Sum.inl 1) * γ.1 (Sum.inr 1) (Sum.inr 1) -
      γ.1 (Sum.inr 0) (Sum.inr 1) * γ.1 (Sum.inr 1) (Sum.inl 1)) : ℤ) : ℂ) = 0 := by
    exact_mod_cast hiso
  rw [h01, h02, h03, h12, h23, j, den, det_fin_two]
  simp only [cx, toBlocks₂₁, toBlocks₂₂, ofInt_val, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, Fin.isValue] 
  push_cast at hiso' ⊢
  linear_combination τ * hiso'

/-! ## The bilinear form at `diag(z, w)` -/

/-- `a = p₀₁`, the coefficient of `zw`. -/
noncomputable def plA (γ : symplecticGroup (Fin 2) ℤ) : ℤ := pl2 γ 0 1 (by decide)
/-- `b = p₀₃`, the coefficient of `z`. -/
noncomputable def plB (γ : symplecticGroup (Fin 2) ℤ) : ℤ := pl2 γ 0 3 (by decide)
/-- `c = −p₁₂`, the coefficient of `w`. -/
noncomputable def plC (γ : symplecticGroup (Fin 2) ℤ) : ℤ := -pl2 γ 1 2 (by decide)
/-- `d = p₂₃`, the constant term. -/
noncomputable def plD (γ : symplecticGroup (Fin 2) ℤ) : ℤ := pl2 γ 2 3 (by decide)
/-- `x = p₀₂ = −p₁₃`, the coordinate that vanishes on split Lagrangians. -/
noncomputable def plX (γ : symplecticGroup (Fin 2) ℤ) : ℤ := pl2 γ 0 2 (by decide)

theorem j_coupled' (γ : symplecticGroup (Fin 2) ℤ) (z τ w : ℂ) :
    j (ofInt γ).1 !![z, τ; τ, w] =
      plA γ * (z * w - τ ^ 2) + plB γ * z + plC γ * w + plD γ - 2 * plX γ * τ := by
  rw [j_coupled, plA, plB, plC, plD, plX]; push_cast; ring

/-- **`ad − bc = −x²`**: the Plücker relation on a Lagrangian, at the diagonal. -/
theorem plA_mul_plD_sub (γ : symplecticGroup (Fin 2) ℤ) :
    plA γ * plD γ - plB γ * plC γ = -plX γ ^ 2 := by
  have h1 := pl2_plucker γ
  have h2 := pl2_isotropic γ
  rw [plA, plB, plC, plD, plX]
  have h3 : pl2 γ 1 3 (by decide) = -pl2 γ 0 2 (by decide) := by linarith
  rw [h3] at h1
  linarith

theorem diagZ_val (z w : ℍ) : (diagZ z w).1 = !![(z : ℂ), 0; 0, (w : ℂ)] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [diagZ]

/-- **`det(CZ + D) = azw + bz + cw + d`** at `diag(z, w)`. -/
theorem j_diagZ (γ : symplecticGroup (Fin 2) ℤ) (z w : ℍ) :
    j (ofInt γ).1 (diagZ z w).1 = plA γ * z * w + plB γ * z + plC γ * w + plD γ := by
  rw [diagZ_val, j_coupled']; ring

/-! ## A non-split Lagrangian is the graph of a Hecke correspondence -/

section NonSplit

variable (γ : symplecticGroup (Fin 2) ℤ) (hx : plX γ ≠ 0)
include hx

theorem denom_ne_zero (z : ℍ) : (plA γ : ℂ) * z + plC γ ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, coe_im, Complex.zero_im] at hi
  have ha : plA γ = 0 := by
    have := mul_eq_zero.mp hi
    rcases this with h' | h'
    · exact_mod_cast h'
    · exact absurd h' z.im_pos.ne'
  have hr := congrArg Complex.re h
  simp only [ha, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re, Complex.zero_re] at hr
  have hc : plC γ = 0 := by exact_mod_cast hr
  have := plA_mul_plD_sub γ
  rw [ha, hc] at this
  exact hx (by nlinarith [sq_nonneg (plX γ)])

/-- The Möbius image `g·z = (bz + d)/(az + c)`, `g = (b d; a c)` of determinant `x²`. -/
noncomputable def corr (z : ℍ) : ℂ := (plB γ * z + plD γ) / (plA γ * z + plC γ)

omit hx in
theorem im_corr (z : ℍ) :
    (corr γ z).im = plX γ ^ 2 * z.im / Complex.normSq (plA γ * z + plC γ) := by
  rw [corr, Complex.div_im]
  have h := plA_mul_plD_sub γ
  have h' : ((plA γ : ℝ) * plD γ - plB γ * plC γ) = -(plX γ : ℝ) ^ 2 := by exact_mod_cast h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, coe_re, coe_im]
  rw [div_sub_div_same]
  congr 1
  linear_combination (-z.im) * h'

theorem im_corr_pos (z : ℍ) : 0 < (corr γ z).im := by
  rw [im_corr γ]
  have : (0 : ℝ) < (plX γ : ℝ) ^ 2 := by positivity
  have h2 : 0 < Complex.normSq ((plA γ : ℂ) * z + plC γ) :=
    Complex.normSq_pos.mpr (denom_ne_zero γ hx z)
  positivity

/-- The mirror image `−\overline{g·z}` of `g·z` in `ℍ`. -/
noncomputable def mirrorCorr (z : ℍ) : ℍ :=
  ⟨-conj (corr γ z), by simpa using im_corr_pos γ hx z⟩

/-- **`det(CZ + D) = (az + c)(w + g·z)`** for a non-split Lagrangian. -/
theorem j_diagZ_factor (z w : ℍ) :
    j (ofInt γ).1 (diagZ z w).1 = ((plA γ : ℂ) * z + plC γ) * (w + corr γ z) := by
  rw [j_diagZ, corr, mul_add, mul_div_cancel₀ _ (denom_ne_zero γ hx z)]; ring

/-- **The non-split term is a function of a hyperbolic distance**:
`det Im(γ · diag(z, w)) = 1 / (4x² cosh²(ρ(w, −\overline{g·z})/2))`. -/
theorem height_nonsplit (z w : ℍ) :
    height (ofInt γ • diagZ z w) =
      1 / (4 * (plX γ : ℝ) ^ 2 * Real.cosh (dist w (mirrorCorr γ hx z) / 2) ^ 2) := by
  rw [height_smul, height_diagZ, j_diagZ_factor γ hx, cosh_half_dist, map_mul]
  have hu : (mirrorCorr γ hx z).im = (corr γ z).im := by simp [mirrorCorr]
  have hc : conj ((mirrorCorr γ hx z : ℍ) : ℂ) = -corr γ z := by simp [mirrorCorr]
  rw [hu, hc, Complex.dist_eq, sub_neg_eq_add, div_pow, mul_pow, Real.sq_sqrt
    (mul_pos w.im_pos (im_corr_pos γ hx z)).le, im_corr γ, ← Complex.sq_norm]
  have hq := Complex.normSq_pos.mpr (denom_ne_zero γ hx z)
  have hx2 : (0 : ℝ) < (plX γ : ℝ) ^ 2 := by positivity
  have hn : ‖(w : ℂ) + corr γ z‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, coe_im, Complex.zero_im] at this
    linarith [w.im_pos, im_corr_pos γ hx z]
  rw [Complex.normSq_eq_norm_sq ((w : ℂ) + corr γ z)]
  field_simp
  norm_num

end NonSplit


/-! ## The coupling `τ`: Taylor coefficients one term at a time -/

/-- Derivative of `(A + Bu + Cu²)^m`. -/
theorem hasDerivAt_quad_zpow (A B C : ℂ) (m : ℤ) {u : ℂ} (h : A + B * u + C * u ^ 2 ≠ 0) :
    HasDerivAt (fun u ↦ (A + B * u + C * u ^ 2) ^ m)
      (m * (A + B * u + C * u ^ 2) ^ (m - 1) * (B + 2 * C * u)) u := by
  have hP : HasDerivAt (fun u : ℂ ↦ A + B * u + C * u ^ 2) (B + 2 * C * u) u := by
    have := ((hasDerivAt_id u).const_mul B).const_add A |>.add ((hasDerivAt_pow 2 u).const_mul C)
    convert this using 1
    · funext v; simp only [Pi.add_apply, id]
    · simp; ring
  exact (hasDerivAt_zpow m _ (Or.inl h)).comp u hP

theorem deriv_quad_zpow (A B C : ℂ) (m : ℤ) {u : ℂ} (h : A + B * u + C * u ^ 2 ≠ 0) :
    deriv (fun u ↦ (A + B * u + C * u ^ 2) ^ m) u =
      m * (A + B * u + C * u ^ 2) ^ (m - 1) * (B + 2 * C * u) :=
  (hasDerivAt_quad_zpow A B C m h).deriv

/-- Second derivative at `0` of `(A + Bu + Cu²)^m`: `m(m−1)A^{m−2}B² + 2mCA^{m−1}`. -/
theorem deriv_deriv_quad_zpow (A B C : ℂ) (m : ℤ) (h : A ≠ 0) :
    deriv (deriv (fun u ↦ (A + B * u + C * u ^ 2) ^ m)) 0 =
      m * (m - 1) * A ^ (m - 2) * B ^ 2 + 2 * m * C * A ^ (m - 1) := by
  have hc : Continuous (fun u : ℂ ↦ A + B * u + C * u ^ 2) := by fun_prop
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), A + B * u + C * u ^ 2 ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa using h)
  have heq : deriv (fun u ↦ (A + B * u + C * u ^ 2) ^ m) =ᶠ[𝓝 0]
      fun u ↦ m * (A + B * u + C * u ^ 2) ^ (m - 1) * (B + 2 * C * u) :=
    hev.mono fun u hu ↦ deriv_quad_zpow A B C m hu
  rw [heq.deriv_eq]
  have h0 : A + B * 0 + C * 0 ^ 2 ≠ 0 := by simpa using h
  have hd := ((hasDerivAt_quad_zpow A B C (m - 1) h0).const_mul (m : ℂ)).mul
    (((hasDerivAt_id (0 : ℂ)).const_mul (2 * C)).const_add B)
  have hd' : HasDerivAt (fun u : ℂ ↦ (m : ℂ) * (A + B * u + C * u ^ 2) ^ (m - 1) *
      (B + 2 * C * u)) _ 0 := hd
  rw [hd'.deriv]
  simp only [mul_zero, zero_pow two_ne_zero, add_zero, id, mul_one]
  have : m - 1 - 1 = m - 2 := by ring
  rw [this]
  push_cast
  ring

/-- **The heat-operator correction, one term at a time.** Let
`P(z, τ, w) = a(zw − τ²) + bz + cw + d − 2xτ` with `ad − bc = −x²` and `P₀ = P(z, 0, w) ≠ 0`. For
`F = P^m` (`m ≠ 0`), at `τ = 0`:
`½ ∂_τ² F + (1/m) ∂_z ∂_w F = (m − 1)(2m + 1) x² P₀^{m−2}`.
For `m = −k` (weight `k`): `½ ∂_τ² F − (1/k) ∂_z ∂_w F = (k + 1)(2k − 1) x² P₀^{−k−2}`. -/
theorem heat_correction (a b c d x : ℂ) (hrel : a * d - b * c = -x ^ 2) (m : ℤ) (hm : m ≠ 0)
    (z w : ℂ) (h0 : a * z * w + b * z + c * w + d ≠ 0) :
    deriv (deriv (fun τ ↦ (a * (z * w - τ ^ 2) + b * z + c * w + d - 2 * x * τ) ^ m)) 0 / 2 +
        (1 / m) * deriv (fun z' ↦ deriv (fun w' ↦ (a * (z' * w' - 0 ^ 2) + b * z' + c * w' + d
          - 2 * x * 0) ^ m) w) z =
      (m - 1) * (2 * m + 1) * x ^ 2 * (a * z * w + b * z + c * w + d) ^ (m - 2) := by
  set A := a * z * w + b * z + c * w + d with hA
  -- the τ-direction
  have eτ : (fun τ ↦ (a * (z * w - τ ^ 2) + b * z + c * w + d - 2 * x * τ) ^ m) =
      fun τ ↦ (A + (-2 * x) * τ + (-a) * τ ^ 2) ^ m := by funext τ; rw [hA]; ring_nf
  rw [eτ, deriv_deriv_quad_zpow A (-2 * x) (-a) m h0]
  -- the mixed direction
  have ew : ∀ z' : ℂ, (fun w' ↦ (a * (z' * w' - 0 ^ 2) + b * z' + c * w' + d - 2 * x * 0) ^ m) =
      fun w' ↦ ((b * z' + d) + (a * z' + c) * w' + 0 * w' ^ 2) ^ m := by
    intro z'; funext w'; ring_nf
  simp only [ew]
  have hc : Continuous (fun z' : ℂ ↦ (b * z' + d) + (a * z' + c) * w + 0 * w ^ 2) := by fun_prop
  have hev : ∀ᶠ z' in 𝓝 z, (b * z' + d) + (a * z' + c) * w + 0 * w ^ 2 ≠ 0 :=
    hc.continuousAt.eventually_ne (by rw [hA] at h0; intro h; apply h0; linear_combination h)
  have heq : (fun z' ↦ deriv (fun w' ↦ ((b * z' + d) + (a * z' + c) * w' + 0 * w' ^ 2) ^ m) w) =ᶠ[𝓝 z]
      fun z' ↦ m * ((c * w + d) + (a * w + b) * z' + 0 * z' ^ 2) ^ (m - 1) * (a * z' + c) :=
    hev.mono fun z' hz' ↦ by
      beta_reduce
      rw [deriv_quad_zpow _ _ _ m hz']; ring_nf
  rw [heq.deriv_eq]
  have hz0 : (c * w + d) + (a * w + b) * z + 0 * z ^ 2 ≠ 0 := by
    intro h; apply h0; linear_combination h
  have hd := ((hasDerivAt_quad_zpow (c * w + d) (a * w + b) 0 (m - 1) hz0).const_mul (m : ℂ)).mul
    (((hasDerivAt_id z).const_mul a).add_const c)
  have hd' : HasDerivAt (fun z' : ℂ ↦ (m : ℂ) * ((c * w + d) + (a * w + b) * z' + 0 * z' ^ 2) ^
      (m - 1) * (a * z' + c)) _ z := hd
  rw [hd'.deriv]
  have hAz : (c * w + d) + (a * w + b) * z + 0 * z ^ 2 = A := by rw [hA]; ring
  rw [hAz]
  have hm1 : m - 1 - 1 = m - 2 := by ring
  rw [hm1]
  have hpow : A ^ (m - 1) = A ^ (m - 2) * A := by
    rw [← zpow_add_one₀ h0]; ring_nf
  rw [hpow]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  simp only [id, mul_one, mul_zero]
  push_cast
  field_simp
  ring_nf
  linear_combination (-((m : ℂ) - 1) * a) * hA + (-((m : ℂ) - 1)) * hrel

/-- The first `τ`-coefficient: `∂_τ P^m = m P₀^{m−1}(−2x)` at `τ = 0`. -/
theorem deriv_tau (a b c d x : ℂ) (m : ℤ) (z w : ℂ) (h0 : a * z * w + b * z + c * w + d ≠ 0) :
    deriv (fun τ ↦ (a * (z * w - τ ^ 2) + b * z + c * w + d - 2 * x * τ) ^ m) 0 =
      -2 * m * x * (a * z * w + b * z + c * w + d) ^ (m - 1) := by
  have eτ : (fun τ ↦ (a * (z * w - τ ^ 2) + b * z + c * w + d - 2 * x * τ) ^ m) =
      fun τ ↦ ((a * z * w + b * z + c * w + d) + (-2 * x) * τ + (-a) * τ ^ 2) ^ m := by
    funext τ; ring_nf
  rw [eτ, deriv_quad_zpow _ _ _ m (by simpa using h0)]
  simp only [mul_zero, zero_pow two_ne_zero, add_zero]
  ring

/-! ## For a Lagrangian bottom row -/

theorem j_coupled_fun (γ : symplecticGroup (Fin 2) ℤ) (z w : ℂ) :
    (fun τ ↦ j (ofInt γ).1 !![z, τ; τ, w]) = fun τ ↦
      (plA γ : ℂ) * (z * w - τ ^ 2) + plB γ * z + plC γ * w + plD γ - 2 * plX γ * τ := by
  funext τ; exact j_coupled' γ z τ w

/-- **The coupling sees only non-split Lagrangians (first order)**:
`∂_τ det(CZ + D)^m = −2mx · det(CZ + D)^{m−1}` at `τ = 0`. -/
theorem deriv_tau_lagrangian (γ : symplecticGroup (Fin 2) ℤ) (m : ℤ) (z w : ℂ)
    (h0 : j (ofInt γ).1 !![z, 0; 0, w] ≠ 0) :
    deriv (fun τ ↦ j (ofInt γ).1 !![z, τ; τ, w] ^ m) 0 =
      -2 * m * plX γ * j (ofInt γ).1 !![z, 0; 0, w] ^ (m - 1) := by
  have e : (fun τ ↦ j (ofInt γ).1 !![z, τ; τ, w] ^ m) = fun τ ↦
      ((plA γ : ℂ) * (z * w - τ ^ 2) + plB γ * z + plC γ * w + plD γ - 2 * plX γ * τ) ^ m := by
    funext τ; rw [j_coupled']
  have hj : j (ofInt γ).1 !![z, 0; 0, w] =
      (plA γ : ℂ) * z * w + plB γ * z + plC γ * w + plD γ := by rw [j_coupled']; ring
  rw [hj] at h0 ⊢
  rw [e, deriv_tau _ _ _ _ _ m z w h0]

/-- **The coupling sees only non-split Lagrangians (second order)**: for `F = det(CZ + D)^m`,
`½ ∂_τ² F + (1/m) ∂_z ∂_w F = (m − 1)(2m + 1) x² det(CZ + D)^{m−2}` at `τ = 0`. For the weight-`k`
term (`m = −k`) the coefficient is `(k + 1)(2k − 1) x²`: zero on split Lagrangians. -/
theorem heat_correction_lagrangian (γ : symplecticGroup (Fin 2) ℤ) (m : ℤ) (hm : m ≠ 0) (z w : ℂ)
    (h0 : j (ofInt γ).1 !![z, 0; 0, w] ≠ 0) :
    deriv (deriv (fun τ ↦ j (ofInt γ).1 !![z, τ; τ, w] ^ m)) 0 / 2 +
        (1 / m) * deriv (fun z' ↦ deriv (fun w' ↦ j (ofInt γ).1 !![z', 0; 0, w'] ^ m) w) z =
      (m - 1) * (2 * m + 1) * plX γ ^ 2 * j (ofInt γ).1 !![z, 0; 0, w] ^ (m - 2) := by
  have e : (fun τ ↦ j (ofInt γ).1 !![z, τ; τ, w] ^ m) = fun τ ↦
      ((plA γ : ℂ) * (z * w - τ ^ 2) + plB γ * z + plC γ * w + plD γ - 2 * plX γ * τ) ^ m := by
    funext τ; rw [j_coupled']
  have e' : ∀ z' : ℂ, (fun w' ↦ j (ofInt γ).1 !![z', 0; 0, w'] ^ m) = fun w' ↦
      ((plA γ : ℂ) * (z' * w' - 0 ^ 2) + plB γ * z' + plC γ * w' + plD γ - 2 * plX γ * 0) ^ m :=
    fun z' ↦ funext fun w' ↦ by rw [j_coupled']
  have hj : j (ofInt γ).1 !![z, 0; 0, w] =
      (plA γ : ℂ) * z * w + plB γ * z + plC γ * w + plD γ := by rw [j_coupled']; ring
  have hrel : (plA γ : ℂ) * plD γ - plB γ * plC γ = -(plX γ : ℂ) ^ 2 := by
    exact_mod_cast plA_mul_plD_sub γ
  rw [hj] at h0 ⊢
  simp only [e']
  rw [e]
  exact heat_correction _ _ _ _ _ hrel m hm z w h0

end TauTrack.Siegel
