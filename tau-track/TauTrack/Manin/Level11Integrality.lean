module

public import TauTrack.Manin.Level11TwistThree
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic

/-!
# Integrality of the twisted central values at level 11

Let `f = η(z)² η(11z)²`, `I₀ = ∫₀^{i∞} f(z) dz = iκ` and `w = ∫_{−1/3}^0 f(z) dz`, so that
`Λ_f = ℤ·5I₀ + ℤ·w` is a lattice (`Level11Lattice.lean`). Put

* `Ω⁺ = 5 L(f, 1) = 10πκ` (the real period: `2πi·5I₀ = −Ω⁺`), and
* `Ω⁻ = 4π |Re w|` (`2πi·(5I₀ + 2w)` has absolute value `Ω⁻`).

For a primitive quadratic character `χ` mod `m` with `gcd(m, 11) = 1`, this file proves

  `|L(f ⊗ χ, 1)| √m = n Ω^{±}` for some `n ∈ ℕ`, with the sign `χ(−1)`

(`norm_twistL_mul_sqrt_even`, `norm_twistL_mul_sqrt_odd`). So `L(f ⊗ χ, 1) √m / Ω^±` is an integer
up to sign.

## The argument

Birch–Manin (`Level11Twist.lean`): `g(χ) L(f ⊗ χ, 1) = 2πi S`, `S = ∑_a χ(a) ∫₀^{a/m} f ∈ Λ_f`.
Complex conjugation acts on paths between cusps by `α ↦ −α`
(`conj_cuspIntegral`: `conj ∫_α^β f = −∫_{−α}^{−β} f`, for all cusps, through the reflection
`(a b; c d) ↦ (a −b; −c d)` of `GL(2, ℚ)`), and `∫₀^{−a/m} f = ∫₀^{1−a/m} f` by the translation
`z ↦ z + 1`. Reindexing `a ↦ −a` gives `conj S = −χ(−1) S`. So `S` lies in `Λ_f ∩ iℝ = ℤ·5I₀` when
`χ` is even and in `Λ_f ∩ ℝ = ℤ·(5I₀ + 2w)` when `χ` is odd; both intersections use
`Re w ≠ 0`. Finally `|g(χ)| = √m` (Mathlib's `norm_gaussSum_stdAddChar`).

Numerically (`scripts/numerics/level11_twists.py`, 22 characters) `n = 5` for the even
characters with `L ≠ 0` (`m = 5, 12, 37`), `n = 1` for the odd ones, and `L = 0` exactly when
`χ(−11) = −1` (root number `−1`, not proved here).

This is the classical integrality of twisted `L`-values through modular symbols (Birch; Manin,
*Parabolic points and zeta functions of modular curves*, 1972; Mazur–Tate–Teitelbaum, 1986),
here for one curve.

Part of S35(j) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate

namespace TauTrack.Manin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## Complex conjugation on paths between arbitrary cusps -/

section Reflection

/-- `ε = diag(−1, 1)`, acting on cusps by `α ↦ −α`. -/
noncomputable def εGL : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two])

theorem coe_εGL : (εGL : Matrix (Fin 2) (Fin 2) ℚ) = !![(-1 : ℚ), 0; 0, 1] := rfl

theorem εGL_smul_some (q : ℚ) : εGL • (q : OnePoint ℚ) = ((-q : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite]
  simp [coe_εGL]

theorem εGL_smul_zero : εGL • 𝟎 = 𝟎 := by
  rw [εGL_smul_some, neg_zero]

theorem εGL_smul_infty : εGL • (∞ : OnePoint ℚ) = ∞ := by
  rw [smul_infty_eq_ite]
  simp [coe_εGL]

/-- The reflection `ε g ε = (a −b; −c d)` of `g = (a b; c d)`. -/
noncomputable def reflGL (g : GL (Fin 2) ℚ) : GL (Fin 2) ℚ := εGL * g * εGL

theorem coe_reflGL (g : GL (Fin 2) ℚ) :
    (reflGL g : Matrix (Fin 2) (Fin 2) ℚ) = !![g 0 0, -g 0 1; -g 1 0, g 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflGL, coe_εGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem det_reflGL (g : GL (Fin 2) ℚ) :
    (reflGL g : Matrix (Fin 2) (Fin 2) ℚ).det = (g : Matrix (Fin 2) (Fin 2) ℚ).det := by
  rw [coe_reflGL, Matrix.det_fin_two_of, Matrix.det_fin_two]
  ring

theorem reflGL_smul (g : GL (Fin 2) ℚ) {α : OnePoint ℚ} (hα : εGL • α = α) :
    reflGL g • α = εGL • g • α := by
  rw [reflGL, mul_smul, mul_smul, hα]

/-- On the imaginary axis the reflected integrand is the conjugate one, for any `g ∈ GL(2, ℚ)`
with positive determinant. -/
theorem slash_reflGL_I_mul {g : GL (Fin 2) ℚ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det)
    {t : ℝ} (ht : 0 < t) :
    resToImagAxis (⇑eta11Form ∣[(2 : ℤ)] reflGL g) t =
      conj (resToImagAxis (⇑eta11Form ∣[(2 : ℤ)] g) t) := by
  have hg' : 0 < (reflGL g : Matrix (Fin 2) (Fin 2) ℚ).det := by rwa [det_reflGL]
  rw [resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
    ModularForm.rat_slash_apply_of_det_pos 2 hg', ModularForm.rat_slash_apply_of_det_pos 2 hg]
  set τ : ℍ := ⟨I * t, by simpa using ht⟩
  have hτ : (τ : ℂ) = I * t := rfl
  have hdet : ∀ h : GL (Fin 2) ℚ,
      ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) h).det : ℝ) =
        (((h : Matrix (Fin 2) (Fin 2) ℚ).det : ℚ) : ℝ) := by
    intro h
    simp [Matrix.det_fin_two]
  have hpos : ∀ h : GL (Fin 2) ℚ, 0 < (h : Matrix (Fin 2) (Fin 2) ℚ).det →
      0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) h).det : ℝ) := by
    intro h hh
    rw [hdet]
    exact_mod_cast hh
  have hR := hpos _ hg'
  have hG := hpos _ hg
  rw [map_mul, map_mul, map_zpow₀]
  congr 1
  congr 1
  · apply eta11Form_neg_conj
    rw [UpperHalfPlane.coe_smul_of_det_pos hR, UpperHalfPlane.coe_smul_of_det_pos hG]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
      coe_reflGL, hτ]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, map_div₀, map_add, map_mul, conj_ofReal,
      conj_I, map_neg, ← neg_div]
    congr 1 <;> push_cast <;> ring
  · rw [conj_ofReal, hdet, hdet, det_reflGL]
  · rw [map_zpow₀]
    congr 1
    simp only [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply, coe_reflGL, hτ]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, map_add, map_mul, conj_ofReal, conj_I,
      eq_ratCast]
    push_cast
    ring

theorem cuspIntegral_self' (F : ℍ → ℂ) (a : OnePoint ℚ) : cuspIntegral F a a = 0 := by
  have := cuspIntegral_symm F a a
  linear_combination (1 / 2 : ℂ) * this

/-- **Complex conjugation on paths between cusps**: `conj ∫_α^β f = −∫_{−α}^{−β} f` for all
cusps `α, β`. -/
theorem conj_cuspIntegral (α β : OnePoint ℚ) :
    conj (cuspIntegral eta11Form α β) = -cuspIntegral eta11Form (εGL • α) (εGL • β) := by
  rcases eq_or_ne α β with rfl | hab
  · simp
  obtain ⟨g, hdet, rfl, rfl⟩ := OnePoint.exists_smul_zero_infty_eq hab
  have hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det := by rw [hdet]; exact one_pos
  have hg' : 0 < (reflGL g : Matrix (Fin 2) (Fin 2) ℚ).det := by rwa [det_reflGL]
  rw [← reflGL_smul g εGL_smul_zero, ← reflGL_smul g εGL_smul_infty,
    cuspIntegral_smul_zero_smul_infty _ hg, cuspIntegral_smul_zero_smul_infty _ hg',
    Matrix.GeneralLinearGroup.geodesicIntegral_def,
    Matrix.GeneralLinearGroup.geodesicIntegral_def, map_mul, conj_I, ← integral_conj,
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ (slash_reflGL_I_mul hg ht).symm]
  ring

/-- `∫₀^{x+1} f = ∫₀^x f`: the translation `z ↦ z + 1` lies in `Γ₀(11)` and `∫₀^1 f = 0`. -/
theorem cuspIntegral_zero_add_one (x : ℚ) :
    cuspIntegral eta11Form 𝟎 ((x + 1 : ℚ) : OnePoint ℚ) =
      cuspIntegral eta11Form 𝟎 (x : OnePoint ℚ) := by
  have hT : mk2 1 1 0 1 (by ring) ∈ Gamma0 11 := mem_Gamma0_of_dvd (by simp)
  have h0 : mapGL ℚ (mk2 1 1 0 1 (by ring)) • 𝟎 = ((1 : ℚ) : OnePoint ℚ) := by
    rw [mapGL_smul_zero']
    norm_num
  have hx : mapGL ℚ (mk2 1 1 0 1 (by ring)) • (x : OnePoint ℚ) = ((x + 1 : ℚ) : OnePoint ℚ) := by
    rw [smul_some_eq_ite, mapGL_apply, mapGL_apply, mapGL_apply, mapGL_apply]
    simp
  have hper : cuspIntegral eta11Form 𝟎 ((1 : ℚ) : OnePoint ℚ) = 0 := by
    rw [← h0, cuspIntegral_smul_self hT, period11, mapGL_smul_infty']
    simp
  rw [← cuspIntegral_add_adjacent' (Γ := Γ₁₁) eta11Form 𝟎 ((1 : ℚ) : OnePoint ℚ), hper, zero_add,
    ← h0, ← hx, cuspIntegral_mapGL_smul hT]

end Reflection

/-! ## Conjugating the Birch–Manin sum -/

section Sum

variable {m : ℕ} [NeZero m]

/-- `conj ∫₀^{a/m} f = −∫₀^{(−a)/m} f`, with `(−a)/m` read as `cuspOf (−a) ∈ [0, 1)`. -/
theorem conj_cuspIntegral_cuspOf (a : ZMod m) :
    conj (cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ)) =
      -cuspIntegral eta11Form 𝟎 ((cuspOf (-a) : ℚ) : OnePoint ℚ) := by
  rw [conj_cuspIntegral, εGL_smul_zero, εGL_smul_some]
  congr 1
  rcases eq_or_ne a 0 with rfl | ha
  · simp [cuspOf]
  · have : NeZero a := ⟨ha⟩
    have hc : cuspOf (-a) = -cuspOf a + 1 := by
      simp only [cuspOf]
      rw [ZMod.val_neg_of_ne_zero a]
      have hlt : a.val ≤ m := (ZMod.val_lt a).le
      have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      rw [Nat.cast_sub hlt]
      field_simp
      ring
    rw [hc, cuspIntegral_zero_add_one]

/-- **`conj S = −χ(−1) S`** for the Birch–Manin sum `S = ∑_a χ(a) ∫₀^{a/m} f` of a real
character. -/
theorem conj_birchSum (ψ : DirichletCharacter ℂ m) (hreal : ∀ a, conj (ψ a) = ψ a) :
    conj (∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ)) =
      -ψ (-1) * ∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) := by
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod m)) _ _ fun a ↦ ?_
  rw [map_mul, hreal, conj_cuspIntegral_cuspOf, Equiv.neg_apply]
  have h : ψ (-1) * ψ (-a) = ψ a := by rw [← map_mul, neg_one_mul, neg_neg]
  linear_combination (cuspIntegral eta11Form 𝟎 ((cuspOf (-a) : ℚ) : OnePoint ℚ)) * h

end Sum

/-! ## The real and imaginary lines of `Λ_f` -/

section Lines

/-- `Λ_f ∩ iℝ = ℤ·5I₀`. -/
theorem exists_eq_of_mem_of_re_eq_zero {z : ℂ} (hz : z ∈ periodLattice11) (hre : z.re = 0) :
    ∃ n : ℤ, z = n * (5 * cuspIntegral eta11Form 𝟎 ∞) := by
  rw [periodLattice11_eq, AddSubgroup.mem_sup] at hz
  obtain ⟨y, hy, y', hy', rfl⟩ := hz
  obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy'
  have hb : (b : ℝ) * (x 3).re = 0 := by
    have := hre
    simp only [zsmul_eq_mul, add_re, mul_re, intCast_re, intCast_im, cuspIntegral_zero_infty_eq]
      at this
    simpa using this
  have hb0 : b = 0 := by
    exact_mod_cast (mul_eq_zero.mp hb).resolve_right re_x_three_ne_zero
  exact ⟨a, by simp [hb0, zsmul_eq_mul]⟩

/-- `Λ_f ∩ ℝ = ℤ·(5I₀ + 2w)`. -/
theorem exists_eq_of_mem_of_im_eq_zero {z : ℂ} (hz : z ∈ periodLattice11) (him : z.im = 0) :
    ∃ n : ℤ, z = n * (5 * cuspIntegral eta11Form 𝟎 ∞ + 2 * x 3) := by
  rw [periodLattice11_eq, AddSubgroup.mem_sup] at hz
  obtain ⟨y, hy, y', hy', rfl⟩ := hz
  obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy'
  have hab : ((b - 2 * a : ℤ) : ℝ) * κ = 0 := by
    have := him
    simp only [zsmul_eq_mul, add_im, mul_im, intCast_re, intCast_im, cuspIntegral_zero_infty_eq,
      im_x_three] at this
    push_cast
    simp at this
    linear_combination (-2 / 5 : ℝ) * this
  have hb : b = 2 * a := by
    have := (mul_eq_zero.mp hab).resolve_right κ_pos.ne'
    have : b - 2 * a = 0 := by exact_mod_cast this
    omega
  exact ⟨a, by rw [hb]; simp only [zsmul_eq_mul]; push_cast; ring⟩

end Lines

/-! ## Integrality -/

section Integrality

/-- **`L(f, 1) = 2πκ`**: Mathlib's `L`-function of `f` at `s = 1`, through TauCeti's
`cuspIntegral_mul_pow_zero_infty_eq_L` (`I₀ = L(f, 1)/(−2πi)`). -/
theorem L_eta11Form_one : ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form 1 = 2 * π * κ := by
  have h := TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L (by norm_num : (0 : ℤ) < 2) eta11Form 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    Nat.cast_zero] at h
  have h' : cuspIntegral eta11Form 𝟎 ∞ = cuspIntegral (fun τ ↦ eta11Form τ) 𝟎 ∞ := rfl
  rw [← h', cuspIntegral_zero_infty_eq] at h
  have hc : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp at h
  linear_combination h - (2 * (π : ℂ) * (κ : ℂ)) * I_sq

variable {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m)

omit [NeZero m] in
theorem inv_eq_self_of_sq_eq_one (hψ2 : ψ ^ 2 = 1) : ψ⁻¹ = ψ :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_two, hψ2])

/-- A quadratic character takes the values `0, ±1`. -/
theorem apply_mem_of_sq_eq_one (hψ2 : ψ ^ 2 = 1) (a : ZMod m) :
    ψ a = 0 ∨ ψ a = 1 ∨ ψ a = -1 := by
  by_cases ha : IsUnit a
  · have h : ψ a * ψ a = 1 := by
      have := congrArg (fun χ : DirichletCharacter ℂ m ↦ χ a) hψ2
      simpa [pow_two, MulChar.mul_apply, MulChar.one_apply ha] using this
    exact Or.inr (mul_self_eq_one_iff.mp h)
  · exact Or.inl (MulChar.map_nonunit ψ ha)

theorem conj_apply_of_sq_eq_one (hψ2 : ψ ^ 2 = 1) (a : ZMod m) : conj (ψ a) = ψ a := by
  rcases apply_mem_of_sq_eq_one ψ hψ2 a with h | h | h <;> simp [h]

theorem exists_int_of_sq_eq_one (hψ2 : ψ ^ 2 = 1) (a : ZMod m) : ∃ n : ℤ, ψ a = n := by
  rcases apply_mem_of_sq_eq_one ψ hψ2 a with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

/-- The Birch–Manin sum of a quadratic character, with `g(ψ) L(f ⊗ ψ, 1) = 2πi S`. -/
theorem gaussSum_mul_twistL_birchSum (hψ : ψ.IsPrimitive) (hψ1 : ψ ≠ 1) (hψ2 : ψ ^ 2 = 1) :
    gaussSum ψ ZMod.stdAddChar * twistL ψ = 2 * π * I *
      ∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) := by
  have h := gaussSum_mul_twistL_eq hψ hψ1
  rwa [inv_eq_self_of_sq_eq_one ψ hψ2] at h

theorem birchSum_mem (hψ : ψ.IsPrimitive) (hψ1 : ψ ≠ 1) (hψ2 : ψ ^ 2 = 1)
    (hm : Nat.Coprime m 11) :
    ∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) ∈
      periodLattice11 := by
  obtain ⟨l, hl, heq⟩ := gaussSum_mul_twistL_mem hψ hψ1 hm (exists_int_of_sq_eq_one ψ hψ2)
  rw [inv_eq_self_of_sq_eq_one ψ hψ2, gaussSum_mul_twistL_birchSum ψ hψ hψ1 hψ2] at heq
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rwa [mul_left_cancel₀ h2 heq]

/-- `|L(f ⊗ ψ, 1)| √m = 2π |S|`. -/
theorem norm_twistL_mul_sqrt (hψ : ψ.IsPrimitive) (hψ1 : ψ ≠ 1) (hψ2 : ψ ^ 2 = 1) :
    ‖twistL ψ‖ * √m =
      2 * π * ‖∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ)‖ := by
  have h := congrArg norm (gaussSum_mul_twistL_birchSum ψ hψ hψ1 hψ2)
  rw [norm_mul, DirichletCharacter.norm_gaussSum_stdAddChar hψ] at h
  rw [mul_comm, h]
  simp [abs_of_pos Real.pi_pos]

/-- **Even quadratic twists**: `|L(f ⊗ ψ, 1)| √m = n · 5 L(f, 1)` for some `n ∈ ℕ`, where
`5 L(f, 1) = 10πκ = Ω⁺`. -/
theorem norm_twistL_mul_sqrt_even (hψ : ψ.IsPrimitive) (hψ1 : ψ ≠ 1) (hψ2 : ψ ^ 2 = 1)
    (hm : Nat.Coprime m 11) (heven : ψ (-1) = 1) :
    ∃ n : ℕ, ‖twistL ψ‖ * √m = n * (5 * (2 * π * κ)) := by
  set S := ∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ)
  have hc := conj_birchSum ψ (conj_apply_of_sq_eq_one ψ hψ2)
  rw [heven] at hc
  have hre : S.re = 0 := by
    have := congrArg Complex.re hc
    simp only [conj_re, neg_mul, one_mul, neg_re] at this
    linarith
  obtain ⟨n, hn⟩ := exists_eq_of_mem_of_re_eq_zero (birchSum_mem ψ hψ hψ1 hψ2 hm) hre
  refine ⟨n.natAbs, ?_⟩
  rw [norm_twistL_mul_sqrt ψ hψ hψ1 hψ2]
  change 2 * π * ‖S‖ = _
  rw [show S = (n : ℂ) * (5 * cuspIntegral eta11Form 𝟎 ∞) from hn, norm_mul, norm_mul,
    cuspIntegral_zero_infty_eq, norm_mul, norm_I, Complex.norm_real,
    Real.norm_of_nonneg κ_pos.le, Complex.norm_intCast, Nat.cast_natAbs]
  push_cast
  simp
  ring

/-- **Odd quadratic twists**: `|L(f ⊗ ψ, 1)| √m = n · 4π |Re w|` for some `n ∈ ℕ`. -/
theorem norm_twistL_mul_sqrt_odd (hψ : ψ.IsPrimitive) (hψ1 : ψ ≠ 1) (hψ2 : ψ ^ 2 = 1)
    (hm : Nat.Coprime m 11) (hodd : ψ (-1) = -1) :
    ∃ n : ℕ, ‖twistL ψ‖ * √m = n * (4 * π * |(x 3).re|) := by
  set S := ∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ)
  have hc := conj_birchSum ψ (conj_apply_of_sq_eq_one ψ hψ2)
  rw [hodd] at hc
  have him : S.im = 0 := by
    have := congrArg Complex.im hc
    simp only [conj_im, neg_neg, one_mul] at this
    linarith
  obtain ⟨n, hn⟩ := exists_eq_of_mem_of_im_eq_zero (birchSum_mem ψ hψ hψ1 hψ2 hm) him
  refine ⟨n.natAbs, ?_⟩
  rw [norm_twistL_mul_sqrt ψ hψ hψ1 hψ2]
  change 2 * π * ‖S‖ = _
  rw [show S = (n : ℂ) * (5 * cuspIntegral eta11Form 𝟎 ∞ + 2 * x 3) from hn,
    five_mul_add_two_mul_x_three, norm_mul, norm_mul, Complex.norm_intCast,
    Complex.norm_real, Nat.cast_natAbs]
  push_cast
  simp [Real.norm_eq_abs]
  ring

end Integrality

end TauTrack.Manin
