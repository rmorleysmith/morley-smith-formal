module

public import TauTrack.SiegelEisenstein.LagrangianPetersson
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke

/-!
# S5b: the Petersson product of the Hecke kernel is a Hecke operator

For a level-one cusp form `f = Σ aₘ qᵐ` of weight `κ > 6`, `x ≠ 0` and `w ∈ ℍ`
(`petersson_heckeKernel_hecke`):

**`∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{f(z)} y^κ dμ = C_κ Σ_{ge = |x|} μ(g) g^{−κ} (e²)^{1−κ} (T_{e²} f^ρ)(w)`**,

with `C_κ = 2(−2πi)^κ Γ(κ − 1)/((κ − 1)!(4π)^{κ−1})`, `f^ρ(τ) = Σ \overline{aₘ} e(mτ)` (`fRho`) and
`T_n` TauCeti's level-one Hecke slash sum `heckeSlashLevelOne` (`heckeSlashNat` puts the `NeZero`
instance inside, so it can sit under a divisor sum). This is Zagier's computation (1977, §5) of the
Petersson product of his kernel `ω_n`, done for the primitive kernel of the Plücker sum.

The steps:

* `petersson_heckeKernel_slash`: S5's series is `C_κ Σ_{(a, b₀)} a^{−κ} f^ρ((dw + b₀)/a)` over the seeds,
  the factor `m^{κ−1}` of the seed coefficients cancelling `(4πm)^{1−κ}`.
* `heckeSlashLevelOne_apply`: TauCeti's `Tₙ`, evaluated, is `n^{k−1} Σ_{a ∣ n} Σ_{b < a} a^{−k} H((dw + b)/a)`
  (`d = n/a`) for any function `H`; `slash_apply_upperTri` is the slash by a rational `(a b; 0 d)`.
* `sum_hermiteIdx_eq_sum_primHermiteIdx`: **the content fibration**. The matrices `(a 0; b d)` of
  determinant `x²` with `gcd(a, b, d) = g` are `g` times the primitive ones of determinant `(x/g)²`
  (`hermiteIdx`, `primHermiteIdx` over `ℕ`); `gcd_dvd_of_sq`: `g² ∣ x²` forces `g ∣ x`.
* `primHermiteIdx_moebius`: Möbius inversion of the content (`sum_eq_iff_sum_mul_moebius_eq`).
* `sum_seedIndex_eq`: S3b's seed index over `ℤ` is `primHermiteIdx` over `ℕ` (`isPrimMat_nat_iff`).
* `petersson_heckeKernel_eigen`: **for a Hecke eigenform with real coefficients**, `Tₙ f = ε(n) f`,
  the product is `C_κ (Σ_{ge = |x|} μ(g) g^{−κ} (e²)^{1−κ} ε(e²)) f(w)`. The bracket is S6's
  `primAF F |x|` (`SiegelEisenstein/HeckeKernelTwelve.lean`, `primAF_twelve` at weight twelve).

## Status (29 Nov 2026)

Done: S5b for every level-one cusp form and every `x ≠ 0`, and the eigenform form. Open: the general
weight needs the reality of newform coefficients (true: Hecke operators are self-adjoint; the corpus has
`Haberland/HeckeSelfAdjoint.lean`, not yet joined to TauCeti's `Newform`) to apply
`petersson_heckeKernel_eigen` to each element of TauCeti's eigenbasis; with it, the full spectral
expansion `K_{κ,x²} = C_κ Σ_F primAF F |x| · F ⊗ F/⟨F, F⟩` follows from the orthonormal basis
`exists_peterssonOrthonormalBasis_eigenformAwayFromLevel`. At weight twelve `S₁₂ = ℂΔ`, and that is
done (`SiegelEisenstein/HeckeKernelTwelve.lean`).
-/

@[expose] public section

open Matrix UpperHalfPlane
open scoped MatrixGroups Nat ModularForm

namespace TauTrack.Siegel


/-- `f^ρ(τ) = Σ \overline{a_m} e(mτ)`, which is `\overline{f(−\bar τ)}` on `ℍ`. -/
noncomputable def fRho {κ : ℕ} (f : CuspForm 𝒮ℒ (κ : ℤ)) (τ : ℂ) : ℂ :=
  ∑' m : ℕ, (starRingEnd ℂ) ((qExpansion 1 f).coeff m) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ m

theorem im_div_pos {a d : ℤ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) (w : ℍ) :
    0 < (((d : ℂ) * w + b) / a).im := by
  have him : (((d : ℂ) * (w : ℂ) + b) / a).im = (d : ℝ) / a * w.im := by
    rw [show ((d : ℂ) * (w : ℂ) + b) / a = ((((d : ℝ) / a : ℝ)) : ℂ) * w + (((b : ℝ) / a : ℝ) : ℂ) by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast; field_simp, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    rfl
  rw [him]
  exact mul_pos (div_pos (by exact_mod_cast hd) (by exact_mod_cast ha)) w.im_pos

theorem norm_exp_two_pi_I (τ : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = Real.exp (-(2 * Real.pi * τ.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem summable_fRho_term {κ : ℕ} (f : CuspForm 𝒮ℒ (κ : ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℕ ↦ (starRingEnd ℂ) ((qExpansion 1 f).coeff m) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ m := by
  refine Summable.of_norm ((cusp_summable_exp f hτ).congr fun m ↦ ?_)
  rw [norm_mul, Complex.norm_conj, norm_pow, norm_exp_two_pi_I, ← Real.exp_natCast_mul]
  ring_nf

/-- **S5b(i): the Petersson product as a primitive Hecke sum of `f^ρ`**:
`∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{f(z)} y^κ dμ = C_κ Σ_{(a, b₀)} a^{−κ} f^ρ((dw + b₀)/a)`,
the sum over the seeds, `d = x²/a`, and `C_κ` the constant of `petersson_heckeKernel_one`. -/
theorem petersson_heckeKernel_slash {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    (f : CuspForm 𝒮ℒ (κ : ℤ)) (w : ℍ) :
    ∫ z in ModularGroup.fdo, heckeKernel κ (x ^ 2) z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ =
      2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
        (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) *
        ∑ p ∈ seedIndex (x ^ 2), (p.1 : ℂ) ^ (-(κ : ℤ)) *
          fRho f ((((x ^ 2 / p.1 : ℤ) : ℂ) * w + p.2) / p.1) := by
  have hn : 0 < x ^ 2 := by positivity
  rw [petersson_heckeKernel hκ hx f w]
  have hs : ∀ p ∈ seedIndex (x ^ 2), Summable fun m : ℕ ↦ (p.1 : ℂ) ^ (-(κ : ℤ)) *
      ((starRingEnd ℂ) ((qExpansion 1 f).coeff m) * seedPhase (x ^ 2) w p ^ m) := by
    intro p hp
    obtain ⟨h1, h2, -, -, -⟩ := (mem_seedIndex hn).1 hp
    exact (summable_fRho_term f (im_div_pos h1 (Int.ediv_pos_of_pos_of_dvd hn h1.le h2) p.2 w)).mul_left _
  have key : ∑ p ∈ seedIndex (x ^ 2), (p.1 : ℂ) ^ (-(κ : ℤ)) *
        fRho f ((((x ^ 2 / p.1 : ℤ) : ℂ) * w + p.2) / p.1) =
      ∑' m : ℕ, ∑ p ∈ seedIndex (x ^ 2), (p.1 : ℂ) ^ (-(κ : ℤ)) *
        ((starRingEnd ℂ) ((qExpansion 1 f).coeff m) * seedPhase (x ^ 2) w p ^ m) := by
    rw [Summable.tsum_finsetSum hs]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fRho, ← tsum_mul_left]
    rfl
  rw [key, ← tsum_mul_left (a := (2 : ℂ)), ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cusp_coeff_zero f]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (1 / (4 * Real.pi * m)) ^ ((κ : ℝ) - 1) =
      (1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * ((m : ℝ) ^ (κ - 1))⁻¹ := by
    have hmk : (m : ℝ) ^ ((κ : ℝ) - 1) = (m : ℝ) ^ (κ - 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast [show 1 ≤ κ by omega]; ring
    rw [show 1 / (4 * Real.pi * m) = (1 / (4 * Real.pi)) * (m : ℝ)⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hm'.le, hmk]
  have hmc : ((m : ℂ)) ^ (κ - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
  rw [seedCoeff, hr, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [seedPhase]
  push_cast
  field_simp



theorem det_upperTri_pos {g : GL (Fin 2) ℚ} {a d : ℕ} {b : ℚ} (ha : 0 < a) (hd : 0 < d)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![(a : ℚ), b; 0, (d : ℚ)]) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det := by
  rw [hg, Matrix.det_fin_two_of]; simp; positivity

theorem coe_smul_upperTri {g : GL (Fin 2) ℚ} {a d : ℕ} {b : ℚ} (ha : 0 < a) (hd : 0 < d)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![(a : ℚ), b; 0, (d : ℚ)]) (τ : ℍ) :
    ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g • τ : ℍ) : ℂ) = ((a : ℂ) * τ + b) / d := by
  rw [UpperHalfPlane.coe_smul_of_det_pos
    (ModularForm.det_map_ratCast_pos (det_upperTri_pos ha hd hg))]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, hg]

theorem slash_apply_upperTri (k : ℤ) {g : GL (Fin 2) ℚ} {a d : ℕ} {b : ℚ} (ha : 0 < a) (hd : 0 < d)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![(a : ℚ), b; 0, (d : ℚ)]) (H : ℂ → ℂ) (τ : ℍ) :
    ((fun z : ℍ ↦ H z) ∣[k] g) τ =
      ((a * d : ℕ) : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k) * H (((a : ℂ) * τ + b) / d) := by
  rw [ModularForm.rat_slash_apply_of_det_pos k (det_upperTri_pos ha hd hg), coe_smul_upperTri ha hd hg]
  have hdet : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g).det : ℝ) = ((a * d : ℕ) : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_map_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, hg, Matrix.det_fin_two_of]
    simp
  have hden : denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) τ = (d : ℂ) := by
    simp [UpperHalfPlane.denom, hg]
  rw [hdet, hden, abs_of_nonneg (Nat.cast_nonneg _), Complex.ofReal_natCast]
  ring

/-- **The level-one Hecke slash sum, evaluated**: `(Tₙ H)(τ) = n^{k−1} Σ_{a ∣ n} Σ_{b < a} a^{−k}
H((dτ + b)/a)`, `d = n/a`, for any function `H` (here on `ℂ`, restricted to `ℍ`). -/
theorem heckeSlashLevelOne_apply (k : ℤ) (n : ℕ) [NeZero n] (H : ℂ → ℂ) (τ : ℍ) :
    TauCeti.heckeSlashLevelOne k n (fun z : ℍ ↦ H z) τ = (n : ℂ) ^ (k - 1) *
      ∑ a ∈ n.divisors, ∑ b ∈ Finset.range a,
        (a : ℂ) ^ (-k) * H ((((n / a : ℕ) : ℂ) * τ + b) / a) := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
  rw [TauCeti.heckeSlashLevelOne_def, Finset.sum_apply,
    ← (FixedDetMatrices.repsEquiv hn).symm.sum_comp, Fintype.sum_sigma, Finset.mul_sum]
  set F : ℕ → ℕ → ℂ := fun d a ↦ (n : ℂ) ^ (k - 1) *
    ∑ b ∈ Finset.range a, (a : ℂ) ^ (-k) * H ((((d : ℕ) : ℂ) * τ + b) / a) with hF
  have h (x : ↥(n : ℤ).natAbs.divisorsAntidiagonal) :
      ∑ y : Fin x.val.2, ((fun z : ℍ ↦ H z) ∣[k] FixedDetMatrices.toGL hn
        ((FixedDetMatrices.repsEquiv hn).symm ⟨x, y⟩).val) τ = F x.val.1 x.val.2 := by
    have hx : x.1.1 * x.1.2 = n := by
      have := (Nat.mem_divisorsAntidiagonal.1 x.2).1
      simpa using this
    have ha : 0 < x.1.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal x.2)
    have hd : 0 < x.1.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal x.2)
    rw [hF]; beta_reduce; rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_congr _ _ fun y ↦ ?_
    have hg : ((FixedDetMatrices.toGL hn ((FixedDetMatrices.repsEquiv hn).symm ⟨x, y⟩).val :
        GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
          !![(x.1.1 : ℚ), ((y : ℕ) : ℚ); 0, (x.1.2 : ℚ)] := by
      rw [FixedDetMatrices.coe_toGL, FixedDetMatrices.coe_repsEquiv_symm_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Int.sign_natCast_of_ne_zero (NeZero.ne n)]
    rw [slash_apply_upperTri k ha hd hg, hx]
    push_cast
    ring
  rw [Fintype.sum_congr _ _ h, Finset.sum_coe_sort (n : ℤ).natAbs.divisorsAntidiagonal
    fun p ↦ F p.1 p.2, Int.natAbs_natCast, Nat.sum_divisorsAntidiagonal' F]



/-- The index pairs `(a, b)`, `a ∣ n`, `0 ≤ b < a`, of the matrices `(a 0; b d)` of determinant `n`
in lower-triangular Hermite form. -/
def hermiteIdx (n : ℕ) : Finset (ℕ × ℕ) := (n.divisors ×ˢ Finset.range n).filter fun p ↦ p.2 < p.1

/-- The primitive ones, `gcd(a, b, d) = 1`. -/
def primHermiteIdx (n : ℕ) : Finset (ℕ × ℕ) :=
  (hermiteIdx n).filter fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) (n / p.1) = 1

/-- The summand `a^{−κ} H((dw + b)/a)`, `d = n/a`. -/
noncomputable def hermiteTerm (κ : ℕ) (H : ℂ → ℂ) (w : ℂ) (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  (p.1 : ℂ) ^ (-(κ : ℤ)) * H ((((n / p.1 : ℕ) : ℂ) * w + p.2) / p.1)

theorem mem_hermiteIdx {n : ℕ} (hn : n ≠ 0) {p : ℕ × ℕ} :
    p ∈ hermiteIdx n ↔ p.1 ∣ n ∧ p.2 < p.1 := by
  simp only [hermiteIdx, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h, -⟩, -⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨⟨⟨h, hn⟩, h2.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)⟩, h2⟩

theorem sum_hermiteIdx {n : ℕ} (hn : n ≠ 0) (F : ℕ × ℕ → ℂ) :
    ∑ p ∈ hermiteIdx n, F p = ∑ a ∈ n.divisors, ∑ b ∈ Finset.range a, F (a, b) := by
  rw [hermiteIdx, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hle : a ≤ n := Nat.divisor_le ha
  rw [← Finset.sum_filter]
  congr 1
  ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- `gcd(a, b, n/a)` divides `x` when `n = x²` and `a ∣ n`. -/
theorem gcd_dvd_of_sq {x a b : ℕ} (ha : a ∣ x ^ 2) :
    Nat.gcd (Nat.gcd a b) (x ^ 2 / a) ∣ x := by
  set g := Nat.gcd (Nat.gcd a b) (x ^ 2 / a)
  have h1 : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have h2 : g ∣ x ^ 2 / a := Nat.gcd_dvd_right _ _
  have : g ^ 2 ∣ x ^ 2 := by
    rw [sq, ← Nat.mul_div_cancel' ha]; exact Nat.mul_dvd_mul h1 h2
  exact (Nat.pow_dvd_pow_iff two_ne_zero).1 this

theorem div_scale {g a y : ℕ} (hg : 0 < g) (ha : a ∣ y ^ 2) :
    (g * y) ^ 2 / (g * a) = g * (y ^ 2 / a) := by
  obtain ⟨c, hc⟩ := ha
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp
  rw [hc, show (g * y) ^ 2 = (g * a) * (g * c) by rw [mul_pow, hc]; ring,
    Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ ha0]

theorem gcd_scale {g a b y : ℕ} (hg : 0 < g) (ha : a ∣ y ^ 2) :
    Nat.gcd (Nat.gcd (g * a) (g * b)) ((g * y) ^ 2 / (g * a)) =
      g * Nat.gcd (Nat.gcd a b) (y ^ 2 / a) := by
  rw [div_scale hg ha, Nat.gcd_mul_left, Nat.gcd_mul_left]

/-- **The fibres of `gcd(a, b, d)`**: the matrices of determinant `x²` with content `g` are `g`
times the primitive ones of determinant `(x/g)²`. -/
theorem sum_hermiteIdx_eq_sum_primHermiteIdx (κ : ℕ) (H : ℂ → ℂ) (w : ℂ) {x : ℕ} (hx : 0 < x) :
    ∑ p ∈ hermiteIdx (x ^ 2), hermiteTerm κ H w (x ^ 2) p =
      ∑ g ∈ x.divisors, (g : ℂ) ^ (-(κ : ℤ)) *
        ∑ q ∈ primHermiteIdx ((x / g) ^ 2), hermiteTerm κ H w ((x / g) ^ 2) q := by
  have hn : x ^ 2 ≠ 0 := by positivity
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) (x ^ 2 / p.1))
    (t := x.divisors) fun p hp ↦ Nat.mem_divisors.2 ⟨gcd_dvd_of_sq ((mem_hermiteIdx hn).1 hp).1, hx.ne'⟩]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  obtain ⟨⟨y, rfl⟩, -⟩ := Nat.mem_divisors.1 hg
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  rw [Nat.mul_div_cancel_left _ hg0, Finset.mul_sum]
  have hny : y ^ 2 ≠ 0 := by positivity
  symm
  refine Finset.sum_nbij' (fun q ↦ (g * q.1, g * q.2)) (fun p ↦ (p.1 / g, p.2 / g)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [primHermiteIdx, Finset.mem_filter, mem_hermiteIdx hny] at hq
    obtain ⟨⟨hd, hlt⟩, hpr⟩ := hq
    simp only [Finset.mem_filter, mem_hermiteIdx hn]
    refine ⟨⟨?_, Nat.mul_lt_mul_of_pos_left hlt hg0⟩, ?_⟩
    · rw [mul_pow, sq g]; exact Nat.mul_dvd_mul (dvd_mul_right g g) hd
    · rw [gcd_scale hg0 hd, hpr, mul_one]
  · intro p hp
    simp only [Finset.mem_filter, mem_hermiteIdx hn] at hp
    obtain ⟨⟨hd, hlt⟩, hpr⟩ := hp
    have h1 := (Nat.gcd_dvd_left (Nat.gcd p.1 p.2) ((g * y) ^ 2 / p.1)).trans (Nat.gcd_dvd_left p.1 p.2)
    rw [hpr] at h1
    have h2 := (Nat.gcd_dvd_left (Nat.gcd p.1 p.2) ((g * y) ^ 2 / p.1)).trans (Nat.gcd_dvd_right p.1 p.2)
    rw [hpr] at h2
    have h3 := Nat.gcd_dvd_right (Nat.gcd p.1 p.2) ((g * y) ^ 2 / p.1)
    rw [hpr] at h3
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    obtain ⟨d, hd'⟩ := h3
    have had : a * d = y ^ 2 := by
      have := Nat.div_mul_cancel hd
      rw [hd', ha] at this
      have h' : g ^ 2 * (a * d) = g ^ 2 * y ^ 2 := by rw [← mul_pow, ← this]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h'
    have hay : a ∣ y ^ 2 := ⟨d, had.symm⟩
    simp only [primHermiteIdx, Finset.mem_filter, mem_hermiteIdx hny, ha, hb, Nat.mul_div_cancel_left _ hg0]
    refine ⟨⟨hay, ?_⟩, ?_⟩
    · rw [ha, hb] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    · rw [ha, hb, gcd_scale hg0 hay] at hpr
      exact (Nat.mul_eq_left hg0.ne').1 hpr
  · intro q _
    simp [Nat.mul_div_cancel_left _ hg0]
  · intro p hp
    simp only [Finset.mem_filter, mem_hermiteIdx hn] at hp
    obtain ⟨-, hpr⟩ := hp
    have h1 := (Nat.gcd_dvd_left (Nat.gcd p.1 p.2) ((g * y) ^ 2 / p.1)).trans (Nat.gcd_dvd_left p.1 p.2)
    rw [hpr] at h1
    have h2 := (Nat.gcd_dvd_left (Nat.gcd p.1 p.2) ((g * y) ^ 2 / p.1)).trans (Nat.gcd_dvd_right p.1 p.2)
    rw [hpr] at h2
    ext
    · exact Nat.mul_div_cancel' h1
    · exact Nat.mul_div_cancel' h2
  · intro q hq
    simp only [primHermiteIdx, Finset.mem_filter, mem_hermiteIdx hny] at hq
    obtain ⟨⟨hd, -⟩, -⟩ := hq
    have hq1 : q.1 ≠ 0 := by rintro h; rw [h, zero_dvd_iff] at hd; exact hny hd
    simp only [hermiteTerm, div_scale hg0 hd]
    have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hqc : (q.1 : ℂ) ≠ 0 := by exact_mod_cast hq1
    push_cast
    rw [mul_zpow, show ((g : ℂ) * (((y ^ 2 / q.1 : ℕ) : ℂ)) * w + g * q.2) / (g * q.1) =
      ((((y ^ 2 / q.1 : ℕ) : ℂ)) * w + q.2) / q.1 by field_simp]
    ring


/-! ### The Möbius step and the seed index -/

open ArithmeticFunction in
/-- **Möbius inversion of the content**: the primitive sum at `x²` is
`Σ_{ge = x} μ(g) g^{−κ}` times the full sum at `e²`. -/
theorem primHermiteIdx_moebius (κ : ℕ) (H : ℂ → ℂ) (w : ℂ) {x : ℕ} (hx : 0 < x) :
    ∑ q ∈ primHermiteIdx (x ^ 2), hermiteTerm κ H w (x ^ 2) q =
      ∑ p ∈ x.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) * (p.1 : ℂ) ^ (-(κ : ℤ)) *
        ∑ q ∈ hermiteIdx (p.2 ^ 2), hermiteTerm κ H w (p.2 ^ 2) q := by
  set P : ℕ → ℂ := fun y ↦ (y : ℂ) ^ κ * ∑ q ∈ primHermiteIdx (y ^ 2), hermiteTerm κ H w (y ^ 2) q
  set Q : ℕ → ℂ := fun y ↦ (y : ℂ) ^ κ * ∑ q ∈ hermiteIdx (y ^ 2), hermiteTerm κ H w (y ^ 2) q
  have hPQ : ∀ y > 0, ∑ e ∈ y.divisors, P e = Q y := by
    intro y hy
    simp only [Q]
    rw [sum_hermiteIdx_eq_sum_primHermiteIdx κ H w hy, Finset.mul_sum, ← Nat.sum_div_divisors y P]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    obtain ⟨⟨e, he⟩, -⟩ := Nat.mem_divisors.1 hg
    have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp [he] at hy)
    have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
    simp only [P, he, Nat.mul_div_cancel_left _ hg0]
    push_cast
    rw [mul_pow, _root_.zpow_neg, zpow_natCast]
    field_simp
  have hinv := (sum_eq_iff_sum_mul_moebius_eq (R := ℂ)).1 hPQ x hx
  have hxc : (x : ℂ) ^ κ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
  apply mul_left_cancel₀ hxc
  change P x = _
  rw [← hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := (Nat.mem_divisorsAntidiagonal.1 hp).1
  have hg0 : p.1 ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have hgc : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hg0
  simp only [Q]
  rw [← hp']
  push_cast
  rw [mul_pow, _root_.zpow_neg, zpow_natCast]
  field_simp

/-- The full sum at `n` is `n^{1−κ}` times TauCeti's level-one Hecke slash sum `Tₙ`. -/
theorem hermiteIdx_eq_heckeSlash (κ : ℕ) (H : ℂ → ℂ) (w : ℍ) {n : ℕ} [NeZero n] :
    ∑ q ∈ hermiteIdx n, hermiteTerm κ H w n q =
      (n : ℂ) ^ (1 - (κ : ℤ)) * TauCeti.heckeSlashLevelOne κ n (fun z : ℍ ↦ H z) w := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [heckeSlashLevelOne_apply, sum_hermiteIdx (NeZero.ne n), ← mul_assoc, ← zpow_add₀ hnc]
  simp [hermiteTerm]

theorem isPrimMat_nat_iff (a b d : ℕ) :
    IsPrimMat !![(a : ℤ), 0; (b : ℤ), (d : ℤ)] ↔ Nat.gcd (Nat.gcd a b) d = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  simp only [IsPrimMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, dvd_zero, true_and,
    Int.natCast_dvd_natCast, Nat.dvd_gcd_iff, and_assoc]

/-- The seed index of `x²` (over `ℤ`) is the primitive index of `|x|²` (over `ℕ`). -/
theorem sum_seedIndex_eq (κ : ℕ) (H : ℂ → ℂ) (w : ℂ) {x : ℤ} (hx : x ≠ 0) :
    ∑ p ∈ seedIndex (x ^ 2), (p.1 : ℂ) ^ (-(κ : ℤ)) *
        H ((((x ^ 2 / p.1 : ℤ) : ℂ) * w + p.2) / p.1) =
      ∑ q ∈ primHermiteIdx (x.natAbs ^ 2), hermiteTerm κ H w (x.natAbs ^ 2) q := by
  have hn : (0 : ℤ) < x ^ 2 := by positivity
  have hn' : x.natAbs ^ 2 ≠ 0 := by positivity
  have hsq : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hdiv : ∀ a : ℕ, ((x.natAbs ^ 2 / a : ℕ) : ℤ) = x ^ 2 / a := fun a ↦ by
    rw [Int.natCast_div, hsq]
  refine Finset.sum_nbij' (fun p ↦ (p.1.toNat, p.2.toNat)) (fun q ↦ ((q.1 : ℤ), (q.2 : ℤ)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_seedIndex hn).1 hp
    simp only [primHermiteIdx, Finset.mem_filter, mem_hermiteIdx hn']
    have e1 : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg h1.le
    have e2 : ((p.2.toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg h3
    refine ⟨⟨?_, by omega⟩, ?_⟩
    · rw [← Int.natCast_dvd_natCast, e1, hsq]; exact h2
    · rw [← isPrimMat_nat_iff, e1, e2, hdiv, e1]; exact h5
  · intro q hq
    simp only [primHermiteIdx, Finset.mem_filter, mem_hermiteIdx hn'] at hq
    obtain ⟨⟨h2, h4⟩, h5⟩ := hq
    have hq1 : 0 < q.1 := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_dvd_iff] at h2; exact hn' h2)
    rw [mem_seedIndex hn]
    refine ⟨by dsimp only; exact_mod_cast hq1, ?_, by dsimp only; positivity,
      by dsimp only; exact_mod_cast h4, ?_⟩
    · rw [← hsq]; exact Int.natCast_dvd_natCast.2 h2
    · simp only; rw [← hdiv, isPrimMat_nat_iff]; exact h5
  · intro p hp
    obtain ⟨h1, -, h3, -⟩ := (mem_seedIndex hn).1 hp
    simp [Int.toNat_of_nonneg h1.le, Int.toNat_of_nonneg h3]
  · intro q _
    simp
  · intro p hp
    obtain ⟨h1, -, h3, -⟩ := (mem_seedIndex hn).1 hp
    have e1 : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg h1.le
    have e2 : ((p.2.toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg h3
    have c1 : ((p.1.toNat : ℕ) : ℂ) = (p.1 : ℂ) := by exact_mod_cast e1
    have c2 : ((p.2.toNat : ℕ) : ℂ) = (p.2 : ℂ) := by exact_mod_cast e2
    have c3 : (((x.natAbs ^ 2 / p.1.toNat : ℕ)) : ℂ) = ((x ^ 2 / p.1 : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, hdiv, e1]
    simp only [hermiteTerm, c1, c2, c3]

/-! ### The Petersson product as a Hecke operator -/

/-- TauCeti's `Tₙ` slash sum with the `NeZero` instance discharged inside (`0` at `n = 0`), so that
it can sit under a sum over divisors. -/
noncomputable def heckeSlashNat (k : ℤ) (n : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  if h : n = 0 then 0 else haveI : NeZero n := ⟨h⟩; TauCeti.heckeSlashLevelOne k n f

theorem heckeSlashNat_eq (k : ℤ) (n : ℕ) [NeZero n] (f : ℍ → ℂ) :
    heckeSlashNat k n f = TauCeti.heckeSlashLevelOne k n f := by
  rw [heckeSlashNat, dif_neg (NeZero.ne n)]

open ArithmeticFunction in
/-- **S5b: the Petersson product of the primitive kernel is a Möbius sum of Hecke operators**.
For a level-one cusp form `f` of weight `κ > 6`, `x ≠ 0`, `w ∈ ℍ`,
`∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{f(z)} y^κ dμ = C_κ Σ_{ge = |x|} μ(g) g^{−κ} (e²)^{1−κ} (T_{e²} f^ρ)(w)`,
with `T_{e²}` TauCeti's level-one Hecke slash sum and `f^ρ(τ) = Σ \overline{a_m} e(mτ)`. -/
theorem petersson_heckeKernel_hecke {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    (f : CuspForm 𝒮ℒ (κ : ℤ)) (w : ℍ) :
    ∫ z in ModularGroup.fdo, heckeKernel κ (x ^ 2) z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ =
      2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
        (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) *
        ∑ p ∈ x.natAbs.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) * (p.1 : ℂ) ^ (-(κ : ℤ)) *
          ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (κ : ℤ)) *
            heckeSlashNat κ (p.2 ^ 2) (fun z : ℍ ↦ fRho f z) w := by
  rw [petersson_heckeKernel_slash hκ hx f w, sum_seedIndex_eq κ (fRho f) w hx,
    primHermiteIdx_moebius κ (fRho f) w (Int.natAbs_pos.2 hx)]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have : NeZero (p.2 ^ 2) := ⟨pow_ne_zero _ (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)⟩
  rw [heckeSlashNat_eq, hermiteIdx_eq_heckeSlash]; ring


/-- For real coefficients, `f^ρ = f` on `ℍ`. -/
theorem fRho_eq_of_real {κ : ℕ} (f : CuspForm 𝒮ℒ (κ : ℤ))
    (hreal : ∀ m, (starRingEnd ℂ) ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m) :
    (fun z : ℍ ↦ fRho f z) = ⇑f := by
  funext z
  rw [cusp_qExpansion f z, fRho]
  simp only [hreal]

open ArithmeticFunction in
/-- **S5b for an eigenform**: if `f` has real coefficients and `Tₙ f = ε(n) f` for every `n ≥ 1`
(a normalised Hecke eigenform), then
`∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{f(z)} y^κ dμ = C_κ (Σ_{ge = |x|} μ(g) g^{−κ} (e²)^{1−κ} ε(e²)) f(w)`.
At `κ = 12`, `f = Δ`, `ε = τ`, this is the ratio the script `hecke_kernel_spectral.py` checks
(`predicted_ratio`, times the Petersson norm). -/
theorem petersson_heckeKernel_eigen {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    (f : CuspForm 𝒮ℒ (κ : ℤ))
    (hreal : ∀ m, (starRingEnd ℂ) ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (ε : ℕ → ℂ) (heig : ∀ (n : ℕ) [NeZero n], TauCeti.heckeTCuspLevelOne κ n f = ε n • f)
    (w : ℍ) :
    ∫ z in ModularGroup.fdo, heckeKernel κ (x ^ 2) z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ =
      2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
        (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) *
        (∑ p ∈ x.natAbs.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
          (p.1 : ℂ) ^ (-(κ : ℤ)) * ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (κ : ℤ)) * ε (p.2 ^ 2)) * f w := by
  rw [petersson_heckeKernel_hecke hκ hx f w, fRho_eq_of_real f hreal]
  have hs : ∑ p ∈ x.natAbs.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
      (p.1 : ℂ) ^ (-(κ : ℤ)) * ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (κ : ℤ)) * heckeSlashNat κ (p.2 ^ 2) f w =
      (∑ p ∈ x.natAbs.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
        (p.1 : ℂ) ^ (-(κ : ℤ)) * ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (κ : ℤ)) * ε (p.2 ^ 2)) * f w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have : NeZero (p.2 ^ 2) := ⟨pow_ne_zero _ (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)⟩
    rw [heckeSlashNat_eq, ← TauCeti.coe_heckeTCuspLevelOne, heig, CuspForm.smul_apply, smul_eq_mul]
    ring
  rw [hs]
  ring

end TauTrack.Siegel
