module

public import TauTrack.Manin.Level11Order
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
import Mathlib.Tactic

/-!
# Twisted central values at level 11: Birch's formula and Manin's periods

Let `f(z) = η(z)² η(11z)² = ∑ a(n) qⁿ` and let `χ` be a Dirichlet character modulo `m`. The
**twist** is `f_χ(z) = ∑ χ(n) a(n) qⁿ` (`twist11`), and its central value is

`L(f ⊗ χ, 1) = −2πi ∫₀^{i∞} f_χ(z) dz = 2π ∫₀^∞ f_χ(iy) dy`   (`twistL`).

**Birch's identity** (`gaussSum_mul_twist11`). For `ψ` primitive modulo `m`, with Gauss sum
`g(ψ) = ∑_a ψ(a) e^{2πia/m}` (Mathlib's `gaussSum ψ ZMod.stdAddChar`),

`g(ψ) f_{ψ⁻¹}(z) = ∑_{a mod m} ψ(a) f(z + a/m)`,

because `∑_a ψ(a) e^{2πian/m} = ψ⁻¹(n) g(ψ)` for every `n` (Mathlib's
`gaussSum_mulShift_of_isPrimitive`; this is where primitivity is used). The Gauss sum is nonzero
because `|g(ψ)| = √m` (Mathlib's `norm_gaussSum_stdAddChar`).

**The Birch–Manin formula** (`gaussSum_mul_twistL_eq`). Integrating from `0` to `i∞`, each
translate contributes `∫_{a/m}^{i∞} f`, and for `ψ ≠ 1` the `∫₀^{i∞} f` parts cancel because
`∑_a ψ(a) = 0`:

`g(ψ) L(f ⊗ ψ⁻¹, 1) = 2πi ∑_{a mod m} ψ(a) ∫₀^{a/m} f(z) dz`.

**The values are periods** (`exists_gaussSum_mul_twistL`, `gaussSum_mul_twistL_mem`). If
`gcd(m, 11) = 1`, every cusp `a/m` with `gcd(a, m) = 1` is `Γ₀(11)`-equivalent to `0`, so each
`∫₀^{a/m} f` lies in the period group `Λ_f = ℤ · 5I₀ + ℤ · w` (`periodLattice11_eq`). Hence
`g(ψ) L(f ⊗ ψ⁻¹, 1) ∈ 2πi · ℤ[ψ] Λ_f`, and for a real-valued `ψ` (a quadratic character, for
which `ψ⁻¹ = ψ`), `g(ψ) L(f ⊗ ψ⁻¹, 1) ∈ 2πi Λ_f = ℤ · 5L(f, 1) + ℤ · 2πi w`.

So the twisted central values are, up to the Gauss sum, integer combinations of two periods.
This is the algebraicity of twisted `L`-values (Manin 1972; Shimura), in its simplest case.

**`twistL` is the central `L`-value** (`twistL_eq_L`, `hasSum_L_twistForm`). TauCeti's
`CuspForm.twist` makes `f ⊗ χ` a cusp form for `Γ₁(11m²)` (`twistForm`), whose function is
`twist11 χ` (`coe_twistForm`). So `twistL χ` is Mathlib's `L(f ⊗ χ, 1)`, the value at `s = 1`
of an entire function equal to `∑ χ(n) a(n) n^{−s}` for `Re s > 2`.

TauCeti's `Twist/Basic.lean` also states the translate formula, with the discrete Fourier
transform `𝓕χ` in place of `g(ψ) ψ⁻¹`; `gaussSum_mul_twist11` is its Gauss-sum form, proved here
directly from the `q`-expansion (the TauCeti file was found after this one was written).

## Numerics

`scripts/numerics/level11_twists.py` checks the formula for the 22 quadratic characters of
conductor `≤ 41` prime to 11, against the smoothed series for `L(f ⊗ χ, 1)`, to `10⁻²³`. With
`Ω = 5 L(f, 1) = 1.2692093042795534…` the period of `(6 1; 11 2)` times `−2πi`: every even
twist with nonzero value (`d = 5, 12, 37`) has `∑ ψ(a) ∫₀^{a/m} f = −5 · 5I₀`, so
`L(f ⊗ χ_d, 1) √d / Ω = 5`; every odd one (`d = −3, −4, −15, −20, −23, −31`) has
`∑ = 5I₀ + 2w`, real. The twists with `χ(−11) = −1` vanish on both sides (sign of the
functional equation `−1`; the root-number formula is from memory and is confirmed by the period
side).

## Not proved here

* The sharper parity statements visible in the numerics (`L(f ⊗ χ, 1) √m / Ω ∈ ½ℤ` for even
  real `χ`), which need the reflection of `Level11Order.lean` for general cusps.

## References

* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66 (twisted values via modular symbols).
* B. J. Birch, *Elliptic curves over ℚ: a progress report*, Proc. Sympos. Pure Math. **20**
  (1971), 396–400 (the identity `g(ψ) f_{ψ⁻¹} = ∑ ψ(a) f(z + a/m)`; from memory).
* J. E. Cremona, *Algorithms for modular elliptic curves*, 2nd ed., §2.8 (from memory).

Part of S35 in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate

namespace TauTrack.Manin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## Translations -/

section Translation

/-- The translation `z ↦ z + r`, `(1 r; 0 1) ∈ GL(2, ℚ)`. -/
noncomputable abbrev transGL (r : ℚ) : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.upperRightHom r

theorem det_transGL_pos (r : ℚ) :
    0 < ((transGL r : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
  simp [transGL, Matrix.det_fin_two]

theorem slash_transGL (F : ℍ → ℂ) (r : ℚ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] transGL r) τ = F ((r : ℝ) +ᵥ τ) := by
  rw [ModularForm.rat_slash_apply_of_det_pos 2 (det_transGL_pos r)]
  have h1 : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (transGL r)) • τ = (r : ℝ) +ᵥ τ := by
    ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp [Matrix.det_fin_two]), coe_vadd]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]
    ring
  have h2 : denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (transGL r)) τ = 1 := by
    simp [UpperHalfPlane.denom]
  rw [h1, h2]
  simp [Matrix.det_fin_two]

theorem transGL_smul_zero (r : ℚ) : transGL r • 𝟎 = ((r : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite]
  simp

theorem transGL_smul_infty (r : ℚ) : transGL r • (∞ : OnePoint ℚ) = ∞ := by
  rw [smul_infty_eq_ite]
  simp

end Translation

/-! ## Periods at the cusps `b/m` -/

/-- For `gcd(m, 11b) = 1` the cusp `b/m` is `Γ₀(11)`-equivalent to `0`, so `∫₀^{b/m} f(z) dz`
is a period. -/
theorem cuspIntegral_zero_div_mem' {b m : ℕ} (hcop : Nat.Coprime m (11 * b)) :
    cuspIntegral eta11Form 𝟎 (((b : ℚ) / m : ℚ) : OnePoint ℚ) ∈ periodLattice11 := by
  have hm : m ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hcop
    omega
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  let γ : SL(2, ℤ) := mk2 u b (-(11 * w)) m (by push_cast at huw; linear_combination huw)
  have hγ : γ ∈ Gamma0 11 := mem_Gamma0_of_dvd (by simp [γ])
  have hγ0 : mapGL ℚ γ • 𝟎 = (((b : ℚ) / m : ℚ) : OnePoint ℚ) := by
    rw [mapGL_smul_zero']
    simp [γ, hm]
  rw [← hγ0, cuspIntegral_smul_self hγ]
  exact period11_mem hγ

/-! ## The twist and Birch's identity -/

section Twist

variable {m : ℕ} [NeZero m]

/-- **The twist** `f_χ(z) = ∑ χ(n) a(n) qⁿ` of `f = η(z)² η(11z)²` by a Dirichlet character. -/
noncomputable def twist11 (χ : DirichletCharacter ℂ m) (z : ℍ) : ℂ :=
  ∑' n : ℕ, χ n * newform11 n * Function.Periodic.qParam 1 (z : ℂ) ^ n

/-- **The twisted central value** `L(f ⊗ χ, 1) = −2πi ∫₀^{i∞} f_χ(z) dz`, the completed Mellin
transform `2π ∫₀^∞ f_χ(iy) dy` at `s = 1`. -/
noncomputable def twistL (χ : DirichletCharacter ℂ m) : ℂ :=
  -2 * π * I * cuspIntegral (twist11 χ) 𝟎 ∞

/-- The cusp `a/m` for `a ∈ ℤ/m`, with `0 ≤ a < m`. -/
noncomputable abbrev cuspOf (a : ZMod m) : ℚ := (a.val : ℚ) / m

theorem eta11Form_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (newform11 n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (eta11Form τ) := by
  have hper : Function.Periodic (⇑eta11Form ∘ ofComplex) ((1 : ℕ) : ℝ) := by
    simpa using SlashInvariantFormClass.periodic_comp_ofComplex eta11Form
      one_mem_strictPeriods_Γ₁₁
  have h := UpperHalfPlane.hasSum_qExpansion (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)) hper
    (ModularFormClass.holo eta11Form) (ModularFormClass.bdd_at_infty eta11Form) τ
  simp only [Nat.cast_one, newform11_spec, smul_eq_mul] at h
  exact h

/-- `q(z + a/m)ⁿ = e^{2πi na/m} q(z)ⁿ`. -/
theorem qParam_vadd_pow (a : ZMod m) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (((cuspOf a : ℚ) : ℝ) +ᵥ τ : ℍ) ^ n =
      ZMod.stdAddChar ((n : ZMod m) * a) * Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
  have he : ZMod.stdAddChar ((n : ZMod m) * a) =
      cexp (2 * π * I * ((n * a.val : ℕ) : ℤ) / m) := by
    rw [← ZMod.stdAddChar_coe]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [he, coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [cuspOf]
  push_cast
  field_simp

/-- **Birch's identity**: `g(ψ) f_{ψ⁻¹}(z) = ∑_{a mod m} ψ(a) f(z + a/m)` for primitive `ψ`. -/
theorem gaussSum_mul_twist11 {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) (τ : ℍ) :
    gaussSum ψ ZMod.stdAddChar * twist11 ψ⁻¹ τ =
      ∑ a : ZMod m, ψ a * eta11Form (((cuspOf a : ℚ) : ℝ) +ᵥ τ) := by
  set g := gaussSum ψ ZMod.stdAddChar
  have hg : g ≠ 0 := by
    rw [← norm_ne_zero_iff, DirichletCharacter.norm_gaussSum_stdAddChar hψ]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have hsum : HasSum (fun n : ℕ ↦ ∑ a : ZMod m, ψ a * ((newform11 n : ℂ) *
      Function.Periodic.qParam 1 ((((cuspOf a : ℚ) : ℝ) +ᵥ τ : ℍ) : ℂ) ^ n))
      (∑ a : ZMod m, ψ a * eta11Form (((cuspOf a : ℚ) : ℝ) +ᵥ τ)) :=
    hasSum_sum fun a _ ↦ (eta11Form_hasSum _).mul_left (ψ a)
  have hterm (n : ℕ) : ∑ a : ZMod m, ψ a * ((newform11 n : ℂ) *
      Function.Periodic.qParam 1 ((((cuspOf a : ℚ) : ℝ) +ᵥ τ : ℍ) : ℂ) ^ n) =
      g * (ψ⁻¹ n * newform11 n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) := by
    simp only [qParam_vadd_pow]
    have hG : ∑ a : ZMod m, ψ a * ZMod.stdAddChar ((n : ZMod m) * a) = ψ⁻¹ n * g := by
      rw [← gaussSum_mulShift_of_isPrimitive _ hψ, gaussSum]
      simp [AddChar.mulShift_apply]
    calc _ = (∑ a : ZMod m, ψ a * ZMod.stdAddChar ((n : ZMod m) * a)) *
          ((newform11 n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
      _ = _ := by rw [hG]; ring
  simp only [hterm] at hsum
  have h := (hsum.mul_left g⁻¹)
  simp only [← mul_assoc, inv_mul_cancel₀ hg, one_mul] at h
  rw [twist11, h.tsum_eq, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]

/-- Birch's identity as an identity of functions, through slashes by translations. -/
theorem gaussSum_smul_twist11 {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) :
    gaussSum ψ ZMod.stdAddChar • twist11 ψ⁻¹ =
      ∑ a : ZMod m, ψ a • (⇑eta11Form ∣[(2 : ℤ)] transGL (cuspOf a)) := by
  funext τ
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, slash_transGL]
  exact gaussSum_mul_twist11 hψ τ

theorem integrableOn_resToImagAxis_smul_slash (c : ℂ) (r : ℚ) :
    IntegrableOn (resToImagAxis (c • (⇑eta11Form ∣[(2 : ℤ)] transGL r))) (Ioi 0) := by
  have h := (integrableOn_resToImagAxis_slash eta11Form (det_transGL_pos r)).smul c
  refine IntegrableOn.congr_fun h (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  simp [resToImagAxis_of_pos _ ht]

/-- **Integrating Birch's identity**: `g(ψ) ∫₀^{i∞} f_{ψ⁻¹} = ∑_a ψ(a) ∫_{a/m}^{i∞} f`. -/
theorem gaussSum_mul_cuspIntegral_twist11 {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) :
    gaussSum ψ ZMod.stdAddChar * cuspIntegral (twist11 ψ⁻¹) 𝟎 ∞ =
      ∑ a : ZMod m, ψ a * cuspIntegral eta11Form ((cuspOf a : ℚ) : OnePoint ℚ) ∞ := by
  rw [← cuspIntegral_smul, gaussSum_smul_twist11 hψ,
    cuspIntegral_zero_infty_sum _ fun a _ ↦ integrableOn_resToImagAxis_smul_slash _ _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cuspIntegral_smul, cuspIntegral_slash _ (det_transGL_pos _), transGL_smul_zero,
    transGL_smul_infty]

/-- **The Birch–Manin formula** at level 11: for primitive `ψ ≠ 1` modulo `m`,
`g(ψ) L(f ⊗ ψ⁻¹, 1) = 2πi ∑_{a mod m} ψ(a) ∫₀^{a/m} f(z) dz`. -/
theorem gaussSum_mul_twistL_eq {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) (hψ1 : ψ ≠ 1) :
    gaussSum ψ ZMod.stdAddChar * twistL ψ⁻¹ =
      2 * π * I * ∑ a : ZMod m, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) := by
  have h := gaussSum_mul_cuspIntegral_twist11 hψ
  have hsplit (a : ZMod m) : cuspIntegral eta11Form ((cuspOf a : ℚ) : OnePoint ℚ) ∞ =
      cuspIntegral eta11Form 𝟎 ∞ - cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) := by
    have := cuspIntegral_add_adjacent' eta11Form ((cuspOf a : ℚ) : OnePoint ℚ) 𝟎 ∞
    rw [cuspIntegral_symm] at this
    linear_combination -this
  simp only [hsplit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    MulChar.sum_eq_zero_of_ne_one hψ1, zero_mul, zero_sub] at h
  rw [twistL]
  linear_combination (-2 * π * I) * h

/-- **Twisted central values are periods**: for primitive `ψ ≠ 1` modulo `m` with
`gcd(m, 11) = 1`, `g(ψ) L(f ⊗ ψ⁻¹, 1) = 2πi ∑_a ψ(a) λ_a` with every `λ_a ∈ Λ_f`. -/
theorem exists_gaussSum_mul_twistL {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive)
    (hψ1 : ψ ≠ 1) (hm : Nat.Coprime m 11) :
    ∃ l : ZMod m → ℂ, (∀ a, l a ∈ periodLattice11) ∧
      gaussSum ψ ZMod.stdAddChar * twistL ψ⁻¹ = 2 * π * I * ∑ a : ZMod m, ψ a * l a := by
  classical
  refine ⟨fun a ↦ if IsUnit a then cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) else 0,
    fun a ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with ha
    · refine cuspIntegral_zero_div_mem' (Nat.Coprime.mul_right hm ?_)
      have := ZMod.val_coe_unit_coprime ha.unit
      rw [IsUnit.unit_spec] at this
      exact this.symm
    · exact periodLattice11.zero_mem
  · rw [gaussSum_mul_twistL_eq hψ hψ1]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    split_ifs with ha
    · rfl
    · rw [MulChar.map_nonunit _ ha, zero_mul, zero_mul]

/-- **For a real character** (values in `ℤ`, such as a quadratic character):
`g(ψ) L(f ⊗ ψ⁻¹, 1) ∈ 2πi Λ_f`, and `2πi Λ_f = ℤ · 2πi·5I₀ + ℤ · 2πi w` with
`2πi · 5I₀ = −5 L(f, 1)`. -/
theorem gaussSum_mul_twistL_mem {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive)
    (hψ1 : ψ ≠ 1) (hm : Nat.Coprime m 11) (hreal : ∀ a, ∃ n : ℤ, ψ a = n) :
    ∃ l ∈ periodLattice11, gaussSum ψ ZMod.stdAddChar * twistL ψ⁻¹ = 2 * π * I * l := by
  obtain ⟨l, hl, heq⟩ := exists_gaussSum_mul_twistL hψ hψ1 hm
  refine ⟨∑ a : ZMod m, ψ a * l a, AddSubgroup.sum_mem _ fun a _ ↦ ?_, heq⟩
  obtain ⟨n, hn⟩ := hreal a
  rw [hn, ← zsmul_eq_mul]
  exact AddSubgroup.zsmul_mem _ (hl a) n

end Twist

/-! ## The twist as a cusp form of level `Γ₁(11m²)`: `twistL` is the central `L`-value -/

section Modular

variable {m : ℕ} [NeZero m]

/-- **The twist `f ⊗ χ` as a cusp form for `Γ₁(11m²)`**: TauCeti's `CuspForm.twist`, built from
the translates `f(z + a/m)` and Mathlib's `CuspForm.translate`. -/
noncomputable def twistForm (χ : DirichletCharacter ℂ m) :
    CuspForm ((Gamma1 (11 * m * m)).map (mapGL ℝ)) 2 :=
  CuspForm.twist (⇑χ) (⟨m, rfl⟩ : 11 * m ∣ 11 * m * m) (⟨11, by ring⟩ : m * m ∣ 11 * m * m)
    eta11Form₁

theorem qExpansion_twistForm_coeff (χ : DirichletCharacter ℂ m) (n : ℕ) :
    (qExpansion 1 (twistForm χ)).coeff n = χ n * newform11 n := by
  rw [twistForm, CuspForm.qExpansion_twist_coeff]
  congr 1
  exact newform11_spec n

/-- The cusp form `f ⊗ χ` is the function `twist11 χ = ∑ χ(n) a(n) qⁿ`. -/
theorem coe_twistForm (χ : DirichletCharacter ℂ m) : ⇑(twistForm χ) = twist11 χ := by
  funext τ
  have h := ModularForm.hasSum_qExpansion (twistForm χ) one_pos
    (one_mem_strictPeriods_Gamma1_map _) τ
  rw [twist11, ← h.tsum_eq]
  congr 1
  funext n
  rw [qExpansion_twistForm_coeff]

/-- **`twistL χ` is the central value of the `L`-function of `f ⊗ χ`**, Mathlib's `L` of the
cusp form `twistForm χ` at `s = 1`. -/
theorem twistL_eq_L (χ : DirichletCharacter ℂ m) :
    twistL χ = ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm χ) 1 := by
  have h := TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L (by norm_num : (0 : ℤ) < 2)
    (twistForm χ) 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    Nat.cast_zero] at h
  rw [show (fun τ : ℍ ↦ twistForm χ τ) = twist11 χ from coe_twistForm χ] at h
  rw [twistL, h]
  have : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

/-- **The Dirichlet series**: for `Re s > 2`, `L(f ⊗ χ, s) = ∑ χ(n) a(n) n^{−s}`. Mathlib's `L` is
entire (`CuspForm.differentiable_L`), so `twistL χ` is the value at `s = 1` of the analytic
continuation of this series. -/
theorem hasSum_L_twistForm (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ ↦ χ n * newform11 n / (n : ℂ) ^ s)
      (ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm χ) s) := by
  have h := CuspForm.hasSum_L (by norm_num : (0 : ℤ) < 2) (twistForm χ)
    (s := s) (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, ofReal_one, one_cpow, one_mul] at h
  simpa only [qExpansion_twistForm_coeff] using h

end Modular

end TauTrack.Manin
