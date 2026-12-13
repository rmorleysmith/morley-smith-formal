module

public import TauTrack.Manin.Level11Twist
public import TauTrack.Manin.LevelN
public import Mathlib.Tactic

/-!
# The Birch–Manin formula at any level

Let `f = ∑ a(n) qⁿ` be a weight-2 cusp form on `Γ₀(N)` and `χ` a Dirichlet character modulo `m`.
The twist `f ⊗ χ = ∑ χ(n) a(n) qⁿ` is TauCeti's `CuspForm.twist` of the restriction of `f` to
`Γ₁(N)`, a cusp form on `Γ₁(Nm²)` (`twistForm`). This file proves, for every such `f`:

* `hasSum_twistForm`: `(f ⊗ χ)(τ) = ∑ χ(n) a(n) qⁿ`.
* `gaussSum_mul_twistForm` (**Birch's identity**): for `ψ` primitive modulo `m`,
  `g(ψ)·(f ⊗ ψ⁻¹)(τ) = ∑_{a mod m} ψ(a) f(τ + a/m)`, with `g(ψ) = ∑ ψ(a) e^{2πia/m}`.
* `gaussSum_mul_L_twistForm` (**the Birch–Manin formula**): for `ψ` primitive and `ψ ≠ 1`,
  `g(ψ)·L(f ⊗ ψ⁻¹, 1) = 2πi ∑_{a mod m} ψ(a) ∫₀^{a/m} f(z) dz`.
* `hasSum_L_twistForm`: for `Re s > 2`, `L(f ⊗ χ, s) = ∑ χ(n) a(n) n^{−s}`.

So twisted central values are finite combinations of modular symbols. The level-11 file
`Manin/Level11Twist.lean` has the same statements for `η(z)²η(11z)²`; the proofs here are the same
with the `q`-expansion of the restriction of `f` in place of the eta product.

## References

* B. J. Birch, *Elliptic curves over ℚ: a progress report*, Proc. Sympos. Pure Math. **20**
  (1971), 396–400 (the identity `g(ψ) f_{ψ⁻¹} = ∑ ψ(a) f(z + a/m)`; from memory).
* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66 (twisted values through modular symbols).
* B. Mazur, J. Tate, J. Teitelbaum, *On p-adic analogues of the conjectures of Birch and
  Swinnerton-Dyer*, Invent. Math. **84** (1986), §8 (the formula in this normalisation; from
  memory).

Lane D, S79 (8 Dec 2026).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Real

namespace TauTrack.Heegner.BirchManin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

variable {N : ℕ} [NeZero N] (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {m : ℕ} [NeZero m]

/-- The `q`-expansion coefficients `a(n)` of `f` (through its restriction to `Γ₁(N)`). -/
noncomputable abbrev coeff (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

theorem hasSum_coeff (τ : ℍ) :
    HasSum (fun n : ℕ ↦ coeff f n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ) := by
  have h := ModularForm.hasSum_qExpansion (res f) one_pos (one_mem_strictPeriods_Gamma1_map N) τ
  simpa using h

/-- **The twist** `f ⊗ χ`, a cusp form on `Γ₁(Nm²)`. -/
noncomputable def twistForm (χ : DirichletCharacter ℂ m) :
    CuspForm ((Gamma1 (N * m * m)).map (mapGL ℝ)) 2 :=
  CuspForm.twist (⇑χ) (⟨m, rfl⟩ : N * m ∣ N * m * m) (⟨N, by ring⟩ : m * m ∣ N * m * m) (res f)

omit [NeZero N] in
theorem qExpansion_twistForm_coeff (χ : DirichletCharacter ℂ m) (n : ℕ) :
    (qExpansion 1 (twistForm f χ)).coeff n = χ n * coeff f n := by
  rw [twistForm, CuspForm.qExpansion_twist_coeff]
  rfl

/-- `(f ⊗ χ)(τ) = ∑ χ(n) a(n) qⁿ`. -/
theorem hasSum_twistForm (χ : DirichletCharacter ℂ m) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ χ n * coeff f n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (twistForm f χ τ) := by
  have h := ModularForm.hasSum_qExpansion (twistForm f χ) one_pos
    (one_mem_strictPeriods_Gamma1_map _) τ
  simpa only [qExpansion_twistForm_coeff] using h

/-- **Birch's identity**: `g(ψ)·(f ⊗ ψ⁻¹)(τ) = ∑_{a mod m} ψ(a) f(τ + a/m)` for primitive `ψ`. -/
theorem gaussSum_mul_twistForm {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) (τ : ℍ) :
    gaussSum ψ ZMod.stdAddChar * twistForm f ψ⁻¹ τ =
      ∑ a : ZMod m, ψ a * f (((cuspOf a : ℚ) : ℝ) +ᵥ τ) := by
  set g := gaussSum ψ ZMod.stdAddChar
  have hg : g ≠ 0 := by
    rw [← norm_ne_zero_iff, DirichletCharacter.norm_gaussSum_stdAddChar hψ]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have hsum : HasSum (fun n : ℕ ↦ ∑ a : ZMod m, ψ a * (coeff f n *
      Function.Periodic.qParam 1 ((((cuspOf a : ℚ) : ℝ) +ᵥ τ : ℍ) : ℂ) ^ n))
      (∑ a : ZMod m, ψ a * f (((cuspOf a : ℚ) : ℝ) +ᵥ τ)) :=
    hasSum_sum fun a _ ↦ (hasSum_coeff f _).mul_left (ψ a)
  have hterm (n : ℕ) : ∑ a : ZMod m, ψ a * (coeff f n *
      Function.Periodic.qParam 1 ((((cuspOf a : ℚ) : ℝ) +ᵥ τ : ℍ) : ℂ) ^ n) =
      g * (ψ⁻¹ n * coeff f n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) := by
    simp only [qParam_vadd_pow]
    have hG : ∑ a : ZMod m, ψ a * ZMod.stdAddChar ((n : ZMod m) * a) = ψ⁻¹ n * g := by
      rw [← gaussSum_mulShift_of_isPrimitive _ hψ, gaussSum]
      simp [AddChar.mulShift_apply]
    calc _ = (∑ a : ZMod m, ψ a * ZMod.stdAddChar ((n : ZMod m) * a)) *
          (coeff f n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
      _ = _ := by rw [hG]; ring
  simp only [hterm] at hsum
  have h := hsum.mul_left g⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hg, one_mul] at h
  rw [(hasSum_twistForm f ψ⁻¹ τ).unique h, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]

/-- Birch's identity as an identity of functions, through slashes by translations. -/
theorem gaussSum_smul_twistForm {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) :
    gaussSum ψ ZMod.stdAddChar • ⇑(twistForm f ψ⁻¹) =
      ∑ a : ZMod m, ψ a • (⇑f ∣[(2 : ℤ)] transGL (cuspOf a)) := by
  funext τ
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, slash_transGL]
  exact gaussSum_mul_twistForm f hψ τ

theorem integrableOn_resToImagAxis_smul_slash (c : ℂ) (r : ℚ) :
    IntegrableOn (resToImagAxis (c • (⇑f ∣[(2 : ℤ)] transGL r))) (Ioi 0) := by
  have h := (integrableOn_resToImagAxis_slash (Γ := (Gamma0 N).map (mapGL ℝ)) f
    (det_transGL_pos r)).smul c
  refine IntegrableOn.congr_fun h (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  simp [resToImagAxis_of_pos _ ht]

/-- **Integrating Birch's identity**: `g(ψ) ∫₀^{i∞} f ⊗ ψ⁻¹ = ∑_a ψ(a) ∫_{a/m}^{i∞} f`. -/
theorem gaussSum_mul_cuspIntegral_twistForm {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) :
    gaussSum ψ ZMod.stdAddChar * cuspIntegral (twistForm f ψ⁻¹) 𝟎 ∞ =
      ∑ a : ZMod m, ψ a * cuspIntegral f ((cuspOf a : ℚ) : OnePoint ℚ) ∞ := by
  rw [← cuspIntegral_smul, gaussSum_smul_twistForm f hψ,
    cuspIntegral_zero_infty_sum _ fun a _ ↦ integrableOn_resToImagAxis_smul_slash f _ _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cuspIntegral_smul, cuspIntegral_slash _ (det_transGL_pos _), transGL_smul_zero,
    transGL_smul_infty]

omit [NeZero N] [NeZero m] in
/-- The central value as an integral: `L(F, 1) = −2πi ∫₀^{i∞} F(z) dz` for a weight-2 cusp form
`F` on `Γ₁(M)`. -/
theorem L_one_eq {M : ℕ} [NeZero M] (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) F 1 = -2 * π * I * cuspIntegral F 𝟎 ∞ := by
  have h := TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L (by norm_num : (0 : ℤ) < 2) F 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    Nat.cast_zero] at h
  rw [show (fun τ : ℍ ↦ F τ) = ⇑F from rfl] at h
  rw [h]
  have : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

/-- **The Birch–Manin formula**: for primitive `ψ ≠ 1` modulo `m`,
`g(ψ)·L(f ⊗ ψ⁻¹, 1) = 2πi ∑_{a mod m} ψ(a) ∫₀^{a/m} f(z) dz`. -/
theorem gaussSum_mul_L_twistForm {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive)
    (hψ1 : ψ ≠ 1) :
    gaussSum ψ ZMod.stdAddChar * ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm f ψ⁻¹) 1 =
      2 * π * I * ∑ a : ZMod m, ψ a * cuspIntegral f 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) := by
  have h := gaussSum_mul_cuspIntegral_twistForm f hψ
  have hsplit (a : ZMod m) : cuspIntegral f ((cuspOf a : ℚ) : OnePoint ℚ) ∞ =
      cuspIntegral f 𝟎 ∞ - cuspIntegral f 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) := by
    have := cuspIntegral_add_adjacent' (Γ := (Gamma0 N).map (mapGL ℝ)) f
      ((cuspOf a : ℚ) : OnePoint ℚ) 𝟎 ∞
    rw [cuspIntegral_symm] at this
    linear_combination -this
  simp only [hsplit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    MulChar.sum_eq_zero_of_ne_one hψ1, zero_mul, zero_sub] at h
  rw [L_one_eq]
  linear_combination (-2 * π * I) * h

/-- **The Dirichlet series**: for `Re s > 2`, `L(f ⊗ χ, s) = ∑ χ(n) a(n) n^{−s}`. -/
theorem hasSum_L_twistForm (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ ↦ χ n * coeff f n / (n : ℂ) ^ s)
      (ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm f χ) s) := by
  have h := CuspForm.hasSum_L (by norm_num : (0 : ℤ) < 2) (twistForm f χ)
    (s := s) (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, ofReal_one, one_cpow, one_mul] at h
  simpa only [qExpansion_twistForm_coeff] using h

end TauTrack.Heegner.BirchManin
