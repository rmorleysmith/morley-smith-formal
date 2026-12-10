module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.DedekindSum
public import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Rademacher's function `Φ`: the eta multiplier as an integer

For `γ = (a b; c d) ∈ SL(2, ℤ)` Rademacher's function is

`Φ(γ) = b/d` if `c = 0`,   `Φ(γ) = (a + d)/c − 12·sgn(c)·s(d, |c|)` if `c ≠ 0`,

with `s(d, c)` Dedekind's sum (TauCeti's `dedekindSum`). Dedekind's sums enter through the
transformation law of `η`: TauCeti proves `η(γτ) = ε(γ)·√(cτ + d)·η(τ)` with
`ε(γ) = exp(πi((a + d)/(12c) − sgn(c)(s(d, |c|) + 1/4)))` (`etaMultiplier_of_c_ne_zero`).

* `rademacherPhi`: the function `Φ`, with values in `ℚ`.
* `etaMultiplier_eq_exp_rademacherPhi`: **`ε(γ) = exp(πi(Φ(γ) − 3·sgn(c))/12)`** for `c ≠ 0`.
* `exists_rademacherPhi_eq_intCast`: **`Φ(γ)` is an integer**, for every `γ`. A Dedekind sum is a
  rational with denominator dividing `6c·gcd(…)`. Its multiple `12·s(d, c)` differs from `(a + d)/c`
  by an integer, because `ε(γ)` is a 24th root of unity (`etaMultiplier_pow_twentyFour`).
* `rademacherPhi_T`, `rademacherPhi_S`: `Φ(T) = 1`, `Φ(S) = 0`.
* `etaMultiplier_mul_sq`, `etaCharSq`: **`ε²` is a character `SL(2, ℤ) → ℂˣ`**. The square removes the
  sign of the principal root, through the cocycle `j(AB, τ) = j(A, Bτ)·j(B, τ)` (`denom_mul`).
* `etaCharSq_pow_twelve`, `etaCharSq_T`: its values are twelfth roots of unity, and `ε(T)² = e^{2πi/12}`
  is a primitive twelfth root (read off; primitivity is not stated as a theorem here). So `ε²` has
  order 12, the order of the abelianisation `SL(2, ℤ)^{ab} = ℤ/12`.
* `rademacherPhi_mul_cocycle_mod_twelve`: **`Φ(γ) − 3·sgn(c)` is additive modulo 12** (when the three lower-left
  entries are non-zero). Read through the previous line, `Φ(γ) − 3·sgn(c) mod 12` is the abelianisation
  map. The exact law `Φ(AB) = Φ(A) + Φ(B) − 3·sgn(c_A c_B c_{AB})` is `[script]`
  (`scripts/numerics/s54_rademacher_phi.py`), not proved here.

On the torus `ℂ/(ℤ + ℤτ)` an element `γ` is a symmetry of the lattice, and the mapping torus of `γ`
is a torus bundle over the circle with monodromy `γ`. Atiyah (*The logarithm of the Dedekind
η-function*, Math. Ann. 278, 1987) shows that `Φ` agrees with several invariants of that bundle.
That reading is `[memory]` and is not formalised here.

S54 strand R, R1 (the unpublished plan of S54).
-/

@[expose] public section

open Complex Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm
open scoped Real MatrixGroups UpperHalfPlane ModularForm

namespace TauTrack.EtaQuotients

/-- **Rademacher's function** `Φ(γ)`: `b/d` if `c = 0`, and
`(a + d)/c − 12·sgn(c)·s(d, |c|)` otherwise. -/
noncomputable def rademacherPhi (γ : SL(2, ℤ)) : ℚ :=
  if γ 1 0 = 0 then (γ 0 1 : ℚ) / γ 1 1
  else ((γ 0 0 : ℚ) + γ 1 1) / γ 1 0 - 12 * (γ 1 0).sign * dedekindSum (γ 1 1) (γ 1 0).natAbs

theorem rademacherPhi_of_c_ne_zero (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) :
    rademacherPhi γ =
      ((γ 0 0 : ℚ) + γ 1 1) / γ 1 0 - 12 * (γ 1 0).sign * dedekindSum (γ 1 1) (γ 1 0).natAbs := by
  simp [rademacherPhi, hc]

/-- The exponent of the eta multiplier, as a rational number. -/
noncomputable def multiplierExponent (γ : SL(2, ℤ)) : ℚ :=
  ((γ 0 0 : ℚ) + γ 1 1) / (12 * γ 1 0) - (γ 1 0).sign * (dedekindSum (γ 1 1) (γ 1 0).natAbs + 1 / 4)

theorem twelve_mul_multiplierExponent (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) :
    12 * multiplierExponent γ = rademacherPhi γ - 3 * (γ 1 0).sign := by
  have hc' : (γ 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
  rw [rademacherPhi_of_c_ne_zero γ hc, multiplierExponent]
  field_simp
  ring

theorem etaMultiplier_eq_exp_multiplierExponent (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) :
    etaMultiplier γ = cexp (π * I * (multiplierExponent γ : ℂ)) := by
  rw [etaMultiplier_of_c_ne_zero γ hc, multiplierExponent]
  push_cast
  ring_nf

/-- **The eta multiplier through `Φ`**: `ε(γ) = exp(πi(Φ(γ) − 3·sgn(c))/12)` for `c ≠ 0`. -/
theorem etaMultiplier_eq_exp_rademacherPhi (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) :
    etaMultiplier γ = cexp (π * I * ((rademacherPhi γ : ℂ) - 3 * (γ 1 0).sign) / 12) := by
  rw [etaMultiplier_eq_exp_multiplierExponent γ hc]
  congr 1
  have h := twelve_mul_multiplierExponent γ hc
  have h' : (multiplierExponent γ : ℂ) = ((rademacherPhi γ : ℂ) - 3 * (γ 1 0).sign) / 12 := by
    have : ((12 * multiplierExponent γ : ℚ) : ℂ) = ((rademacherPhi γ - 3 * (γ 1 0).sign : ℚ) : ℂ) := by
      rw [h]
    push_cast at this
    linear_combination this / 12
  rw [h']
  ring

/-- `12·x` is an integer when `exp(πi x)` is a 24th root of unity, for rational `x`. -/
theorem exists_twelve_mul_eq_intCast_of_exp_pow {x : ℚ} (h : cexp (π * I * (x : ℂ)) ^ 24 = 1) :
    ∃ n : ℤ, 12 * x = n := by
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hx : ((12 * x : ℚ) : ℂ) = (n : ℂ) := by
    push_cast
    apply mul_left_cancel₀ hπ
    linear_combination hn / 2
  exact_mod_cast hx

/-- **`Φ(γ)` is an integer.** -/
theorem exists_rademacherPhi_eq_intCast (γ : SL(2, ℤ)) : ∃ n : ℤ, rademacherPhi γ = n := by
  by_cases hc : γ 1 0 = 0
  · -- `c = 0`: `ad = 1`, so `d = ±1` and `b/d = ±b`.
    have hdet : γ 0 0 * γ 1 1 = 1 := by
      have := γ.det_coe
      rw [Matrix.det_fin_two, hc] at this
      simpa using this
    have hd : γ 1 1 = 1 ∨ γ 1 1 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hdet |>.elim
      (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    rcases hd with hd | hd
    · exact ⟨γ 0 1, by simp [rademacherPhi, hc, hd]⟩
    · exact ⟨-γ 0 1, by simp [rademacherPhi, hc, hd, div_neg]⟩
  · have h24 := etaMultiplier_pow_twentyFour γ
    rw [etaMultiplier_eq_exp_multiplierExponent γ hc] at h24
    obtain ⟨n, hn⟩ := exists_twelve_mul_eq_intCast_of_exp_pow h24
    refine ⟨n + 3 * (γ 1 0).sign, ?_⟩
    have := twelve_mul_multiplierExponent γ hc
    push_cast
    linarith

theorem rademacherPhi_T : rademacherPhi ModularGroup.T = 1 := by
  simp [rademacherPhi, ModularGroup.T]

theorem rademacherPhi_S : rademacherPhi ModularGroup.S = 0 := by
  simp [rademacherPhi, ModularGroup.S]

/-! ### The square of the multiplier is a character of `SL(2, ℤ)` -/

theorem denom_ne_zero' (γ : SL(2, ℤ)) (τ : ℍ) : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 :=
  UpperHalfPlane.denom_ne_zero γ τ

theorem denom_mul (A B : SL(2, ℤ)) (τ : ℍ) :
    ((A * B : SL(2, ℤ)) 1 0 : ℂ) * τ + (A * B : SL(2, ℤ)) 1 1 =
      ((A 1 0 : ℂ) * (B • τ : ℍ) + A 1 1) * ((B 1 0 : ℂ) * τ + B 1 1) := by
  have h := Matrix.SpecialLinearGroup.denom_mapGL_mul A B τ
  rw [ModularGroup.denom_mapGL, ModularGroup.denom_mapGL, ModularGroup.denom_mapGL] at h
  exact h

/-- **`ε²` is multiplicative**: `ε(AB)² = ε(A)²·ε(B)²`. The square removes the sign ambiguity of
the principal square root in `√(cτ + d)`. -/
theorem etaMultiplier_mul_sq (A B : SL(2, ℤ)) :
    etaMultiplier (A * B) ^ 2 = etaMultiplier A ^ 2 * etaMultiplier B ^ 2 := by
  let τ : ℍ := UpperHalfPlane.I
  have h1 := eta_smul (A * B) τ
  have h2 : η ((A * B) • τ : ℍ) = etaMultiplier A * Complex.sqrt ((A 1 0 : ℂ) * (B • τ : ℍ) + A 1 1) *
      (etaMultiplier B * Complex.sqrt ((B 1 0 : ℂ) * τ + B 1 1) * η τ) := by
    rw [mul_smul, eta_smul A, eta_smul B]
  have hη : η (τ : ℂ) ≠ 0 := _root_.ModularForm.eta_ne_zero τ.coe_im_pos
  have hw := denom_ne_zero' (A * B) τ
  have e := congrArg (· ^ 2) (h1.symm.trans h2)
  simp only [mul_pow, Complex.sq_sqrt] at e
  rw [denom_mul A B τ] at e hw
  have key : etaMultiplier (A * B) ^ 2 * (((A 1 0 : ℂ) * (B • τ : ℍ) + A 1 1) *
      ((B 1 0 : ℂ) * τ + B 1 1)) * η τ ^ 2 = etaMultiplier A ^ 2 * etaMultiplier B ^ 2 *
      (((A 1 0 : ℂ) * (B • τ : ℍ) + A 1 1) * ((B 1 0 : ℂ) * τ + B 1 1)) * η τ ^ 2 := by
    linear_combination e
  exact mul_right_cancel₀ hw (mul_right_cancel₀ (pow_ne_zero 2 hη) key)

/-- **The character `ε² : SL(2, ℤ) → ℂˣ`**, with values twelfth roots of unity. -/
noncomputable def etaCharSq : SL(2, ℤ) →* ℂˣ where
  toFun γ := Units.mk0 (etaMultiplier γ ^ 2) (pow_ne_zero 2 (etaMultiplier_ne_zero γ))
  map_one' := by ext; simp
  map_mul' A B := by ext; simp [etaMultiplier_mul_sq]

theorem etaCharSq_pow_twelve (γ : SL(2, ℤ)) : etaCharSq γ ^ 12 = 1 := by
  ext
  simp only [etaCharSq, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
    Units.val_mk0, Units.val_one]
  rw [← pow_mul]
  exact etaMultiplier_pow_twentyFour γ

/-- `ε(T)² = e^{2πi/12}` is a primitive twelfth root of unity, so `ε²` has order exactly 12. -/
theorem etaCharSq_T : (etaCharSq ModularGroup.T : ℂ) = cexp (2 * π * I / 12) := by
  simp only [etaCharSq, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, etaMultiplier_T,
    ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- **`Φ(γ) − 3·sgn(c)` modulo 12 is additive**: for `c_A, c_B, c_{AB}` all non-zero,
`Φ(AB) − 3 sgn(c_{AB}) ≡ (Φ(A) − 3 sgn(c_A)) + (Φ(B) − 3 sgn(c_B)) (mod 12)`. -/
theorem rademacherPhi_mul_cocycle_mod_twelve (A B : SL(2, ℤ)) (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hAB : (A * B) 1 0 ≠ 0) :
    ∃ k : ℤ, rademacherPhi (A * B) - 3 * ((A * B) 1 0).sign =
      rademacherPhi A - 3 * (A 1 0).sign + (rademacherPhi B - 3 * (B 1 0).sign) + 12 * k := by
  have h := etaMultiplier_mul_sq A B
  rw [etaMultiplier_eq_exp_rademacherPhi _ hA, etaMultiplier_eq_exp_rademacherPhi _ hB,
    etaMultiplier_eq_exp_rademacherPhi _ hAB, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hq : (((rademacherPhi (A * B) - 3 * ((A * B) 1 0).sign) : ℚ) : ℂ) =
      (((rademacherPhi A - 3 * (A 1 0).sign + (rademacherPhi B - 3 * (B 1 0).sign) + 12 * k) : ℚ) :
        ℂ) := by
    push_cast
    apply mul_left_cancel₀ hπ
    linear_combination 6 * hk
  exact_mod_cast hq

end TauTrack.EtaQuotients
