module

public import TauTrack.Siegel.JacobiHolomorphic
import Mathlib.Tactic

/-!
# Jacobi forms, and the Fourier–Jacobi coefficients as Jacobi forms

A **Jacobi form** of weight `k` and index `m` (Eichler–Zagier) is a holomorphic function
`φ(τ, z)` on `ℍ × ℂ` with

* the modular law `φ((pτ+q)/(rτ+s), z/(rτ+s)) = (rτ+s)^k e^{2πi m r z²/(rτ+s)} φ(τ, z)` for
  `(p q; r s) ∈ SL(2, ℤ)`,
* the elliptic law `φ(τ, z + λτ + μ) = e^{−2πi m (λ²τ + 2λz)} φ(τ, z)` for `λ, μ ∈ ℤ`,
* a Fourier expansion `φ(τ, z) = ∑_{n, r} c(n, r) e^{2πi (nτ + rz)}` with `c(n, r) = 0` unless
  `r² ≤ 4nm`.

`SiegelModularForm.fourierJacobi F m` is the `m`-th Fourier–Jacobi coefficient
`φ_m = fjCoeff F (2m)` of a Siegel modular form of degree two, as a Jacobi form of the same weight
and index `m`. Its coefficients are `c(n, r) = a(2n, r; r, 2m)`.
`SiegelModularForm.hasSum_fourierJacobi_nat`:
`F(τ, z, τ') = ∑_{m ≥ 0} φ_m(τ, z) e^{2πi m τ'}`.

The definition is Eichler–Zagier's, stated from memory (`docs/PROOF-OUTLINES.md`).

Batch S5 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-- A Jacobi form of weight `k` and index `m` for the full Jacobi group `SL(2, ℤ) ⋉ ℤ²`. -/
structure JacobiForm (k m : ℤ) where
  /-- The underlying function of `(τ, z)`. -/
  toFun : ℂ → ℂ → ℂ
  holo : ∀ p : ℂ × ℂ, 0 < p.1.im → DifferentiableAt ℂ (fun p : ℂ × ℂ => toFun p.1 p.2) p
  modular : ∀ p q r s : ℤ, p * s - q * r = 1 → ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    toFun ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ k * cexp (2 * π * I * m * (r * z ^ 2 / (r * τ + s))) * toFun τ z
  elliptic : ∀ (l n : ℤ) (τ z : ℂ),
    toFun τ (z + l * τ + n) = cexp (-(2 * π * I * m * (l ^ 2 * τ + 2 * l * z))) * toFun τ z
  expansion : ∃ coef : ℤ → ℤ → ℂ, (∀ n r, coef n r ≠ 0 → r ^ 2 ≤ 4 * n * m) ∧
    ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ => coef nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (toFun τ z)

/-- `φ_c` is unchanged by `z ↦ z + n`, `n ∈ ℤ`. -/
theorem fjCoeff_add_int_right (F : SiegelModularForm (Fin 2) k) (c n : ℤ) (τ z : ℂ) :
    fjCoeff F c τ (z + n) = fjCoeff F c τ z := by
  unfold fjCoeff
  refine tsum_congr fun M => ?_
  by_cases hM : M.1.IsSymm
  · congr 1
    unfold fjTerm
    have h10 : M.1 1 0 = M.1 0 1 := hM.apply 0 1
    have : π * I * ((M.1 0 0 : ℂ) * τ + ((M.1 0 1 : ℂ) + (M.1 1 0 : ℂ)) * (z + n)) =
        π * I * ((M.1 0 0 : ℂ) * τ + ((M.1 0 1 : ℂ) + (M.1 1 0 : ℂ)) * z) +
          ((M.1 0 1 * n : ℤ) : ℂ) * (2 * π * I) := by
      rw [h10]
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [F.coeff_eq_zero_of_not_isSymm hM, zero_mul, zero_mul]

/-- The matrix `(2n r; r 2m)`. -/
def fjMatrix (m n r : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2 * n, r; r, 2 * m]

theorem fjMatrix_injective (m : ℤ) :
    Function.Injective fun nr : ℤ × ℤ => fjMatrix m nr.1 nr.2 := by
  rintro ⟨n, r⟩ ⟨n', r'⟩ h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [fjMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one] at h00 h01
  ext
  · exact mul_left_cancel₀ two_ne_zero h00
  · exact h01

/-- **The Fourier expansion of `φ_m`**: `φ_m(τ, z) = ∑_{n, r} a(2n, r; r, 2m) e^{2πi (nτ + rz)}`. -/
theorem hasSum_fjCoeff (F : SiegelModularForm (Fin 2) k) (m : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ => F.coeff (fjMatrix m nr.1 nr.2) *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (fjCoeff F (2 * m) τ z) := by
  let ι : ℤ × ℤ → {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 2 * m} :=
    fun nr => ⟨fjMatrix m nr.1 nr.2, rfl⟩
  have hι : Function.Injective ι := fun a b h =>
    fjMatrix_injective m (congrArg Subtype.val h)
  have hs := (summable_fjCoeff F (2 * m) hτ z).hasSum
  have hzero : ∀ M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 2 * m}, M ∉ Set.range ι →
      F.coeff M.1 * fjTerm M.1 τ z = 0 := by
    intro M hM
    by_contra hne
    have ha : F.coeff M.1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hsym := F.isSymm_of_coeff_ne_zero ha
    obtain ⟨n, hn⟩ := F.even_of_coeff_ne_zero ha 0
    apply hM
    refine ⟨(n, M.1 0 1), Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · change 2 * n = M.1 0 0
      rw [hn]
      ring
    · rfl
    · change M.1 0 1 = M.1 1 0
      exact (hsym.apply 0 1).symm
    · change 2 * m = M.1 1 1
      exact M.2.symm
  have h : HasSum ((fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 2 * m} =>
      F.coeff M.1 * fjTerm M.1 τ z) ∘ ι) (fjCoeff F (2 * m) τ z) :=
    (hι.hasSum_iff hzero).mpr hs
  convert h using 1
  funext nr
  change _ = F.coeff (fjMatrix m nr.1 nr.2) * fjTerm (fjMatrix m nr.1 nr.2) τ z
  congr 1
  unfold fjTerm
  congr 1
  simp only [fjMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  push_cast
  ring

/-- The coefficient `a(2n, r; r, 2m)` vanishes unless `r² ≤ 4nm`. -/
theorem sq_le_of_coeff_fjMatrix_ne_zero (F : SiegelModularForm (Fin 2) k) {m n r : ℤ}
    (h : F.coeff (fjMatrix m n r) ≠ 0) : r ^ 2 ≤ 4 * n * m := by
  have hdet := (F.posSemidef_of_coeff_ne_zero h).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [fjMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] at hdet
  have hR : ((r ^ 2 : ℤ) : ℝ) ≤ ((4 * n * m : ℤ) : ℝ) := by
    push_cast at hdet ⊢
    linarith
  exact_mod_cast hR

/-- **The `m`-th Fourier–Jacobi coefficient of a Siegel modular form of degree two and weight `k`
is a Jacobi form of weight `k` and index `m`.** -/
noncomputable def SiegelModularForm.fourierJacobi (F : SiegelModularForm (Fin 2) k) (m : ℤ) :
    JacobiForm k m where
  toFun := fjCoeff F (2 * m)
  holo p hp := differentiableAt_fjCoeff F (2 * m) hp
  modular p q r s h τ hτ z := by
    rw [F.fjCoeff_modular (2 * m) p q r s h hτ z]
    congr 3
    push_cast
    ring
  elliptic l n τ z := by
    rw [fjCoeff_add_int_right, F.fjCoeff_add_int_mul]
    congr 3
    push_cast
    ring
  expansion := ⟨fun n r => F.coeff (fjMatrix m n r),
    fun _ _ h => sq_le_of_coeff_fjMatrix_ne_zero F h, fun _ hτ z => hasSum_fjCoeff F m hτ z⟩

theorem SiegelModularForm.fourierJacobi_apply (F : SiegelModularForm (Fin 2) k) (m : ℤ)
    (τ z : ℂ) : (F.fourierJacobi m).toFun τ z = fjCoeff F (2 * m) τ z := rfl

/-- **The Fourier–Jacobi expansion with Jacobi forms as coefficients**:
`F(τ, z, τ') = ∑_{m ≥ 0} φ_m(τ, z) e^{2πi m τ'}`. -/
theorem SiegelModularForm.hasSum_fourierJacobi_nat (F : SiegelModularForm (Fin 2) k)
    {τ z τ' : ℂ} (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    HasSum (fun m : ℕ => (F.fourierJacobi m).toFun τ z * cexp (2 * π * I * m * τ'))
      (F ⟨_, hZ⟩) := by
  have h := F.hasSum_fourierJacobi hZ
  let ι : ℕ → ℤ := fun m => 2 * (m : ℤ)
  have hι : Function.Injective ι := fun a b h => by
    have : (a : ℤ) = b := mul_left_cancel₀ two_ne_zero h
    exact_mod_cast this
  have hzero : ∀ c : ℤ, c ∉ Set.range ι → fjCoeff F c τ z * cexp (π * I * (c * τ')) = 0 := by
    intro c hc
    rcases Int.even_or_odd c with he | ho
    · rcases lt_or_ge c 0 with hneg | hpos
      · rw [fjCoeff_eq_zero_of_neg F hneg, zero_mul]
      · exfalso
        apply hc
        obtain ⟨r, hr⟩ := he
        have hr0 : 0 ≤ r := by omega
        refine ⟨r.toNat, ?_⟩
        change 2 * ((r.toNat : ℕ) : ℤ) = c
        rw [Int.toNat_of_nonneg hr0]
        omega
    · rw [fjCoeff_eq_zero_of_odd F ho, zero_mul]
  have h' := (hι.hasSum_iff hzero).mpr h
  convert h' using 1
  funext m
  change fjCoeff F (2 * (m : ℤ)) τ z * _ = fjCoeff F (2 * (m : ℤ)) τ z * _
  congr 2
  simp only [ι]
  push_cast
  ring

end TauTrack.Siegel
