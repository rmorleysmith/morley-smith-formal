module

public import TauTrack.Siegel.SiegelPhi
public import TauTrack.Siegel.CuspForm
import Mathlib.Tactic

/-!
# Cusp forms of degree two are the kernel of `Φ`

`SiegelModularForm.isCusp_iff_siegelPhi_eq_zero`: for a Siegel modular form `F` of degree two,

  `a(M) = 0` for every `M` that is not positive definite  ⟺  `Φ F = 0`.

* `⟹`: every term of `φ_0` has `M₁₁ = 0`, so `M` is not positive definite.
* `⟸`: if `Φ F = 0` then its `q`-expansion coefficients `a(2n 0; 0 0)` vanish (uniqueness of the
  expansion), hence `a(M) = 0` whenever `M₁₁ = 0`. A positive semidefinite integral `M` that is
  not positive definite has determinant `0`; then `Wᵀ M W` has lower right entry `0` for a
  suitable `W ∈ SL(2, ℤ)` (its second column is a primitive vector in the kernel of `M`), and
  `a(Wᵀ M W) = a(M)`.

Batch S5 (`Φ` in degree two; Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
The statement in every degree is `SiegelModularForm.phi_eq_zero_iff_isCusp'`
(`CornerCompletion.lean`).
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularForm
open scoped Real MatrixGroups

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-- The expansion of `φ_0(τ, 0)` over `n ∈ ℤ`. -/
theorem hasSum_fjCoeff_zero_int (F : SiegelModularForm (Fin 2) k) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => F.coeff (fjMatrix 0 n 0) * cexp (2 * π * Complex.I * (n * τ)))
      (fjCoeff F 0 τ 0) := by
  have h := hasSum_fjCoeff F 0 hτ 0
  rw [mul_zero] at h
  let ι : ℤ → ℤ × ℤ := fun n => (n, 0)
  have hι : Function.Injective ι := fun a b hab => congrArg Prod.fst hab
  have hzero : ∀ nr : ℤ × ℤ, nr ∉ Set.range ι →
      F.coeff (fjMatrix 0 nr.1 nr.2) * cexp (2 * π * Complex.I * (nr.1 * τ + nr.2 * 0)) = 0 := by
    rintro ⟨n, r⟩ hnr
    have hr : r ≠ 0 := fun hr => hnr ⟨n, by simp only [ι]; rw [hr]⟩
    rw [coeff_fjMatrix_zero_eq_zero F (Or.inl hr), zero_mul]
  have h' := (hι.hasSum_iff hzero).mpr h
  convert h' using 1
  funext n
  simp [ι]

/-- If `Φ F = 0` then the coefficients `a(2n 0; 0 0)` vanish. -/
theorem coeff_fjMatrix_zero_of_siegelPhi (F : SiegelModularForm (Fin 2) k)
    (hF : F.siegelPhi = 0) (n : ℤ) : F.coeff (fjMatrix 0 n 0) = 0 := by
  have hτ : ∀ x : ℝ, 0 < (((x : ℂ) + (2 : ℝ) * Complex.I) / 2).im := by
    intro x
    simp
  have hval : ∀ x : ℝ, fjCoeff F 0 (((x : ℂ) + (2 : ℝ) * Complex.I) / 2) 0 = 0 := by
    intro x
    have h := congrArg (fun f : ModularForm 𝒮ℒ k => f ⟨_, hτ x⟩) hF
    simpa [SiegelModularForm.siegelPhi_apply] using h
  have hα : ∀ x : ℝ, HasSum (fun c : ℤ => F.coeff (fjMatrix 0 c 0) *
      cexp (π * Complex.I * (c * ((x : ℂ) + (2 : ℝ) * Complex.I)))) ((fun _ : ℝ => (0 : ℂ)) x) := by
    intro x
    have h := hasSum_fjCoeff_zero_int F (hτ x)
    rw [hval x] at h
    convert h using 1
    funext c
    congr 2
    ring
  have hαs : Summable fun c : ℤ => ‖F.coeff (fjMatrix 0 c 0) *
      cexp (π * Complex.I * (c * ((2 : ℝ) * Complex.I)))‖ := by
    have h := summable_norm_iff.mpr (hα 0).summable
    refine h.congr fun c => ?_
    rw [Complex.ofReal_zero, zero_add]
  exact eq_of_hasSum_cexp_int (α := fun c : ℤ => F.coeff (fjMatrix 0 c 0)) (β := fun _ => 0)
    (g := fun _ => 0) 2 hαs (by simp) hα (fun x => by simp) n

/-- If `Φ F = 0` then `a(M) = 0` for every `M` with lower right entry `0`. -/
theorem coeff_eq_zero_of_siegelPhi (F : SiegelModularForm (Fin 2) k) (hF : F.siegelPhi = 0)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (h11 : M 1 1 = 0) : F.coeff M = 0 := by
  by_contra ha
  have hs := F.isSymm_of_coeff_ne_zero ha
  have h01 := apply_zero_one_eq_zero hs (F.posSemidef_of_coeff_ne_zero ha) h11
  have h10 : M 1 0 = 0 := by rw [hs.apply 0 1, h01]
  obtain ⟨n, hn⟩ := F.even_of_coeff_ne_zero ha 0
  have hM : M = fjMatrix 0 n 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · change M 0 0 = 2 * n
      rw [hn]
      ring
    · exact h01
    · exact h10
    · change M 1 1 = 2 * 0
      rw [h11]
      ring
  rw [hM] at ha
  exact ha (coeff_fjMatrix_zero_of_siegelPhi F hF n)

theorem conj_apply_one_one (W M : Matrix (Fin 2) (Fin 2) ℤ) :
    (Wᵀ * M * W) 1 1 =
      W 0 1 * (M 0 0 * W 0 1 + M 0 1 * W 1 1) + W 1 1 * (M 1 0 * W 0 1 + M 1 1 * W 1 1) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Cusp forms of degree two are the kernel of Siegel's `Φ` operator.** -/
theorem SiegelModularForm.isCusp_iff_siegelPhi_eq_zero (F : SiegelModularForm (Fin 2) k) :
    F.IsCusp ↔ F.siegelPhi = 0 := by
  constructor
  · intro hF
    refine DFunLike.ext _ _ fun z => ?_
    rw [F.siegelPhi_apply]
    have h : ∀ M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 0},
        F.coeff M.1 * fjTerm M.1 (z : ℂ) 0 = 0 := fun M => by
      have hnot : ¬ (M.1.map (Int.cast : ℤ → ℝ)).PosDef := fun hp => by
        have := hp.diag_pos (i := 1)
        rw [Matrix.map_apply, M.2] at this
        simp at this
      rw [hF M.1 hnot, zero_mul]
    simp only [fjCoeff, h, tsum_zero]
    rfl
  · intro hF M hM
    by_contra ha
    have hs := F.isSymm_of_coeff_ne_zero ha
    have hpsd := F.posSemidef_of_coeff_ne_zero ha
    have h10 : M 1 0 = M 0 1 := hs.apply 0 1
    -- the determinant vanishes
    have h00 : (0 : ℝ) ≤ (M 0 0 : ℝ) := by
      have := hpsd.diag_nonneg (i := 0)
      simpa using this
    have hdet : (M 0 1 : ℝ) ^ 2 ≤ (M 0 0 : ℝ) * (M 1 1 : ℝ) := by
      have hd := hpsd.det_nonneg
      rw [Matrix.det_fin_two] at hd
      simp only [Matrix.map_apply, h10] at hd
      nlinarith
    have hmap : M.map (Int.cast : ℤ → ℝ) =
        !![(M 0 0 : ℝ), (M 0 1 : ℝ); (M 0 1 : ℝ), (M 1 1 : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10]
    have hdet0 : (M 0 1 : ℝ) ^ 2 = (M 0 0 : ℝ) * (M 1 1 : ℝ) := by
      by_contra hne
      have hlt : (M 0 1 : ℝ) ^ 2 < (M 0 0 : ℝ) * (M 1 1 : ℝ) := lt_of_le_of_ne hdet hne
      have hpos : (0 : ℝ) < (M 0 0 : ℝ) := by
        rcases eq_or_lt_of_le h00 with h0 | h0
        · rw [← h0, zero_mul] at hlt
          nlinarith [sq_nonneg (M 0 1 : ℝ)]
        · exact h0
      apply hM
      rw [hmap]
      exact posDef_two hpos hlt
    have hdetZ : M 0 1 ^ 2 = M 0 0 * M 1 1 := by exact_mod_cast hdet0
    by_cases ha0 : M 0 0 = 0
    · -- exchange the two variables
      have h := F.coeff_swap M
      rw [coeff_eq_zero_of_siegelPhi F hF (M := !![M 1 1, M 1 0; M 0 1, M 0 0]) ha0] at h
      have hk : ((-1 : ℂ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
      exact ha ((mul_eq_zero.mp h.symm).resolve_left hk)
    · -- a primitive vector in the kernel of `M`
      have hg : ((Int.gcd (M 0 0) (M 0 1) : ℕ) : ℤ) ≠ 0 := by
        intro h
        have := Int.gcd_eq_zero_iff.mp (by exact_mod_cast h)
        exact ha0 this.1
      obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (M 0 0) (M 0 1)
      obtain ⟨b', hb'⟩ := Int.gcd_dvd_right (M 0 0) (M 0 1)
      have hbez := Int.gcd_eq_gcd_ab (M 0 0) (M 0 1)
      generalize ((Int.gcd (M 0 0) (M 0 1) : ℕ) : ℤ) = g at hg ha' hb' hbez
      generalize Int.gcdA (M 0 0) (M 0 1) = A at hbez
      generalize Int.gcdB (M 0 0) (M 0 1) = B at hbez
      have hbez' : a' * A + b' * B = 1 := by
        have : g * (a' * A + b' * B) = g * 1 := by
          rw [ha', hb'] at hbez
          linear_combination -hbez
        exact mul_left_cancel₀ hg this
      have hk : a' * M 1 1 = g * b' ^ 2 := by
        have : g * (a' * M 1 1) = g * (g * b' ^ 2) := by
          rw [ha', hb'] at hdetZ
          linear_combination -hdetZ
        exact mul_left_cancel₀ hg this
      have hWU : (!![A, -b'; B, a'] : Matrix (Fin 2) (Fin 2) ℤ) * !![a', b'; -B, A] = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | linear_combination hbez' | ring1
      have hdetW : (!![A, -b'; B, a'] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        rw [Matrix.det_fin_two]
        simp
        linear_combination hbez'
      have h11 : ((!![A, -b'; B, a'] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M * !![A, -b'; B, a']) 1 1 = 0 := by
        rw [conj_apply_one_one]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
          Matrix.cons_val_fin_one]
        rw [h10, ha', hb']
        linear_combination a' * hk
      have hc := F.coeff_conj !![a', b'; -B, A] !![A, -b'; B, a'] hWU M
      rw [coeff_eq_zero_of_siegelPhi F hF h11, hdetW, Int.cast_one, _root_.one_zpow, one_mul] at hc
      exact ha hc.symm

end TauTrack.Siegel
