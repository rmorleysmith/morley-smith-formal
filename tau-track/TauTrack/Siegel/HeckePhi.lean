module

public import TauTrack.Siegel.HeckeFourier
public import TauTrack.Siegel.SiegelPhiHom
public import TauTrack.CauchyDirichlet.Hecke
import Mathlib.Tactic

/-!
# `T(p)` and Siegel's `Φ` operator; `T(p)` preserves cusp forms

Degree two, `p` prime, any integer weight `k`.

* `SiegelModularForm.qExpansion_coeff_siegelPhi`: the `q`-expansion of `Φ F` is
  `∑_{n ≥ 0} A(n, 0, 0) qⁿ`, with `A(n, r, m) = F.coeff₂ (n, r, m)`.
* `siegelPhi_hecke`: **`Φ(T(p) F) = (1 + p^{k−2}) · T_p(Φ F)`**, an identity of modular forms of
  level one; `T_p` is TauCeti's `heckeTLevelOne`. As linear maps: `siegelPhiₗ_comp_hecke`.
* `SiegelModularForm.IsCusp.hecke`: **`T(p)` maps cusp forms to cusp forms**; `heckeCusp` is the
  restriction.
* `siegelPhi_eigen`: if `T(p) F = λ F` then `(1 + p^{k−2}) T_p(Φ F) = λ Φ F`. So for an
  eigenform `F` that is not a cusp form, `Φ F` is an eigenform of `T_p` with eigenvalue
  `λ / (1 + p^{k−2})` (when `1 + p^{k−2} ≠ 0`).

Proof of the identity: both sides are modular forms of level one, so it is enough to compare
`q`-expansions (`ModularForm.qExpansion_injective`). The left side has coefficients
`A*(n, 0, 0)`, computed in `coeff₂_hecke_left`; the right side is `U_p + p^{k−1} V_p` applied to
`∑ A(n, 0, 0) qⁿ` (`qExpansion_heckeTLevelOne_prime`).

Batch S18(c) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularForm PowerSeries
open scoped Real MatrixGroups

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

theorem fjMatrix_zero_eq_triMatrix (n : ℤ) : fjMatrix 0 n 0 = triMatrix (n, 0, 0) := by
  simp [fjMatrix, triMatrix]

/-- The expansion of `Φ F` over `n ∈ ℕ`. -/
theorem SiegelModularForm.hasSum_siegelPhi_nat (F : SiegelModularForm (Fin 2) k) (τ : ℍ) :
    HasSum (fun n : ℕ => F.coeff₂ ((n : ℤ), 0, 0) • Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (F.siegelPhi τ) := by
  have h1 := hasSum_fjCoeff_zero_int F (τ := (τ : ℂ)) τ.im_pos
  have hzero : ∀ c : ℤ, c ∉ Set.range ((↑) : ℕ → ℤ) →
      F.coeff (fjMatrix 0 c 0) * cexp (2 * π * Complex.I * (c * (τ : ℂ))) = 0 := by
    intro c hc
    have hneg : c < 0 := by
      by_contra hcn
      exact hc ⟨c.toNat, Int.toNat_of_nonneg (not_lt.mp hcn)⟩
    rw [coeff_fjMatrix_zero_eq_zero F (Or.inr hneg), zero_mul]
  have h2 := ((Nat.cast_injective (R := ℤ)).hasSum_iff hzero).mpr h1
  rw [F.siegelPhi_apply]
  convert h2 using 1
  funext n
  simp only [Function.comp_apply, smul_eq_mul, SiegelModularForm.coeff₂,
    fjMatrix_zero_eq_triMatrix]
  congr 1
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The `q`-expansion of `Φ F`**: its `n`-th coefficient is `A(n, 0, 0)`. -/
theorem SiegelModularForm.qExpansion_coeff_siegelPhi (F : SiegelModularForm (Fin 2) k) (n : ℕ) :
    (qExpansion 1 F.siegelPhi).coeff n = F.coeff₂ ((n : ℤ), 0, 0) :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    F.hasSum_siegelPhi_nat n).symm

/-- **`Φ(T(p) F) = (1 + p^{k−2}) · T_p(Φ F)`.** -/
theorem siegelPhi_hecke {p : ℕ} [NeZero p] (hp : p.Prime) (F : SiegelModularForm (Fin 2) k) :
    (hecke k p F).siegelPhi =
      (1 + (p : ℂ) ^ (k - 2)) • TauCeti.heckeTLevelOne k p F.siegelPhi := by
  apply ModularForm.qExpansion_injective one_pos one_mem_strictPeriods_SL
  change qExpansion 1 (hecke k p F).siegelPhi =
    qExpansion 1 ((1 + (p : ℂ) ^ (k - 2)) • ⇑(TauCeti.heckeTLevelOne k p F.siegelPhi))
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    CauchyDirichlet.qExpansion_heckeTLevelOne_prime k hp]
  ext n
  rw [SiegelModularForm.qExpansion_coeff_siegelPhi, coeff₂_hecke_left hp]
  simp only [map_smul, map_add, CauchyDirichlet.coeff_U, CauchyDirichlet.coeff_V, smul_eq_mul,
    SiegelModularForm.qExpansion_coeff_siegelPhi, Nat.cast_mul, Int.natCast_dvd_natCast]
  by_cases hd : p ∣ n
  · simp only [hd, ↓reduceIte, Int.natCast_div]
  · simp only [hd, ↓reduceIte, mul_zero]

/-- `Φ ∘ T(p) = (1 + p^{k−2}) · T_p ∘ Φ` as linear maps. -/
theorem siegelPhiₗ_comp_hecke {p : ℕ} [NeZero p] (hp : p.Prime) :
    siegelPhiₗ k ∘ₗ hecke k p =
      (1 + (p : ℂ) ^ (k - 2)) • (TauCeti.heckeTLevelOne k p ∘ₗ siegelPhiₗ k) :=
  LinearMap.ext fun F => siegelPhi_hecke hp F

/-- **`T(p)` maps cusp forms to cusp forms.** -/
theorem SiegelModularForm.IsCusp.hecke {p : ℕ} [NeZero p] (hp : p.Prime)
    {F : SiegelModularForm (Fin 2) k} (hF : F.IsCusp) : (Siegel.hecke k p F).IsCusp := by
  rw [SiegelModularForm.isCusp_iff_siegelPhi_eq_zero] at hF ⊢
  rw [siegelPhi_hecke hp, hF, map_zero, smul_zero]

/-- `T(p)` on the space of cusp forms of degree two. -/
noncomputable def heckeCusp (k : ℤ) {p : ℕ} [NeZero p] (hp : p.Prime) :
    Module.End ℂ (cuspSubmodule (Fin 2) k) :=
  (hecke k p).restrict fun _ hF => mem_cuspSubmodule.mpr ((mem_cuspSubmodule.mp hF).hecke hp)

@[simp] theorem coe_heckeCusp {p : ℕ} [NeZero p] (hp : p.Prime)
    (F : cuspSubmodule (Fin 2) k) : (heckeCusp k hp F : SiegelModularForm (Fin 2) k) =
      hecke k p F.1 := rfl

/-- If `T(p) F = c F`, then `(1 + p^{k−2}) T_p(Φ F) = c Φ F`. -/
theorem siegelPhi_eigen {p : ℕ} [NeZero p] (hp : p.Prime) {F : SiegelModularForm (Fin 2) k}
    {c : ℂ} (hF : hecke k p F = c • F) :
    (1 + (p : ℂ) ^ (k - 2)) • TauCeti.heckeTLevelOne k p F.siegelPhi = c • F.siegelPhi := by
  rw [← siegelPhi_hecke hp, hF, SiegelModularForm.siegelPhi_smul]

end TauTrack.Siegel
