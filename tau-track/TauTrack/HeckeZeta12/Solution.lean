module

public import TauTrack.PsiRankinSelberg.PsiLSeries

/-!
# Solution: the functional equation of `L(ψ, s)` for a Hecke character of `ℚ(ζ₁₂)`

Restates `Challenge.lean` and proves it from `TauTrack.PsiRankinSelberg`:

* `ψ` on ideals is `PsiRankinSelberg/PsiIdeal.psiHom` (`psi_eq`), a monoid-with-zero homomorphism;
* the ideal sum is the Rankin–Selberg series `L_RS(t) = Σ_N (Σ_{m²n = N} η(m) m³ aₙ b̄ₙ) N^{−t}`
  (`η` the character `χ₁₂χ̄₋₃` modulo 144)
  of the coefficients `aₙ` of `f₁ = ¼ Σ_{α ∈ ℤ[i]} Φ₁(α) q^{N(α)} ∈ S₂(Γ₀(144), χ₁₂)` and `bₙ` of
  `f₂ = η(2z)³η(6z)³`, coefficient by coefficient
  (`PsiRankinSelberg/PsiLSeries.LSeries_rsCoeff_eq_tsum_ideals`, from the local identity at every prime);
* `Λ = completedRS` is entire with `Λ(4 − t) = −Λ(t)` (`PsiRankinSelberg/RankinL`), by Shimura's unfolding of
  the Rankin–Selberg integral at `Γ₀(144)` and the computation of the sign cusp by cusp
  (`PsiRankinSelberg/DualSign`); it is not identically zero because the first coefficient is `1`
  (`PsiRankinSelberg/PsiLSeries.exists_completedRS_ne_zero`).
-/

@[expose] public section

open NumberField Complex
open scoped nonZeroDivisors

-- The workshop instance `Fact p.Prime → NeZero p` changes how the numerals `3` and `4` elaborate
-- (through `Nat.fact_prime_two`, `Nat.fact_prime_three`); switched off so that the statements
-- below elaborate exactly as in `Challenge.lean`.
attribute [-instance] TauTrack.Zeta12.JacobiHecke.neZeroOfFactPrime
-- The workshop's instances for `ℚ(ζ₁₂)` are switched off for the same reason: the definitions below
-- use the instances declared here, as in `Challenge.lean`.
attribute [-instance] TauTrack.PsiRankinSelberg.CycloTwelve.instNeZeroRatCastOfNatNat_tauTrack
attribute [-instance] TauTrack.PsiRankinSelberg.CycloTwelve.isCyclotomicExtension_Kz
attribute [-instance] TauTrack.PsiRankinSelberg.CycloTwelve.instNeZeroNatOfNat_tauTrack

namespace HeckeZeta12

instance instNeZeroTwelve : NeZero ((12 : ℕ) : ℚ) := ⟨by norm_num⟩

instance instIsCyclotomicExtensionTwelve : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
  CyclotomicField.isCyclotomicExtension 12 ℚ

/-- `ζ₁₂` as an element of the ring of integers of `ℚ(ζ₁₂)`. -/
noncomputable def zeta : 𝓞 (CyclotomicField 12 ℚ) :=
  (IsCyclotomicExtension.zeta_spec 12 ℚ (CyclotomicField 12 ℚ)).toInteger

/-- `c₀ + c₁ζ + c₂ζ² + c₃ζ³`. -/
noncomputable def coordOf (c : Fin 4 → ℤ) : 𝓞 (CyclotomicField 12 ℚ) :=
  (c 0 : 𝓞 (CyclotomicField 12 ℚ)) + c 1 * zeta + c 2 * zeta ^ 2 + c 3 * zeta ^ 3

/-- The relative norm to `ℚ(i)`, `a + bi`, in coordinates. -/
def normI (c : Fin 4 → ℤ) : ℤ × ℤ :=
  (c 0 ^ 2 + c 0 * c 2 - c 1 ^ 2 - c 1 * c 3 + c 2 ^ 2 - c 3 ^ 2,
    c 0 * c 1 + 2 * c 0 * c 3 - c 1 * c 2 + c 2 * c 3)

/-- The relative norm to `ℚ(ρ)`, `c' + d'ρ`, in coordinates. -/
def normRho (c : Fin 4 → ℤ) : ℤ × ℤ :=
  (c 0 ^ 2 + 2 * c 1 * c 3 - c 2 ^ 2 + c 3 ^ 2 + (2 * c 0 * c 2 - c 1 ^ 2 - 2 * c 1 * c 3 + c 2 ^ 2),
    2 * c 0 * c 2 - c 1 ^ 2 - 2 * c 1 * c 3 + c 2 ^ 2)

/-- The absolute norm `a² + b²`. -/
def normC (c : Fin 4 → ℤ) : ℤ := (normI c).1 ^ 2 + (normI c).2 ^ 2

/-- `log₉`: the `k` with `a + bi ≡ (1 + i)^k mod 3`, indexed by `a + 3b` (value `0` at `0`). -/
def logF9 (x : ZMod 3 × ZMod 3) : ℕ := [0, 0, 4, 6, 1, 7, 2, 3, 5].getD (x.1.val + 3 * x.2.val) 0

/-- `log₄`: the `k` with `c + dρ ≡ ρ^k mod 2`, indexed by `c + 2d` (value `0` at `0`). -/
def logF4 (x : ZMod 2 × ZMod 2) : ℕ := [0, 0, 1, 2].getD (x.1.val + 2 * x.2.val) 0

/-- `Φ₁(a + bi) = (−1)^b ω₁(a + bi) (a − bi)`, with `w = e^{2πi/24}`, `i = w⁶`. -/
def Phi1 (w : ℂ) (α : ℤ × ℤ) : ℂ :=
  w ^ (12 * (α.2 : ZMod 2).val + 3 * logF9 ((α.1 : ZMod 3), (α.2 : ZMod 3))) * (α.1 - α.2 * w ^ 6)

/-- `Φ₂(c + dρ) = ω₂(c + dρ) (c + dρ)²`, with `ρ = w⁸`. -/
def Phi2 (w : ℂ) (β : ℤ × ℤ) : ℂ :=
  w ^ (8 * logF4 ((β.1 : ZMod 2), (β.2 : ZMod 2))) * (β.1 + β.2 * w ^ 8) ^ 2

/-- `ψ(c₀ + c₁ζ + c₂ζ² + c₃ζ³)`. -/
noncomputable def psiC (c : Fin 4 → ℤ) : ℂ :=
  if IsCoprime (normC c) 6 then
    Phi1 (cexp (2 * Real.pi * I / 24)) (normI c) * Phi2 (cexp (2 * Real.pi * I / 24)) (normRho c)
  else 0

open Classical in
/-- `ψ` on the ideals of `𝓞 K`: its value at a generator. -/
noncomputable def psi (𝔞 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : ℂ :=
  if h : ∃ c : Fin 4 → ℤ, 𝔞 = Ideal.span {coordOf c} then psiC (Classical.choose h) else 0

/-! ### The definitions agree with those of `TauTrack.PsiRankinSelberg` -/

theorem zeta_eq : zeta = TauTrack.PsiRankinSelberg.CycloTwelve.ζ := rfl

theorem coordOf_eq (c : Fin 4 → ℤ) : coordOf c = TauTrack.PsiRankinSelberg.CycloTwelve.coord c := rfl

theorem psiC_eq (c : Fin 4 → ℤ) :
    psiC c = TauTrack.PsiRankinSelberg.PsiIdeal.psiElt (TauTrack.PsiRankinSelberg.CycloTwelve.coord c) := by
  simp only [TauTrack.PsiRankinSelberg.PsiIdeal.psiElt, TauTrack.PsiRankinSelberg.PsiIdeal.n1, TauTrack.PsiRankinSelberg.PsiIdeal.n2,
    TauTrack.PsiRankinSelberg.PsiIdeal.phiI, TauTrack.PsiRankinSelberg.PsiIdeal.phiR, TauTrack.PsiRankinSelberg.PsiIdeal.coords_coord]
  rfl

theorem psi_eq (𝔞 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : psi 𝔞 = TauTrack.PsiRankinSelberg.PsiIdeal.psiHom 𝔞 := by
  have hex : ∃ c : Fin 4 → ℤ, 𝔞 = Ideal.span {coordOf c} := by
    obtain ⟨x, rfl⟩ := TauTrack.PsiRankinSelberg.PsiIdeal.exists_span 𝔞
    exact ⟨TauTrack.PsiRankinSelberg.PsiIdeal.coords x, by rw [coordOf_eq, TauTrack.PsiRankinSelberg.PsiIdeal.coord_coords]⟩
  rw [psi, dif_pos hex]
  conv_rhs => rw [Classical.choose_spec hex]
  rw [psiC_eq, TauTrack.PsiRankinSelberg.PsiIdeal.psiHom_span, coordOf_eq]

/-! ### The statements -/

theorem psi_mul (𝔞 𝔟 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : psi (𝔞 * 𝔟) = psi 𝔞 * psi 𝔟 := by
  rw [psi_eq, psi_eq, psi_eq, map_mul]

theorem psi_top : psi ⊤ = 1 := by
  rw [psi_eq, ← Ideal.one_eq_top, map_one]

theorem summable_psi {t : ℂ} (ht : 5 / 2 < t.re) :
    Summable fun 𝔞 : (Ideal (𝓞 (CyclotomicField 12 ℚ)))⁰ ↦
      psi 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : ℂ) ^ t := by
  refine (TauTrack.PsiRankinSelberg.PsiLSeries.summable_idealTerm_psi ht).congr fun 𝔞 ↦ ?_
  rw [TauCeti.idealTerm_def, psi_eq]
  rfl

theorem functional_equation :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∃ t, Λ t ≠ 0) ∧
      (∀ t : ℂ, 7 / 2 < t.re → Λ t = 2 * (144 : ℂ) ^ (t - 1) * (Real.pi : ℂ) ^ (1 - t) *
        ((4 * Real.pi : ℝ) : ℂ) ^ (-t) * Gamma (t - 1) * Gamma t *
          ∑' 𝔞 : (Ideal (𝓞 (CyclotomicField 12 ℚ)))⁰,
            psi 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : ℂ) ^ t) ∧
      (∀ t, Λ (4 - t) = -Λ t) ∧ Λ 2 = 0 := by
  refine ⟨TauTrack.PsiRankinSelberg.RankinL.completedRS, TauTrack.PsiRankinSelberg.RankinL.differentiable_completedRS,
    TauTrack.PsiRankinSelberg.PsiLSeries.exists_completedRS_ne_zero, fun t ht ↦ ?_,
    TauTrack.PsiRankinSelberg.RankinL.completedRS_four_sub, TauTrack.PsiRankinSelberg.PsiLSeries.completedRS_two_eq_zero⟩
  rw [TauTrack.PsiRankinSelberg.RankinL.completedRS_eq ht,
    TauTrack.PsiRankinSelberg.PsiLSeries.LSeries_rsCoeff_eq_tsum_ideals (by linarith)]
  simp only [psi_eq]

end HeckeZeta12
