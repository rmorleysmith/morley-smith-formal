module

public import TauTrack.PsiRankinSelberg.CycloTwelve
public import TauTrack.PsiRankinSelberg.RankinHecke
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic

/-!
# The Hecke character `ψ` on the ideals of `ℤ[ζ₁₂]`

S69, the ideal layer of stage 5(d) (`docs/S69-RANKIN-SELBERG-P.md`).

* **The two weights on lattice points.** `φ_i(a + bi) = Φ₁(a, b)` on `ℤ[i]` and
  `φ_ρ(c + dω) = Φ₂(c, d)` on `ℤ[ω]` (`HeckeSplit`). On elements prime to `6`, `φ_i` is invariant
  under the four units (`phiI_unit_mul`) and multiplicative (`phiI_mul`: through the primary
  associate, where it is the monoid homomorphism `g₁`); `φ_ρ` is `g₂` on elements prime to `2`, so
  multiplicative (`phiR_mul`), and `1` on the six units (`phiR_unit`).
* **The two norm maps** `N₁ : 𝓞 K → ℤ[i]`, `N₂ : 𝓞 K → ℤ[ω]` (`n1`, `n2`) are multiplicative, with
  `N(N₁π) = N(N₂π) = N(π)` (`nrm_n1`, `nrm_n2`).
* **`ψ` on elements**: `ψ(π) = φ_i(N₁π) φ_ρ(N₂π)` when `N(π)` is prime to `6`, else `0`
  (`psiElt`). By `HeckeSplit.psi_split` this is the Hecke character of `P`,
  `ψ(π) = χ_f(π) σ₁(π)² σ₇(π)³ σ₁₁(π)` (`psiElt_coord_eq_hecke`). It is multiplicative and
  unit-invariant (`psiElt_mul`, `psiElt_unit_mul`).
* **`ψ` on ideals**: `ψ(𝔞) = ψ(generator)`, a `MonoidWithZeroHom` on the ideals of the principal
  ideal ring `𝓞 K` (`psiHom`, `psiHom_span`), vanishing exactly where it should not be seen,
  on ideals of norm not prime to `6` (`psiHom_eq_zero_of_not_coprime`). As a TauCeti ideal
  arithmetic function it is multiplicative (`isMultiplicative_psiArith`).
-/

@[expose] public section

open NumberField Ideal
open scoped nonZeroDivisors

namespace TauTrack.PsiRankinSelberg.PsiIdeal

open TauTrack TauTrack.LatticeLadder TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.CycloTwelve TauTrack.PsiRankinSelberg.HeckeSplit
  TauTrack.PsiRankinSelberg.ThetaCoeffs TauTrack.PsiRankinSelberg.F1Form TauTrack.Zeta12.JacobiHecke
  TauTrack.Zeta12.RootNumberLocal TauTrack.PsiRankinSelberg.Eta26Form

local notation "ℤ[i]" => GaussianInt

open Lean.Parser.Tactic in
/-- Unfold the coordinates in `ℤ[ω]`. -/
local macro "qs" loc:(location)? : tactic =>
  `(tactic| simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_id] $[$loc]?)

/-! ### Residues of a norm prime to `6` -/

theorem cast_ne_zero_of_isCoprime {N : ℤ} {q : ℕ} (h : IsCoprime N 6) (hq : q ∣ 6) (hq1 : q ≠ 1) :
    (N : ZMod q) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have := h.isUnit_of_dvd' h0 (by exact_mod_cast hq)
  rw [Int.isUnit_iff] at this
  omega

/-! ### The Gaussian weight -/

/-- `φ_i(a + bi) = Φ₁(a, b)`. -/
noncomputable def phiI (α : ℤ[i]) : ℂ := Phi1 w24 (α.re, α.im)

theorem gauss_unit {u : ℤ[i]} (hu : u * star u = 1) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg Zsqrtd.re hu
    rw [mul_star_eq, Zsqrtd.re_intCast, Zsqrtd.re_one] at this
    exact this
  have h1 : u.re ≤ 1 := by nlinarith
  have h2 : -1 ≤ u.re := by nlinarith
  have h3 : u.im ≤ 1 := by nlinarith
  have h4 : -1 ≤ u.im := by nlinarith
  obtain ⟨x, y⟩ := u
  simp only at hn h1 h2 h3 h4
  interval_cases x <;> interval_cases y <;> simp_all [Zsqrtd.ext_iff]

theorem gauss_res {α : ℤ[i]} (h : IsCoprime (ladderGauss.nrm α) 6) :
    ((α.re : ZMod 2) + (α.im : ZMod 2)) = 1 ∧ ((α.re : ZMod 3), (α.im : ZMod 3)) ≠ (0, 0) := by
  have h2 := cast_ne_zero_of_isCoprime h (q := 2) (by norm_num) (by norm_num)
  have h3 := cast_ne_zero_of_isCoprime h (q := 3) (by norm_num) (by norm_num)
  change ((α.re ^ 2 + α.im ^ 2 : ℤ) : ZMod 2) ≠ 0 at h2
  change ((α.re ^ 2 + α.im ^ 2 : ℤ) : ZMod 3) ≠ 0 at h3
  push_cast at h2 h3
  constructor
  · generalize (α.re : ZMod 2) = x at h2 ⊢
    generalize (α.im : ZMod 2) = y at h2 ⊢
    revert x y; decide
  · generalize (α.re : ZMod 3) = x at h3 ⊢
    generalize (α.im : ZMod 3) = y at h3 ⊢
    revert x y; decide

theorem nrm_unit_mul {u α : ℤ[i]} (hu : u * star u = 1) :
    ladderGauss.nrm (u * α) = ladderGauss.nrm α := by
  rw [ladderGauss.nrm_mul, ladderGauss.nrm_eq (N := 1) (by rw [hu]; simp), one_mul]

/-- `φ_i` is a function of the ideal `(α)`, for `α` prime to `6`. -/
theorem phiI_unit_mul {u α : ℤ[i]} (hu : u * star u = 1) (hα : IsCoprime (ladderGauss.nrm α) 6) :
    phiI (u * α) = phiI α := by
  obtain ⟨h2, h3⟩ := gauss_res hα
  rcases gauss_unit hu with rfl | rfl | rfl | rfl
  · rw [one_mul]
  · simp only [phiI, neg_mul, one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg]
    exact Phi1_neg w24 w24_rel _ _ h3
  · have e : (⟨0, 1⟩ * α : ℤ[i]) = ⟨-α.im, α.re⟩ := by ext <;> simp
    rw [phiI, e]
    exact Phi1_mul_I w24 w24_rel _ _ h2 h3
  · have e : (⟨0, -1⟩ * α : ℤ[i]) = ⟨α.im, -α.re⟩ := by ext <;> simp
    rw [phiI, e, phiI]
    have h2' : ((α.im : ZMod 2) + ((-α.re : ℤ) : ZMod 2)) = 1 := by
      push_cast
      have : (-(α.re : ZMod 2)) = α.re := by
        generalize (α.re : ZMod 2) = x; revert x; decide
      rw [this, add_comm]; exact h2
    have h3' : ((α.im : ZMod 3), ((-α.re : ℤ) : ZMod 3)) ≠ (0, 0) := by
      push_cast
      intro h
      apply h3
      simp only [Prod.mk.injEq, neg_eq_zero] at h ⊢
      exact ⟨h.2, h.1⟩
    have := Phi1_mul_I w24 w24_rel α.im (-α.re) h2' h3'
    simp only [neg_neg] at this
    exact this.symm

theorem resI_ne_zero {α : ℤ[i]} (hα : IsCoprime (ladderGauss.nrm α) 6) : resI α ≠ 0 := by
  have h := (gauss_res hα).2
  intro h0
  apply h
  simpa [resI, Prod.ext_iff] using h0

/-- On `α` prime to `6`, `φ_i(α) = g₁(uα)` for the primary associate `uα`. -/
theorem phiI_eq_g1 {α : ℤ[i]} (hα : IsCoprime (ladderGauss.nrm α) 6) :
    ∃ u : ℤ[i], u * star u = 1 ∧ ladderGauss.Primary (u * α) ∧
      phiI α = g1 w24 w24_rel (u * α) := by
  have hc : IsCoprime (ladderGauss.nrm α) ladderGauss.f :=
    hα.of_isCoprime_of_dvd_right (by norm_num [ladderGauss])
  obtain ⟨u, -, -, hus, hprim⟩ := ladderGauss.exists_primary α hc
  refine ⟨u, hus, hprim, ?_⟩
  rw [← phiI_unit_mul hus hα, g1_eq_Phi1 w24 w24_rel hprim
    (resI_ne_zero (by rwa [nrm_unit_mul hus])), phiI]

/-- **`φ_i` is multiplicative** on elements prime to `6`. -/
theorem phiI_mul {α β : ℤ[i]} (hα : IsCoprime (ladderGauss.nrm α) 6)
    (hβ : IsCoprime (ladderGauss.nrm β) 6) : phiI (α * β) = phiI α * phiI β := by
  obtain ⟨u, hu, hpu, eu⟩ := phiI_eq_g1 hα
  obtain ⟨v, hv, hpv, ev⟩ := phiI_eq_g1 hβ
  have huv : (u * v) * star (u * v) = 1 := by
    rw [star_mul', show u * v * (star u * star v) = (u * star u) * (v * star v) by ring, hu, hv,
      one_mul]
  have hαβ : IsCoprime (ladderGauss.nrm (α * β)) 6 := by
    rw [ladderGauss.nrm_mul]; exact hα.mul_left hβ
  have hp : ladderGauss.Primary (u * v * (α * β)) := by
    rw [show u * v * (α * β) = u * α * (v * β) by ring]
    exact ladderGauss.primary_mul hpu hpv
  rw [eu, ev, ← map_mul, ← phiI_unit_mul huv hαβ, phiI,
    ← g1_eq_Phi1 w24 w24_rel hp (resI_ne_zero (by rwa [nrm_unit_mul huv]))]
  congr 1
  ring

theorem phiI_one : phiI 1 = 1 := by
  have h : logF9 (1, 0) = 0 := by decide
  simp [phiI, Phi1, h]

/-! ### The Eisenstein weight -/

/-- `φ_ρ(c + dω) = Φ₂(c, d)`. -/
noncomputable def phiR (β : Zω) : ℂ := Phi2 w24 (β.re, β.im)

theorem resR_ne_zero {β : Zω} (h : IsCoprime (ladderRho.nrm β) 6) : resR β ≠ 0 := by
  have h2 := cast_ne_zero_of_isCoprime h (q := 2) (by norm_num) (by norm_num)
  change ((β.re ^ 2 - β.re * β.im + β.im ^ 2 : ℤ) : ZMod 2) ≠ 0 at h2
  push_cast at h2
  intro h0
  simp only [resR, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
  rw [h0.1, h0.2] at h2
  simp at h2

/-- **`φ_ρ` is multiplicative** on elements prime to `2`. -/
theorem phiR_mul {β γ : Zω} (hβ : resR β ≠ 0) (hγ : resR γ ≠ 0) :
    phiR (β * γ) = phiR β * phiR γ := by
  have hβγ : resR (β * γ) ≠ 0 := by rw [resR_mul]; exact (log4_mul _ _ hβ hγ).1
  rw [phiR, phiR, phiR, ← g2_eq_Phi2 w24 w24_rel hβ, ← g2_eq_Phi2 w24 w24_rel hγ,
    ← g2_eq_Phi2 w24 w24_rel hβγ, map_mul]

theorem phiR_one : phiR 1 = 1 := by
  have h : logF4 (1, 0) = 0 := by decide
  simp only [phiR, Phi2]
  qs
  simp [h]

theorem eis_unit {u : Zω} (hu : u * star u = 1) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨ (u.re = 0 ∧ u.im = 1) ∨
      (u.re = 0 ∧ u.im = -1) ∨ (u.re = -1 ∧ u.im = -1) ∨ (u.re = 1 ∧ u.im = 1) := by
  have hn : u.re ^ 2 - u.re * u.im + u.im ^ 2 = 1 := by
    have := ladderRho.nrm_eq (N := 1) (by rw [hu]; simp)
    exact this
  have h1 : u.re ≤ 1 := by nlinarith [sq_nonneg (u.re - 2 * u.im)]
  have h2 : -1 ≤ u.re := by nlinarith [sq_nonneg (u.re - 2 * u.im)]
  have h3 : u.im ≤ 1 := by nlinarith [sq_nonneg (2 * u.re - u.im)]
  have h4 : -1 ≤ u.im := by nlinarith [sq_nonneg (2 * u.re - u.im)]
  obtain ⟨x, y⟩ := u
  simp only at hn h1 h2 h3 h4 ⊢
  interval_cases x <;> interval_cases y <;> simp_all

theorem phi2_one : Phi2 w24 (1, 0) = 1 := by
  have h : logF4 (1, 0) = 0 := by decide
  simp [Phi2, h]

theorem phiR_unit {u : Zω} (hu : u * star u = 1) : phiR u = 1 := by
  have hr : Phi2 w24 (0, 1) = 1 := by
    have := Phi2_mul_rho w24 w24_rel 1 0 (by decide)
    simp only [neg_zero, sub_zero] at this
    rw [this, phi2_one]
  have hr2 : Phi2 w24 (-1, -1) = 1 := by
    have := Phi2_mul_rho w24 w24_rel 0 1 (by decide)
    simp only [zero_sub] at this
    rw [this, hr]
  rw [phiR]
  rcases eis_unit hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2]
  · exact phi2_one
  · rw [show ((-1 : ℤ), (0 : ℤ)) = (-1, -0) by simp, Phi2_neg, phi2_one]
  · exact hr
  · rw [show ((0 : ℤ), (-1 : ℤ)) = (-0, -1) by simp, Phi2_neg, hr]
  · exact hr2
  · rw [show ((1 : ℤ), (1 : ℤ)) = (-(-1), -(-1)) by simp, Phi2_neg, hr2]

theorem phiR_unit_mul {u β : Zω} (hu : u * star u = 1) (hβ : resR β ≠ 0) :
    phiR (u * β) = phiR β := by
  have hu2 : resR u ≠ 0 := by
    apply resR_ne_zero
    rw [ladderRho.nrm_eq (N := 1) (by rw [hu]; simp)]
    exact isCoprime_one_left
  rw [phiR_mul hu2 hβ, phiR_unit hu, one_mul]

/-! ### The two norm maps on `𝓞 K` -/

/-- The coordinates of an element of `𝓞 K`. -/
noncomputable def coords (x : 𝓞 Kz) : Fin 4 → ℤ := coordEquiv.symm x

theorem coord_coords (x : 𝓞 Kz) : coord (coords x) = x := coordEquiv.apply_symm_apply x

theorem coords_coord (c : Fin 4 → ℤ) : coords (coord c) = c := coordEquiv.symm_apply_apply c

theorem coords_mul (x y : 𝓞 Kz) : coords (x * y) = mulC (coords x) (coords y) := by
  rw [← coords_coord (mulC _ _), ← coord_mul, coord_coords, coord_coords]

theorem coords_one : coords 1 = ![1, 0, 0, 0] := by rw [← coords_coord ![1, 0, 0, 0], coord_one]

/-- `N_{K/ℚ(i)}` as a map to `ℤ[i]`. -/
def toGI (v : ℤ × ℤ) : ℤ[i] := ⟨v.1, v.2⟩

/-- `N_{K/ℚ(ρ)}` lands in `ℤ[ω]`, `ω = ρ`. -/
def toZw (v : ℤ × ℤ) : Zω := ⟨v.1, v.2⟩

theorem toGI_normI_mulC (c d : Fin 4 → ℤ) :
    toGI (normI (mulC c d)) = toGI (normI c) * toGI (normI d) := by
  ext <;> simp [toGI, normI, mulC] <;> ring

theorem toZw_normRho_mulC (c d : Fin 4 → ℤ) :
    toZw (normRho (mulC c d)) = toZw (normRho c) * toZw (normRho d) := by
  ext <;> simp only [toZw, normRho, mulC, Matrix.cons_val] <;> qs <;> ring

/-- `N₁π ∈ ℤ[i]`. -/
noncomputable def n1 (x : 𝓞 Kz) : ℤ[i] := toGI (normI (coords x))

/-- `N₂π ∈ ℤ[ω]`. -/
noncomputable def n2 (x : 𝓞 Kz) : Zω := toZw (normRho (coords x))

theorem n1_mul (x y : 𝓞 Kz) : n1 (x * y) = n1 x * n1 y := by
  rw [n1, coords_mul, toGI_normI_mulC]; rfl

theorem n2_mul (x y : 𝓞 Kz) : n2 (x * y) = n2 x * n2 y := by
  rw [n2, coords_mul, toZw_normRho_mulC]; rfl

theorem nrm_n1 (x : 𝓞 Kz) : ladderGauss.nrm (n1 x) = normC (coords x) := rfl

theorem nrm_n2 (x : 𝓞 Kz) : ladderRho.nrm (n2 x) = normC (coords x) := by
  change nrmE _ = _
  simp only [nrmE, n2, toZw, normC, normI, normRho]
  ring

theorem normC_coords_mul (x y : 𝓞 Kz) : normC (coords (x * y)) = normC (coords x) * normC (coords y) := by
  rw [coords_mul, normC_mulC]

theorem normC_coords_unit (u : (𝓞 Kz)ˣ) : normC (coords u) = 1 := by
  have h : normC (coords (u : 𝓞 Kz)) * normC (coords ((u⁻¹ : (𝓞 Kz)ˣ) : 𝓞 Kz)) = 1 := by
    rw [← normC_coords_mul, Units.mul_inv, coords_one]
    simp [normC, normI]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h1 | h1
  · exact h1
  · have := normC_nonneg (coords (u : 𝓞 Kz)); omega

/-! ### `ψ` on elements -/

/-- **`ψ(π) = φ_i(N₁π) φ_ρ(N₂π)`** for `N(π)` prime to `6`, and `0` otherwise. -/
noncomputable def psiElt (x : 𝓞 Kz) : ℂ :=
  if IsCoprime (normC (coords x)) 6 then phiI (n1 x) * phiR (n2 x) else 0

theorem psiElt_mul (x y : 𝓞 Kz) : psiElt (x * y) = psiElt x * psiElt y := by
  unfold psiElt
  rw [normC_coords_mul]
  by_cases hx : IsCoprime (normC (coords x)) 6
  · by_cases hy : IsCoprime (normC (coords y)) 6
    · rw [if_pos (hx.mul_left hy), if_pos hx, if_pos hy, n1_mul, n2_mul,
        phiI_mul (by rwa [nrm_n1]) (by rwa [nrm_n1]),
        phiR_mul (resR_ne_zero (by rwa [nrm_n2])) (resR_ne_zero (by rwa [nrm_n2]))]
      ring
    · rw [if_neg (fun h ↦ hy (IsCoprime.of_mul_left_right h)), if_neg hy, mul_zero]
  · rw [if_neg (fun h ↦ hx (IsCoprime.of_mul_left_left h)), if_neg hx, zero_mul]

theorem psiElt_one : psiElt 1 = 1 := by
  have h1 : n1 1 = 1 := by
    rw [n1, coords_one]; ext <;> simp [toGI, normI]
  have h2 : n2 1 = 1 := by
    rw [n2, coords_one]; ext <;> simp [toZw, normRho]
  have hc : normC (coords 1) = 1 := by rw [coords_one]; simp [normC, normI]
  rw [psiElt, hc, if_pos isCoprime_one_left, h1, h2, phiI_one, phiR_one, one_mul]

theorem psiElt_unit_mul (u : (𝓞 Kz)ˣ) (x : 𝓞 Kz) : psiElt (u * x) = psiElt x := by
  rw [psiElt_mul]
  have hu := normC_coords_unit u
  have h1 : n1 u * star (n1 u) = 1 := by
    rw [mul_star_eq]; change ((normC (coords (u : 𝓞 Kz)) : ℤ) : ℤ[i]) = 1; rw [hu]; simp
  have h2 : n2 u * star (n2 u) = 1 := by
    rw [mul_star_eqE]; change ((ladderRho.nrm (n2 u) : ℤ) : Zω) = 1; rw [nrm_n2, hu]; simp
  have e : psiElt (u : 𝓞 Kz) = 1 := by
    rw [psiElt, hu, if_pos isCoprime_one_left, phiR_unit h2]
    have : phiI (n1 u) = phiI (n1 u * 1) := by rw [mul_one]
    rw [this, phiI_unit_mul h1 (by rw [ladderGauss.nrm_one]; exact isCoprime_one_left), phiI_one,
      one_mul]
  rw [e, one_mul]

/-- **`ψ` is the Hecke character of `P`**: for `π` prime to `6`,
`ψ(π) = χ_f(π) σ₁(π)² σ₇(π)³ σ₁₁(π)` (`HeckeSplit.psi_split`). -/
theorem psiElt_coord_eq_hecke (c : Fin 4 → ℤ) (h : IsCoprime (normC c) 6) :
    psiElt (coord c) =
      w24 ^ chiExp c * sig c w24 1 ^ 2 * sig c w24 7 ^ 3 * sig c w24 11 := by
  have h2 := cast_ne_zero_of_isCoprime h (q := 2) (by norm_num) (by norm_num)
  have h3 := cast_ne_zero_of_isCoprime h (q := 3) (by norm_num) (by norm_num)
  have hu2 : red2 c ∈ U2 := by
    rw [red2_eq]
    have key : ∀ x : Fin 4 → ZMod 2, (x 0 ^ 2 + x 0 * x 2 - x 1 ^ 2 - x 1 * x 3 + x 2 ^ 2 - x 3 ^ 2) ^ 2 +
        (x 0 * x 1 + 2 * x 0 * x 3 - x 1 * x 2 + x 2 * x 3) ^ 2 ≠ 0 → red2Z x ∈ U2 := by
      decide +kernel
    apply key
    simpa [normC, normI] using h2
  have hu3 : red3 c ∈ U3 := by
    rw [red3_eq]
    have key : ∀ x : Fin 4 → ZMod 3, (x 0 ^ 2 + x 0 * x 2 - x 1 ^ 2 - x 1 * x 3 + x 2 ^ 2 - x 3 ^ 2) ^ 2 +
        (x 0 * x 1 + 2 * x 0 * x 3 - x 1 * x 2 + x 2 * x 3) ^ 2 ≠ 0 → red3Z x ∈ U3 := by
      decide +kernel
    apply key
    simpa [normC, normI] using h3
  have e1 : n1 (coord c) = toGI (normI c) := by rw [n1, coords_coord]
  have e2 : n2 (coord c) = toZw (normRho c) := by rw [n2, coords_coord]
  rw [psi_split c hu2 hu3 w24 w24_rel, psiElt, coords_coord, if_pos h, e1, e2]
  rfl

/-! ### `ψ` on ideals -/

theorem psiElt_associated {x y : 𝓞 Kz} (h : Associated x y) : psiElt x = psiElt y := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_comm, psiElt_unit_mul]

/-- `ψ` of the generator. -/
noncomputable def psiI (I : Ideal (𝓞 Kz)) : ℂ := psiElt (Submodule.IsPrincipal.generator I)

theorem psiI_span (x : 𝓞 Kz) : psiI (span {x}) = psiElt x := by
  apply psiElt_associated
  rw [← span_singleton_eq_span_singleton, Ideal.span_singleton_generator]

theorem exists_span (I : Ideal (𝓞 Kz)) : ∃ x, I = span {x} :=
  ⟨_, (Ideal.span_singleton_generator I).symm⟩

/-- **`ψ` on the ideals of `ℤ[ζ₁₂]`**, completely multiplicative. -/
noncomputable def psiHom : Ideal (𝓞 Kz) →*₀ ℂ where
  toFun := psiI
  map_zero' := by
    show psiI 0 = 0
    rw [show (0 : Ideal (𝓞 Kz)) = span {0} from (Ideal.span_singleton_eq_bot.mpr rfl).symm,
      psiI_span, psiElt, if_neg]
    have : coords 0 = 0 := by rw [← coords_coord (0 : Fin 4 → ℤ)] ; simp [coord]
    rw [this]
    simp [normC, normI, isCoprime_zero_left]
    decide
  map_one' := by rw [one_eq_top, ← span_singleton_one, psiI_span, psiElt_one]
  map_mul' I J := by
    obtain ⟨x, rfl⟩ := exists_span I
    obtain ⟨y, rfl⟩ := exists_span J
    rw [span_singleton_mul_span_singleton, psiI_span, psiI_span, psiI_span, psiElt_mul]

theorem psiHom_span (x : 𝓞 Kz) : psiHom (span {x}) = psiElt x := psiI_span x

theorem isCoprime_normC_iff (x : 𝓞 Kz) :
    IsCoprime (normC (coords x)) 6 ↔ Nat.Coprime (absNorm (span {x})) 6 := by
  rw [← coord_coords x, absNorm_span_coord, coords_coord, ← Nat.isCoprime_iff_coprime,
    Int.toNat_of_nonneg (normC_nonneg _)]
  rfl

theorem psiHom_eq_zero_of_not_coprime {I : Ideal (𝓞 Kz)} (h : ¬ Nat.Coprime (absNorm I) 6) :
    psiHom I = 0 := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [psiHom_span, psiElt, if_neg (by rwa [isCoprime_normC_iff])]

/-- `ψ` as a TauCeti ideal arithmetic function. -/
noncomputable def psiArith : TauCeti.IdealArithmeticFunction Kz := fun I ↦ psiHom I

theorem isMultiplicative_psiArith : psiArith.IsMultiplicative where
  map_one := by
    show psiHom ((1 : (Ideal (𝓞 Kz))⁰) : Ideal (𝓞 Kz)) = 1
    rw [Submonoid.coe_one, map_one]
  map_mul_of_isRelPrime {I J} _ := by simp [psiArith, map_mul]

end TauTrack.PsiRankinSelberg.PsiIdeal
