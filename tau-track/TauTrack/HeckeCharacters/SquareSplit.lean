module

public import TauTrack.PsiRankinSelberg.PsiPrimes

/-!
# The square of a Hecke character of `ℚ(ζ₁₂)` splits

S71.3(c) (`docs/S71-HECKE-OVER-K.md`).

`K = ℚ(ζ₁₂)` is the compositum of `K₁ = ℚ(i)` and `K₂ = ℚ(ω)`. Its Galois group is
`{1, σ₅, σ₇, σ₁₁}`, where `σ₅` fixes `K₁`, `σ₇` fixes `K₂` and `σ₁₁ = σ₅σ₇` is complex conjugation.

For a completely multiplicative function `χ` on the ideals of `ℤ[ζ₁₂]`, write
`χ|_{K₁}(𝔟) = χ(𝔟 ℤ[ζ₁₂])` and `χ|_{K₂}` likewise. These are completely multiplicative on the
ideals of `ℤ[i]` and `ℤ[ω]` (`restrI`, `restrRho`). The third quadratic subfield is
`K₃ = ℚ(√3)`, fixed by `σ₁₁`, with `√3 = 2ζ − ζ³` (`restrS`); `restrQ` restricts to `ℚ`.

* **`sq_mul_restrQ_eq`, no hypothesis.**
  `χ(𝔞)² · χ|_ℚ(N𝔞) = χ|_{K₁}(N₁𝔞) · χ|_{K₂}(N₂𝔞) · χ|_{K₃}(N₃𝔞)` for every `χ`. It is the
  relation `2 + Σ_g g = Σ_j (1 + σⱼ)` in the group ring of the Klein four-group, the same relation
  that gives Kuroda's `ζ_K ζ_ℚ² = ζ_{K₁} ζ_{K₂} ζ_{K₃}`.
* **`sq_mul_pow_eq`.** Suppose `χ` vanishes on the ideals whose norm is not prime to `6`, and
  `χ(𝔞) χ(σ₁₁𝔞) = N𝔞^w` on the others. Then
  `χ(𝔞)² · N𝔞^w = χ|_{K₁}(N_{K/K₁}𝔞) · χ|_{K₂}(N_{K/K₂}𝔞)`.
  The proof: `𝔞 · σ₅𝔞 = N₁𝔞` and `𝔞 · σ₇𝔞 = N₂𝔞`, so the right side is
  `χ(𝔞)² · χ(σ₅𝔞) χ(σ₇𝔞)`, and `σ₇ = σ₁₁σ₅`.
* So `χ²` is a product of two characters pulled back from the quadratic subfields, divided by
  `N^w`, whatever `χ` is. Whether `χ` itself factors is a question about a class of order
  dividing `2`.
* **The hypothesis is the right one.** It is not `χ∘σ₁₁ = χ̄`: for `ψ` of S69 that fails, since
  `f₁` has coefficients in `ℚ(√−2)`. It is `χ · (χ∘σ₁₁) = N^w`, which holds for `ψ` with `w = 3`
  (`psiHom_mul_gal11`). There it comes down to two facts about the finite characters:
  `log₉(x̄) = 3 log₉(x)` in `𝔽₉ˣ`, with norms from `K` being `≡ 1 (mod 3)`, and
  `log₄(x̄) = 2 log₄(x)` in `𝔽₄ˣ` (`Phi1_mul_conj`, `Phi2_mul_conj`).
-/

@[expose] public section

open NumberField Ideal

namespace TauTrack.HeckeCharacters.SquareSplit

open TauTrack TauTrack.LatticeLadder TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.CycloTwelve TauTrack.PsiRankinSelberg.HeckeSplit
  TauTrack.PsiRankinSelberg.PsiIdeal TauTrack.PsiRankinSelberg.PsiPrimes TauTrack.PsiRankinSelberg.F1Form TauTrack.PsiRankinSelberg.Eta26Form
  TauTrack.Zeta12.JacobiHecke

local notation "ℤ[i]" => GaussianInt

/-! ### Restriction to the two quadratic subfields -/

/-- `χ|_{ℚ(i)}(𝔟) = χ(𝔟 ℤ[ζ₁₂])`. -/
noncomputable def restrI (χ : Ideal (𝓞 Kz) →*₀ ℂ) : Ideal ℤ[i] →*₀ ℂ :=
  χ.comp (Ideal.mapHom giHom)

/-- `χ|_{ℚ(ω)}(𝔟) = χ(𝔟 ℤ[ζ₁₂])`. -/
noncomputable def restrRho (χ : Ideal (𝓞 Kz) →*₀ ℂ) : Ideal Zω →*₀ ℂ :=
  χ.comp (Ideal.mapHom zwHom)

theorem restrI_span (χ : Ideal (𝓞 Kz) →*₀ ℂ) (v : ℤ × ℤ) :
    restrI χ (span {toGI v}) = χ (span {embI v}) := by
  simp [restrI, Ideal.mapHom, Ideal.map_span, giHom_toGI]

theorem restrRho_span (χ : Ideal (𝓞 Kz) →*₀ ℂ) (v : ℤ × ℤ) :
    restrRho χ (span {toZw v}) = χ (span {embRho v}) := by
  simp [restrRho, Ideal.mapHom, Ideal.map_span, zwHom_toZw]

/-! ### The third quadratic subfield `ℚ(√3)` and the identity with no hypothesis -/

/-- `√3 = ζ + ζ¹¹ = 2ζ − ζ³` in `ℤ[ζ₁₂]`. -/
theorem sqrt3_sq : (2 * ζ - ζ ^ 3) * (2 * ζ - ζ ^ 3) = ((3 : ℤ) : 𝓞 Kz) := by
  push_cast
  linear_combination (-4 : 𝓞 Kz) * zeta_rel + zeta_six

/-- `ℤ[√3] → ℤ[ζ₁₂]`, `√3 ↦ 2ζ − ζ³`. -/
noncomputable def sqrt3Hom : ℤ√3 →+* 𝓞 Kz := Zsqrtd.lift ⟨2 * ζ - ζ ^ 3, sqrt3_sq⟩

/-- `a + b√3`. -/
def toZS (v : ℤ × ℤ) : ℤ√3 := ⟨v.1, v.2⟩

/-- `a + b√3` inside `ℤ[ζ₁₂]`. -/
noncomputable def embS (v : ℤ × ℤ) : 𝓞 Kz := (v.1 : 𝓞 Kz) + v.2 * (2 * ζ - ζ ^ 3)

theorem sqrt3Hom_toZS (v : ℤ × ℤ) : sqrt3Hom (toZS v) = embS v := by
  simp [sqrt3Hom, toZS, embS]

/-- `N_{K/ℚ(√3)} π = π · σ₁₁(π) = a + b√3`. -/
def normS (π : Fin 4 → ℤ) : ℤ × ℤ :=
  (π 0 ^ 2 + π 0 * π 2 + π 1 ^ 2 + π 1 * π 3 + π 2 ^ 2 + π 3 ^ 2, π 0 * π 1 + π 1 * π 2 + π 2 * π 3)

/-- **`N_{K/ℚ(√3)}`**: `π·σ₁₁(π) = a + b√3`. -/
theorem coord_mul_gal11 (c : Fin 4 → ℤ) : coord c * coord (gal11 c) = embS (normS c) := by
  rw [coord_mul]
  simp only [coord, mulC, gal11, embS, normS, Matrix.cons_val]
  push_cast
  ring

theorem normS_norm (c : Fin 4 → ℤ) : (normS c).1 ^ 2 - 3 * (normS c).2 ^ 2 = normC c := by
  simp only [normS, normC, normI]
  ring

/-- `χ|_{ℚ(√3)}(𝔟) = χ(𝔟 ℤ[ζ₁₂])`. -/
noncomputable def restrS (χ : Ideal (𝓞 Kz) →*₀ ℂ) : Ideal (ℤ√3) →*₀ ℂ :=
  χ.comp (Ideal.mapHom sqrt3Hom)

/-- `χ|_ℚ(n) = χ(n ℤ[ζ₁₂])`. -/
noncomputable def restrQ (χ : Ideal (𝓞 Kz) →*₀ ℂ) : Ideal ℤ →*₀ ℂ :=
  χ.comp (Ideal.mapHom (Int.castRingHom (𝓞 Kz)))

theorem restrS_span (χ : Ideal (𝓞 Kz) →*₀ ℂ) (v : ℤ × ℤ) :
    restrS χ (span {toZS v}) = χ (span {embS v}) := by
  simp [restrS, Ideal.mapHom, Ideal.map_span, sqrt3Hom_toZS]

theorem restrQ_span (χ : Ideal (𝓞 Kz) →*₀ ℂ) (n : ℤ) :
    restrQ χ (span {n}) = χ (span {(n : 𝓞 Kz)}) := by
  simp [restrQ, Ideal.mapHom, Ideal.map_span]

/-- **The square of every `χ` splits over the three quadratic subfields.** For every completely
multiplicative `χ` on the ideals of `ℤ[ζ₁₂]`, with no hypothesis,
`χ(𝔞)² · χ|_ℚ(N𝔞) = χ|_{ℚ(i)}(N₁𝔞) · χ|_{ℚ(ω)}(N₂𝔞) · χ|_{ℚ(√3)}(N₃𝔞)`.

This is the identity `2 + (1 + σ₅ + σ₇ + σ₁₁) = (1 + σ₅) + (1 + σ₇) + (1 + σ₁₁)` in the group
ring of the Klein four-group, the relation behind Kuroda's
`ζ_K ζ_ℚ² = ζ_{ℚ(i)} ζ_{ℚ(ω)} ζ_{ℚ(√3)}`. -/
theorem sq_mul_restrQ_eq (χ : Ideal (𝓞 Kz) →*₀ ℂ) (c : Fin 4 → ℤ) :
    χ (span {coord c}) ^ 2 * restrQ χ (span {normC c}) =
      restrI χ (span {toGI (normI c)}) * restrRho χ (span {toZw (normRho c)}) *
        restrS χ (span {toZS (normS c)}) := by
  rw [restrQ_span, restrI_span, restrRho_span, restrS_span, ← coord_prod_gal, ← coord_mul_gal5,
    ← coord_mul_gal7, ← coord_mul_gal11]
  simp only [← span_singleton_mul_span_singleton, map_mul]
  ring

/-! ### The square identity with two subfields -/

/-- **The square of `χ` splits.** If `χ(𝔞) χ(σ₁₁𝔞) = N𝔞^w` for `𝔞` prime to `6`, and `χ` vanishes
on the other ideals, then `χ((π))² N(π)^w = χ|_{K₁}((N₁π)) χ|_{K₂}((N₂π))`. -/
theorem sq_mul_pow_eq (χ : Ideal (𝓞 Kz) →*₀ ℂ) (w : ℕ)
    (hdual : ∀ c, IsCoprime (normC c) 6 →
      χ (span {coord c}) * χ (span {coord (gal11 c)}) = (normC c : ℂ) ^ w)
    (hzero : ∀ c, ¬ IsCoprime (normC c) 6 → χ (span {coord c}) = 0) (c : Fin 4 → ℤ) :
    χ (span {coord c}) ^ 2 * (normC c : ℂ) ^ w =
      restrI χ (span {toGI (normI c)}) * restrRho χ (span {toZw (normRho c)}) := by
  rw [restrI_span, restrRho_span, ← coord_mul_gal5, ← coord_mul_gal7,
    ← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton, map_mul, map_mul]
  by_cases h : IsCoprime (normC c) 6
  · have h5 := hdual (gal5 c) (by rwa [normC_gal5])
    rw [gal11_gal5, normC_gal5] at h5
    linear_combination (-(χ (span {coord c})) ^ 2) * h5
  · rw [hzero c h]; ring

/-- The same identity on every element `x` of `ℤ[ζ₁₂]`. -/
theorem sq_mul_pow_eq' (χ : Ideal (𝓞 Kz) →*₀ ℂ) (w : ℕ)
    (hdual : ∀ c, IsCoprime (normC c) 6 →
      χ (span {coord c}) * χ (span {coord (gal11 c)}) = (normC c : ℂ) ^ w)
    (hzero : ∀ c, ¬ IsCoprime (normC c) 6 → χ (span {coord c}) = 0) (x : 𝓞 Kz) :
    χ (span {x}) ^ 2 * (normC (coords x) : ℂ) ^ w =
      restrI χ (span {n1 x}) * restrRho χ (span {n2 x}) := by
  have := sq_mul_pow_eq χ w hdual hzero (coords x)
  rwa [coord_coords] at this

/-! ### `ψ` satisfies the hypothesis, with `w = 3` -/

section Finite

variable {R : Type*} [CommRing R]

/-- `Φ₁(α) Φ₁(ᾱ) = Nα` when `log₉ α + log₉ ᾱ ≡ 0 (mod 8)`, i.e. when `α mod 3` is a square in
`𝔽₉ˣ`. -/
theorem Phi1_mul_conj (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (a b : ℤ)
    (h : (3 * (logF9 ((a : ZMod 3), (b : ZMod 3)) + logF9 ((a : ZMod 3), -(b : ZMod 3)))) % 24
      = 0) :
    Phi1 w (a, b) * Phi1 w (a, -b) = a ^ 2 + b ^ 2 := by
  have hneg : ∀ x : ZMod 2, (-x).val = x.val := by decide
  have hE : w ^ (12 * ((b : ℤ) : ZMod 2).val + 3 * logF9 ((a : ZMod 3), (b : ZMod 3)) +
      (12 * ((-b : ℤ) : ZMod 2).val + 3 * logF9 ((a : ZMod 3), ((-b : ℤ) : ZMod 3)))) = 1 := by
    rw [w_pow_congr w hw (b := 0)]
    · simp
    · push_cast
      rw [hneg]
      omega
  simp only [Phi1]
  rw [mul_mul_mul_comm, ← pow_add, hE, one_mul]
  push_cast
  linear_combination (-(b : R) ^ 2) * w12 w hw

/-- `Φ₂(β) Φ₂(β̄) = (Nβ)²`, since `log₄ β̄ = 2 log₄ β` in `𝔽₄ˣ`. -/
theorem Phi2_mul_conj (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (c d : ℤ) :
    Phi2 w (c, d) * Phi2 w (c - d, -d) = (c ^ 2 - c * d + d ^ 2) ^ 2 := by
  have key : ∀ x y : ZMod 2, (8 * logF4 (x, y) + 8 * logF4 (x - y, -y)) % 24 = 0 := by
    decide
  have hE : w ^ (8 * logF4 ((c : ZMod 2), (d : ZMod 2)) +
      8 * logF4 (((c - d : ℤ) : ZMod 2), ((-d : ℤ) : ZMod 2))) = 1 := by
    rw [w_pow_congr w hw (b := 0)]
    · simp
    · push_cast
      rw [key]
  simp only [Phi2]
  rw [mul_mul_mul_comm, ← pow_add, hE, one_mul]
  push_cast
  linear_combination (-(d : R) ^ 2 * (w ^ 8 + w ^ 4 + 1) *
    ((c + d * w ^ 8) * (c - d + -d * w ^ 8) + (c ^ 2 - c * d + d ^ 2))) * hw

end Finite

/-- Norms from `ℚ(ζ₁₂)` prime to `3` are `≡ 1 (mod 3)`, so `N₁π mod 3` is `±1` or `±i`, a square
in `𝔽₉ˣ`. -/
theorem logF9_normI {c : Fin 4 → ℤ} (h : IsCoprime (normC c) 6) :
    (3 * (logF9 (((normI c).1 : ZMod 3), ((normI c).2 : ZMod 3)) +
      logF9 (((normI c).1 : ZMod 3), -((normI c).2 : ZMod 3)))) % 24 = 0 := by
  have h3 := cast_ne_zero_of_isCoprime h (q := 3) (by norm_num) (by norm_num)
  have key : ∀ x : Fin 4 → ZMod 3,
      (x 0 ^ 2 + x 0 * x 2 - x 1 ^ 2 - x 1 * x 3 + x 2 ^ 2 - x 3 ^ 2) ^ 2 +
        (x 0 * x 1 + 2 * x 0 * x 3 - x 1 * x 2 + x 2 * x 3) ^ 2 ≠ 0 →
      (3 * (logF9 (x 0 ^ 2 + x 0 * x 2 - x 1 ^ 2 - x 1 * x 3 + x 2 ^ 2 - x 3 ^ 2,
          x 0 * x 1 + 2 * x 0 * x 3 - x 1 * x 2 + x 2 * x 3) +
        logF9 (x 0 ^ 2 + x 0 * x 2 - x 1 ^ 2 - x 1 * x 3 + x 2 ^ 2 - x 3 ^ 2,
          -(x 0 * x 1 + 2 * x 0 * x 3 - x 1 * x 2 + x 2 * x 3)))) % 24 = 0 := by
    decide +kernel
  have := key (fun j ↦ (c j : ZMod 3)) (by simpa [normC, normI] using h3)
  simpa [normI] using this

theorem normRho_norm (c : Fin 4 → ℤ) :
    (normRho c).1 ^ 2 - (normRho c).1 * (normRho c).2 + (normRho c).2 ^ 2 = normC c := by
  simp only [normRho, normC, normI]
  ring

/-- **`ψ · (ψ∘σ₁₁) = N³`** on the ideals prime to `6`. -/
theorem psiHom_mul_gal11 {c : Fin 4 → ℤ} (h : IsCoprime (normC c) 6) :
    psiHom (span {coord c}) * psiHom (span {coord (gal11 c)}) = (normC c : ℂ) ^ 3 := by
  rw [psiHom_span_coord h, psiHom_span_coord (by rwa [normC_gal11]), normI_gal11, normRho_gal11]
  simp only [phiI, phiR, toGI, toZw, conjRho]
  rw [show ∀ A B C D : ℂ, A * B * (C * D) = (A * C) * (B * D) from fun _ _ _ _ ↦ by ring,
    Phi1_mul_conj w24 w24_rel _ _ (logF9_normI h), Phi2_mul_conj w24 w24_rel]
  have e1 : ((normI c).1 : ℂ) ^ 2 + ((normI c).2 : ℂ) ^ 2 = (normC c : ℂ) := by
    simp only [normC]; push_cast; ring
  have e2 := congrArg (fun n : ℤ ↦ (n : ℂ)) (normRho_norm c)
  push_cast at e2
  rw [e1, e2]
  ring

theorem psiHom_coord_eq_zero {c : Fin 4 → ℤ} (h : ¬ IsCoprime (normC c) 6) :
    psiHom (span {coord c}) = 0 := by
  simp [psiHom_span, psiElt, coords_coord, h]

/-- **The identity for `ψ`**: `ψ(𝔞)² N𝔞³ = ψ|_{ℚ(i)}(N₁𝔞) · ψ|_{ℚ(ω)}(N₂𝔞)`. -/
theorem psi_sq_mul_pow_eq (x : 𝓞 Kz) :
    psiHom (span {x}) ^ 2 * (normC (coords x) : ℂ) ^ 3 =
      restrI psiHom (span {n1 x}) * restrRho psiHom (span {n2 x}) :=
  sq_mul_pow_eq' psiHom 3 (fun _ h ↦ psiHom_mul_gal11 h) (fun _ h ↦ psiHom_coord_eq_zero h) x

end TauTrack.HeckeCharacters.SquareSplit
