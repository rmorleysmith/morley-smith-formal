module

public import TauTrack.PsiRankinSelberg.RankinEuler

/-!
# The local factors of `L(f₁ ⊗ f₂)` as local factors of `ψ`

S69 stage 5(d), third layer (`docs/S69-RANKIN-SELBERG-P.md`).

The Euler factor of `L_RS` at `p ≥ 5` is `S_p(p^{−t})^{−1}` (`RankinEuler.hasProd_rsLocal`). Here
`S_p` is factored by the splitting of `p` in `ℤ[i]` and in `ℤ[ω]`, with the Hecke weights
`g₁(α) = ω₁(α)ᾱ` and `g₂(β) = ω₂(β)β²` (`ThetaCoeffs`; `g₁ = Φ₁`, `g₂ = Φ₂` on primary elements,
`g1_eq_Phi1`, `g2_eq_Phi2`). With `α, ᾱ` the primary primes of `ℤ[i]` above a split `p`, `β, β̄`
those of `ℤ[ω]`, and `q = −p` the primary generator at an inert `p`:

| `p mod 12` | `S_p(T)` | primes of `K = ℚ(ζ₁₂)` above `p` |
|---|---|---|
| `1`  | `∏ (1 − g₁(α′)g₂(β′)T)`, `α′ ∈ {α, ᾱ}`, `β′ ∈ {β, β̄}` | four, degree 1, norms `(α′, β′)` |
| `5`  | `∏ (1 − g₁(α′)²g₂(q)T²)` | two, degree 2, norms `(α′², q)` |
| `7`  | `∏ (1 − g₁(q)g₂(β′)²T²)` | two, degree 2, norms `(q, β′²)` |
| `11` | `(1 − g₁(q)g₂(q)T²)²` | two, degree 2, norms `(q, q)` |

(`satakeP_one_mod_twelve`, `satakeP_five_mod_twelve`, `satakeP_seven_mod_twelve`,
`satakeP_eleven_mod_twelve`). In each row the factor is `∏_{𝔓 ∣ p} (1 − Φ₁(N₁𝔓)Φ₂(N₂𝔓) T^{f_𝔓})`,
where `N₁`, `N₂` are the relative norms to `ℚ(i)` and `ℚ(ω)` and `f_𝔓` is the residue degree; by
`HeckeSplit.psi_split`, `Φ₁(N₁π)Φ₂(N₂π) = ψ(π)` for every `π ∈ O_K` prime to 6. So `S_p` is the
Euler polynomial of `ψ` at `p`, and `L_RS = L(ψ)`, prime by prime.

What is used about `K` itself (not formalised here): the decomposition of `p` in the biquadratic
field `ℚ(i, ω)` (residue degree 1 if `p ≡ 1 (12)`, else 2) and the norm pairs in the last column.
-/

@[expose] public section

open Finset

namespace TauTrack.PsiRankinSelberg.RankinHecke

open TauTrack.LatticeLadder TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.HeckeSplit
  TauTrack.PsiRankinSelberg.HeckeLadder TauTrack.PsiRankinSelberg.ThetaCoeffs TauTrack.PsiRankinSelberg.RankinEuler TauTrack.PsiRankinSelberg.F1Form
  TauTrack.PsiRankinSelberg.Eta26Form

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

variable {R : Type*} [CommRing R]

/-! ### The Satake polynomial from the roots -/

theorem satake_eq_prod {s P σ Q x₁ x₂ u₁ u₂ : R} (T : R) (hs : s = x₁ + x₂) (hP : P = x₁ * x₂)
    (hσ : σ = u₁ + u₂) (hQ : Q = u₁ * u₂) :
    1 - e₁ s σ * T + e₂ s P σ Q * T ^ 2 - e₃ s P σ Q * T ^ 3 + e₄ P Q * T ^ 4 =
      (1 - x₁ * u₁ * T) * (1 - x₁ * u₂ * T) * (1 - x₂ * u₁ * T) * (1 - x₂ * u₂ * T) := by
  subst hs hP hσ hQ
  simp only [e₁, e₂, e₃, e₄]
  ring

theorem satake_split_inert {s P σ Q x₁ x₂ G : R} (T : R) (hs : s = x₁ + x₂) (hP : P = x₁ * x₂)
    (hσ : σ = 0) (hQ : Q = -G) :
    1 - e₁ s σ * T + e₂ s P σ Q * T ^ 2 - e₃ s P σ Q * T ^ 3 + e₄ P Q * T ^ 4 =
      (1 - x₁ ^ 2 * G * T ^ 2) * (1 - x₂ ^ 2 * G * T ^ 2) := by
  subst hs hP hσ hQ
  simp only [e₁, e₂, e₃, e₄]
  ring

theorem satake_inert_split {s P σ Q F u₁ u₂ : R} (T : R) (hs : s = 0) (hP : P = -F)
    (hσ : σ = u₁ + u₂) (hQ : Q = u₁ * u₂) :
    1 - e₁ s σ * T + e₂ s P σ Q * T ^ 2 - e₃ s P σ Q * T ^ 3 + e₄ P Q * T ^ 4 =
      (1 - F * u₁ ^ 2 * T ^ 2) * (1 - F * u₂ ^ 2 * T ^ 2) := by
  subst hs hP hσ hQ
  simp only [e₁, e₂, e₃, e₄]
  ring

theorem satake_inert_inert {s P σ Q F G : R} (T : R) (hs : s = 0) (hP : P = -F) (hσ : σ = 0)
    (hQ : Q = -G) :
    1 - e₁ s σ * T + e₂ s P σ Q * T ^ 2 - e₃ s P σ Q * T ^ 3 + e₄ P Q * T ^ 4 =
      (1 - F * G * T ^ 2) ^ 2 := by
  subst hs hP hσ hQ
  simp only [e₁, e₂, e₃, e₄]
  ring

/-! ### The Satake data of `f₁` and `f₂` at `p ≥ 5` -/

theorem three_ne_of_five_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 3 ≠ 0 := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

/-- **`f₁` at a split prime**: `aₚ = g₁(α) + g₁(ᾱ)`, `χ₁₂(p)p = g₁(α)g₁(ᾱ)`, `αᾱ = p`. -/
theorem coeffA_split_data (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) [hp : Fact p.Prime]
    (h5 : 5 ≤ p) (h4 : p % 4 = 1) :
    ∃ α : ℤ[i], α * star α = (p : ℤ[i]) ∧ ladderGauss.Primary α ∧
      coeffA w hw p = g1 w hw α + g1 w hw (star α) ∧
      (chi12 p : R) * p = g1 w hw α * g1 w hw (star α) := by
  have h3 := three_ne_of_five_le hp.out h5
  obtain ⟨m, k, -, h, hm⟩ := gauss32 (F := ZMod p) (by rw [ZMod.card]; omega)
  rw [ZMod.card] at h
  obtain ⟨hπ, hprim, hprime, hnd⟩ := split_setup hp.out h hm
  have hprim' := (ladderGauss_primary _).mpr hprim
  have H := fun e ↦ cW_split_hecke ladderGauss (g1 w hw) hπ hprim' hprime hnd e
  have hP : g1 w hw (toG (m, k)) * g1 w hw (star (toG (m, k))) = (chi12 p : R) * p := by
    rw [← map_mul, hπ, g1_natCast w hw p h3]
    have : chi12 p = chiM3 p := by
      have e3 : p % 3 = p % 12 % 3 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
      have h12 : p % 12 = 1 ∨ p % 12 = 5 := by omega
      simp only [chi12, chiM3]
      rw [e3]
      rcases h12 with h | h <;> rw [h] <;> rfl
    rw [this]
  have h1 : coeffA w hw p = g1 w hw (toG (m, k)) + g1 w hw (star (toG (m, k))) := by
    have := H 1
    rw [pow_one] at this
    exact this
  exact ⟨toG (m, k), hπ, hprim', h1, hP.symm⟩

/-- **`f₁` at an inert prime**: `aₚ = 0`, `χ₁₂(p)p = −g₁(−p)`. -/
theorem coeffA_inert_data (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) [hp : Fact p.Prime]
    (h5 : 5 ≤ p) (h4 : p % 4 = 3) :
    coeffA w hw p = 0 ∧ (chi12 p : R) * p = -g1 w hw (-(p : ℤ[i])) := by
  have h3 := three_ne_of_five_le hp.out h5
  have hpr : Prime (p : ℤ[i]) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4
  have hq : ladderGauss.Primary (-(p : ℤ[i])) := by
    rw [ladderGauss_primary]
    unfold Primary
    simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast, Zsqrtd.im_natCast, neg_zero]
    constructor <;> omega
  have hε : (-1 : ℤ[i]) * star (-1 : ℤ[i]) = 1 := by
    rw [star_neg, star_one]
    ring
  have H := fun e ↦ cW_inert_hecke ladderGauss (g1 w hw) hpr hq
    (by ring : -(p : ℤ[i]) = -1 * (p : ℤ[i])) hε e
  have hgq : -g1 w hw (-(p : ℤ[i])) = (chi12 p : R) * p := by
    rw [show -(p : ℤ[i]) = -1 * (p : ℤ[i]) by ring, map_mul, g1_neg_one, one_mul,
      g1_natCast w hw p h3]
    have : chi12 p = -chiM3 p := by
      have e3 : p % 3 = p % 12 % 3 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
      have h12 : p % 12 = 7 ∨ p % 12 = 11 := by omega
      simp only [chi12, chiM3]
      rw [e3]
      rcases h12 with h | h <;> rw [h] <;> rfl
    rw [this]
    push_cast
    ring
  have h1 : coeffA w hw p = 0 := by
    have := H 1
    rw [pow_one] at this
    exact this
  exact ⟨h1, hgq.symm⟩

/-- **`f₂` at a split prime**: `bₚ = g₂(β) + g₂(β̄)`, `χ₋₃(p)p² = g₂(β)g₂(β̄)`, `ββ̄ = p`. -/
theorem coeffB_split_data (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) [hp : Fact p.Prime]
    (h5 : 5 ≤ p) (h3' : p % 3 = 1) :
    ∃ β : Zω, β * star β = (p : Zω) ∧ ladderRho.Primary β ∧
      coeffB w hw p = g2 w hw β + g2 w hw (star β) ∧
      (chiM3 p : R) * p ^ 2 = g2 w hw β * g2 w hw (star β) := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  obtain ⟨d, hd, ha⟩ := gauss27 (F := ZMod p) (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hd
  set a := (curve27 (ZMod p)).frobeniusTrace with ha_def
  have hmem : ((a, d) : ℤ × ℤ) ∈ heckeFibre (p : ℤ) :=
    ⟨hd.symm, by
      show a % 3 = 2
      omega⟩
  obtain ⟨hfib, -⟩ := toE_mem hmem
  obtain ⟨hπ, hprim⟩ := ladderRho.mem_fib.mp hfib
  rw [Int.cast_natCast] at hπ
  have hd0 := (heckeFibre_prime hp.out hd ha).2
  have hnrm : ladderRho.nrm (toE (a, d)) = p :=
    ladderRho.nrm_eq (by rw [hπ]; norm_cast)
  have hprime : Prime (toE (a, d)) :=
    ladderRho.prime_of_irreducible (ladderRho.irreducible_of_nrm_prime hp.out hnrm)
  have hne : star (toE (a, d)) ≠ toE (a, d) := by
    intro h
    have := congrArg QuadraticAlgebra.im h
    qs at this
    change -(3 * d) = 3 * d at this
    exact hd0 (by omega)
  have hnd := ladderRho.not_dvd_star (p := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero)
    (by rw [hπ]; norm_cast) hprim hne
  have H := fun e ↦ cW_split_hecke ladderRho (g2 w hw) hπ hprim hprime hnd e
  have hP : g2 w hw (toE (a, d)) * g2 w hw (star (toE (a, d))) = (chiM3 p : R) * p ^ 2 := by
    rw [← map_mul, hπ, g2_natCast w hw p h2]
    simp [chiM3, h3']
  have h1 : coeffB w hw p = g2 w hw (toE (a, d)) + g2 w hw (star (toE (a, d))) := by
    have := H 1
    rw [pow_one] at this
    exact this
  exact ⟨toE (a, d), hπ, hprim, h1, hP.symm⟩

/-- **`f₂` at an inert prime**: `bₚ = 0`, `χ₋₃(p)p² = −g₂(−p)`. -/
theorem coeffB_inert_data (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) [hp : Fact p.Prime]
    (h5 : 5 ≤ p) (h3' : p % 3 = 2) :
    coeffB w hw p = 0 ∧ (chiM3 p : R) * p ^ 2 = -g2 w hw (-(p : Zω)) := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hpr := prime_natCast_of_mod_three p h3'
  have hq : ladderRho.Primary (-(p : Zω)) := by
    show (3 : Zω) ∣ -(p : Zω) - 1
    refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
    · qs
      omega
    · qs
      norm_num
  have hε : (-1 : Zω) * star (-1 : Zω) = 1 := by
    rw [star_neg, star_one]
    ring
  have H := fun e ↦ cW_inert_hecke ladderRho (g2 w hw) hpr hq
    (by ring : -(p : Zω) = -1 * (p : Zω)) hε e
  have hgq : -g2 w hw (-(p : Zω)) = (chiM3 p : R) * p ^ 2 := by
    rw [show -(p : Zω) = -1 * (p : Zω) by ring, map_mul, g2_neg_one, one_mul,
      g2_natCast w hw p h2]
    simp [chiM3, h3']
  have h1 : coeffB w hw p = 0 := by
    have := H 1
    rw [pow_one] at this
    exact this
  exact ⟨h1, hgq.symm⟩

/-! ### The Euler polynomial of `ψ` at `p`, by the class of `p mod 12` -/

/-- **`p ≡ 1 (12)`**: four primes of degree 1, `S_p(T) = ∏_{α′, β′} (1 − g₁(α′)g₂(β′)T)`. -/
theorem satakeP_one_mod_twelve (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : p % 12 = 1)
    (T : ℂ) :
    ∃ (α : ℤ[i]) (β : Zω), α * star α = (p : ℤ[i]) ∧ ladderGauss.Primary α ∧
      β * star β = (p : Zω) ∧ ladderRho.Primary β ∧
      satakeP p T =
        (1 - g1 w24 w24_rel α * g2 w24 w24_rel β * T) *
          (1 - g1 w24 w24_rel α * g2 w24 w24_rel (star β) * T) *
          (1 - g1 w24 w24_rel (star α) * g2 w24 w24_rel β * T) *
          (1 - g1 w24 w24_rel (star α) * g2 w24 w24_rel (star β) * T) := by
  obtain ⟨α, hα, hαp, hA, hPA⟩ := coeffA_split_data w24 w24_rel p h5 (by omega)
  obtain ⟨β, hβ, hβp, hB, hQB⟩ := coeffB_split_data w24 w24_rel p h5 (by omega)
  refine ⟨α, β, hα, hαp, hβ, hβp, ?_⟩
  rw [satakeP]
  exact satake_eq_prod T hA hPA hB hQB

/-- **`p ≡ 5 (12)`**: two primes of degree 2, `S_p(T) = ∏_{α′} (1 − g₁(α′)²g₂(−p)T²)`. -/
theorem satakeP_five_mod_twelve (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : p % 12 = 5)
    (T : ℂ) :
    ∃ α : ℤ[i], α * star α = (p : ℤ[i]) ∧ ladderGauss.Primary α ∧
      satakeP p T =
        (1 - g1 w24 w24_rel α ^ 2 * g2 w24 w24_rel (-(p : Zω)) * T ^ 2) *
          (1 - g1 w24 w24_rel (star α) ^ 2 * g2 w24 w24_rel (-(p : Zω)) * T ^ 2) := by
  obtain ⟨α, hα, hαp, hA, hPA⟩ := coeffA_split_data w24 w24_rel p h5 (by omega)
  obtain ⟨hB, hQB⟩ := coeffB_inert_data w24 w24_rel p h5 (by omega)
  refine ⟨α, hα, hαp, ?_⟩
  rw [satakeP]
  exact satake_split_inert T hA hPA hB hQB

/-- **`p ≡ 7 (12)`**: two primes of degree 2, `S_p(T) = ∏_{β′} (1 − g₁(−p)g₂(β′)²T²)`. -/
theorem satakeP_seven_mod_twelve (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : p % 12 = 7)
    (T : ℂ) :
    ∃ β : Zω, β * star β = (p : Zω) ∧ ladderRho.Primary β ∧
      satakeP p T =
        (1 - g1 w24 w24_rel (-(p : ℤ[i])) * g2 w24 w24_rel β ^ 2 * T ^ 2) *
          (1 - g1 w24 w24_rel (-(p : ℤ[i])) * g2 w24 w24_rel (star β) ^ 2 * T ^ 2) := by
  obtain ⟨hA, hPA⟩ := coeffA_inert_data w24 w24_rel p h5 (by omega)
  obtain ⟨β, hβ, hβp, hB, hQB⟩ := coeffB_split_data w24 w24_rel p h5 (by omega)
  refine ⟨β, hβ, hβp, ?_⟩
  rw [satakeP]
  exact satake_inert_split T hA hPA hB hQB

/-- **`p ≡ 11 (12)`**: two primes of degree 2, `S_p(T) = (1 − g₁(−p)g₂(−p)T²)²`. -/
theorem satakeP_eleven_mod_twelve (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : p % 12 = 11)
    (T : ℂ) :
    satakeP p T = (1 - g1 w24 w24_rel (-(p : ℤ[i])) * g2 w24 w24_rel (-(p : Zω)) * T ^ 2) ^ 2 := by
  obtain ⟨hA, hPA⟩ := coeffA_inert_data w24 w24_rel p h5 (by omega)
  obtain ⟨hB, hQB⟩ := coeffB_inert_data w24 w24_rel p h5 (by omega)
  rw [satakeP]
  exact satake_inert_inert T hA hPA hB hQB

end TauTrack.PsiRankinSelberg.RankinHecke
