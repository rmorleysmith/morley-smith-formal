module

public import TauTrack.PsiRankinSelberg.ThetaCoeffs
public import TauTrack.PsiRankinSelberg.EtaLattice

/-!
# `f₂ = η(2z)³η(6z)³` is the theta series of `g₂` at `n` prime to `6`

S69 stage 1(c), part C3 (`docs/S69-RANKIN-SELBERG-P.md`). `PsiRankinSelberg/ThetaCoeffs.lean` defines
`bₙ = coeffB n = Σ g₂(β)` over the primary `β ≡ 1 mod 3` of norm `n` in `ℤ[ω]`, with
`g₂(β) = ω₂(β)β²`. `PsiRankinSelberg/EtaLattice.lean` proves, for odd `n`,

  `2·c_n(η(2z)³η(6z)³) = Σ_{a² + 3b² = n} (a² − 3b²)`.

Here the two are matched. Every primary `β` of odd norm has exactly two associates in
`ℤ[√−3] = {x + yω : y even}`: `±u(β)β`, with `u(β) ∈ {1, ω, ω²}` chosen by `β mod 2` (`unitR`).
Writing `±u(β)β = a + b√−3` (`√−3 = 1 + 2ω`) gives a bijection

  `{β primary, Nβ = n} × {±1} → {(a, b) : a² + 3b² = n}`   (`fwd`),

for `n` prime to `3`. Injectivity: the six units are distinct mod `3`, so `±u(β)` is read off
`±u(β)β mod 3` (`unit_mod_three`). Surjectivity: the primary associate of `a + b√−3` exists
(`exists_primary_rho`), and a unit keeping `ℤ[√−3]` is `±1` (`unit_of_even`). Since `g₂` kills the
units, and `ω₂ = 1` on `a + b√−3` with `a + b` odd,

  `2 bₙ = Σ_{a² + 3b² = n} (a + b√−3)² = Σ (a² − 3b²)`,

the cross terms `2ab√−3` cancelling under `b ↦ −b`.

**Results.**
- `two_mul_coeffB`: `2 bₙ = Σ_{a² + 3b² = n} (a² − 3b²)` for `n` prime to `6`.
- `coeffB_eq_eta26`: **`bₙ = c_n(η(2z)³η(6z)³)` for `n` prime to `6`**, in any domain of
  characteristic zero containing a root `w` of `w⁸ − w⁴ + 1`.

So the Hecke theta series `f₂` of `ThetaCoeffs` agrees with the eta quotient `η(2z)³η(6z)³` at every
`n` prime to `6`; both vanish at even `n` (`eta26Series` is odd in `q`), and at `3 ∣ n` the sum
`coeffB` is `0` by its definition (primary elements have norm prime to `3`).
-/

@[expose] public section

open Finset PowerSeries

namespace TauTrack.PsiRankinSelberg.Eta26Hecke

open TauTrack.LatticeLadder TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.HeckeSplit
  TauTrack.PsiRankinSelberg.HeckeLadder TauTrack.PsiRankinSelberg.ThetaCoeffs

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

/-! ### The units `1, ω, ω²` and the normalisation into `ℤ[√−3]` -/

/-- `ω` in `ℤ[ω]`. -/
def omZ : Zω := ⟨0, 1⟩

/-- The unit `u(β) ∈ {1, ω, ω²}` with `u(β)β ∈ ℤ[√−3]`, chosen by `β mod 2`. -/
def unitR (β : Zω) : Zω :=
  if β.im % 2 = 0 then 1 else if β.re % 2 = 0 then omZ * omZ else omZ

theorem unitR_cases (β : Zω) : unitR β = 1 ∨ unitR β = omZ * omZ ∨ unitR β = omZ := by
  unfold unitR
  split_ifs <;> simp

/-- `u(β)β` has even `ω`-coordinate. -/
theorem unitR_im_even (β : Zω) : (unitR β * β).im % 2 = 0 := by
  unfold unitR omZ
  split_ifs with h1 h2
  · simpa using h1
  · qs
    omega
  · qs
    omega

theorem nrmE_unit {u : Zω} (hu : u = 1 ∨ u = omZ * omZ ∨ u = omZ) : nrmE u = 1 := by
  rcases hu with rfl | rfl | rfl <;> simp only [nrmE, omZ] <;> (try qs) <;> norm_num

theorem nrmE_sign {s : ℤ} (hs : s = 1 ∨ s = -1) : nrmE (s : Zω) = 1 := by
  rcases hs with rfl | rfl <;> simp only [nrmE] <;> qs <;> norm_num

/-- The six units `±1, ±ω, ±ω²` are distinct mod `3`. -/
theorem unit_mod_three {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) {u u' : Zω}
    (hu : u = 1 ∨ u = omZ * omZ ∨ u = omZ) (hu' : u' = 1 ∨ u' = omZ * omZ ∨ u' = omZ)
    (h : (3 : Zω) ∣ (s : Zω) * u - (s' : Zω) * u') : s = s' ∧ u = u' := by
  rw [three_dvd_iff] at h
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl <;>
    simp only [omZ] at h ⊢ <;> qs at h <;> norm_num at h <;> norm_num

/-- A unit `u` with `uγ ∈ ℤ[√−3]`, for `γ ∈ ℤ[√−3]` with odd `re`, is `±1`. -/
theorem unit_of_even {u γ : Zω} (hu : nrmE u = 1) (hγ : γ.re % 2 = 1) (hγ2 : γ.im % 2 = 0)
    (h : (u * γ).im % 2 = 0) : u = 1 ∨ u = -1 := by
  unfold nrmE at hu
  have him : (u * γ).im = u.re * γ.im + u.im * γ.re - u.im * γ.im := by
    qs
    ring
  obtain ⟨k, hk⟩ : ∃ k, γ.re = 2 * k + 1 := ⟨γ.re / 2, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, γ.im = 2 * l := ⟨γ.im / 2, by omega⟩
  rw [him, hk, hl] at h
  have e : u.re * (2 * l) + u.im * (2 * k + 1) - u.im * (2 * l) =
      2 * (u.re * l + u.im * k - u.im * l) + u.im := by ring
  rw [e] at h
  have hi : u.im % 2 = 0 := by omega
  have hb1 : -1 ≤ u.im := by nlinarith [sq_nonneg (2 * u.re - u.im)]
  have hb2 : u.im ≤ 1 := by nlinarith [sq_nonneg (2 * u.re - u.im)]
  have h0 : u.im = 0 := by omega
  rw [h0] at hu
  have hr : (u.re - 1) * (u.re + 1) = 0 := by linear_combination hu
  rcases mul_eq_zero.mp hr with h1 | h1
  · left
    exact QuadraticAlgebra.ext (by qs; omega) (by qs; omega)
  · right
    exact QuadraticAlgebra.ext (by qs; omega) (by qs; omega)

/-! ### The bijection with the lattice points `a² + 3b² = n` -/

/-- `a + b√−3 = (a + b) + 2bω`. -/
def ofAB (v : ℤ × ℤ) : Zω := ⟨v.1 + v.2, 2 * v.2⟩

/-- The pair `(a, b)` of `γ = a + b√−3`. -/
def toAB (γ : Zω) : ℤ × ℤ := (γ.re - γ.im / 2, γ.im / 2)

theorem ofAB_toAB {γ : Zω} (h : γ.im % 2 = 0) : ofAB (toAB γ) = γ :=
  QuadraticAlgebra.ext (by show γ.re - γ.im / 2 + γ.im / 2 = γ.re; omega)
    (by show 2 * (γ.im / 2) = γ.im; omega)

theorem toAB_ofAB (v : ℤ × ℤ) : toAB (ofAB v) = v := by
  show (v.1 + v.2 - 2 * v.2 / 2, 2 * v.2 / 2) = v
  ext <;> simp only <;> omega

theorem nrmE_ofAB (v : ℤ × ℤ) : nrmE (ofAB v) = v.1 ^ 2 + 3 * v.2 ^ 2 := by
  show (v.1 + v.2) ^ 2 - (v.1 + v.2) * (2 * v.2) + (2 * v.2) ^ 2 = _
  ring

/-- `(β, s) ↦ (a, b)` with `a + b√−3 = s·u(β)·β`. -/
def fwd (p : Zω × ℤ) : ℤ × ℤ := toAB ((p.2 : Zω) * unitR p.1 * p.1)

theorem sign_im_even {s : ℤ} (hs : s = 1 ∨ s = -1) (β : Zω) :
    ((s : Zω) * unitR β * β).im % 2 = 0 := by
  have h := unitR_im_even β
  rcases hs with rfl | rfl
  · simpa using h
  · rw [mul_assoc, Int.cast_neg, Int.cast_one, neg_one_mul, QuadraticAlgebra.im_neg]
    omega

theorem nrmE_cast {β : Zω} {N : ℤ} (h : β * star β = (N : Zω)) : nrmE β = N := by
  rw [mul_star_eqE] at h
  exact intCast_injE h

theorem isCoprime_three {n : ℕ} (h3 : n % 3 ≠ 0) : IsCoprime (n : ℤ) 3 := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have : Nat.Coprime n 3 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))
  exact this

theorem g2_omZ (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) : g2 w hw omZ = 1 := by
  rw [g2_apply, omega2, embR]
  have hr : resR omZ = (0, 1) := by
    simp only [resR, omZ, Int.cast_zero, Int.cast_one]
  rw [hr, ite_of_not (show _ ≠ _ by decide), show logF4 (0, 1) = 1 by decide]
  simp only [omZ, Int.cast_zero, Int.cast_one, zero_add, one_mul]
  linear_combination (w ^ 8 - 1) * (w ^ 8 + w ^ 4 + 1) * hw

theorem g2_unit (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {u : Zω}
    (hu : u = 1 ∨ u = omZ * omZ ∨ u = omZ) : g2 w hw u = 1 := by
  rcases hu with rfl | rfl | rfl
  · exact map_one _
  · rw [map_mul, g2_omZ, one_mul]
  · exact g2_omZ w hw

theorem g2_sign (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    g2 w hw (s : Zω) = 1 := by
  rcases hs with rfl | rfl
  · rw [Int.cast_one, map_one]
  · rw [Int.cast_neg, Int.cast_one, g2_neg_one]

theorem mem_signs {s : ℤ} (h : s ∈ ({1, -1} : Finset ℤ)) : s = 1 ∨ s = -1 := by
  simpa using h

/-- **`2 bₙ` is the sum of `g₂(a + b√−3)` over `a² + 3b² = n`**, for `n` prime to `3`. -/
theorem two_mul_coeffB_sum (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (n : ℕ) (h2 : n % 2 = 1)
    (h3 : n % 3 ≠ 0) :
    2 * coeffB w hw (n : ℤ) = ∑ v ∈ normBox3 n, g2 w hw (ofAB v) := by
  have hsrc : 2 * coeffB w hw (n : ℤ) =
      ∑ p ∈ ladderRho.fib (n : ℤ) ×ˢ ({1, -1} : Finset ℤ), g2 w hw p.1 := by
    rw [sum_product, coeffB, cW, mul_sum]
    refine sum_congr rfl fun β _ ↦ ?_
    rw [sum_pair (by norm_num)]
    ring
  rw [hsrc]
  refine sum_nbij fwd ?_ ?_ ?_ ?_
  · -- `fwd` lands in the lattice points of norm `n`
    rintro ⟨β, s⟩ hp
    obtain ⟨hβ, hs⟩ := mem_product.mp hp
    obtain ⟨hn, -⟩ := ladderRho.mem_fib.mp hβ
    have hs' := mem_signs hs
    rw [mem_normBox3, ← nrmE_ofAB]
    show nrmE (ofAB (toAB ((s : Zω) * unitR β * β))) = n
    rw [ofAB_toAB (sign_im_even hs' β), nrmE_mul, nrmE_mul, nrmE_sign hs',
      nrmE_unit (unitR_cases β), nrmE_cast hn]
    ring
  · -- injective: `±u(β)` is read off mod `3`
    rintro ⟨β, s⟩ hp ⟨β', s'⟩ hp' he
    obtain ⟨hβ, hs⟩ := mem_product.mp hp
    obtain ⟨hβ', hs2⟩ := mem_product.mp hp'
    simp only at hβ hs hβ' hs2
    have hs1 := mem_signs hs
    have hs2' := mem_signs hs2
    obtain ⟨-, hpβ⟩ := ladderRho.mem_fib.mp hβ
    obtain ⟨-, hpβ'⟩ := ladderRho.mem_fib.mp hβ'
    change (3 : Zω) ∣ β - 1 at hpβ
    change (3 : Zω) ∣ β' - 1 at hpβ'
    have hγ : (s : Zω) * unitR β * β = (s' : Zω) * unitR β' * β' := by
      have := congrArg ofAB he
      simp only [fwd] at this
      rwa [ofAB_toAB (sign_im_even hs1 β), ofAB_toAB (sign_im_even hs2' β')] at this
    have hd : (3 : Zω) ∣ (s : Zω) * unitR β - (s' : Zω) * unitR β' := by
      have e : (s : Zω) * unitR β - (s' : Zω) * unitR β' =
          (s' : Zω) * unitR β' * (β' - 1) - (s : Zω) * unitR β * (β - 1) := by
        linear_combination hγ
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hpβ' _) (dvd_mul_of_dvd_right hpβ _)
    obtain ⟨hss, huu⟩ := unit_mod_three hs1 hs2' (unitR_cases β) (unitR_cases β') hd
    have hne : (s : Zω) * unitR β ≠ 0 := by
      intro h0
      have := congrArg nrmE h0
      rw [nrmE_mul, nrmE_sign hs1, nrmE_unit (unitR_cases β)] at this
      simp [nrmE] at this
    rw [← hss, ← huu] at hγ
    have hββ : β = β' := mul_left_cancel₀ hne hγ
    rw [hββ, hss]
  · -- surjective: the primary associate of `a + b√−3`
    intro v hv
    rw [mem_coe, mem_normBox3] at hv
    set γ := ofAB v with hγdef
    have hnγ : nrmE γ = n := by rw [hγdef, nrmE_ofAB, hv]
    have hre : γ.re % 2 = 1 := by
      show (v.1 + v.2) % 2 = 1
      have hsq : (v.1 + v.2) ^ 2 = n + 2 * (v.1 * v.2 - v.2 ^ 2) := by linear_combination hv
      by_contra hc
      obtain ⟨k, hk⟩ : ∃ k, v.1 + v.2 = 2 * k := ⟨(v.1 + v.2) / 2, by omega⟩
      rw [hk, show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring] at hsq
      omega
    have him : γ.im % 2 = 0 := by
      show (2 * v.2) % 2 = 0
      omega
    obtain ⟨u0, -, -, hu0, hpr⟩ := exists_primary_rho γ (by rw [hnγ]; exact isCoprime_three h3)
    set β := u0 * γ with hβdef
    have hnu0 : nrmE u0 = 1 := nrmE_cast (by rw [hu0]; norm_num)
    have hβ : β ∈ ladderRho.fib (n : ℤ) := by
      refine ladderRho.mem_fib.mpr ⟨?_, hpr⟩
      rw [mul_star_eqE, hβdef, nrmE_mul, hnu0, hnγ, one_mul]
    have h1 : nrmE (unitR β * u0) = 1 := by
      rw [nrmE_mul, nrmE_unit (unitR_cases β), hnu0, one_mul]
    have h1e : ((unitR β * u0) * γ).im % 2 = 0 := by
      rw [mul_assoc, ← hβdef]
      exact unitR_im_even β
    rcases unit_of_even h1 hre him h1e with hu | hu
    · refine ⟨(β, 1), mem_coe.mpr (mem_product.mpr ⟨hβ, by simp⟩), ?_⟩
      show toAB (((1 : ℤ) : Zω) * unitR β * β) = v
      rw [Int.cast_one, one_mul, hβdef, ← mul_assoc, hu, one_mul, hγdef, toAB_ofAB]
    · refine ⟨(β, -1), mem_coe.mpr (mem_product.mpr ⟨hβ, by simp⟩), ?_⟩
      show toAB (((-1 : ℤ) : Zω) * unitR β * β) = v
      rw [hβdef, mul_assoc, ← mul_assoc (unitR β), hu, hγdef]
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, toAB_ofAB]
  · -- the weights agree: `g₂` kills the units
    rintro ⟨β, s⟩ hp
    obtain ⟨-, hs⟩ := mem_product.mp hp
    have hs' := mem_signs hs
    show g2 w hw β = g2 w hw (ofAB (toAB ((s : Zω) * unitR β * β)))
    rw [ofAB_toAB (sign_im_even hs' β), map_mul, map_mul, g2_sign w hw hs',
      g2_unit w hw (unitR_cases β), one_mul, one_mul]

/-! ### `ω₂ = 1` on `ℤ[√−3]`, and the cross terms cancel -/

/-- On `a + b√−3` with `a + b` odd, `g₂ = (a + b√−3)² = a² − 3b² + 2ab√−3`. -/
theorem g2_ofAB (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {v : ℤ × ℤ} (h : (v.1 + v.2) % 2 = 1) :
    g2 w hw (ofAB v) = ((v.1 ^ 2 - 3 * v.2 ^ 2 : ℤ) : R) + ((v.1 * v.2 : ℤ) : R) * (2 + 4 * w ^ 8) := by
  rw [g2_apply, omega2, embR]
  have hr : resR (ofAB v) = (1, 0) := by
    refine Prod.ext ?_ ?_
    · show ((v.1 + v.2 : ℤ) : ZMod 2) = 1
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
      omega
    · show ((2 * v.2 : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
  rw [hr, ite_of_not (show _ ≠ _ by decide), show logF4 (1, 0) = 0 by decide]
  show w ^ (8 * 0) * (((v.1 + v.2 : ℤ) : R) + ((2 * v.2 : ℤ) : R) * w ^ 8) ^ 2 = _
  push_cast
  linear_combination (4 * (v.2 : R) ^ 2 * (w ^ 8 + w ^ 4 + 1)) * hw

/-- The cross terms `Σ ab` over `a² + 3b² = n` vanish (`b ↦ −b`). -/
theorem sum_cross_eq_zero (n : ℕ) : ∑ v ∈ normBox3 n, v.1 * v.2 = 0 := by
  have h : ∑ v ∈ normBox3 n, v.1 * v.2 = ∑ v ∈ normBox3 n, v.1 * (-v.2) := by
    refine sum_nbij' (fun v ↦ (v.1, -v.2)) (fun v ↦ (v.1, -v.2)) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_normBox3] at hv ⊢
      simpa [neg_sq] using hv
    · intro v hv
      rw [mem_normBox3] at hv ⊢
      simpa [neg_sq] using hv
    · intro v _
      simp
    · intro v _
      simp
    · intro v _
      simp
  simp only [mul_neg, sum_neg_distrib] at h
  linarith

theorem odd_of_mem {n : ℕ} (h2 : n % 2 = 1) {v : ℤ × ℤ} (hv : v ∈ normBox3 n) :
    (v.1 + v.2) % 2 = 1 := by
  rw [mem_normBox3] at hv
  have hsq : (v.1 + v.2) ^ 2 = n + 2 * (v.1 * v.2 - v.2 ^ 2) := by linear_combination hv
  by_contra hc
  obtain ⟨k, hk⟩ : ∃ k, v.1 + v.2 = 2 * k := ⟨(v.1 + v.2) / 2, by omega⟩
  rw [hk, show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring] at hsq
  omega

/-- **`2 bₙ = Σ_{a² + 3b² = n} (a² − 3b²)`** for `n` prime to `6`. -/
theorem two_mul_coeffB (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (n : ℕ) (h2 : n % 2 = 1)
    (h3 : n % 3 ≠ 0) :
    2 * coeffB w hw (n : ℤ) = ((∑ v ∈ normBox3 n, (v.1 ^ 2 - 3 * v.2 ^ 2) : ℤ) : R) := by
  rw [two_mul_coeffB_sum w hw n h2 h3,
    sum_congr rfl fun v hv ↦ g2_ofAB w hw (odd_of_mem h2 hv), sum_add_distrib, ← sum_mul,
    ← Int.cast_sum (s := normBox3 n) (f := fun v ↦ v.1 * v.2), sum_cross_eq_zero, Int.cast_zero,
    zero_mul, add_zero, Int.cast_sum]

/-- `2 bₙ = 2 c_n(η(2z)³η(6z)³)` for `n` prime to `6`. -/
theorem two_mul_coeffB_eta26 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (n : ℕ) (h2 : n % 2 = 1)
    (h3 : n % 3 ≠ 0) :
    2 * coeffB w hw (n : ℤ) = 2 * ((coeff n eta26Series : ℤ) : R) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [two_mul_coeffB w hw _ h2 h3, ← two_mul_coeff_eta26_sq N (by omega)]
  push_cast
  ring

/-- **`f₂ = η(2z)³η(6z)³`**: `bₙ = c_n(η(2z)³η(6z)³)` for every `n` prime to `6`. -/
theorem coeffB_eq_eta26 [IsDomain R] [CharZero R] (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (n : ℕ)
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    coeffB w hw (n : ℤ) = ((coeff n eta26Series : ℤ) : R) :=
  mul_left_cancel₀ two_ne_zero (two_mul_coeffB_eta26 w hw n h2 h3)

end TauTrack.PsiRankinSelberg.Eta26Hecke
