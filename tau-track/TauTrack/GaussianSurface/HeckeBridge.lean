module

public import TauTrack.HeckeCharacters.GaussianPsi
public import TauTrack.LatticeLadder.AtIEulerFactors
public import TauTrack.GaussianSurface.H2Package

/-!
# `ψ` and the lattice: S41's Hecke character is S56's lattice coefficient

S41 (`HeckeCharacters/GaussianPsi.lean`) defined the Hecke character `ψ(α) = λ(α)α²` of `ℚ(i)` and the
coefficients `psiCoeff n = ¼ Σ_{N(α) = n} ψ(α)` of `L(ψ, s)`. A script checked that they are the
coefficients of `η(4z)⁶` for `n ≤ 8000`. S56 (`LatticeLadder/AtI.lean`, `LatticeLadder/AtIMultiplicative.lean`) proved
`η(4z)⁶ = Σ_{α primary} α² q^{N(α)}` at every `n`. This file proves the two agree.

* `psiCoeff_eq_rungFun`: **`psiCoeff n = c(n)`** for every `n`. Every Gaussian integer of odd
  norm is `uβ` for exactly one unit `u` and one primary `β`: existence is S56's
  `exists_unit_primary`, uniqueness is `primary_unit`. Also `ψ(uβ) = ψ(β) = β²`.
* `psiCoeff_eq_coeff_eta16`: **`psiCoeff n` is the `n`-th coefficient of `η(4z)⁶`**, for every
  `n`. This replaces S41's script check with a theorem.

So `L(ψ, s) = L(η(4z)⁶, s)`, and the transcendental factor of `L(H²(E_i × E_i), s)`
(`GaussianSurface/H2Package.lean`) is the Hecke `L`-function of `ψ`: the Epstein zeta of `ℤ[i]` weighted by the
harmonic polynomial `α²`, restricted to `α ≡ 1 (mod 2)` up to sign.

## Status (29 Nov 2026)

Complete. The idelic form of `ψ` (TauCeti's `HeckeCharacter`) is still open in
`docs/batches/S41-progress.md`; it is not needed here. S62 stage (f).
-/

@[expose] public section

open Finset GaussianInt

local notation "ℤ[i]" => GaussianInt

namespace TauTrack.GaussianSurface

open TauTrack.HeckeCharacters TauTrack.TatePoles TauTrack.LatticeLadder

/-- The four units of `ℤ[i]`. -/
def gaussUnits : Finset ℤ[i] := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

theorem card_gaussUnits : gaussUnits.card = 4 := by decide

theorem mul_star_of_mem_gaussUnits {u : ℤ[i]} (hu : u ∈ gaussUnits) : u * star u = 1 := by
  simp only [gaussUnits, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> decide

theorem norm_of_mem_gaussUnits {u : ℤ[i]} (hu : u ∈ gaussUnits) : u.norm = 1 := by
  simp only [gaussUnits, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> decide

theorem mem_gaussUnits_of_mul_star {z : ℤ[i]} (h : z * star z = 1) : z ∈ gaussUnits := by
  obtain ⟨a, b⟩ := z
  have hn : a ^ 2 + b ^ 2 = 1 := by
    have := congrArg Zsqrtd.re h
    rw [mul_star_eq, Zsqrtd.re_intCast, Zsqrtd.re_one] at this
    exact this
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
  interval_cases a <;> interval_cases b <;> norm_num at hn <;> decide

theorem gaussSign_toG {v : ℤ × ℤ} (hv : Odd v.1) : gaussSign (toG v) = 1 := by
  obtain ⟨t, ht⟩ := hv
  unfold gaussSign toG signTable
  simp only [ht]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [h2]

theorem odd_of_mem_fib {n : ℕ} (hn : n % 4 = 1) {v : ℤ × ℤ} (hv : v ∈ fib (n : ℤ)) : Odd v.1 := by
  have h := ((mem_fib.mp hv).1)
  rw [mul_star_eq] at h
  have h' : (toG v).re ^ 2 + (toG v).im ^ 2 = n := by exact_mod_cast intCast_inj' h
  simp only [toG] at h'
  rw [Int.odd_iff]
  have : ((n : ℤ)) % 4 = 1 := by exact_mod_cast hn
  rcases Int.emod_two_eq_zero_or_one v.1 with h0 | h1
  · exfalso
    obtain ⟨c, hc⟩ : (2 : ℤ) ∣ v.1 := Int.dvd_of_emod_eq_zero h0
    have h4 : (n : ℤ) = 4 * (c ^ 2 + v.2 ^ 2) := by rw [← h', hc]; ring
    omega
  · exact h1

theorem sq_add_sq_unit_mul {n : ℕ} {u : ℤ[i]} (hu : u ∈ gaussUnits) {v : ℤ × ℤ}
    (hv : v ∈ fib (n : ℤ)) : (u * toG v).re ^ 2 + (u * toG v).im ^ 2 = n := by
  have h1 := (mem_fib.mp hv).1
  have hu1 := mul_star_of_mem_gaussUnits hu
  have h : (u * toG v) * star (u * toG v) = ((n : ℤ) : ℤ[i]) := by
    rw [star_mul']
    linear_combination (toG v * star (toG v)) * hu1 + h1
  rw [mul_star_eq] at h
  exact intCast_inj' h

/-- **`S41`'s `ψ`-coefficients are `S56`'s lattice coefficients**: `psiCoeff n = c(n)`. Each
Gaussian integer of odd norm is `u·β` for exactly one unit `u` and one primary `β`, and
`ψ(uβ) = ψ(β) = β²`. -/
theorem psiCoeff_eq_rungFun (n : ℕ) : psiCoeff n = (rungIFun 2 n : ℂ) := by
  by_cases hn : n % 4 = 1
  swap
  · rw [psiCoeff_eq_zero hn, rungFun_apply, cG_of_mod_four 2 hn]; simp
  have key : ∑ p ∈ normPairs n, psiGauss ⟨p.1, p.2⟩ =
      ∑ x ∈ gaussUnits ×ˢ fib (n : ℤ), ((toG x.2 : ℂ) ^ 2) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ ((x.1 * toG x.2).re, (x.1 * toG x.2).im)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hx
      rw [mem_product] at hx
      have h := sq_add_sq_unit_mul hx.1 hx.2
      have hn1 : (1 : ℤ) ≤ n := by have := hn; omega
      simp only [normPairs, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩ <;>
        nlinarith [sq_nonneg ((u * toG v).re - 1), sq_nonneg ((u * toG v).re + 1),
          sq_nonneg ((u * toG v).im - 1), sq_nonneg ((u * toG v).im + 1),
          sq_nonneg (u * toG v).re, sq_nonneg (u * toG v).im]
    · rintro ⟨u, v⟩ hx ⟨u', w⟩ hy hxy
      rw [mem_product] at hx hy
      have hz : u * toG v = u' * toG w := by
        simp only [Prod.mk.injEq] at hxy
        exact Zsqrtd.ext hxy.1 hxy.2
      have ha := (mem_fib.mp hx.2).2
      have hb := (mem_fib.mp hy.2).2
      have hu := mul_star_of_mem_gaussUnits hx.1
      have hu' := mul_star_of_mem_gaussUnits hy.1
      have hbc : toG w = toG v * (star u' * u) := by
        linear_combination (-star u') * hz - toG w * hu'
      have hcp : Primary (star u' * u) := Primary.of_mul (hbc ▸ hb) ha
      have hcs : (star u' * u) * star (star u' * u) = 1 := by
        rw [star_mul', star_star]
        linear_combination (u' * star u') * hu + hu'
      have hc1 := primary_unit hcs hcp
      have huu : u = u' := by linear_combination u' * hc1 - u * hu'
      have hvw : toG v = toG w := by rw [hbc, hc1, mul_one]
      rw [huu, toG_injective hvw]
    · intro p hp
      simp only [normPairs, mem_filter] at hp
      have hpn := hp.2
      set α : ℤ[i] := ⟨p.1, p.2⟩ with hα
      have hodd : (α.re + α.im) % 2 = 1 := by
        rw [← sq_add_sq_mod_two]
        show (p.1 ^ 2 + p.2 ^ 2) % 2 = 1
        rw [hpn]; omega
      obtain ⟨u, u', -, hu, hprim⟩ := exists_unit_primary α hodd
      have hv := toG_of_primary hprim
      refine ⟨(star u, (-(u * α).re, (u * α).im / 2)), ?_, ?_⟩
      · rw [mem_product]
        refine ⟨mem_gaussUnits_of_mul_star (by rw [star_star, mul_comm]; exact hu), ?_⟩
        rw [mem_fib, hv]
        refine ⟨?_, hprim⟩
        have hαs : α * star α = ((n : ℤ) : ℤ[i]) := by
          rw [mul_star_eq]; exact congrArg _ hpn
        rw [star_mul']
        linear_combination (α * star α) * hu + hαs
      · simp only
        rw [hv, show star u * (u * α) = α by linear_combination α * hu]
    · rintro ⟨u, v⟩ hx
      rw [mem_product] at hx
      simp only
      have he : (⟨(u * toG v).re, (u * toG v).im⟩ : ℤ[i]) = u * toG v := rfl
      rw [he]
      change _ = psiGaussFun (u * toG v)
      rw [psiGaussFun_mul, psiGaussFun_of_norm_eq_one (norm_of_mem_gaussUnits hx.1), one_mul,
        psiGaussFun, gaussSign_toG (odd_of_mem_fib hn hx.2)]
      push_cast
      ring
  have hc : ((rungIFun 2 n : ℤ) : ℂ) = toComplex (cG 2 (n : ℤ)) := by
    rw [rungFun_apply]
    conv_rhs => rw [cG_eq_cast]
    simp
  rw [psiCoeff, key, sum_product, hc, cG]
  simp only [sum_const, card_gaussUnits, nsmul_eq_mul, map_sum, map_pow]
  push_cast
  ring

/-- **S41's `L(ψ, s)` has the coefficients of `η(4z)⁶`**, at every `n`. -/
theorem psiCoeff_eq_coeff_eta16 (n : ℕ) :
    psiCoeff n = ((PowerSeries.coeff n TauTrack.CMCurves.eta16Series : ℤ) : ℂ) := by
  rw [psiCoeff_eq_rungFun, rungFun_two_eq_coeff]

end TauTrack.GaussianSurface
