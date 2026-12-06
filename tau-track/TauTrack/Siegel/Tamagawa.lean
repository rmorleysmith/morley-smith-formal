module

public import TauTrack.Siegel.Volume
import Mathlib.Tactic

/-!
# The Tamagawa form of Siegel's volume in every genus

`TauTrack/Siegel/Volume.lean` writes the genus-one covolume `V_1 = π/3` as an archimedean factor
divided by the Euler product of the local densities `#SL(2, 𝔽_p)/p³`. This file does the same in
every genus `n`.

Dickson's order of the finite symplectic group is
`#Sp(2n, 𝔽_q) = q^{n²} ∏_{k=1}^n (q^{2k} − 1)` (`spOrder`). The group `Sp_{2n}` has dimension
`n(2n + 1)`, so the local density at `p` is

  `#Sp(2n, 𝔽_p) / p^{n(2n+1)} = ∏_{k=1}^n (1 − p^{−2k})` (`spOrder_div_pow`).

The Euler product of `ζ(2k)` gives `∏_p ∏_{k=1}^n (1 − p^{−2k}) = ∏_{k=1}^n ζ(2k)^{−1}`
(`hasProd_spDensity`). Hence

  `V_n = 2 ∏_{k=1}^n π^{−k} Γ(k) · (∏_p #Sp(2n, 𝔽_p)/p^{n(2n+1)})^{−1}`
  (`siegelVolume_eq_tamagawa_card`).

The archimedean factor is `2 ∏_{k=1}^n π^{−k} Γ(k)` and the local densities sit underneath it.
That is the shape of Weil's statement that the Tamagawa number of `Sp_{2n}` is `1`. Dickson's
count is proved in every genus in `Dickson.lean` (`natCard_symplecticGroup`). There,
`siegelVolume_eq_tamagawa_group` restates the last theorem below with the true group orders. At `n = 1` the count is Mathlib's order of `SL(2, 𝔽_p)`
(`card_SL_two_zmod_eq_spOrder`), and the statement is `siegelVolume_one_eq_tamagawa`.

At `n = 1` the product `∏_p (1 − p^{−2}) = 6/π²` is the density of coprime pairs of integers.
In genus `n` the product of the local densities is `∏_{k=1}^n ζ(2k)^{−1}`.

## Main results

* `spDensity`, `spOrder`, `spOrder_eq`, `spOrder_div_pow`.
* `hasProd_one_sub_inv_pow_two_mul`: `∏_p (1 − p^{−2k}) = ζ(2k)^{−1}`.
* `hasProd_spDensity`, `tprod_spDensity`.
* `siegelVolume_eq_tamagawa`, `siegelVolume_eq_tamagawa_card`.
* `card_SL_two_zmod_eq_spOrder`.

## References

* L. E. Dickson, *Linear groups*, Teubner, 1901.
* C. L. Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), 1–86.
* A. Weil, *Adeles and algebraic groups*, Birkhäuser, 1982.

## Status (29 Nov 2026)

* Proved: the Euler product of the local densities, and the Tamagawa form of `V_n`. Dickson's
  count is in `Dickson.lean`.
* Open: Siegel's theorem `μ(Sp(2n, ℤ)\ℍ_n) = V_n`, and so `τ(Sp_{2n}) = 1`. Given the formula
  here, they are equivalent. Hard; see `Volume.lean` for the steps.
-/

@[expose] public section

open Real Finset Matrix

namespace TauTrack.Siegel

/-- The local density `∏_{k=1}^n (1 − p^{−2k})`. -/
noncomputable def spDensity (n p : ℕ) : ℝ := ∏ k ∈ Icc 1 n, (1 - 1 / (p : ℝ) ^ (2 * k))

/-- Dickson's order `#Sp(2n, 𝔽_q) = q^{n²} ∏_{k=1}^n (q^{2k} − 1)`. -/
def spOrder (n q : ℕ) : ℕ := q ^ (n ^ 2) * ∏ k ∈ Icc 1 n, (q ^ (2 * k) - 1)

theorem spOrder_succ (n q : ℕ) :
    spOrder (n + 1) q = q ^ (2 * n + 1) * spOrder n q * (q ^ (2 * (n + 1)) - 1) := by
  rw [spOrder, spOrder, prod_Icc_succ_top (by omega)]
  rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add]
  ring

/-- **`#Sp(2n, 𝔽_p) = p^{n(2n+1)} ∏ (1 − p^{−2k})`.** -/
theorem spOrder_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (spOrder n p : ℝ) = (p : ℝ) ^ (n * (2 * n + 1)) * spDensity n p := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp [spOrder, spDensity]
  | succ n ih =>
    rw [spOrder_succ, spDensity, prod_Icc_succ_top (by omega), ← spDensity]
    push_cast
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp), ih]
    push_cast
    rw [show (n + 1) * (2 * (n + 1) + 1) = (2 * n + 1) + n * (2 * n + 1) + 2 * (n + 1) by ring,
      pow_add, pow_add]
    field_simp
    ring

/-- **The local density** `#Sp(2n, 𝔽_p)/p^{dim Sp_{2n}} = ∏_{k=1}^n (1 − p^{−2k})`. -/
theorem spOrder_div_pow (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (spOrder n p : ℝ) / (p : ℝ) ^ (n * (2 * n + 1)) = spDensity n p := by
  have hp0 : (p : ℝ) ^ (n * (2 * n + 1)) ≠ 0 := by positivity
  rw [spOrder_eq n hp]
  field_simp

/-- At `n = 1` Dickson's count is Mathlib's order of `SL(2, 𝔽_p) = Sp(2, 𝔽_p)`. -/
theorem card_SL_two_zmod_eq_spOrder (p : ℕ) [Fact p.Prime] :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) = spOrder 1 p := by
  rw [card_SL_two_zmod]
  simp [spOrder]

/-- `ζ(2k)` is real. -/
theorem riemannZeta_two_mul_eq_ofReal {k : ℕ} (hk : k ≠ 0) :
    riemannZeta (2 * k) = (((riemannZeta (2 * k)).re : ℝ) : ℂ) := by
  rw [riemannZeta_two_mul_re hk, riemannZeta_two_mul_nat hk]
  push_cast
  ring

/-- **The Euler product** `∏_p (1 − p^{−2k}) = ζ(2k)^{−1}`. -/
theorem hasProd_one_sub_inv_pow_two_mul {k : ℕ} (hk : k ≠ 0) :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ (2 * k)) ((riemannZeta (2 * k)).re)⁻¹ := by
  have hζ := riemannZeta_two_mul_eq_ofReal hk
  have hs : 1 < (2 * (k : ℂ)).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith
  have hpos := riemannZeta_two_mul_re_pos hk
  have h := (riemannZeta_eulerProduct_hasProd hs).inv₀
    (by rw [hζ]; exact Complex.ofReal_ne_zero.mpr hpos.ne')
  simp only [inv_inv] at h
  rw [← (Topology.IsInducing.hasProd_iff (g := Complex.ofRealHom)
    Complex.isometry_ofReal.isEmbedding.isInducing _ _)]
  convert h using 1
  · funext p
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    rw [Complex.cpow_neg, show (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
    push_cast
    ring
  · rw [Complex.ofRealHom_eq_coe, Complex.ofReal_inv, ← hζ]

/-- **The Euler product of the local densities in genus `n`**:
`∏_p ∏_{k=1}^n (1 − p^{−2k}) = ∏_{k=1}^n ζ(2k)^{−1}`. -/
theorem hasProd_spDensity (n : ℕ) :
    HasProd (fun p : Nat.Primes ↦ spDensity n p) (∏ k ∈ Icc 1 n, ((riemannZeta (2 * k)).re)⁻¹) :=
  hasProd_prod fun k hk ↦ hasProd_one_sub_inv_pow_two_mul (by simp at hk; omega)

theorem tprod_spDensity (n : ℕ) :
    ∏' p : Nat.Primes, spDensity n p = ∏ k ∈ Icc 1 n, ((riemannZeta (2 * k)).re)⁻¹ :=
  (hasProd_spDensity n).tprod_eq

/-- **The Tamagawa form of Siegel's volume**:
`V_n = 2 ∏_{k=1}^n π^{−k} Γ(k) · (∏_p ∏_{k=1}^n (1 − p^{−2k}))^{−1}`. -/
theorem siegelVolume_eq_tamagawa (n : ℕ) :
    siegelVolume n = 2 * (∏ k ∈ Icc 1 n, (π ^ k)⁻¹ * ((k - 1).factorial : ℝ)) *
      (∏' p : Nat.Primes, spDensity n p)⁻¹ := by
  rw [tprod_spDensity, ← prod_inv_distrib]
  simp only [inv_inv]
  rw [siegelVolume, mul_assoc, ← prod_mul_distrib]

/-- **The Tamagawa form with the group orders**:
`V_n = 2 ∏_{k=1}^n π^{−k} Γ(k) · (∏_p #Sp(2n, 𝔽_p)/p^{n(2n+1)})^{−1}`,
with Dickson's `#Sp(2n, 𝔽_p)`. -/
theorem siegelVolume_eq_tamagawa_card (n : ℕ) :
    siegelVolume n = 2 * (∏ k ∈ Icc 1 n, (π ^ k)⁻¹ * ((k - 1).factorial : ℝ)) *
      (∏' p : Nat.Primes, (spOrder n p : ℝ) / (p : ℝ) ^ (n * (2 * n + 1)))⁻¹ := by
  rw [siegelVolume_eq_tamagawa]
  congr 3
  funext p
  exact (spOrder_div_pow n p.2.one_lt.le).symm

end TauTrack.Siegel
