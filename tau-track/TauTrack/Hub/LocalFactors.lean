module

public import TauTrack.SingularSeries.KaufholdCohen
public import TauTrack.SingularSeries.GenusDiscriminant
public import TauTrack.CauchyDirichlet.Witt
public import TauTrack.CauchyDirichlet.Congruence

/-!
# Hub: every local factor is a Witt vector

The Bell map sends a multiplicative function to its family of local factors, one power series with
constant term `1` per prime (`CauchyDirichlet/Bell.lean`). By `CauchyDirichlet/Witt.lean` those series
are the big Witt vectors, `E(x) = ∏ (1 − x_n Xⁿ)`, with Witt addition as the product of local factors
and the Teichmüller vector `[a]` as `1 − aX`. This file reads the local factors of the tree in that one
language.

| strand | local factor | Witt vector |
|---|---|---|
| Hecke eigenform, Satake `α, β` | `1 − (α + β)X + αβX²` | `[α] + [β]` (`heckePoly_eq_wittSeries`) |
| Rankin–Selberg | the product of four factors | the Witt product (`wittSeries_rankinSelberg`) |
| `τ` mod 691 | factor of `Δ` ≡ factor of `E₁₂` | `[1] + [p^{11}]` (`heckePoly_tau_mod_691`) |
| level 11 mod 5 | factor of the newform ≡ Eisenstein | `[1] + [p]` (`heckePoly_newform11_mod_5`) |
| Siegel coefficient, genus 2, good `p` | `(1 − X)(1 + χpX)` | `[1] + [−χp]` (`locSer_good_witt`) |
| Siegel coefficient, genus 2, every `T`, odd `p` | Kaufhold | `E([χp])·L = E([1] + [p] + [−p])·F` (`kaufhold_witt`) |
| Siegel coefficient, degree `2k + 1`, good `p` | `(1 − X)∏(1 − p^{2i}X²)` | `[1] + Σ_{i ≤ k}([pⁱ] + [−pⁱ])` (`katsurada_odd_witt`) |
| Siegel coefficient, degree `2k + 2`, good `p` | the same times `1 + εp^{k+1}X` | add `[−εp^{k+1}]` (`katsurada_even_witt`) |
| adding a hyperbolic plane | `P ↦ (1 − X)(1 + pX)P(pX)` | `w ↦ [1] + [−p] + [p]·w` (`hyperbolic_witt`) |

The last row reads the genus tower of S65 (`rankPoly_hyp`) as an affine map on the Witt ring:
**adding a hyperbolic plane adds `[1] + [−p]` and multiplies by the Teichmüller vector `[p]`.** The
conductor tower of Kaufhold (`kaufG`) is instead affine in the Cauchy algebra:
`G ↦ 1 − χpX + p³X²·G`. Both towers are one step per index-`p` move.

Classical: Witt (1937) and Cartier for the Witt model of local factors; Katsurada (1999) and Kaufhold
(1959) for the Siegel factors. No novelty is claimed. What is ours: the Siegel factors were derived by
counting on the Veronese cone (S65), and this file puts them next to the Hecke factors as Witt vectors.
-/

@[expose] public section

open PowerSeries TauCeti TauCeti.BigWitt Finset
open scoped Matrix
open TauTrack.CauchyDirichlet

namespace TauTrack.Hub

/-! ### Finite sums of Teichmüller vectors -/

theorem wittSeries_zero : wittSeries (0 : BigWittVector ⊤ ℂ).coeff = 1 := by
  have h := wittSeries_add (0 : BigWittVector ⊤ ℂ) 0
  rw [add_zero] at h
  have h0 : wittSeries (0 : BigWittVector ⊤ ℂ).coeff ≠ 0 := by
    intro h0
    have := constantCoeff_wittSeries (0 : BigWittVector ⊤ ℂ).coeff
    rw [h0, map_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem wittSeries_sum {ι : Type*} (s : Finset ι) (f : ι → BigWittVector ⊤ ℂ) :
    wittSeries (∑ i ∈ s, f i).coeff = ∏ i ∈ s, wittSeries (f i).coeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittSeries_zero
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, wittSeries_add, ih]

/-- `E([a] + [−a]) = 1 − a²X²`. -/
theorem wittSeries_pm (a : ℂ) :
    wittSeries (teichmuller a + teichmuller (-a)).coeff = 1 - C (a ^ 2) * X ^ 2 := by
  rw [wittSeries_add, wittSeries_teichmuller, wittSeries_teichmuller, map_neg, map_pow]
  ring

/-! ### Katsurada's good factor in every degree -/

/-- The Witt vector of the hyperbolic part: `Σ_{i < k} ([p^{i+1}] + [−p^{i+1}])`. -/
noncomputable def hypWitt (p : ℕ) (k : ℕ) : BigWittVector ⊤ ℂ :=
  ∑ i ∈ range k, (teichmuller ((p : ℂ) ^ (i + 1)) + teichmuller (-(p : ℂ) ^ (i + 1)))

theorem wittSeries_hypWitt (p k : ℕ) :
    wittSeries (hypWitt p k).coeff = ∏ i ∈ range k, (1 - C ((p : ℂ) ^ (2 * (i + 1))) * X ^ 2) := by
  rw [hypWitt, wittSeries_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [wittSeries_pm, ← pow_mul, mul_comm (i + 1) 2]

/-- **Odd degree `2k + 1`.** Katsurada's good factor `(1 − X)∏_{i ≤ k}(1 − p^{2i}X²)` is the Witt
vector `[1] + Σ_{i ≤ k}([pⁱ] + [−pⁱ])`. -/
theorem katsurada_odd_witt (p k : ℕ) :
    (1 - X) * ∏ i ∈ range k, (1 - C ((p : ℂ) ^ (2 * (i + 1))) * X ^ 2) =
      wittSeries (teichmuller 1 + hypWitt p k).coeff := by
  rw [wittSeries_add, wittSeries_teichmuller, wittSeries_hypWitt, map_one, one_mul]

/-- **Even degree `2k + 2`.** The extra factor `1 + εp^{k+1}X` is `[−εp^{k+1}]`. -/
theorem katsurada_even_witt (p k : ℕ) (ε : ℂ) :
    (1 - X) * (1 + C (ε * (p : ℂ) ^ (k + 1)) * X) *
        ∏ i ∈ range k, (1 - C ((p : ℂ) ^ (2 * (i + 1))) * X ^ 2) =
      wittSeries (teichmuller 1 + teichmuller (-(ε * (p : ℂ) ^ (k + 1))) + hypWitt p k).coeff := by
  rw [wittSeries_add, wittSeries_add, wittSeries_teichmuller, wittSeries_teichmuller,
    wittSeries_hypWitt, map_one, one_mul, map_neg]
  ring

/-- The polynomial-function form of `siegel_poly_odd`, as the evaluation of the Witt factor. -/
theorem katsurada_odd_eval {p : ℕ} [Fact p.Prime] {n k : ℕ} (hn : n = 2 * k + 1)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) (x : ℂ) :
    1 + ∑ j ∈ range n, Siegel.siegelCoeff A p (j + 1) * x ^ (j + 1) =
      Polynomial.eval x ((1 - Polynomial.X) *
        ∏ i ∈ range k, (1 - Polynomial.C ((p : ℂ) ^ (2 * (i + 1))) * Polynomial.X ^ 2)) := by
  rw [Siegel.siegel_poly_odd hn A hA x]
  simp [Polynomial.eval_prod]

/-! ### The hyperbolic step is affine on the Witt ring -/

theorem rescale_C' (a c : ℂ) : rescale a (C c) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

/-- `rescale a` (`X ↦ aX`) on a sum of Teichmüller vectors is multiplication by `[a]`. -/
theorem rescale_wittSeries_teich {ι : Type*} (s : Finset ι) (b : ι → ℂ) (a : ℂ) :
    rescale a (wittSeries (∑ i ∈ s, teichmuller (b i)).coeff) =
      wittSeries (teichmuller a * ∑ i ∈ s, teichmuller (b i)).coeff := by
  rw [mul_sum, wittSeries_sum, wittSeries_sum, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [teichmuller_mul, wittSeries_teichmuller, wittSeries_teichmuller, map_sub, map_one,
    map_mul, rescale_X, rescale_C', map_mul]
  ring

/-- **The hyperbolic step in Witt form.** If `w = Σ [bᵢ]` is the Witt vector of `P_{A'}`, then
`(1 − X)(1 + pX)P_{A'}(pX)` (`rankPoly_hyp`) is the Witt vector `[1] + [−p] + [p]·w`. -/
theorem hyperbolic_witt {ι : Type*} (s : Finset ι) (b : ι → ℂ) (p : ℂ) :
    (1 - X) * (1 + C p * X) * rescale p (wittSeries (∑ i ∈ s, teichmuller (b i)).coeff) =
      wittSeries (teichmuller 1 + teichmuller (-p) +
        teichmuller p * ∑ i ∈ s, teichmuller (b i)).coeff := by
  rw [rescale_wittSeries_teich, wittSeries_add, wittSeries_add, wittSeries_teichmuller,
    wittSeries_teichmuller, map_one, map_neg]
  ring

/-! ### Genus two: the Siegel coefficient at good and bad primes -/

section GenusTwo

open Siegel

variable {p : ℕ} [Fact p.Prime]

/-- **Good primes**: `L_p(T, X) = E([1] + [−χp])`, `p ∤ 2Δ`. -/
theorem locSer_good_witt (hp2 : p ≠ 2) (T : ℤ × ℤ × ℤ) (hD : ¬ (p : ℤ) ∣ discT T) :
    locSer T p = wittSeries (teichmuller 1 +
      teichmuller (-((quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) : ℂ) * p))).coeff := by
  rw [locSer_eq, cSer_good hp2 T hD, wittSeries_add, wittSeries_teichmuller,
    wittSeries_teichmuller, map_one, map_neg]
  ring

/-- **Kaufhold in Witt form**: `E([χp])·L_p(T, X) = E([1] + [p] + [−p])·F_p(T, X)`, odd `p`, every
`T`. -/
theorem kaufhold_witt (hp2 : p ≠ 2) (T₀ : ℤ × ℤ × ℤ) (hT : ¬ AllDvd p T₀.2.2 T₀.1 T₀.2.1)
    (Δ₁ : ℤ) (β : ℕ) (hΔ : discT T₀ = (p : ℤ) ^ (2 * β) * Δ₁) (hΔ1 : ¬ (p : ℤ) ^ 2 ∣ Δ₁) (α : ℕ) :
    wittSeries (teichmuller ((quadraticChar (ZMod p) ((Δ₁ : ℤ) : ZMod p) : ℂ) * p)).coeff *
        locSer (scaleContent ((p : ℤ) ^ α) T₀) p =
      wittSeries (teichmuller 1 + teichmuller (p : ℂ) + teichmuller (-(p : ℂ))).coeff *
        (kaufF p (quadraticChar (ZMod p) ((Δ₁ : ℤ) : ZMod p) : ℂ) α (β + α) : PowerSeries ℂ) := by
  rw [wittSeries_teichmuller, kaufhold hp2 T₀ hT Δ₁ β hΔ hΔ1 α, add_assoc, wittSeries_add,
    wittSeries_pm, wittSeries_teichmuller, map_one, qSer]
  ring

end GenusTwo

/-! ### The Hecke strand, cited -/

alias hecke_witt := heckePoly_eq_wittSeries
alias rankinSelberg_witt := wittSeries_rankinSelberg
alias tau691_witt := heckePoly_tau_mod_691
alias newform11_mod5_witt := heckePoly_newform11_mod_5

end TauTrack.Hub
