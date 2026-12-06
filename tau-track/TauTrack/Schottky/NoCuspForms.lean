module

public import TauTrack.Schottky.CuspForm
import Mathlib.Tactic

/-!
# "Up to 3" as "no cusp forms of weight 8": the Schottky form vanishes until a cusp form can exist

S46's `schottky n` is `J⁽ⁿ⁾ = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` in degree `n`, with `J⁽¹⁾ = 0` (TauCeti) and
`isCusp_schottky_iff : J⁽ⁿ⁺¹⁾ is a cusp form ↔ J⁽ⁿ⁾ = 0` (Φ maps `J⁽ⁿ⁺¹⁾` to `J⁽ⁿ⁾`, and `ker Φ` is the cusp forms).
Iterating: **if there are no non-zero cusp forms of weight 8 in degrees `2, …, g`, then `J` vanishes in every degree
`≤ g`**, and the first degree where `J ≠ 0` carries a non-zero cusp form of weight 8, namely `J` itself.

* `Deg m`: the index type of degree `m + 1` (`Fin 1`, then `⊕ Fin 1` at each step), so `Φ : Deg (m+1) → Deg m`.
* `NoCuspForms n k`: every cusp form of weight `k` in degree `n` is zero (`S_k(Γ_n) = 0`).
* `schottky_deg_eq_zero`: **`S₈ = 0` in degrees `2, …, g` ⟹ `J⁽ᵍ⁾ = 0`**, for every `g` (induction on the degree).
* `schottky_two_eq_zero`, `schottky_three_eq_zero`: degrees 2 and 3, from the named dimension facts
  `S₈(Γ₂) = 0` (Igusa 1962: the even-weight ring is `ℂ[ψ₄, ψ₆, χ₁₀, χ₁₂]`, so `M₈ = ℂψ₄²`) and `S₈(Γ₃) = 0` (Igusa 1967:
  `M₈(Γ₃) = ℂf₄²`, `Φ(f₄²) ≠ 0`), both `[source, S]` (`docs/batches/S47-sources.md` item 10).
* `isCusp_schottky_four_of_noCusp`: **`J⁽⁴⁾` is a cusp form**, now from the two dimension facts instead of S44's
  degree-3 theta identity (`isCusp_schottky_four`).
* `isCusp_schottky_birth`, `not_noCuspForms_of_birth`: **if `J⁽ᵐ⁾ = 0` and `J⁽ᵐ⁺¹⁾ ≠ 0`, then `J⁽ᵐ⁺¹⁾` is a non-zero
  cusp form of weight 8**, so `S₈ ≠ 0` there. With `J⁽⁴⁾ ≠ 0` (`[script]`, S44, `schottky_birth.py`) and
  `dim S₈(Γ₄) = 1` (Poor–Yuen 1996, Thm 2.6, `[source, P]`), `J⁽⁴⁾` spans `S₈(Γ₄)`.

So "up to 3 / at 4" for `J` is exactly "no cusp forms of weight 8 up to degree 3, one at degree 4": one direction is
proved here, the other is the named input. S47 stage 9(a) (`docs/batches/S47-progress.md`).
-/

@[expose] public section

open TauTrack.Siegel TauTrack.Schottky

namespace TauTrack.Schottky

/-- The index type of degree `m + 1`: `Fin 1`, then one more `Fin 1` summand per degree. -/
@[reducible] def Deg : ℕ → Type
  | 0 => Fin 1
  | m + 1 => Deg m ⊕ Fin 1

instance instFintypeDeg : (m : ℕ) → Fintype (Deg m)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | m + 1 => letI := instFintypeDeg m; inferInstanceAs (Fintype (Deg m ⊕ Fin 1))

instance instDecidableEqDeg : (m : ℕ) → DecidableEq (Deg m)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | m + 1 => letI := instDecidableEqDeg m; inferInstanceAs (DecidableEq (Deg m ⊕ Fin 1))

/-- **`S_k(Γ_n) = 0`**: every Siegel cusp form of weight `k` in degree `n` is zero. -/
def NoCuspForms (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ) : Prop :=
  ∀ F : SiegelModularForm n k, F.IsCusp → F = 0

/-- **`S₈ = 0` in degrees `2, …, g` ⟹ `J⁽ᵍ⁾ = 0`** (here `Deg m` has degree `m + 1`). -/
theorem schottky_deg_eq_zero (m : ℕ) (h : ∀ j, j < m → NoCuspForms (Deg (j + 1)) ((8 : ℕ) : ℤ)) :
    schottky (Deg m) = 0 := by
  induction m with
  | zero => exact schottky_one
  | succ m ih =>
    have hm : schottky (Deg m) = 0 := ih fun j hj => h j (by omega)
    exact h m (by omega) _ (isCusp_schottky_iff.2 hm)

/-- **`J⁽²⁾ = 0`** from `S₈(Γ₂) = 0`. -/
theorem schottky_two_eq_zero (h2 : NoCuspForms (Deg 1) ((8 : ℕ) : ℤ)) : schottky (Deg 1) = 0 :=
  schottky_deg_eq_zero 1 fun j hj => by
    obtain rfl : j = 0 := by omega
    exact h2

/-- **`J⁽³⁾ = 0`** from `S₈(Γ₂) = S₈(Γ₃) = 0`. -/
theorem schottky_three_eq_zero (h2 : NoCuspForms (Deg 1) ((8 : ℕ) : ℤ))
    (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) : schottky (Deg 2) = 0 :=
  schottky_deg_eq_zero 2 fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h2
    · exact h3

/-- **`J⁽⁴⁾` is a cusp form**, from the two dimension facts. -/
theorem isCusp_schottky_four_of_noCusp (h2 : NoCuspForms (Deg 1) ((8 : ℕ) : ℤ))
    (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) : (schottky (Deg 3)).IsCusp :=
  isCusp_schottky_iff.2 (schottky_three_eq_zero h2 h3)

/-- **The birth of `J` is a cusp form**: if `J⁽ᵐ⁾ = 0`, then `J⁽ᵐ⁺¹⁾` is a cusp form. -/
theorem isCusp_schottky_birth {m : ℕ} (hm : schottky (Deg m) = 0) : (schottky (Deg (m + 1))).IsCusp :=
  isCusp_schottky_iff.2 hm

/-- **Where `J` is born there is a non-zero cusp form of weight 8**: `J⁽ᵐ⁾ = 0` and `J⁽ᵐ⁺¹⁾ ≠ 0` contradict
`S₈ = 0` in that degree. -/
theorem not_noCuspForms_of_birth {m : ℕ} (hm : schottky (Deg m) = 0) (hne : schottky (Deg (m + 1)) ≠ 0) :
    ¬ NoCuspForms (Deg (m + 1)) ((8 : ℕ) : ℤ) :=
  fun h => hne (h _ (isCusp_schottky_birth hm))

/-- **At degree 4**: with the two dimension facts and `J⁽⁴⁾ ≠ 0`, there is a non-zero cusp form of weight 8 in degree 4. -/
theorem not_noCuspForms_four (h2 : NoCuspForms (Deg 1) ((8 : ℕ) : ℤ)) (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ))
    (hne : schottky (Deg 3) ≠ 0) : ¬ NoCuspForms (Deg 3) ((8 : ℕ) : ℤ) :=
  not_noCuspForms_of_birth (schottky_three_eq_zero h2 h3) hne

end TauTrack.Schottky
