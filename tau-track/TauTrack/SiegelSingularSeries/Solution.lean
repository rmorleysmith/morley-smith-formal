module

public import TauTrack.SingularSeries.KaufholdCohen

/-!
# Solution: the local factors of the singular series of the genus-two Siegel Eisenstein series

Restates `Challenge.lean` and proves it from `TauTrack.SingularSeries.PluckerSingularSeries` (multiplicativity
and the prime value, through the Veronese parametrisation of the cone `bc = x²` over `𝔽_p`) and
`TauTrack.SingularSeries.KaufholdCohen` (Kaufhold's polynomial, through the content tower, the conductor
chain and the root count of the binary form of `T`). Those files and the four they import
(`PluckerRankTwo`, `PluckerPrimePowers`, `PluckerSublattice`, `PluckerContent`, `PluckerRootCount`)
use Mathlib only.
-/

@[expose] public section

open Complex PowerSeries
open scoped Real

namespace SiegelSingularSeries

/-- `e(t/a) = exp(2πi t/a)`. -/
noncomputable def ePh (a : ℕ) (t : ℤ) : ℂ := Complex.exp (2 * π * I * t / a)

/-- The residues `(b, c, x)` modulo `a` of the Plücker points with `det C = a`: `a ∣ bc − x²` and,
at every prime `ℓ ∣ a`, not all of `ℓ ∣ b, c, x` and `aℓ ∣ bc − x²`. -/
def plCond (a : ℕ) (b c x : ℤ) : Prop :=
  (a : ℤ) ∣ b * c - x ^ 2 ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a →
    ¬((ℓ : ℤ) ∣ b ∧ (ℓ : ℤ) ∣ c ∧ (ℓ : ℤ) ∣ x ∧ ((a : ℤ) * ℓ) ∣ b * c - x ^ 2)

open Classical in
/-- `S_T(a) = Σ_{(b, c, x) mod a, plCond} e((mb + nc + rx)/a)` for `T = (n, r, m)`. -/
noncomputable def plSum (T : ℤ × ℤ × ℤ) (a : ℕ) [NeZero a] : ℂ :=
  ∑ v : ZMod a × ZMod a × ZMod a,
    if plCond a v.1.val v.2.1.val v.2.2.val then
      ePh a (T.2.2 * v.1.val + T.1 * v.2.1.val + T.2.1 * v.2.2.val)
    else 0

/-- Kaufhold's polynomials: `G_0 = 1`, `G_{b+1} = 1 − χpX + p³X² G_b`. -/
noncomputable def kaufG (p : ℕ) (χ : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | b + 1 => 1 - Polynomial.C (χ * p) * Polynomial.X +
      Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2 * kaufG p χ b

/-- `F_{α, B} = Σ_{i ≤ α} (p²X)^i G_{B−i}`. -/
noncomputable def kaufF (p : ℕ) (χ : ℂ) (α B : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (α + 1), (Polynomial.C ((p : ℂ) ^ 2) * Polynomial.X) ^ i * kaufG p χ (B - i)

/-- `1 + P + ⋯ + P^{n−1}`; at `P = p^s` this is `σ_s(p^{n−1})`. -/
noncomputable def sigP (P : ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, P ^ i

/-! ### The definitions agree with those of `SingularSeries/` -/

theorem plSum_eq (T : ℤ × ℤ × ℤ) (a : ℕ) [NeZero a] : plSum T a = TauTrack.Siegel.plSum T a := by
  simp only [plSum, TauTrack.Siegel.plSum, TauTrack.Siegel.plTerm, one_mul, ePh,
    TauTrack.Siegel.ePh, plCond, TauTrack.Siegel.plCond]
  congr 1

theorem kaufG_eq' (p : ℕ) (χ : ℂ) (b : ℕ) : kaufG p χ b = TauTrack.Siegel.kaufG p χ b := by
  induction b with
  | zero => simp [kaufG, TauTrack.Siegel.kaufG]
  | succ b ih => simp [kaufG, TauTrack.Siegel.kaufG, ih]

theorem kaufF_eq (p : ℕ) (χ : ℂ) (α B : ℕ) : kaufF p χ α B = TauTrack.Siegel.kaufF p χ α B := by
  simp only [kaufF, TauTrack.Siegel.kaufF, kaufG_eq']

theorem sigP_eq (P : ℂ) (n : ℕ) : sigP P n = TauTrack.Siegel.sigP P n := rfl

/-! ### The statements -/

theorem plSum_mul (T : ℤ × ℤ × ℤ) {a a' : ℕ} [NeZero a] [NeZero a'] (h : Nat.Coprime a a') :
    plSum T (a * a') = plSum T a * plSum T a' := by
  rw [plSum_eq, plSum_eq, plSum_eq]
  exact TauTrack.Siegel.plSum_mul T h

theorem plSum_prime (p : ℕ) [Fact p.Prime] (T : ℤ × ℤ × ℤ) (hp2 : p ≠ 2)
    (hT : ¬((T.1 : ZMod p) = 0 ∧ (T.2.1 : ZMod p) = 0 ∧ (T.2.2 : ZMod p) = 0)) :
    plSum T p = (quadraticChar (ZMod p) ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) : ℂ) * p - 1 := by
  rw [plSum_eq]
  exact TauTrack.Siegel.plSum_prime T hp2 hT

theorem kaufhold (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n r m : ℤ)
    (hT : ¬((p : ℤ) ∣ m ∧ (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r)) (Δ₁ : ℤ) (β : ℕ)
    (hΔ : r ^ 2 - 4 * n * m = (p : ℤ) ^ (2 * β) * Δ₁) (hΔ1 : ¬ (p : ℤ) ^ 2 ∣ Δ₁) (α : ℕ) :
    (1 - C ((quadraticChar (ZMod p) (Δ₁ : ZMod p) : ℂ) * p) * X) *
      mk (fun j ↦ plSum ((p : ℤ) ^ α * n, (p : ℤ) ^ α * r, (p : ℤ) ^ α * m) (p ^ j)) =
    (1 - X) * (1 - C ((p : ℂ) ^ 2) * X ^ 2) *
      (kaufF p (quadraticChar (ZMod p) (Δ₁ : ZMod p) : ℂ) α (β + α) : PowerSeries ℂ) := by
  have h := TauTrack.Siegel.kaufhold (p := p) hp2 (n, r, m) hT Δ₁ β hΔ hΔ1 α
  rw [kaufF_eq]
  have e : mk (fun j ↦ plSum ((p : ℤ) ^ α * n, (p : ℤ) ^ α * r, (p : ℤ) ^ α * m) (p ^ j)) =
      TauTrack.Siegel.locSer (TauTrack.Siegel.scaleContent ((p : ℤ) ^ α) (n, r, m)) p := by
    ext j
    simp only [coeff_mk, TauTrack.Siegel.locSer, TauTrack.Siegel.scaleContent, plSum_eq]
  rw [e]
  simpa [TauTrack.Siegel.qSer] using h

theorem kaufG_eq (p : ℕ) (χ : ℂ) (b : ℕ) :
    kaufG p χ b = ∑ j ∈ Finset.range (b + 1), (Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2) ^ j -
      Polynomial.C (χ * p) * Polynomial.X *
        ∑ j ∈ Finset.range b, (Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2) ^ j := by
  rw [kaufG_eq']
  exact TauTrack.Siegel.kaufG_eq p χ b

theorem cohen_G (p : ℕ) (χ : ℂ) (k' : ℕ) (x : ℂ) (hx : (p : ℂ) ^ (k' + 2) * x = 1) (b : ℕ) :
    ((p : ℂ) ^ (2 * k' + 1)) ^ b * (kaufG p χ b).eval x =
      sigP ((p : ℂ) ^ (2 * k' + 1)) (b + 1) -
        χ * (p : ℂ) ^ k' * sigP ((p : ℂ) ^ (2 * k' + 1)) b := by
  rw [kaufG_eq', sigP_eq, sigP_eq]
  exact TauTrack.Siegel.cohen_G χ k' x hx b

theorem cohen_F (p : ℕ) (χ : ℂ) (k' : ℕ) (x : ℂ) (hx : (p : ℂ) ^ (k' + 2) * x = 1) (α B : ℕ)
    (hαB : α ≤ B) :
    ((p : ℂ) ^ (2 * k' + 1)) ^ B * (kaufF p χ α B).eval x =
      ∑ i ∈ Finset.range (α + 1), ((p : ℂ) ^ (k' + 1)) ^ i *
        (sigP ((p : ℂ) ^ (2 * k' + 1)) (B - i + 1) -
          χ * (p : ℂ) ^ k' * sigP ((p : ℂ) ^ (2 * k' + 1)) (B - i)) := by
  simp only [kaufF_eq, sigP_eq]
  exact TauTrack.Siegel.cohen_F χ k' x hx α B hαB

end SiegelSingularSeries
