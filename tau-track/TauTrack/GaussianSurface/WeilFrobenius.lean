module

public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Zeta
public import TauTrack.CyclesOnTori.Intersections
public import TauTrack.CMCurves.Modularity32
public import TauTrack.CMCurves.Modularity27

/-!
# Weil's positivity on the four curves, over `𝔽_q`

Weil's proof of the Riemann hypothesis for curves over finite fields is the Hodge index theorem
(Castelnuovo–Severi) on `C × C`, applied to the span of `C × 0`, `0 × C`, the diagonal `Δ` and
the graph `Γ_π` of Frobenius. For an elliptic curve these are S47's four curves
`E × 0, 0 × E, Δ, Γ_i` with `Γ_i` replaced by `Γ_π`. This file records the shape of the argument
on that span and closes it with TauCeti's Frobenius (`HasseBound`, `Isogeny/Frobenius/Trace`,
`Isogeny/Frobenius/Zeta`, from Birkbeck's AINTLIB HasseWeil), which proves Hasse by positivity of
the degree form on `ℤ[π]`.

* `frobGram q a`: the Gram matrix of `E × 0, 0 × E, Δ, Γ_π`, from `Γ_φ · Γ_ψ = deg(φ − ψ)`,
  `(E × 0)·Γ_φ = deg φ`, `(0 × E)·Γ_φ = 1`, `deg π = q`, `deg(1 − π) = q + 1 − a`.
* `frobGram_one_zero`, `fourCurves_gram_eq_frobGram`: at `(q, a) = (1, 0)` it is S47's
  `fourCurves_gram` for `E_i` over `ℂ`, with `i` in place of `π` (`deg i = 1`, `tr i = 0`).
* `det_frobGram`: `det = a² − 4q`, the discriminant of `X² − aX + q`.
* `frobPair_reduced`: the projection of `mΔ + nΓ_π` off the hyperbolic plane `⟨E × 0, 0 × E⟩`
  has square `−2(m² + amn + qn²)` (S47's `reduced_mul_reduced` is the case `q = 1, a = 0`).
* `hodgeIndex_iff_hasse`: the Hodge index inequality on that plane holds iff `a² ≤ 4q`.
* `frobPair_reduced_eq_degree`: the square is `−2 deg(nπ + m)`, TauCeti's degree of the
  Frobenius pencil; `hodgeIndex_frobenius`: Hodge index on the Frobenius plane and `det ≤ 0` for
  every Weierstrass curve over a finite field.
* `sq_coeff_eta32_le`, `sq_coeff_eta27_le`: `c_p² ≤ 4p` for `η(4z)²η(8z)²` and `η(3z)²η(9z)²` at
  every prime, from S54's modularity and Hasse; `localRH_eta32`, `localRH_eta27`: the roots of
  `1 − c_p T + pT²` have `|T| = p^{−1/2}`.

## Status (29 Nov 2026)

All results carry the standard axioms only. The Gram entries are recorded as a matrix over `ℤ`;
the intersection theory of `E × E` over `𝔽_q` behind them is the `ℂ`-side computation of S47
(`CyclesOnTori/Intersections.lean`) and is not redone in characteristic `p`.
-/

@[expose] public section

open Matrix PowerSeries

namespace TauTrack.GaussianSurface.Weil

/-- **The four curves of Weil's argument on `E × E`**, in the order `E × 0, 0 × E, Δ, Γ_π`
(S47's order), with `q = deg π` and `a = tr π`. -/
def frobGram (q a : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, q; 1, 0, 1, 1; 1, 1, 0, q + 1 - a; q, 1, q + 1 - a, 0]

/-- At `q = 1`, `a = 0` (the automorphism `i` of `E_i` in place of `π`) it is the matrix of
S47's `fourCurves_gram`. -/
theorem frobGram_one_zero :
    frobGram 1 0 = !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 2; 1, 1, 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

open TauTrack.CyclesOnTori TauTrack.HodgeStructures in
/-- **S47's four curves on `E_i × E_i` have Gram matrix `frobGram 1 0`**: the cup products
`C s ∪ C t` of `E × 0, 0 × E, Δ, Γ_i` in `H⁴`. -/
theorem fourCurves_gram_eq_frobGram (s t : Fin 4) :
    (![endoGraph 0 0, vertClass, endoGraph 1 0, endoGraph 0 1] : Fin 4 → _) s *
        (![endoGraph 0 0, vertClass, endoGraph 1 0, endoGraph 0 1] : Fin 4 → _) t =
      ((frobGram 1 0 s t : ℤ) : ℝ) • omegaC := by
  have h := fourCurves_gram s t
  rw [frobGram_one_zero]
  fin_cases s <;> fin_cases t <;> simpa using h

/-- **`det = a² − 4q`**: the discriminant of the characteristic polynomial `X² − aX + q`. -/
theorem det_frobGram (q a : ℤ) : (frobGram q a).det = a ^ 2 - 4 * q := by
  simp (config := {decide := true}) [frobGram, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.succAbove]
  ring

/-- The intersection pairing on the span of the four curves. -/
def frobPair (q a : ℤ) (v w : Fin 4 → ℤ) : ℤ := v ⬝ᵥ (frobGram q a *ᵥ w)

/-- The projection of `mΔ + nΓ_π` off the hyperbolic plane `U = ⟨E × 0, 0 × E⟩`:
`mΔ + nΓ_π − (m + n)(E × 0) − (m + qn)(0 × E)`. -/
def reduced (q m n : ℤ) : Fin 4 → ℤ := ![-(m + n), -(m + q * n), m, n]

/-- **The Hodge index form on the Frobenius plane.** The projection of `mΔ + nΓ_π` off `U` is
orthogonal to `E × 0` and `0 × E` and has square `−2(m² + amn + qn²)`. At `q = 1, a = 0` this is
S47's `reduced_mul_reduced`, `−2|m + ni|²`. -/
theorem frobPair_reduced (q a m n : ℤ) :
    frobPair q a (reduced q m n) (reduced q m n) = -2 * (m ^ 2 + a * m * n + q * n ^ 2) ∧
      frobPair q a (reduced q m n) ![1, 0, 0, 0] = 0 ∧
      frobPair q a (reduced q m n) ![0, 1, 0, 0] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [frobPair, frobGram, reduced, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- A binary quadratic form `m² + amn + qn²` with `q > 0` is positive semidefinite iff
`a² ≤ 4q`. -/
theorem nonneg_quadForm_iff {q a : ℤ} :
    (∀ m n : ℤ, 0 ≤ m ^ 2 + a * m * n + q * n ^ 2) ↔ a ^ 2 ≤ 4 * q := by
  constructor
  · intro h
    have := h (-a) 2
    nlinarith
  · intro h m n
    nlinarith [sq_nonneg (2 * m + a * n), sq_nonneg n]

/-- **Hodge index on the four curves is Hasse.** The intersection form is negative semidefinite
on the orthogonal complement of `U` in the span of `Δ` and `Γ_π` exactly when `a² ≤ 4q`. -/
theorem hodgeIndex_iff_hasse (q a : ℤ) :
    (∀ m n : ℤ, frobPair q a (reduced q m n) (reduced q m n) ≤ 0) ↔ a ^ 2 ≤ 4 * q := by
  rw [← nonneg_quadForm_iff]
  refine forall₂_congr fun m n => ?_
  rw [(frobPair_reduced q a m n).1]
  constructor <;> intro h <;> linarith

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)

open WeierstrassCurve TauCeti.Isogeny in
/-- **The Hodge index form is the degree of an isogeny**: at the projection of `mΔ + nΓ_π` it is
`−2 deg(nπ + m)`, with TauCeti's degree of the Frobenius pencil over an algebraic closure. -/
theorem frobPair_reduced_eq_degree [W.IsElliptic] (m n : ℤ) :
    frobPair (Nat.card F) W.frobeniusTrace (reduced (Nat.card F) m n)
        (reduced (Nat.card F) m n) =
      -2 * ((n • Hom.ofIsogeny (baseChangeFrobenius (AlgebraicClosure F) W) -
        (-m) • Hom.id (W.baseChange (AlgebraicClosure F)).toAffine).degree : ℤ) := by
  rw [(frobPair_reduced _ _ m n).1,
    Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace]
  ring

/-- **The Hodge index theorem on the Frobenius plane, for every Weierstrass curve over a finite
field**, from TauCeti's Hasse bound: the form is `≤ 0` off `U`, and `det ≤ 0`, with `det = 0`
exactly when `a² = 4q` (Frobenius acts as an integer). -/
theorem hodgeIndex_frobenius :
    (∀ m n : ℤ, frobPair (Nat.card F) W.frobeniusTrace (reduced (Nat.card F) m n)
        (reduced (Nat.card F) m n) ≤ 0) ∧
      (frobGram (Nat.card F) W.frobeniusTrace).det ≤ 0 := by
  have h := W.frobeniusTrace_sq_le_four_mul_card
  refine ⟨(hodgeIndex_iff_hasse _ _).2 h, ?_⟩
  rw [det_frobGram]
  linarith

open TauTrack.CMCurves

/-- **Ramanujan–Petersson for `η(4z)²η(8z)²` at every prime**: `c_p² ≤ 4p`, from S54's
modularity of `y² = x³ − x` and Hasse. -/
theorem sq_coeff_eta32_le (p : ℕ) [Fact p.Prime] : (coeff p eta32Series) ^ 2 ≤ 4 * p := by
  rw [← frobeniusTrace_curve32_eq_coeff]
  simpa [Nat.card_zmod] using (curve32 (ZMod p)).frobeniusTrace_sq_le_four_mul_card

/-- **Ramanujan–Petersson for `η(3z)²η(9z)²` at every prime**: `c_p² ≤ 4p`, from S54's
modularity of `y² + y = x³` and Hasse. -/
theorem sq_coeff_eta27_le (p : ℕ) [Fact p.Prime] : (coeff p eta27Series) ^ 2 ≤ 4 * p := by
  rw [← frobeniusTrace_curve27_eq_coeff]
  simpa [Nat.card_zmod] using (curve27 (ZMod p)).frobeniusTrace_sq_le_four_mul_card

/-- **Local RH for `η(4z)²η(8z)²`**: every complex root of the Euler factor `1 − c_p T + pT²`
has `|T| = p^{−1/2}`. -/
theorem localRH_eta32 (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : 1 - ((coeff p eta32Series : ℤ) : ℂ) * z + p * z ^ 2 = 0) : ‖z‖ = (√(p : ℝ))⁻¹ := by
  have := (curve32 (ZMod p)).norm_eq_inv_sqrt_card_of_one_sub_frobeniusTrace_mul_add_card_mul_sq_eq_zero
    (z := z) (by rw [frobeniusTrace_curve32_eq_coeff, Nat.card_zmod]; exact hz)
  simpa [Nat.card_zmod] using this

/-- **Local RH for `η(3z)²η(9z)²`**: every complex root of the Euler factor `1 − c_p T + pT²`
has `|T| = p^{−1/2}`. -/
theorem localRH_eta27 (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : 1 - ((coeff p eta27Series : ℤ) : ℂ) * z + p * z ^ 2 = 0) : ‖z‖ = (√(p : ℝ))⁻¹ := by
  have := (curve27 (ZMod p)).norm_eq_inv_sqrt_card_of_one_sub_frobeniusTrace_mul_add_card_mul_sq_eq_zero
    (z := z) (by rw [frobeniusTrace_curve27_eq_coeff, Nat.card_zmod]; exact hz)
  simpa [Nat.card_zmod] using this

end TauTrack.GaussianSurface.Weil
