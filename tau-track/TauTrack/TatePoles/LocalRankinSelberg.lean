module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# The local Rankin–Selberg identity

Let `g` act on a 2-dimensional space with trace `a` and determinant `d` (a Frobenius at a good
prime `p`, with `d = χ(p) p^{k−1}` for a newform of weight `k` and character `χ`). The Hecke
coefficients at the powers of `p` are `a_{p^0} = 1`, `a_{p^1} = a`,
`a_{p^{m+2}} = a·a_{p^{m+1}} − d·a_{p^m}` (`heckeSeq`).

* `heckeSeq_sq_rec`: **`a_{p^m}²` satisfies the order-3 recursion with characteristic polynomial
  `(1 − α²X)(1 − β²X)(1 − αβX)`** (a ring identity at each `m`).
* `rankinSelberg_local'`: **`∑ a_{p^m}² X^m · (1 − (a² − d)X + (a²d − d²)X² − d³X³) = 1 + dX`**.
* `rankinSelberg_local`: **`∑ a_{p^m}² X^m · det(1 − X(g ⊗ g)) = 1 − d²X²`**, with
  `det(1 − X(g ⊗ g)) = (1 − (a² − 2d)X + d²X²)(1 − dX)²` (`TatePoles/TensorEuler.lean`).

Taking the product over good primes with `X = p^{−s}`, this is the Euler-product form of the
Rankin–Selberg identity

  `∑ a_n² n^{−s} · L^{(N)}(χ², 2s − 2k + 2) = L(f ⊗ f, s)`

(Rankin, Proc. Cambridge Philos. Soc. 35 (1939); Selberg, Arch. Math. Naturvid. 43 (1940); with
characters, Shimura, Comm. Pure Appl. Math. 29 (1976)). The analytic statements (continuation of
`∑ a_n² n^{−s}`, simple pole at `s = k` with residue a multiple of the Petersson norm `⟨f, f⟩`) are
recorded in `docs/batches/S41-progress.md` and not proved here.

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open PowerSeries

namespace TauTrack.TatePoles

variable {R : Type*} [CommRing R]

/-- The Hecke recursion at a good prime: `a_{p^m}` from the trace `a` and determinant `d`. -/
def heckeSeq (a d : R) : ℕ → R
  | 0 => 1
  | 1 => a
  | (m + 2) => a * heckeSeq a d (m + 1) - d * heckeSeq a d m

/-- **`a_{p^m}²` satisfies the recursion of `(1 − α²X)(1 − β²X)(1 − αβX)`.** -/
theorem heckeSeq_sq_rec (a d : R) (m : ℕ) :
    heckeSeq a d (m + 3) ^ 2 = (a ^ 2 - d) * heckeSeq a d (m + 2) ^ 2 -
      (a ^ 2 * d - d ^ 2) * heckeSeq a d (m + 1) ^ 2 + d ^ 3 * heckeSeq a d m ^ 2 := by
  have h2 : heckeSeq a d (m + 2) = a * heckeSeq a d (m + 1) - d * heckeSeq a d m := rfl
  have h3 : heckeSeq a d (m + 3) = a * heckeSeq a d (m + 2) - d * heckeSeq a d (m + 1) := rfl
  rw [h3, h2]
  ring

/-- **`∑ a_{p^m}² X^m · (1 − (a² − d)X + (a²d − d²)X² − d³X³) = 1 + dX`.** -/
theorem rankinSelberg_local' (a d : R) :
    mk (fun m ↦ heckeSeq a d m ^ 2) *
        (1 - C (a ^ 2 - d) * X + C (a ^ 2 * d - d ^ 2) * X ^ 2 - C (d ^ 3) * X ^ 3) =
      1 + C d * X := by
  set S : R⟦X⟧ := mk fun m ↦ heckeSeq a d m ^ 2 with hS
  have h0 : ∀ j, coeff j S = heckeSeq a d j ^ 2 := fun j ↦ by rw [hS, coeff_mk]
  have hc : ∀ (k j n : ℕ) (u : R), n = j + k →
      coeff n (C u * (S * X ^ k)) = u * heckeSeq a d j ^ 2 := by
    intro k j n u h
    subst h
    rw [coeff_C_mul, coeff_mul_X_pow, h0]
  have hz : ∀ (k n : ℕ) (u : R), n < k → coeff n (C u * (S * X ^ k)) = 0 := by
    intro k n u h
    rw [coeff_C_mul, coeff_mul_X_pow', ite_eq_right (by omega), mul_zero]
  have hr : ∀ n, coeff n (1 + C d * X : R⟦X⟧) = if n = 0 then 1 else if n = 1 then d else 0 := by
    intro n
    rw [map_add (coeff n), coeff_one, coeff_C_mul, coeff_X]
    split_ifs <;> simp_all
  have e : S * (1 - C (a ^ 2 - d) * X + C (a ^ 2 * d - d ^ 2) * X ^ 2 - C (d ^ 3) * X ^ 3) =
      S - C (a ^ 2 - d) * (S * X ^ 1) + C (a ^ 2 * d - d ^ 2) * (S * X ^ 2) -
        C (d ^ 3) * (S * X ^ 3) := by ring
  rw [e]
  ext n
  rw [map_sub (coeff n), map_add (coeff n), map_sub (coeff n), hr]
  match n with
  | 0 =>
    rw [h0, hz 1 0 _ (by norm_num), hz 2 0 _ (by norm_num), hz 3 0 _ (by norm_num)]
    simp [heckeSeq]
  | 1 =>
    rw [h0, hc 1 0 1 _ rfl, hz 2 1 _ (by norm_num), hz 3 1 _ (by norm_num)]
    simp [heckeSeq]
  | 2 =>
    rw [h0, hc 1 1 2 _ rfl, hc 2 0 2 _ rfl, hz 3 2 _ (by norm_num)]
    simp [heckeSeq]
    ring
  | n + 3 =>
    rw [h0, hc 1 (n + 2) (n + 3) _ rfl, hc 2 (n + 1) (n + 3) _ rfl, hc 3 n (n + 3) _ rfl,
      ite_eq_right (by omega), ite_eq_right (by omega), heckeSeq_sq_rec]
    ring

/-- **The local Rankin–Selberg identity**: `∑ a_{p^m}² X^m · det(1 − X(g ⊗ g)) = 1 − d²X²`. -/
theorem rankinSelberg_local (a d : R) :
    mk (fun m ↦ heckeSeq a d m ^ 2) *
        ((1 - C (a ^ 2 - 2 * d) * X + C (d ^ 2) * X ^ 2) * (1 - C d * X) ^ 2) =
      1 - C (d ^ 2) * X ^ 2 := by
  have hQ : (1 - C (a ^ 2 - 2 * d) * X + C (d ^ 2) * X ^ 2) * (1 - C d * X) =
      (1 - C (a ^ 2 - d) * X + C (a ^ 2 * d - d ^ 2) * X ^ 2 - C (d ^ 3) * X ^ 3 : R⟦X⟧) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  calc mk (fun m ↦ heckeSeq a d m ^ 2) *
        ((1 - C (a ^ 2 - 2 * d) * X + C (d ^ 2) * X ^ 2) * (1 - C d * X) ^ 2)
      = (mk (fun m ↦ heckeSeq a d m ^ 2) *
          ((1 - C (a ^ 2 - 2 * d) * X + C (d ^ 2) * X ^ 2) * (1 - C d * X))) * (1 - C d * X) := by
        ring
    _ = (1 + C d * X) * (1 - C d * X) := by rw [hQ, rankinSelberg_local']
    _ = 1 - C (d ^ 2) * X ^ 2 := by
        rw [map_pow]
        ring

end TauTrack.TatePoles
