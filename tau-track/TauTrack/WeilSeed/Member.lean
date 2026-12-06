module

public import TauTrack.CyclesOnTori.AbelJacobiClass
public import TauTrack.WeilClasses.Family
public import TauTrack.Siegel.Equivariance
public import TauTrack.Siegel.Petersson
import Mathlib.Tactic

/-!
# The torus `ℂ^k/(ℤ^k + Zℤ^k)` as a member of S47's Weil family

S47 (`WeilClasses/Family.lean`) parametrises the complex structures of its family as `Jfam p q P = P J₀ P⁻¹`. S48's tori
(`CyclesOnTori/AbelJacobiClass.lean`) carry the real complex structure `J_Z = siegelJ Z`. This file finds the member.

* `seedP Z = [[−Z̄, −Z], [1, 1]]` for `Z ∈ ℍ_k`, with `det_seedP` (`det = det(Z − Z̄) = (2i)^k det Y`) and
  `isUnit_det_seedP`.
* `cx_siegelJ_mul_seedP`: `J_Z·P = P·J₀`: the columns `(−Z̄w, w)` and `(−Zw, w)` are the `±i` eigenvectors of `J_Z`.
* `jfam_seedP`: **`Jfam k k (seedP Z) = J_Z`** (complexified): a member of signature `(k, k)`.

The bridge to `X × X̂` and its `ℚ(√−d)`-action is `WeilSeed/Coordinates.lean`; the transport with this seed is
`WeilSeed/Transport.lean`. (S48's `WeilSeed/MarkmanShape.lean` and `WeilClasses/HodgeOnProduct.lean` each declare a `weilRe`, now
`TauTrack.WeilSeed.weilRe` and `TauTrack.WeilClasses.weilRe`; when this file was written they had one name and could not
be imported together, and the three files keep them apart.) S51 stage 13 (`docs/batches/S51-progress.md`).
-/

@[expose] public section

namespace TauTrack.WeilSeed

open Matrix Complex TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.WeilClasses TauTrack.Siegel

theorem cx_fromBlocks {n : Type*} [Fintype n] [DecidableEq n] (A B C D : Matrix n n ℝ) :
    (fromBlocks A B C D).map Complex.ofReal = fromBlocks (cx A) (cx B) (cx C) (cx D) := by
  rw [fromBlocks_map]; rfl

/-! ### The seed matrix -/

section Seed

variable {k : ℕ}

/-- **The seed** `P = [[−Z̄, −Z], [1, 1]]`: its first `k` columns `(−Z̄w, w)` span the `+i` eigenspace of the torus's
complex structure, its last `k` the `−i` eigenspace. -/
noncomputable def seedP (Z : SiegelUpperHalfSpace (Fin k)) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
  fromBlocks (-(Z.1.map (starRingEnd ℂ))) (-Z.1) 1 1

theorem conj_eq_sub (Z : Matrix (Fin k) (Fin k) ℂ) :
    Z.map (starRingEnd ℂ) = cx (Z.map Complex.re) - I • cx (Z.map Complex.im) := by
  ext i j
  simp only [map_apply, cx]
  apply Complex.ext <;> simp

/-- `det P = det(Z − Z̄) = (2i)^k det Y`. -/
theorem det_seedP (Z : SiegelUpperHalfSpace (Fin k)) :
    (seedP Z).det = (2 * I) ^ k * ((Z.1.map Complex.im).det : ℂ) := by
  have key : -Z.1.map (starRingEnd ℂ) - -Z.1 * 1 = (2 * I) • cx (Z.1.map Complex.im) := by
    ext i j
    simp only [cx, Matrix.mul_one]
    apply Complex.ext <;> simp; ring
  rw [seedP, det_fromBlocks_one₂₂, key, det_smul, Fintype.card_fin, det_cx]

theorem isUnit_det_seedP (Z : SiegelUpperHalfSpace (Fin k)) : IsUnit (seedP Z).det := by
  rw [isUnit_iff_ne_zero, det_seedP]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero I_ne_zero)) ?_
  exact_mod_cast Z.2.2.det_pos.ne'

theorem J0_eq_fromBlocks : J0 k k = fromBlocks (I • (1 : Matrix (Fin k) (Fin k) ℂ)) 0 0 ((-I) • 1) := by
  rw [J0, sigEigen, smul_one_eq_diagonal, smul_one_eq_diagonal, fromBlocks_diagonal]

/-- **`J_Z·P = P·J₀`**: the columns of `P` are eigenvectors of the torus's complex structure. -/
theorem cx_siegelJ_mul_seedP (Z : SiegelUpperHalfSpace (Fin k)) :
    (TauTrack.CyclesOnTori.siegelJ Z).map Complex.ofReal * seedP Z = seedP Z * J0 k k := by
  have hY : IsUnit (Z.1.map Complex.im).det := Z.2.2.det_pos.ne'.isUnit
  have hPY : cx (Z.1.map Complex.im)⁻¹ * cx (Z.1.map Complex.im) = 1 := by
    rw [← cx_mul, nonsing_inv_mul _ hY, cx_one]
  have hYP : cx (Z.1.map Complex.im) * cx (Z.1.map Complex.im)⁻¹ = 1 := by
    rw [← cx_mul, mul_nonsing_inv _ hY, cx_one]
  have hZ := cx_re_add_im Z.1
  rw [TauTrack.CyclesOnTori.siegelJ, complexStructure, cx_fromBlocks, seedP, J0_eq_fromBlocks, conj_eq_sub]
  simp only [cx_neg, cx_sub, cx_mul]
  generalize cx (Z.1.map Complex.im)⁻¹ = P at hPY hYP ⊢
  generalize cx (Z.1.map Complex.re) = X at hZ ⊢
  generalize cx (Z.1.map Complex.im) = Y at hZ hPY hYP ⊢
  rw [← hZ]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_assoc, hPY, smul_smul,
      I_mul_I, neg_smul, one_smul, neg_neg]
    match_scalars <;> first | ring1 | linear_combination -I_sq
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_assoc, hPY,
      smul_smul, I_mul_I, neg_smul, one_smul, neg_neg, mul_neg]
    match_scalars <;> first | ring1 | linear_combination -I_sq
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
      hPY, smul_smul, neg_smul, one_smul, neg_neg]
    try simp only [smul_add, smul_smul, neg_mul, mul_neg, one_mul, mul_one, I_mul_I, neg_neg]
    module
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.mul_assoc, hPY, smul_smul, neg_smul, one_smul, neg_neg, mul_neg]
    try simp only [smul_add, smul_smul, neg_mul, mul_neg, one_mul, mul_one, I_mul_I, neg_neg]
    module

/-- **`Jfam k k (seedP Z) = J_Z`** (complexified): the matrix of the complex structure `J_Z` of `ℂ^k/(ℤ^k + Zℤ^k)`,
extended `ℂ`-linearly to `ℂ^{k ⊕ k}`, is S47's `Jfam k k (seedP Z)`, of signature `(k, k)`. It becomes the
`K`-linear structure of a Weil-type `2k`-fold, `X × X̂`, through the `K`-coordinates of `WeilSeed/Coordinates.lean`. -/
theorem jfam_seedP (Z : SiegelUpperHalfSpace (Fin k)) :
    Jfam k k (seedP Z) = (TauTrack.CyclesOnTori.siegelJ Z).map Complex.ofReal := by
  rw [Jfam, ← cx_siegelJ_mul_seedP, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_det_seedP Z), Matrix.mul_one]

end Seed

end TauTrack.WeilSeed
