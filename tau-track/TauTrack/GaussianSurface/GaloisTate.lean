module

public import TauTrack.GaussianSurface.TatePole
public import TauTrack.HodgeOnPowers.ProductEndomorphisms


/-!
# The Galois side of the Tate shape for `E_i × E_i`

`GaussianSurface/TatePole.lean` proves that `L(H²(E_i × E_i), s)` has a pole of order exactly `3` at `s = 2`.
Tate's conjecture reads this `3` as the rank of the classes in `NS(E_i × E_i)` fixed by
`Gal(ℚ̄/ℚ)`. The Galois group acts on `NS` through `Gal(ℚ(i)/ℚ)`, because the four curves
`E × 0`, `0 × E`, `Δ`, `Γ_i` (S43) are all defined over `ℚ(i)`. This file makes that reading a set
of theorems, and proves the base change to `ℚ(i)`.

## The curve: Frobenius conjugates `[i]` to `[i^p]`

On `y² = x³ − x` over a ring of characteristic `p`, `[c](x, y) = (−x, cy)` with `c² = −1` is the
automorphism `i` (`cmMap_onCurve`). Frobenius `(x, y) ↦ (x^p, y^p)` satisfies
`Frob ∘ [c] = [c^p] ∘ Frob` (`frobMap_cmMap`), and `c^p = χ₋₄(p)·c` (`pow_eq_chi_mul`). So Frobenius
fixes the graph of `[i]` when `p ≡ 1 (mod 4)` and sends it to the graph of `[−i]` when
`p ≡ 3 (mod 4)`.

## The classes: Frobenius on `NS`

* `frobClass p`: S51's conjugation `conjClass` when `χ₋₄(p) = −1`, the identity otherwise. It
  sends `Γ_α` to `Γ_{α^{(p)}}` (`frobClass_graphClass`), matching the curve.
* `toMatrix_frobNS`: **on `NS ≅ ℤ⁴` (S42's coordinates) Frobenius is `diag(χ₋₄(p), 1, 1, 1)`**.
  `charpoly_frobNS`: `(X − χ₋₄(p))(X − 1)³`.
* `h2CharPoly_curve32_galois`: **at every odd prime,
  `det(1 − X·Frob_p | H²) = det(1 − pX·Frob_p | NS) · (1 − c_p X + χ₋₄(p)p²X²)`.** The algebraic
  factor of the Euler factor is the Tate-twisted characteristic polynomial of Frobenius on `NS`.

## The invariants and the pole

* `galoisInv_oddPrimes`: the classes fixed by Frobenius at every odd prime are S51's
  `fixedHodge`, spanned by `E × 0`, `0 × E`, `Δ`; rank `3` (`finrank_galoisInv_oddPrimes`).
* `galoisInv_splitPrimes`: at the primes that split in `ℚ(i)` every class is fixed; rank `4`.
* `tate_EiEi_rat`: **`L(H², s)` has a pole at `s = 2` of order the rank of the Galois-invariant
  classes**, both `3` (modelled action; a batch not yet published derives the sign from a genuine Frobenius element).

## Base change to `ℚ(i)`

* `pmul_chiA_rungFun_two`: **`η(4z)⁶ ⊗ χ₋₄ = η(4z)⁶`**: the coefficients live on `n ≡ 1 (mod 4)`.
  This is the complex multiplication of the form.
* `LSeries_h2TwFun`: `L(H² ⊗ χ₋₄, s) = L(χ₋₄, s − 1)³ L(χ₀, s − 1) L(η(4z)⁶, s)` on `Re s > 2`.
* `LH2_mul_LH2tw`: `L(H², s)·L(H² ⊗ χ₋₄, s) = (1 − 2^{1−s})·(ζ(s − 1)L(χ₋₄, s − 1))⁴ L(η(4z)⁶, s)²`.
  With `ζ_{ℚ(i)} = ζ·L(χ₋₄)` this is `ζ_{ℚ(i)}(s − 1)⁴ L(η(4z)⁶, s)²`, up to the factor at the
  ramified prime `2`.
* `tate_EiEi_gauss`: **the product has a pole of order `4` at `s = 2`, the rank of `NS`**, all of
  which is fixed at the split primes.

## Status (29 Nov 2026)

* Proved: everything above, with the standard axioms only.
* Reading, not a theorem: that `frobClass p` is the action of Frobenius on the cohomology classes.
  The curve-level statement (`frobMap_cmMap`) and the class-level map (`frobClass_graphClass`)
  are both theorems with the same `χ₋₄(p)`. The cycle class map joining them, and étale
  cohomology, are not formalised. Not feasible on today's libraries (survey of 29 Nov 2026 in
  `GaussianSurface/IdealSum.lean`'s Status); the nearest route is `End(T_ℓ E_i)` through TauCeti.
* The twist `L(H² ⊗ χ₋₄, s)` is the coefficientwise twist, which is why `(1 − 2^{1−s})` appears.
  Explained in `GaussianSurface/IdealSum.lean` (`LH2Gauss_mul_eq`): the true base change, written over the ideals
  of `ℤ[i]`, satisfies `(1 − 2^{1−s}) L(H²/ℚ(i), s) = L(H², s) L(H² ⊗ χ₋₄, s)`; the factor is the
  Euler factor at `(1 + i)` of one copy of `ζ_{ℚ(i)}(s − 1)`.
* Done in `GaussianSurface/IdealSum.lean`: `L(H²/ℚ(i), s)` as sums over the ideals of `ℤ[i]` (Mathlib's ideals and
  `dedekindZeta`), with S41's `HeckeCharacterPID` `ψ` rather than Mathlib's idelic one.

S62 stage (e″) (the unpublished plan of S62).
-/

@[expose] public section

open Polynomial

namespace TauTrack.GaussianSurface

open TauTrack.TatePoles TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeLadder TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.HodgeOnPowers TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum

/-! ### Frobenius on the curve: `[i]` goes to `[i^p]` -/

section Curve

variable {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- `[c](x, y) = (−x, c·y)`; for `c² = −1` this is the automorphism `i` of `y² = x³ − x`. -/
def cmMap (c : F) (P : F × F) : F × F := (-P.1, c * P.2)

/-- The `p`-power Frobenius on coordinates. -/
def frobMap (P : F × F) : F × F := (P.1 ^ p, P.2 ^ p)

omit [Fact p.Prime] [CharP F p] in
/-- `[c]` preserves `y² = x³ − x` when `c² = −1`. -/
theorem cmMap_onCurve {c : F} (hc : c ^ 2 = -1) {P : F × F} (h : P.2 ^ 2 = P.1 ^ 3 - P.1) :
    (cmMap c P).2 ^ 2 = (cmMap c P).1 ^ 3 - (cmMap c P).1 := by
  simp only [cmMap]
  linear_combination P.2 ^ 2 * hc - h

/-- Frobenius preserves `y² = x³ − x`. -/
theorem frobMap_onCurve {P : F × F} (h : P.2 ^ 2 = P.1 ^ 3 - P.1) :
    (frobMap p P).2 ^ 2 = (frobMap p P).1 ^ 3 - (frobMap p P).1 := by
  simp only [frobMap]
  rw [← pow_mul, mul_comm, pow_mul, h, sub_pow_char, ← pow_mul, ← pow_mul, mul_comm]

/-- **Frobenius conjugates `[c]` to `[c^p]`**: `Frob ∘ [c] = [c^p] ∘ Frob`. So Frobenius sends the
graph of `[c]` to the graph of `[c^p]`. -/
theorem frobMap_cmMap (c : F) (P : F × F) : frobMap p (cmMap c P) = cmMap (c ^ p) (frobMap p P) := by
  simp only [frobMap, cmMap, mul_pow]
  congr 1
  rw [← frobenius_def, map_neg, frobenius_def]

omit [Fact p.Prime] [CharP F p] in
/-- **`c^p = χ₋₄(p)·c`** for `c² = −1` and `p` odd: `[i]` is fixed when `p ≡ 1 (mod 4)` and sent to
`[−i] = [i]⁻¹` when `p ≡ 3 (mod 4)`. -/
theorem pow_eq_chi_mul {c : F} (hc : c ^ 2 = -1) (hp : Odd p) :
    c ^ p = (ZMod.χ₄ (p : ZMod 4) : F) * c := by
  have h4 : c ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hc]; norm_num
  have hp' : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
  obtain ⟨m, rfl⟩ := hp
  have : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
  rcases this with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, hp', pow_add, pow_mul, h4, h]; simp
  · rw [ZMod.χ₄_nat_three_mod_four h, hp', pow_add, pow_mul, h4, h,
      show 3 = 2 + 1 from rfl, pow_succ, hc]; simp

end Curve

/-! ### Frobenius on `NS(E_i × E_i)` -/

/-- `NS(E_i × E_i)`, the Hodge classes of type `(1, 1)` at `Z = i·1₂` (S42, S43). -/
noncomputable abbrev NS : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) := hodgeClasses hodgeI 1

/-- **Frobenius at `p` on classes**: S51's conjugation `conjClass` when `p` is inert in `ℚ(i)`
(`χ₋₄(p) = −1`), the identity otherwise. -/
def frobClass (p : ℕ) : StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  if ZMod.χ₄ (p : ZMod 4) = -1 then conjClass else LinearMap.id

theorem chi4_odd {p : ℕ} (hp : Odd p) :
    ZMod.χ₄ (p : ZMod 4) = 1 ∨ ZMod.χ₄ (p : ZMod 4) = -1 := by
  obtain ⟨m, rfl⟩ := hp
  have : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
  rcases this with h | h
  · exact Or.inl (ZMod.χ₄_nat_one_mod_four h)
  · exact Or.inr (ZMod.χ₄_nat_three_mod_four h)

/-- In coordinates Frobenius multiplies `x₁₂` and `x₃₄` by `χ₋₄(p)`. -/
theorem frobClass_apply {p : ℕ} (hp : Odd p) (x : StandardWeightOne.Lattice (Fin 3)) :
    frobClass p x = Sum.elim ![ZMod.χ₄ (p : ZMod 4) * x (inl 0), x (inl 1), x (inl 2)]
      ![ZMod.χ₄ (p : ZMod 4) * x (inr 0), x (inr 1), x (inr 2)] := by
  rcases chi4_odd hp with h | h
  · rw [frobClass, ite_eq_right (by rw [h]; decide), h]
    funext i; rcases i with j | j <;> fin_cases j <;> simp
  · rw [frobClass, ite_eq_left h, h, conjClass_apply]
    funext i; rcases i with j | j <;> fin_cases j <;> simp

theorem frobClass_mem (p : ℕ) {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NS) :
    frobClass p x ∈ NS := by
  unfold frobClass
  split_ifs
  · rw [mem_hodgeClasses_omegaI] at hx ⊢
    simp [conjClass_apply, hx.1, hx.2]
  · exact hx

/-- On the four curves: `E × 0`, `0 × E`, `Δ` are fixed, and `Γ_i` goes to `Γ_{i^p}`. -/
theorem frobClass_graphClass {p : ℕ} (v : Fin 4 → ℤ) :
    frobClass p (graphClass v) =
      graphClass (if ZMod.χ₄ (p : ZMod 4) = -1 then conjHom v else v) := by
  unfold frobClass
  split_ifs
  · exact conjClass_graphClass v
  · rfl

/-- Frobenius at `p` as an endomorphism of `NS`. -/
noncomputable def frobNS (p : ℕ) : NS →ₗ[ℤ] NS := (frobClass p).restrict fun _ hx ↦ frobClass_mem p hx

instance : Module.Free ℤ NS := Module.Free.of_equiv hodgeClassesEquiv.symm
instance : Module.Finite ℤ NS := Module.Finite.equiv hodgeClassesEquiv.symm

/-- The basis of `NS` given by the coordinates `(x₁₂, x₁₃, x₂₄, x₁₄)`. -/
noncomputable def nsBasis : Module.Basis (Fin 4) ℤ NS :=
  (Pi.basisFun ℤ (Fin 4)).map hodgeClassesEquiv.symm

theorem finrank_NS : Module.finrank ℤ NS = 4 := by
  rw [hodgeClassesEquiv.finrank_eq, Module.finrank_fin_fun]

/-- **The matrix of Frobenius on `NS` is `diag(χ₋₄(p), 1, 1, 1)`** for odd `p`. -/
theorem toMatrix_frobNS {p : ℕ} (hp : Odd p) :
    LinearMap.toMatrix nsBasis nsBasis (frobNS p) =
      Matrix.diagonal ![ZMod.χ₄ (p : ZMod 4), 1, 1, 1] := by
  ext i j
  rw [LinearMap.toMatrix_apply, nsBasis, Module.Basis.map_apply, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_apply, Pi.basisFun_repr]
  fin_cases i <;> fin_cases j <;>
    simp [frobNS, LinearMap.restrict_apply, frobClass_apply hp, hodgeClassesEquiv, Matrix.diagonal]

/-- **The characteristic polynomial of Frobenius on `NS`**: `(X − χ₋₄(p))(X − 1)³`. -/
theorem charpoly_frobNS {p : ℕ} (hp : Odd p) :
    (frobNS p).charpoly = (X - C (ZMod.χ₄ (p : ZMod 4) : ℤ)) * (X - 1) ^ 3 := by
  rw [← LinearMap.charpoly_toMatrix (frobNS p) nsBasis, toMatrix_frobNS hp, Matrix.charpoly_diagonal,
    Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, map_one]
  ring

theorem charpolyRev_diagonal {n : ℕ} (d : Fin n → ℤ) :
    (Matrix.diagonal d).charpolyRev = ∏ i, (1 - C (d i) * X) := by
  rw [Matrix.charpolyRev, Matrix.diagonal_map (map_zero _), Matrix.smul_eq_diagonal_mul,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]
  simp [mul_comm]

/-- **The algebraic factor of the Euler factor is `det(1 − pX·Frob_p | NS)`.** At every odd prime
`det(1 − X·Frob_p | H²) = det(1 − pX·Frob_p | NS) · (1 − c_p X + χ₋₄(p)p²X²)`: the Tate twist of
the Galois action on `NS` gives `(1 − pX)³(1 − χ₋₄(p)pX)`, and the rest is `η(4z)⁶`. -/
theorem h2CharPoly_curve32_galois (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    h2CharPoly ((curve32 (ZMod p)).frobeniusTrace) (p : ℤ) =
      ((p : ℤ) • LinearMap.toMatrix nsBasis nsBasis (frobNS p)).charpolyRev *
        (1 - C (PowerSeries.coeff p eta16Series) * X +
          C (ZMod.χ₄ (p : ZMod 4) * (p : ℤ) ^ 2) * X ^ 2) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rw [h2CharPoly_curve32 p hp2, toMatrix_frobNS hodd, ← Matrix.diagonal_smul, charpolyRev_diagonal,
    Fin.prod_univ_four]
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_one]
  ring_nf

/-! ### The Galois invariants -/

/-- The classes in `NS` fixed by Frobenius at every prime of `S`. -/
noncomputable def galoisInv (S : Set ℕ) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NS ⊓ ⨅ p ∈ S, LinearMap.ker (frobClass p - LinearMap.id)

theorem mem_galoisInv (S : Set ℕ) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ galoisInv S ↔ x ∈ NS ∧ ∀ p ∈ S, frobClass p x = x := by
  simp [galoisInv, Submodule.mem_iInf, sub_eq_zero]

/-- The odd primes. -/
def oddPrimes : Set ℕ := {p | p.Prime ∧ p ≠ 2}

/-- The primes that split in `ℚ(i)`. -/
def splitPrimes : Set ℕ := {p | p.Prime ∧ p % 4 = 1}

/-- **Over `ℚ` the Galois-invariant classes are S51's real classes**, spanned by `E × 0`, `0 × E`,
`Δ`. Frobenius at the inert prime `3` is conjugation; at every odd prime it is conjugation or the
identity. -/
theorem galoisInv_oddPrimes : galoisInv oddPrimes = fixedHodge := by
  ext x
  rw [mem_galoisInv, fixedHodge, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have h3 := h 3 ⟨Nat.prime_three, by norm_num⟩
    rwa [frobClass, ite_eq_left (by decide)] at h3
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun p _ ↦ ?_⟩
    unfold frobClass
    split_ifs
    · exact h
    · rfl

/-- **Over `ℚ(i)` every class is invariant**: at the split primes Frobenius is the identity on `NS`. -/
theorem galoisInv_splitPrimes : galoisInv splitPrimes = NS := by
  ext x
  rw [mem_galoisInv]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun p hp ↦ ?_⟩⟩
  rw [frobClass, ite_eq_right (by rw [ZMod.χ₄_nat_one_mod_four hp.2]; decide)]
  rfl

theorem finrank_galoisInv_oddPrimes : Module.finrank ℤ (galoisInv oddPrimes) = 3 := by
  rw [galoisInv_oddPrimes, finrank_fixedHodge]

theorem finrank_galoisInv_splitPrimes : Module.finrank ℤ (galoisInv splitPrimes) = 4 := by
  rw [galoisInv_splitPrimes, finrank_NS]

open TauTrack.TatePoles in
/-- **The shape of Tate's conjecture for `E_i × E_i` over `ℚ`, Galois form (modelled action)**:
the order of the pole of `L(H², s)` at `s = 2` is the rank of the classes in `NS` fixed by
`frobClass p` at every odd prime. `frobClass p` is the modelled Frobenius on classes, defined from
`χ₋₄(p)`; a batch not yet published derives the sign
from a genuine arithmetic Frobenius of `Gal(K/ℚ)`, `K ∋ √−1`. The cycle class map from the curves to
the classes is not formalised. -/
theorem tate_EiEi_rat : HasPoleOfOrder LH2 2 (Module.finrank ℤ (galoisInv oddPrimes)) := by
  rw [finrank_galoisInv_oddPrimes]
  exact hasPoleOfOrder_LH2

/-! ### Base change to `ℚ(i)` -/

section BaseChange

open ArithmeticFunction

/-- `n ↦ χ₋₄(n)`. -/
def chiA : ArithmeticFunction ℤ := ⟨fun n ↦ ZMod.χ₄ (n : ZMod 4), by simp⟩

@[simp] theorem chiA_apply (n : ℕ) : chiA n = ZMod.χ₄ (n : ZMod 4) := rfl

/-- Twisting by the completely multiplicative `χ₋₄` respects Dirichlet convolution. -/
theorem pmul_chiA_mul (f g : ArithmeticFunction ℤ) :
    chiA.pmul (f * g) = chiA.pmul f * chiA.pmul g := by
  ext n
  simp only [pmul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  rw [chiA_apply, chiA_apply, chiA_apply, ← hx.1, Nat.cast_mul, map_mul]
  ring

theorem pmul_chiA_idA : chiA.pmul idA = chiIdA := by
  ext n; simp

/-- `n ↦ χ₋₄(n)²·n`, the coefficients of `L(χ₀, s − 1)` for the trivial character mod `4`. -/
def chi0IdA : ArithmeticFunction ℤ := ⟨fun n ↦ ZMod.χ₄ (n : ZMod 4) ^ 2 * n, by simp⟩

@[simp] theorem chi0IdA_apply (n : ℕ) : chi0IdA n = ZMod.χ₄ (n : ZMod 4) ^ 2 * n := rfl

theorem pmul_chiA_chiIdA : chiA.pmul chiIdA = chi0IdA := by
  ext n; simp; ring

/-- **`η(4z)⁶` is its own twist by `χ₋₄`**: its coefficients live on `n ≡ 1 (mod 4)`. This is the
complex multiplication of the form. -/
theorem pmul_chiA_rungFun_two : chiA.pmul (rungIFun 2) = rungIFun 2 := by
  ext n
  rw [pmul_apply, chiA_apply]
  by_cases h : n % 4 = 1
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul]
  · rw [rungFun_apply, cG_of_mod_four 2 h, Zsqrtd.re_zero, mul_zero]

/-- The coefficients of the twist `L(H² ⊗ χ₋₄, s)`. -/
noncomputable def h2TwFun : ArithmeticFunction ℤ := chiA.pmul h2Fun

theorem h2TwFun_eq : h2TwFun = chiIdA ^ 3 * chi0IdA * rungIFun 2 := by
  rw [h2TwFun, h2Fun, pmul_chiA_mul, pmul_chiA_mul, pow_succ, pow_succ, pow_one, pmul_chiA_mul,
    pmul_chiA_mul, pmul_chiA_idA, pmul_chiA_chiIdA, pmul_chiA_rungFun_two, pow_succ, pow_succ,
    pow_one]

theorem chi4_sq_eq_one_apply (n : ℕ) :
    (((ZMod.χ₄ (n : ZMod 4) ^ 2 : ℤ)) : ℂ) = (1 : DirichletCharacter ℂ 4) n := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  by_cases h2 : n % 2 = 0
  · rw [ite_eq_left h2, MulChar.map_nonunit]
    · simp
    · intro hu
      have hc := ((ZMod.isUnit_iff_coprime n 4).mp hu).coprime_dvd_right (by norm_num : 2 ∣ 4)
      rw [Nat.coprime_two_right] at hc
      exact Nat.not_even_iff_odd.mpr hc (Nat.even_iff.mpr h2)
  · have hc : n.Coprime 4 := by
      rw [show 4 = 2 ^ 2 from rfl]
      exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
    rw [ite_eq_right h2, MulChar.one_apply ((ZMod.isUnit_iff_coprime n 4).mpr hc)]
    split_ifs <;> simp

theorem LSeriesSummable_chi0Id {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n ↦ (n : ℂ) * (1 : DirichletCharacter ℂ 4) n) s := by
  rw [LSeriesSummable_mul_self]
  exact DirichletCharacter.LSeriesSummable_of_one_lt_re _ (by simp; linarith)

theorem LSeries_chi0Id_eq {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (n : ℂ) * (1 : DirichletCharacter ℂ 4) n) s =
      DirichletCharacter.LFunctionTrivChar 4 (s - 1) := by
  rw [LSeries_mul_self]
  exact (DirichletCharacter.LFunction_eq_LSeries _ (by simp; linarith)).symm

/-- **`L(H² ⊗ χ₋₄, s) = L(χ₋₄, s − 1)³ · L(χ₀, s − 1) · L(η(4z)⁶, s)`** on `Re s > 2`. -/
theorem LSeries_h2TwFun {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2TwFun n : ℂ)) s =
      chiFour.LFunction (s - 1) ^ 3 * DirichletCharacter.LFunctionTrivChar 4 (s - 1) *
        LSeries (rungICoeff 2) s := by
  have hs2 : 2 < s.re := hs
  set Ch : ArithmeticFunction ℂ := ↑chiIdA
  set C0 : ArithmeticFunction ℂ := ↑chi0IdA
  set R : ArithmeticFunction ℂ := ↑(rungIFun 2)
  have hcoe : (↑h2TwFun : ArithmeticFunction ℂ) = Ch * Ch * Ch * C0 * R := by
    rw [h2TwFun_eq, intCoe_mul, intCoe_mul, pow_succ, pow_succ, pow_one, intCoe_mul, intCoe_mul]
  have hCh : (fun n ↦ Ch n) = fun n : ℕ ↦ (n : ℂ) * chiFour n := by
    funext n; simp only [Ch, intCoe_apply, chiIdA_apply, chiFour_natCast]; push_cast; ring
  have hC0 : (fun n ↦ C0 n) = fun n : ℕ ↦ (n : ℂ) * (1 : DirichletCharacter ℂ 4) n := by
    funext n; rw [← chi4_sq_eq_one_apply]; simp only [C0, intCoe_apply, chi0IdA_apply]
    push_cast; ring
  have hR : (fun n ↦ R n) = rungICoeff 2 := by
    funext n; simp [R, intCoe_apply, rungICoeff]
  have sCh : LSeriesSummable (fun n ↦ Ch n) s := hCh ▸ LSeriesSummable_chiId hs2
  have sC0 : LSeriesSummable (fun n ↦ C0 n) s := hC0 ▸ LSeriesSummable_chi0Id hs2
  have sR : LSeriesSummable (fun n ↦ R n) s := hR ▸ rungCoeff_two_summable hs2
  have h : (fun n ↦ (h2TwFun n : ℂ)) = fun n ↦ (Ch * Ch * Ch * C0 * R) n := by
    funext n; rw [← hcoe, intCoe_apply]
  have s2 := LSeriesSummable_mul sCh sCh
  have s3 := LSeriesSummable_mul s2 sCh
  have s4 := LSeriesSummable_mul s3 sC0
  rw [h, LSeries_mul' s4 sR, LSeries_mul' s3 sC0, LSeries_mul' s2 sCh, LSeries_mul' sCh sCh, hCh,
    hC0, hR, LSeries_chiId_eq hs2, LSeries_chi0Id_eq hs2]
  ring

/-- The twisted `L`-function, continued: `L(χ₋₄, s − 1)³ · L(χ₀, s − 1) · L(η(4z)⁶, s)`. -/
noncomputable def LH2tw (s : ℂ) : ℂ :=
  chiFour.LFunction (s - 1) ^ 3 * DirichletCharacter.LFunctionTrivChar 4 (s - 1) *
    ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s

theorem LSeries_h2TwFun_eq_LH2tw {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2TwFun n : ℂ)) s = LH2tw s := by
  rw [LSeries_h2TwFun hs, LH2tw, LSeries_rungCoeff_two_eq_L hs]

theorem primeFactors_four : Nat.primeFactors 4 = {2} := by
  rw [show 4 = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]

/-- **Base change to `ℚ(i)`**: `L(H², s) · L(H² ⊗ χ₋₄, s) =
(1 − 2^{1−s}) · (ζ(s − 1) L(χ₋₄, s − 1))⁴ · L(η(4z)⁶, s)²` for `s ≠ 2`. With
`ζ_{ℚ(i)} = ζ · L(χ₋₄)` the right side is `ζ_{ℚ(i)}(s − 1)⁴ L(η(4z)⁶, s)²` up to the factor at the
ramified prime `2`. -/
theorem LH2_mul_LH2tw {s : ℂ} (hs : s ≠ 2) :
    LH2 s * LH2tw s = (1 - (2 : ℂ) ^ (-(s - 1))) *
      ((riemannZeta (s - 1) * chiFour.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s ^ 2) := by
  have hs1 : s - 1 ≠ 1 := fun h ↦ hs (by linear_combination h)
  rw [LH2, LH2tw, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, primeFactors_four,
    Finset.prod_singleton]
  push_cast
  ring

open TauTrack.TatePoles Filter Topology in
/-- **Over `ℚ(i)` the pole has order `4`**, the rank of `NS(E_i × E_i)`, all of which is fixed by
the modelled Frobenius `frobClass p` at the primes that split in `ℚ(i)` (modelled action). -/
theorem tate_EiEi_gauss :
    HasPoleOfOrder (fun s ↦ LH2 s * LH2tw s) 2 (Module.finrank ℤ (galoisInv splitPrimes)) := by
  rw [finrank_galoisInv_splitPrimes]
  obtain ⟨c, hc, ht⟩ := hasPoleOfOrder_h2_algebraic_gauss
  set L := ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form
  have h2 : (1 : ℂ) - (2 : ℂ) ^ (-((2 : ℂ) - 1)) = 1 / 2 := by
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_neg_one]; norm_num
  refine ⟨c * ((1 / 2) * L 2 ^ 2),
    mul_ne_zero hc (mul_ne_zero (by norm_num) (pow_ne_zero _ L_eta16Form_two_ne_zero)), ?_⟩
  have hg : Continuous fun s : ℂ ↦ (1 - (2 : ℂ) ^ (-(s - 1))) * L s ^ 2 :=
    (continuous_const.sub ((continuous_id.sub continuous_const).neg.const_cpow
      (Or.inl two_ne_zero))).mul (TauTrack.LatticeLadder.differentiable_L_rungI_two.continuous.pow 2)
  have hL : Tendsto (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (-(s - 1))) * L s ^ 2) (𝓝[≠] 2)
      (𝓝 ((1 / 2) * L 2 ^ 2)) := by
    rw [← h2]; exact (hg.tendsto 2).mono_left nhdsWithin_le_nhds
  refine (ht.mul hL).congr' (eventually_nhdsWithin_of_forall fun s (hs : s ≠ 2) ↦ ?_)
  simp only
  rw [LH2_mul_LH2tw hs]
  ring

end BaseChange

end TauTrack.GaussianSurface
