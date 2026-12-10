module

public import TauTrack.HodgeStructures.SymplecticOrthogonal
public import TauTrack.Siegel.ThetaOneDerivative

/-!
# The parity in genus two: a reflection, its mirror, the characteristics, and the ladder

`ι = diag(1, −1, 1, −1) ∈ Sp(4)` is the partial parity `(+1, −1)` on `H¹(E) ⊕ H¹(E′)`; on the Siegel
upper half-space it is `z ↦ −z`. This file reads it in three places.

**On `Λ²` (S41's model).** With `ω = −e₁∧e₃ − e₂∧e₄` and `v = ω₁ − ω₂` (`parityVec`: `ω₁ = −e₁∧e₃`,
`ω₂ = −e₂∧e₄`), `v ∈ ω^⊥` and `Pf(v) = 1`, so `v` has norm `−2` for the intersection form `−pfPair`.
* `act_iota_eq_neg_reflect`: on `ω^⊥`, **`ι` acts as `−s_v`**, minus the reflection in `v`.
* `act_iota_parityVec`, `act_iota_of_cross`: `ι v = v`, and `ι = −1` on the cross term
  `H¹(E) ⊗ H¹(E′) = {a₁₃ = a₂₄ = 0}`; `eq_smul_parityVec_add_cross`: `ω^⊥ = ℤv ⊕ cross`, and
  `crossBasis` shows `−Pf` has signature `(2, 2)` on the cross term (`5 = 1 ⊕ 4`).
* `pfPair_plucker_parityVec`: for `Z ∈ ℍ₂` the Plücker vector of `Z` pairs with `v` to
  `z₁₂ + z₂₁`. So, for symmetric `Z`, **the 2-plane of `Z` is orthogonal to `v` exactly when `Z` is
  block-diagonal** (`plucker_perp_parityVec_iff`): the product locus `H₁` is the mirror of `v`.
* `act_iota_plucker`: `ι` moves the Plücker vector of `Z` to minus that of `ιZ = (τ, −z; −z, τ′)`.

**On the characteristics.** A theta characteristic of genus two is `m = (m′, m″) ∈ (𝔽₂²)²`, of parity
`e(m) = m′·m″`. `card_even_chars`, `card_odd_chars`: **10 even and 6 odd**. `charForm m` is the
quadratic refinement `x′·x″ + m″·x′ + m′·x″` of the symplectic form mod 2 (`charForm_polar`), and
`card_charForm_zero`: it vanishes at 10 points if `m` is even and at 6 if `m` is odd, so **the parity of
`m` is the Arf invariant of `charForm m`**. `iota_mod_two`: `ι ≡ 1 (mod 2)`, so `ι` fixes every
characteristic.

**The ladder.** The odd theta function `ϑ` (`thetaOne`) has `ϑ′(τ, 0) = −2πη³`
(`deriv_thetaOne_zero`). The index-½ slice of `χ₅` is `η⁹ϑ` (Gritsenko–Nikulin), and
`deriv_eta_nine_thetaOne_zero`: **`∂_z(η⁹ϑ)(τ, 0) = −2πη(τ)¹²`**; `phiTen_eq_neg_sq`:
`φ_{10,1} = −(η⁹ϑ)²`, whose second derivative is S73's `−8π²Δ` (`deriv_eta_nine_thetaOne_zero_sq`).

Classical: Humbert (1899) for `H₁`; Igusa (1962–64) for `χ₅`, `χ₁₀` and the even characteristics;
Gritsenko–Nikulin (1997) for the lattice `2U ⊕ ⟨−2⟩` and `χ₅` as a reflective form (not in Lean here).
Account: an unpublished working note, STRUCTURES 1.41.
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel.ParityGenusTwo

open TauTrack.HodgeStructures.Wedge

section Wedge

variable {R : Type*} [CommRing R]

/-- **The partial parity** `ι = diag(1, −1, 1, −1)`: `+1` on `H¹(E) = ⟨e₁, e₃⟩`, `−1` on
`H¹(E′) = ⟨e₂, e₄⟩`. -/
def iotaMat : Matrix (Fin 4) (Fin 4) R := diagonal ![1, -1, 1, -1]

theorem isSp_iotaMat : IsSp (iotaMat : Matrix (Fin 4) (Fin 4) R) := by
  unfold IsSp iotaMat J4
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `ι` on Plücker coordinates: the sign `εᵢεⱼ` on `aᵢⱼ`. -/
theorem act_iota (a : Fin 6 → R) :
    TauTrack.HodgeStructures.Wedge.act iotaMat a = ![-a 0, a 1, -a 2, -a 3, a 4, -a 5] := by
  ext k
  fin_cases k <;>
    simp [TauTrack.HodgeStructures.Wedge.act, coords, antisym, iotaMat, Matrix.mul_apply, Matrix.diagonal]

/-- **`v = ω₁ − ω₂`**, with `ω₁ = −e₁∧e₃`, `ω₂ = −e₂∧e₄`. -/
def parityVec : Fin 6 → R := ![0, -1, 0, 0, 1, 0]

theorem pf_parityVec : pf (parityVec : Fin 6 → R) = 1 := by
  simp [pf, parityVec]

theorem pfPair_parityVec_omega : pfPair (parityVec : Fin 6 → R) omega = 0 := by
  rw [pfPair_omega]
  simp [parityVec]

theorem pfPair_parityVec (a : Fin 6 → R) : pfPair a parityVec = a 4 - a 1 := by
  simp [pfPair, parityVec]
  ring

/-- The reflection in `v` (`Pf(v) = 1`, so no division): `s_v(a) = a − pfPair(a, v)·v`. -/
def reflect (a : Fin 6 → R) : Fin 6 → R := a - pfPair a parityVec • parityVec

theorem reflect_parityVec : reflect (parityVec : Fin 6 → R) = -parityVec := by
  ext k
  fin_cases k <;> simp [reflect, pfPair, parityVec]

/-- `s_v` is an isometry of `pfPair`. -/
theorem pfPair_reflect (a b : Fin 6 → R) : pfPair (reflect a) (reflect b) = pfPair a b := by
  simp only [reflect, pfPair, parityVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp
  ring

/-- **On `ω^⊥`, `ι` acts as `−s_v`.** -/
theorem act_iota_eq_neg_reflect {a : Fin 6 → R} (ha : pfPair a omega = 0) :
    TauTrack.HodgeStructures.Wedge.act iotaMat a = -reflect a := by
  rw [pfPair_omega] at ha
  have h4 : a 4 = -a 1 := by linear_combination ha
  rw [act_iota, reflect, pfPair_parityVec]
  ext k
  fin_cases k <;> simp [parityVec, h4, Matrix.vecHead, Matrix.vecTail]

theorem act_iota_parityVec : TauTrack.HodgeStructures.Wedge.act iotaMat (parityVec : Fin 6 → R) = parityVec := by
  rw [act_iota]
  ext k
  fin_cases k <;> simp [parityVec]

/-- The cross term `H¹(E) ⊗ H¹(E′)`: no `e₁∧e₃`, `e₂∧e₄` component. -/
def IsCross (a : Fin 6 → R) : Prop := a 1 = 0 ∧ a 4 = 0

theorem act_iota_of_cross {a : Fin 6 → R} (ha : IsCross a) : TauTrack.HodgeStructures.Wedge.act iotaMat a = -a := by
  rw [act_iota]
  ext k
  fin_cases k <;> simp [ha.1, ha.2]

/-- **`ω^⊥ = ℤv ⊕ cross`**: every `a ∈ ω^⊥` is `a₂₄·v` plus a cross vector. -/
theorem eq_smul_parityVec_add_cross {a : Fin 6 → R} (ha : pfPair a omega = 0) :
    a = a 4 • parityVec + ![a 0, 0, a 2, a 3, 0, a 5] ∧ IsCross ![a 0, 0, a 2, a 3, 0, a 5] := by
  rw [pfPair_omega] at ha
  refine ⟨?_, by simp [IsCross]⟩
  ext k
  fin_cases k <;> simp [parityVec]
  linear_combination ha

theorem pfPair_cross_parityVec {a : Fin 6 → R} (ha : IsCross a) : pfPair a parityVec = 0 := by
  rw [pfPair_parityVec, ha.1, ha.2, sub_zero]

/-- An orthogonal basis of the cross term on which `−Pf` is `1, 1, −1, −1`: signature `(2, 2)`. -/
def crossBasis : Fin 4 → Fin 6 → R :=
  ![![1, 0, 0, 0, 0, -1], ![0, 0, 1, -1, 0, 0], ![1, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 0, 0]]

theorem isCross_crossBasis (i : Fin 4) : IsCross (crossBasis i : Fin 6 → R) := by
  fin_cases i <;> simp [IsCross, crossBasis]

theorem neg_pf_crossBasis : (fun i ↦ -pf (crossBasis i : Fin 6 → R)) = ![1, 1, -1, -1] := by
  ext i
  fin_cases i <;> simp [pf, crossBasis]

theorem pfPair_crossBasis (i j : Fin 4) (hij : i ≠ j) :
    pfPair (crossBasis i : Fin 6 → R) (crossBasis j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [pfPair, crossBasis]

/-- `ι ≡ 1 (mod 2)`. -/
theorem iota_mod_two : (iotaMat : Matrix (Fin 4) (Fin 4) (ZMod 2)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end Wedge

/-! ## The mirror of `v` is the product locus -/

/-- The Plücker vector of `Z` pairs with `v` to `z₁₂ + z₂₁`. -/
theorem pfPair_plucker_parityVec (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    pfPair (plucker Z) parityVec = Z 1 0 + Z 0 1 := by
  rw [pfPair_parityVec]
  simp [plucker]

/-- **For symmetric `Z`, the Plücker vector is orthogonal to `v` iff `Z` is block-diagonal.** -/
theorem plucker_perp_parityVec_iff {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsSymm) :
    pfPair (plucker Z) parityVec = 0 ↔ Z 0 1 = 0 := by
  rw [pfPair_plucker_parityVec, hZ.apply 0 1]
  constructor
  · intro h
    have : (2 : ℂ) * Z 0 1 = 0 := by linear_combination h
    simpa using this
  · intro h
    rw [h, add_zero]

/-- The real and imaginary parts of the Plücker vector, i.e. the positive 2-plane of `Z`, are
orthogonal to `v` exactly on the product locus. -/
theorem plane_perp_parityVec_iff {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsSymm) :
    (pfPair (fun i ↦ (plucker Z i).re) parityVec = 0 ∧
      pfPair (fun i ↦ (plucker Z i).im) parityVec = 0) ↔ Z 0 1 = 0 := by
  rw [← plucker_perp_parityVec_iff hZ, pfPair_parityVec, pfPair_parityVec, pfPair_parityVec]
  constructor
  · rintro ⟨h1, h2⟩
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im] <;> linarith
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at h1 h2
    exact ⟨h1, h2⟩

/-- `ι` moves the Plücker vector of `Z` to minus that of `ιZ = (τ, −z; −z, τ′)`. -/
theorem act_iota_plucker (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    TauTrack.HodgeStructures.Wedge.act iotaMat (plucker Z) = -plucker !![Z 0 0, -Z 0 1; -Z 1 0, Z 1 1] := by
  rw [act_iota]
  ext k
  fin_cases k <;> simp [plucker, Matrix.det_fin_two]

/-! ## The characteristics of genus two -/

/-- A theta characteristic of genus two, `m = (m′, m″) ∈ (𝔽₂²)²`. -/
abbrev Char2 := (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)

/-- The parity `e(m) = m′·m″` (`0` even, `1` odd). -/
def charParity (m : Char2) : ZMod 2 := m.1 ⬝ᵥ m.2

/-- **Ten even characteristics.** -/
theorem card_even_chars :
    (Finset.univ.filter fun m : Char2 ↦ charParity m = 0).card = 10 := by
  decide +kernel

/-- **Six odd characteristics.** -/
theorem card_odd_chars :
    (Finset.univ.filter fun m : Char2 ↦ charParity m = 1).card = 6 := by
  decide +kernel

/-- The quadratic refinement of the symplectic form mod 2 attached to `m`. -/
def charForm (m x : Char2) : ZMod 2 := x.1 ⬝ᵥ x.2 + m.2 ⬝ᵥ x.1 + m.1 ⬝ᵥ x.2

/-- `charForm m` refines the symplectic form `x′·y″ + y′·x″`. -/
theorem charForm_polar (m x y : Char2) :
    charForm m (x + y) - charForm m x - charForm m y = x.1 ⬝ᵥ y.2 + y.1 ⬝ᵥ x.2 := by
  simp only [charForm, Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_comm y.1 x.2]
  ring_nf

/-- **The parity of `m` is the Arf invariant of `charForm m`**: it vanishes at 10 points when `m` is
even and at 6 when `m` is odd. -/
theorem card_charForm_zero (m : Char2) :
    (Finset.univ.filter fun x : Char2 ↦ charForm m x = 0).card =
      if charParity m = 0 then 10 else 6 := by
  revert m
  decide +kernel

/-! ## The ladder -/

open Complex ModularForm
open scoped Real

/-- `φ_{10,1} = −(η⁹ϑ)²`. -/
theorem phiTen_eq_neg_sq (τ z : ℂ) : phiTen τ z = -((η τ ^ 9 * thetaOne τ z) ^ 2) := by
  unfold phiTen
  ring

/-- **`∂_z(η⁹ϑ)(τ, 0) = −2πη(τ)¹²`**: the normal derivative of the index-½ slice of `χ₅` across the
mirror. -/
theorem deriv_eta_nine_thetaOne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ η τ ^ 9 * thetaOne τ z) 0 = -(2 * π * η τ ^ 12) := by
  rw [deriv_const_mul _ ((differentiable_thetaOne hτ) 0), deriv_thetaOne_zero hτ]
  ring

/-- Its square is `4π²Δ`, the genus-one factor of S73's `∂_z²χ₁₀ = −8π²Δ(τ)Δ(τ′)`. -/
theorem deriv_eta_nine_thetaOne_zero_sq {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ η τ ^ 9 * thetaOne τ z) 0 ^ 2 = 4 * π ^ 2 * η τ ^ 24 := by
  rw [deriv_eta_nine_thetaOne_zero hτ]
  ring

end TauTrack.Siegel.ParityGenusTwo
