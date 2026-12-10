module

public import TauTrack.GaussianSurface.GaloisTate
public import TauTrack.CMCurves.KunnethTrace27Form
public import TauTrack.LatticeLadder.PlanePowers

/-!
# The Galois side for `E_ρ × E_ρ`: the `χ₋₃` row of the table

The `E_i × E_i` package of `GaussianSurface/GaloisTate.lean` again, with `ℚ(√−3)` in place of `ℚ(i)`, for
`E_ρ : y² + y = x³` (27a3), which has complex multiplication by `ℤ[ρ]`, `ρ = e^{2πi/3}`.

## The curve

On `y² + y = x³` the map `[c](x, y) = (cx, y)` preserves the curve for every `c` with `c³ = 1`
(`cmRho_onCurve`), and is the automorphism `ρ` for `c ≠ 1`. Frobenius satisfies `Frob ∘ [c] = [c^p] ∘ Frob` (`frobMap_cmRho`), and
`c^p = c^{p mod 3}` (`pow_eq_pow_mod_three`). So Frobenius fixes the graph of `[ρ]` when
`p ≡ 1 (mod 3)` and sends it to the graph of `[ρ²] = [ρ̄]` when `p ≡ 2 (mod 3)`.

## The classes

* `NSRho`: the Hodge classes of `E_ρ × E_ρ` in S42's coordinates; **`x₃₄ = x₁₂` and
  `x₂₃ = x₁₂ + x₁₄`** (`mem_NSRho`), rank 4 (`finrank_NSRho`).
* `conjRho`: complex conjugation on classes. On `H₁` it fixes `e₃ = 1`, `e₄ = 1` and sends
  `e₁ = −ρ` to `−ρ̄ = 1 + ρ`, that is `e₁ ↦ −e₁ + e₃`; on classes it is minus the induced map on
  `Λ²` (the Tate twist), `conjRho_apply`.
* `conjRho_graphClass`: **`Γ_α ↦ Γ_ᾱ`**, with `ᾱ` written in the basis `1, ρ`
  (`conjHomRho`). The fibres and the diagonal are fixed and
  **`Γ_ρ ↦ 3[E × 0] + 3[0 × E] − Δ − Γ_ρ`** (`conjRho_graphRho`).
* `frobClassRho p`: **modelled** as conjugation when `p ≡ 2 (mod 3)`, the identity otherwise
  (a definition, justified by `frobMap_cmRho` on points; see the last paragraph).
  `charpoly_frobNSRho`: **`(X − χ₋₃(p))(X − 1)³`** for `p ≠ 3`. Over `ℤ` the matrix is triangular,
  not diagonal (`toMatrix_frobNSRho_inert`). Remark (not proved here): the fixed and anti-fixed
  classes span a sublattice of index 2, because `Γ_ρ + Γ_ρ̄ = 3[E × 0] + 3[0 × E] − Δ` has odd
  coefficients.

## The Euler factor and the invariants

* `h2CharPoly_curve27` (`h2CharPoly` is S62's Künneth polynomial, so `H²` enters through the
  Künneth reading): **at every prime `p ≠ 3`,
  `det(1 − X·Frob_p | H²) = (1 − pX)³(1 − χ₋₃(p)pX)(1 − c_pX + χ₋₃(p)p²X²)`**, `c_p` the
  coefficient of `η(3z)²η(9z)²Θ_{A₂}(3z)`; and `h2CharPoly_curve27_galois`: the algebraic factor
  is `det(1 − pX·Frob_p | NS)`.
* `galoisInvRho_primesNotThree`: the classes fixed at every `p ≠ 3` are those with `x₁₂ = 0`,
  spanned by `E × 0`, `0 × E`, `Δ`; rank `3`. `galoisInvRho_splitRho`: at the primes that split in
  `ℚ(√−3)` every class is fixed; rank `4`.

The reading of `frobClassRho p` as Frobenius on cohomology classes is the same reading as in
`GaussianSurface/GaloisTate.lean` (no cycle class map is formalised).

Credits: Deuring (CM reduction); Tate (1965) for the conjecture whose shape this is.
ZETA12 task 1 (an unpublished working note).
-/

@[expose] public section

open Polynomial

namespace TauTrack.Zeta12

open TauTrack.TatePoles TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeLadder TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.HodgeOnPowers TauTrack.GaussianSurface
  TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

/-! ### Frobenius on the curve: `[ρ]` goes to `[ρ^p]` -/

section Curve

variable {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- `[c](x, y) = (cx, y)`: an automorphism of `y² + y = x³` for every `c` with `c³ = 1`
(`cmRho_onCurve`); it is `ρ` when moreover `c ≠ 1`, i.e. `c² + c + 1 = 0`. -/
def cmRho (c : F) (P : F × F) : F × F := (c * P.1, P.2)

theorem cmRho_onCurve {c : F} (hc : c ^ 3 = 1) {P : F × F} (h : P.2 ^ 2 + P.2 = P.1 ^ 3) :
    (cmRho c P).2 ^ 2 + (cmRho c P).2 = (cmRho c P).1 ^ 3 := by
  simp only [cmRho, mul_pow, hc, one_mul]
  exact h

theorem frobMap_onCurve27 {P : F × F} (h : P.2 ^ 2 + P.2 = P.1 ^ 3) :
    (frobMap p P).2 ^ 2 + (frobMap p P).2 = (frobMap p P).1 ^ 3 := by
  simp only [frobMap]
  rw [← pow_mul, mul_comm p 2, pow_mul, ← add_pow_char, h, ← pow_mul, ← pow_mul, mul_comm]

omit [Fact p.Prime] [CharP F p] in
/-- **Frobenius conjugates `[c]` to `[c^p]`**: `Frob ∘ [c] = [c^p] ∘ Frob`. -/
theorem frobMap_cmRho (c : F) (P : F × F) : frobMap p (cmRho c P) = cmRho (c ^ p) (frobMap p P) := by
  simp [frobMap, cmRho, mul_pow]

/-- `c^n = c^{n mod 3}` when `c³ = 1`: so `c^p = c` for `p ≡ 1` and `c^p = c²` for `p ≡ 2 (mod 3)`. -/
theorem pow_eq_pow_mod_three {c : F} (hc : c ^ 3 = 1) (n : ℕ) : c ^ n = c ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hc, one_pow, one_mul]

end Curve

/-! ### `ρ` and the Hodge classes of `E_ρ × E_ρ` -/

/-- `ρ = e^{2πi/3} = −½ + (√3/2) i`. -/
noncomputable def rho : ℂ := -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I

theorem rho_im : rho.im = Real.sqrt 3 / 2 := by simp [rho]

theorem rho_im_ne_zero : rho.im ≠ 0 := by
  rw [rho_im]; positivity

theorem rho_sq : rho ^ 2 = -1 - rho := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [rho, ofReal_div, ofReal_ofNat]
  linear_combination (1 / 4 : ℂ) * I ^ 2 * h3 + (3 / 4 : ℂ) * I_sq

/-- `u + vρ = 0` with `u, v ∈ ℤ` forces `u = v = 0`. -/
theorem int_add_mul_rho_eq_zero {u v : ℤ} (h : (u : ℂ) + v * rho = 0) : u = 0 ∧ v = 0 := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  simp [rho] at him hre
  have hv' : v = 0 := by exact_mod_cast him
  subst hv'
  simp at hre
  exact ⟨by exact_mod_cast hre, rfl⟩

/-- `NS(E_ρ × E_ρ)`: the Hodge classes of `E_ρ × E_ρ`. -/
noncomputable abbrev NSRho : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  hodgeClasses (hodgeProd rho rho rho_im_ne_zero rho_im_ne_zero) 1

/-- **`x ∈ NS(E_ρ × E_ρ)` iff `x₃₄ = x₁₂` and `x₂₃ = x₁₂ + x₁₄`.** -/
theorem mem_NSRho (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ NSRho ↔ x (inr 0) = x (inl 0) ∧ x (inr 2) = x (inl 0) + x (inl 2) := by
  rw [mem_hodgeClasses_prod]
  have key : rho * rho * (x (inl 0) : ℂ) - rho * x (inl 2) + rho * x (inr 2) + x (inr 0) =
      ((x (inr 0) - x (inl 0) : ℤ) : ℂ) + ((x (inr 2) - x (inl 0) - x (inl 2) : ℤ) : ℂ) * rho := by
    push_cast
    linear_combination (x (inl 0) : ℂ) * rho_sq
  rw [key]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := int_add_mul_rho_eq_zero h
    omega
  · rintro ⟨h1, h2⟩
    rw [show x (inr 0) - x (inl 0) = 0 by omega, show x (inr 2) - x (inl 0) - x (inl 2) = 0 by omega]
    simp

/-- The coordinates `(x₁₂, x₁₃, x₁₄, x₂₄)` of `NS(E_ρ × E_ρ)`. -/
noncomputable def nsRhoEquiv : NSRho ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun x := ![x.1 (inl 0), x.1 (inl 1), x.1 (inl 2), x.1 (inr 1)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun w := ⟨Sum.elim ![w 0, w 1, w 2] ![w 0, w 3, w 0 + w 2], (mem_NSRho _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := (mem_NSRho x.1).mp x.2
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [h1, h2]
  right_inv w := by ext i; fin_cases i <;> rfl

instance : Module.Free ℤ NSRho := Module.Free.of_equiv nsRhoEquiv.symm
instance : Module.Finite ℤ NSRho := Module.Finite.equiv nsRhoEquiv.symm

/-- The basis of `NS(E_ρ × E_ρ)` given by `(x₁₂, x₁₃, x₁₄, x₂₄)`. -/
noncomputable def nsRhoBasis : Module.Basis (Fin 4) ℤ NSRho :=
  (Pi.basisFun ℤ (Fin 4)).map nsRhoEquiv.symm

theorem finrank_NSRho : Module.finrank ℤ NSRho = 4 := by
  rw [nsRhoEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ### Complex conjugation -/

/-- **Complex conjugation on classes of `E_ρ × E_ρ`**: minus the map induced on `Λ²` by
`e₁ ↦ −e₁ + e₃`, `e₂ ↦ −e₂ + e₄`. In the order `(e₁₂, e₁₃, e₁₄ | e₃₄, e₂₄, e₂₃)`. -/
def conjRho : StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) where
  toFun x := Sum.elim ![-x (inl 0), x (inl 1), x (inl 0) + x (inl 2)]
    ![-x (inl 0) - x (inl 2) - x (inr 0) + x (inr 2), x (inr 1), x (inr 2) - x (inl 0)]
  map_add' x y := by
    funext i
    rcases i with j | j <;> fin_cases j
    all_goals simp
    all_goals ring
  map_smul' c x := by
    funext i
    rcases i with j | j <;> fin_cases j
    all_goals simp
    all_goals ring

theorem conjRho_apply (x : StandardWeightOne.Lattice (Fin 3)) :
    conjRho x = Sum.elim ![-x (inl 0), x (inl 1), x (inl 0) + x (inl 2)]
      ![-x (inl 0) - x (inl 2) - x (inr 0) + x (inr 2), x (inr 1), x (inr 2) - x (inl 0)] := rfl

theorem conjRho_conjRho (x : StandardWeightOne.Lattice (Fin 3)) : conjRho (conjRho x) = x := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjRho_apply]
  ring

theorem conjRho_mem {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NSRho) : conjRho x ∈ NSRho := by
  rw [mem_NSRho] at hx ⊢
  simp only [conjRho_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  omega

/-- `α ↦ ᾱ` on `End(E_ρ)` in S51's coordinates: `(a, b, c, d) ↦ (a − b, −b, −a + b − c + d, b + d)`,
from `ρ̄ = −1 − ρ`. -/
def conjHomRho (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![v 0 - v 1, -v 1, -v 0 + v 1 - v 2 + v 3, v 1 + v 3]

theorem degree_conjHomRho (v : Fin 4 → ℤ) : TauTrack.HodgeOnPowers.degree (conjHomRho v) = TauTrack.HodgeOnPowers.degree v := by
  simp [TauTrack.HodgeOnPowers.degree, conjHomRho]
  ring

/-- **Conjugation takes the graph of `α` to the graph of `ᾱ`.** -/
theorem conjRho_graphClass (v : Fin 4 → ℤ) : conjRho (graphClass v) = graphClass (conjHomRho v) := by
  rw [graphClass_eq, graphClass_eq, degree_conjHomRho]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjRho_apply, conjHomRho] <;> ring

/-- `ρ` as an endomorphism: `(a, b, c, d) = (0, 1, −1, −1)`, since `ρ·ρ = −1 − ρ`. -/
def rhoHom : Fin 4 → ℤ := ![0, 1, -1, -1]

theorem rhoHom_mem : rhoHom ∈ homLattice rho rho := by
  rw [mem_homLattice]
  simp only [rhoHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  linear_combination rho_sq

/-- `Γ_ρ`, the graph of `ρ`. -/
def classGraphRho : StandardWeightOne.Lattice (Fin 3) := graphClass rhoHom

theorem classGraphRho_mem : classGraphRho ∈ NSRho := by
  rw [mem_NSRho, classGraphRho, graphClass_eq]
  simp [rhoHom]

/-- **`Γ_ρ ↦ 3[E × 0] + 3[0 × E] − Δ − Γ_ρ`**: the graph of `ρ̄ = −1 − ρ`. -/
theorem conjRho_graphRho :
    conjRho classGraphRho = (3 : ℤ) • classEx0 + (3 : ℤ) • class0xE - classDiag - classGraphRho := by
  rw [← graphClass_one, classGraphRho, graphClass_eq, graphClass_eq, classEx0_eq, class0xE_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjRho_apply, rhoHom, TauTrack.HodgeOnPowers.degree]

theorem conjRho_classEx0 : conjRho classEx0 = classEx0 := by
  rw [classEx0_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjRho_apply]

theorem conjRho_class0xE : conjRho class0xE = class0xE := by
  rw [class0xE_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjRho_apply]

theorem conjRho_classDiag : conjRho classDiag = classDiag := by
  rw [← graphClass_one, graphClass_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjRho_apply, TauTrack.HodgeOnPowers.degree]

/-! ### Frobenius on `NS(E_ρ × E_ρ)` -/

/-- **Frobenius at `p` on classes, modelled**: conjugation when `p ≡ 2 (mod 3)` (inert in
`ℚ(√−3)`), the identity otherwise. A definition; the identification with Frobenius on cohomology
is the reading of the module docstring. -/
def frobClassRho (p : ℕ) : StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  if p % 3 = 2 then conjRho else LinearMap.id

theorem frobClassRho_mem (p : ℕ) {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NSRho) :
    frobClassRho p x ∈ NSRho := by
  unfold frobClassRho
  split_ifs
  · exact conjRho_mem hx
  · exact hx

theorem frobClassRho_graphClass (p : ℕ) (v : Fin 4 → ℤ) :
    frobClassRho p (graphClass v) = graphClass (if p % 3 = 2 then conjHomRho v else v) := by
  unfold frobClassRho
  split_ifs
  · exact conjRho_graphClass v
  · rfl

/-- Frobenius at `p` as an endomorphism of `NS(E_ρ × E_ρ)`. -/
noncomputable def frobNSRho (p : ℕ) : NSRho →ₗ[ℤ] NSRho :=
  (frobClassRho p).restrict fun _ hx ↦ frobClassRho_mem p hx

theorem toMatrix_frobNSRho_split {p : ℕ} (hp : p % 3 ≠ 2) :
    LinearMap.toMatrix nsRhoBasis nsRhoBasis (frobNSRho p) = 1 := by
  have h : frobNSRho p = LinearMap.id := by
    ext x : 2
    simp [frobNSRho, frobClassRho, hp]
  rw [h, LinearMap.toMatrix_id]

/-- **At an inert prime the matrix is triangular**: `x₁₂ ↦ −x₁₂`, `x₁₄ ↦ x₁₄ + x₁₂`. -/
theorem toMatrix_frobNSRho_inert {p : ℕ} (hp : p % 3 = 2) :
    LinearMap.toMatrix nsRhoBasis nsRhoBasis (frobNSRho p) =
      !![-1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  rw [LinearMap.toMatrix_apply, nsRhoBasis, Module.Basis.map_apply, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_apply, Pi.basisFun_repr]
  fin_cases i <;> fin_cases j <;>
    simp [frobNSRho, LinearMap.restrict_apply, frobClassRho, hp, conjRho_apply, nsRhoEquiv]

/-- `χ₋₃(p) = (p/3)`, as in `kunnethTrace_curve27`. -/
theorem legendreSym_three_of_mod {p : ℕ} (h : p % 3 = 1 ∨ p % 3 = 2) :
    legendreSym 3 p = if p % 3 = 2 then -1 else 1 := by
  have hmod : legendreSym 3 (p : ℤ) = legendreSym 3 ((p : ℤ) % (3 : ℕ)) := legendreSym.mod 3 _
  rcases h with h | h
  · rw [ite_eq_right (by omega), hmod, show (p : ℤ) % (3 : ℕ) = 1 by push_cast; omega]
    exact legendreSym.at_one 3
  · rw [ite_eq_left h, hmod, show (p : ℤ) % (3 : ℕ) = 2 by push_cast; omega]
    decide

/-- The matrix of conjugation in the basis `(x₁₂, x₁₃, x₁₄, x₂₄)`. -/
def conjRhoMatrix : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1]

theorem charpoly_conjRhoMatrix : conjRhoMatrix.charpoly = (X - C (-1)) * (X - 1) ^ 3 := by
  rw [conjRhoMatrix, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.det_fin_zero, Matrix.charmatrix_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.empty_val', Matrix.cons_val_fin_one, Fin.succ_succAbove_zero, Fin.zero_succAbove,
    Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.diagonal_apply]
  norm_num
  left
  ring

theorem charpolyRev_smul_conjRhoMatrix (p : ℤ) :
    (p • conjRhoMatrix).charpolyRev = (1 + C p * X) * (1 - C p * X) ^ 3 := by
  rw [conjRhoMatrix, Matrix.charpolyRev, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Matrix.one_apply,
    Fin.succAbove_ne_zero_zero]
  ring

/-- **The characteristic polynomial of Frobenius on `NS(E_ρ × E_ρ)`**: `(X − χ₋₃(p))(X − 1)³`. -/
theorem charpoly_frobNSRho {p : ℕ} (hp : p % 3 = 1 ∨ p % 3 = 2) :
    (frobNSRho p).charpoly = (X - C (legendreSym 3 p)) * (X - 1) ^ 3 := by
  rw [← LinearMap.charpoly_toMatrix (frobNSRho p) nsRhoBasis, legendreSym_three_of_mod hp]
  by_cases h2 : p % 3 = 2
  · rw [toMatrix_frobNSRho_inert h2, ite_eq_left h2, ← conjRhoMatrix, charpoly_conjRhoMatrix]
  · rw [toMatrix_frobNSRho_split h2, ite_eq_right h2, Matrix.charpoly_one, map_one, Fintype.card_fin]
    ring

/-! ### The Euler factor of `H²(E_ρ × E_ρ)` -/

/-- **The local zeta of `H²(E_ρ × E_ρ)` at every prime `p ≠ 3`**, through the Künneth polynomial
`h2CharPoly` of the Frobenius trace on `H¹`:
`det(1 − X·Frob_p | H²) = (1 − pX)³ (1 − χ₋₃(p)pX) (1 − c_pX + χ₋₃(p)p²X²)`, `c_p` the coefficient of
`η(3z)²η(9z)²Θ_{A₂}(3z)`. -/
theorem h2CharPoly_curve27 (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) :
    h2CharPoly ((curve27 (ZMod p)).frobeniusTrace) (p : ℤ) =
      (1 - C (p : ℤ) * X) ^ 3 * (1 - C (legendreSym 3 p * p) * X) *
        (1 - C (PowerSeries.coeff p eta27HexSeries) * X + C (legendreSym 3 p * (p : ℤ) ^ 2) * X ^ 2) := by
  have h := kunnethTrace_curve27 p hp3
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := fun h0 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  have hl := legendreSym_three_of_mod h3
  rcases h3 with h3 | h3
  · rw [ite_eq_right (by omega)] at hl
    rw [hl] at h ⊢
    have hc : PowerSeries.coeff p eta27HexSeries =
        (curve27 (ZMod p)).frobeniusTrace ^ 2 - 2 * p := by linarith
    rw [hc, h2CharPoly, tensorCharPoly]
    simp only [map_sub, map_mul, map_pow, map_ofNat, one_mul]
    ring
  · rw [ite_eq_left h3] at hl
    have ha := frobeniusTrace_curve27_inert p (by omega)
    rw [hl] at h ⊢
    rw [ha] at h
    have hc : PowerSeries.coeff p eta27HexSeries = 0 := by linarith
    rw [hc, ha, h2CharPoly, tensorCharPoly]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_zero, map_natCast]
    ring

/-- **The algebraic factor is `det(1 − pX·Frob_p | NS)`**, at every prime `p ≠ 3`. -/
theorem h2CharPoly_curve27_galois (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) :
    h2CharPoly ((curve27 (ZMod p)).frobeniusTrace) (p : ℤ) =
      ((p : ℤ) • LinearMap.toMatrix nsRhoBasis nsRhoBasis (frobNSRho p)).charpolyRev *
        (1 - C (PowerSeries.coeff p eta27HexSeries) * X +
          C (legendreSym 3 p * (p : ℤ) ^ 2) * X ^ 2) := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := fun h0 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  rw [h2CharPoly_curve27 p hp3, legendreSym_three_of_mod h3]
  by_cases h2 : p % 3 = 2
  · rw [toMatrix_frobNSRho_inert h2, ite_eq_left h2, ← conjRhoMatrix, charpolyRev_smul_conjRhoMatrix]
    simp only [one_mul, map_neg, map_natCast, neg_mul, sub_neg_eq_add]
    ring
  · rw [toMatrix_frobNSRho_split h2, ite_eq_right h2, Matrix.smul_one_eq_diagonal, charpolyRev_diagonal,
      Fin.prod_univ_four]
    simp only [one_mul, map_natCast]
    ring

/-! ### The Galois invariants -/

/-- The classes in `NS(E_ρ × E_ρ)` fixed by Frobenius at every prime of `S`. -/
noncomputable def galoisInvRho (S : Set ℕ) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NSRho ⊓ ⨅ p ∈ S, LinearMap.ker (frobClassRho p - LinearMap.id)

theorem mem_galoisInvRho (S : Set ℕ) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ galoisInvRho S ↔ x ∈ NSRho ∧ ∀ p ∈ S, frobClassRho p x = x := by
  simp [galoisInvRho, Submodule.mem_iInf, sub_eq_zero]

/-- The primes other than `3`. -/
def primesNotThree : Set ℕ := {p | p.Prime ∧ p ≠ 3}

/-- The primes that split in `ℚ(√−3)`. -/
def splitRho : Set ℕ := {p | p.Prime ∧ p % 3 = 1}

/-- The real classes of `E_ρ × E_ρ`: `x₁₂ = 0`. -/
noncomputable def fixedRho : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NSRho ⊓ LinearMap.ker (conjRho - LinearMap.id)

theorem mem_fixedRho (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ fixedRho ↔ x ∈ NSRho ∧ x (inl 0) = 0 := by
  rw [fixedRho, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have h0 := congrFun h (inl 0)
    simp [conjRho_apply] at h0
    omega
  · rintro ⟨hx, h0⟩
    refine ⟨hx, ?_⟩
    obtain ⟨h1, h2⟩ := (mem_NSRho x).mp hx
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [conjRho_apply, h0, h1, h2]

/-- **Over `ℚ` the invariant classes are the real ones**: at `p = 2` Frobenius is conjugation. -/
theorem galoisInvRho_primesNotThree : galoisInvRho primesNotThree = fixedRho := by
  ext x
  rw [mem_galoisInvRho, fixedRho, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have h2 := h 2 ⟨Nat.prime_two, by norm_num⟩
    rwa [frobClassRho, ite_eq_left (by norm_num)] at h2
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun p _ ↦ ?_⟩
    unfold frobClassRho
    split_ifs
    · exact h
    · rfl

/-- **Over `ℚ(√−3)` every class is invariant.** -/
theorem galoisInvRho_splitRho : galoisInvRho splitRho = NSRho := by
  ext x
  rw [mem_galoisInvRho]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun p hp ↦ ?_⟩⟩
  rw [frobClassRho, ite_eq_right (by rw [hp.2]; decide)]
  rfl

/-- The real classes as `ℤ³`: `(x₁₃, x₁₄, x₂₄)`. -/
noncomputable def fixedRhoEquiv : fixedRho ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x.1 (inl 1), x.1 (inl 2), x.1 (inr 1)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun w := ⟨Sum.elim ![0, w 0, w 1] ![0, w 2, w 1],
    (mem_fixedRho _).mpr ⟨(mem_NSRho _).mpr ⟨rfl, by simp⟩, rfl⟩⟩
  left_inv x := by
    obtain ⟨hx, h0⟩ := (mem_fixedRho x.1).mp x.2
    obtain ⟨h1, h2⟩ := (mem_NSRho x.1).mp hx
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [h0, h1, h2]
  right_inv w := by ext i; fin_cases i <;> rfl

theorem finrank_galoisInvRho_primesNotThree :
    Module.finrank ℤ (galoisInvRho primesNotThree) = 3 := by
  rw [galoisInvRho_primesNotThree, fixedRhoEquiv.finrank_eq, Module.finrank_fin_fun]

theorem finrank_galoisInvRho_splitRho : Module.finrank ℤ (galoisInvRho splitRho) = 4 := by
  rw [galoisInvRho_splitRho, finrank_NSRho]

/-- The three real curves `E × 0`, `0 × E`, `Δ` are invariant over `ℚ`. -/
theorem classes_mem_galoisInvRho :
    classEx0 ∈ galoisInvRho primesNotThree ∧ class0xE ∈ galoisInvRho primesNotThree ∧
      classDiag ∈ galoisInvRho primesNotThree := by
  rw [galoisInvRho_primesNotThree]
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_fixedRho, mem_NSRho]
  · rw [classEx0_eq]; simp
  · rw [class0xE_eq]; simp
  · rw [← graphClass_one, graphClass_eq]; simp [TauTrack.HodgeOnPowers.degree]

end TauTrack.Zeta12
