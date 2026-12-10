module

public import TauTrack.SiegelEisenstein.LagrangianGenusOne


/-!
# The split part of genus two at `diag(z, w)`, and the orbit sum orthogonally

`diag(z, w) ∈ ℍ₂` is the period point of `E_z × E_w`. Among the Lagrangian sublattices of
`ℤ⁴ = ℤ² ⊕ ℤ²` are the split ones `L₁ ⊕ L₂`, with `Lᵢ` a line in the `i`-th plane; they come
from `SL(2, ℤ) × SL(2, ℤ) → Sp(4, ℤ)` (`splitSp`).

* `j_splitSp`, `height_splitSp`: **`det Im(γ · diag(z, w)) = Im(γ₁z) · Im(γ₂w)`**.
* `pl2_splitSp`, `pt5_splitSp`: the Plücker point of `L₁ ⊕ L₂` is the tensor `(c₁, d₁) ⊗ (c₂, d₂)`.
  **Orthogonally, it lies on the hyperplane `x = 0`** of the `(3, 2)` lattice of
  `SiegelEisenstein/LagrangianEpstein.lean`, where `x² + yz + uw` restricts to `yz + uw`, of signature `(2, 2)`: the
  split Lagrangians are the Segre quadric `ℙ¹ × ℙ¹` inside the quadric threefold `LG(2, 4)`, the
  shadow of `SL(2) × SL(2) → SO(2, 2) ⊂ SO(3, 2)`.
* `splitPl_neg`, `splitPl_eq_iff`: the Plücker point determines `(v₁, v₂)` up to a common sign
  (via `eq_or_eq_neg_of_det`: two coprime pairs with `det = 0` agree up to sign); `splitEquiv`:
  **pairs of coprime rows ≃ split points × a sign**.
* `coprimeEisenstein_mul_eq_splitPart`: **`E_1(z, s) E_1(w, s) = 2 · split(s; z, w)`** for `s > 1`,
  and `coprimeEisenstein_mul_le_siegelEpstein`: `E_1(z, s) E_1(w, s) ≤ 2 E₂(diag(z, w), s)` for
  `s > 3`.
* `splitPart_I`: at `E_i × E_i`, `ζ(2s)² · split(s; i, i) = 8 ζ_{ℚ(i)}(s)²`;
  `idealLSeries_absNorm_sq_eq_splitPart`: **the Tate classes of the central object**
  `L(H²/ℚ(i), s) = (Σ_𝔞 N𝔞^{1−s})⁴ L(ψ, s) L(ψ̄, s)` give `(Σ_𝔞 N𝔞^{1−s})² = ζ(2s − 2)²·split(s − 1)/8`:
  their fourth power is the square of the split genus-two orbit sum at the period point of
  `E_i × E_i`.

## The pairing: the Kähler potential orthogonally

* `periodPl Z`: the Plücker vector of the period frame `[Z; 1]`.
* `j_eq_sum_plucker`: **`det(CZ + D) = ⟨p(γ), π(Z)⟩`** in every genus (Cauchy–Binet).
* `height_smul_eq_pairing`: `det Im(γZ) = det Y / |⟨p(γ), π(Z)⟩|²`. So
  `E_m(Z, s) = Σ_p (det Y/|⟨p, π(Z)⟩|²)^s`, and the Kähler potential `−log det Im` of
  `Siegel/Kaehler.lean` moves along the orbit by `log |⟨p, π(Z)⟩|²`. In genus two `π(Z)` is, up to
  reindexing, S41's null vector `plucker Z` (`HodgeStructures/SymplecticOrthogonal.lean`), whose real and imaginary parts span the
  positive 2-plane of `Z` in `(ω^⊥, −Pf)` of signature `(2, 3)`, with `−Pf(Re π) = det Im Z`: this is
  the Eisenstein series of `O(2, 3)` over null vectors, `Σ_ℓ ((π, π̄)/|(ℓ, π)|²)^s`.

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only.
* Not shown: the converse of `pt5_splitSp`, that every Plücker point with `x = p₁₃ = 0` is split.
  It needs "the Plücker point determines the Lagrangian". Moderate.
* Not shown in Lean: `periodPl Z = plucker Z` (`HodgeStructures/SymplecticOrthogonal.lean`) in genus two (different index types,
  `Set.powersetCard (Fin 4) 2` against `Fin 6`) and the `O(2, 3)` form of `E₂` as a theorem.
  Easy to moderate (a reindexing).
* The non-split part of `E₂(diag(z, w))`, the Lagrangians not of the form `L₁ ⊕ L₂`: begun in
  `SiegelEisenstein/LagrangianNonSplit.lean` (each term as a hyperbolic distance to a Hecke correspondence; the
  coupling `τ`). The sum and its spectral side (Garrett–Böcherer pullback, `Σ_f L(Sym² f) f(z) f(w)`)
  are not shown. Hard.
-/

@[expose] public section

open Matrix UpperHalfPlane EisensteinSeries
open scoped MatrixGroups

namespace TauTrack.Siegel

open DegreeOne

/-! ## The split embedding `SL(2, ℤ) × SL(2, ℤ) → Sp(4, ℤ)` and the diagonal point -/

/-- `(γ₁, γ₂) ↦ (diag(a₁, a₂) diag(b₁, b₂); diag(c₁, c₂) diag(d₁, d₂))`. -/
def splitSp (γ₁ γ₂ : SL(2, ℤ)) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks (diagonal ![γ₁ 0 0, γ₂ 0 0]) (diagonal ![γ₁ 0 1, γ₂ 0 1])
      (diagonal ![γ₁ 1 0, γ₂ 1 0]) (diagonal ![γ₁ 1 1, γ₂ 1 1]), by
    have h1 : γ₁ 0 0 * γ₁ 1 1 - γ₁ 1 0 * γ₁ 0 1 = 1 := by
      have := γ₁.det_coe; rw [det_fin_two] at this; linarith
    have h2 : γ₂ 0 0 * γ₂ 1 1 - γ₂ 1 0 * γ₂ 0 1 = 1 := by
      have := γ₂.det_coe; rw [det_fin_two] at this; linarith
    refine SymplecticGroup.fromBlocks_mem_iff.mpr ⟨?_, ?_, ?_⟩
    · simp only [diagonal_transpose, diagonal_mul_diagonal]; congr 1; funext i
      fin_cases i <;> simp [mul_comm]
    · simp only [diagonal_transpose, diagonal_mul_diagonal]; congr 1; funext i
      fin_cases i <;> simp [mul_comm]
    · simp only [diagonal_transpose, diagonal_mul_diagonal, diagonal_sub, ← diagonal_one]
      congr 1; funext i
      fin_cases i <;> simp [h1, h2]⟩

/-- The diagonal point `diag(z, w)` of `ℍ₂`: the period point of `E_z × E_w`. -/
def diagZ (z w : ℍ) : SiegelUpperHalfSpace (Fin 2) :=
  ⟨diagonal ![(z : ℂ), (w : ℂ)], diagonal_transpose _, by
    have : (diagonal ![(z : ℂ), (w : ℂ)]).map Complex.im = diagonal ![z.im, w.im] := by
      ext i j; rcases eq_or_ne i j with rfl | h
      · fin_cases i <;> simp
      · simp [diagonal_apply_ne _ h]
    rw [this, posDef_diagonal_iff]
    intro i; fin_cases i
    · exact z.im_pos
    · exact w.im_pos⟩

theorem height_diagZ (z w : ℍ) : height (diagZ z w) = z.im * w.im := by
  have : (diagZ z w).1.map Complex.im = diagonal ![z.im, w.im] := by
    ext i j; rcases eq_or_ne i j with rfl | h
    · fin_cases i <;> simp [diagZ]
    · simp [diagZ, diagonal_apply_ne _ h]
  rw [height, this, det_diagonal, Fin.prod_univ_two]
  rfl

/-- **`det(CZ + D) = (c₁z + d₁)(c₂w + d₂)`** at `diag(z, w)`. -/
theorem j_splitSp (γ₁ γ₂ : SL(2, ℤ)) (z w : ℍ) :
    j (ofInt (splitSp γ₁ γ₂)).1 (diagZ z w).1 = denom γ₁ z * denom γ₂ w := by
  have hC : (ofInt (splitSp γ₁ γ₂)).1.toBlocks₂₁ = diagonal ![(γ₁ 1 0 : ℝ), (γ₂ 1 0 : ℝ)] := by
    ext i k; rcases eq_or_ne i k with rfl | h
    · fin_cases i <;> simp [ofInt_val, splitSp, toBlocks₂₁]
    · simp [ofInt_val, splitSp, toBlocks₂₁, diagonal_apply_ne _ h]
  have hD : (ofInt (splitSp γ₁ γ₂)).1.toBlocks₂₂ = diagonal ![(γ₁ 1 1 : ℝ), (γ₂ 1 1 : ℝ)] := by
    ext i k; rcases eq_or_ne i k with rfl | h
    · fin_cases i <;> simp [ofInt_val, splitSp, toBlocks₂₂]
    · simp [ofInt_val, splitSp, toBlocks₂₂, diagonal_apply_ne _ h]
  have e : den (ofInt (splitSp γ₁ γ₂)).1 (diagZ z w).1 =
      diagonal ![denom γ₁ z, denom γ₂ w] := by
    rw [den, hC, hD]
    ext i k; rcases eq_or_ne i k with rfl | h
    · fin_cases i <;> simp [cx, diagZ, ModularGroup.denom_apply]
    · simp [cx, diagZ, diagonal_apply_ne _ h]
  rw [j, e, det_diagonal, Fin.prod_univ_two]
  rfl

/-- **The split height**: `det Im(γ · diag(z, w)) = Im(γ₁z) · Im(γ₂w)`. -/
theorem height_splitSp (γ₁ γ₂ : SL(2, ℤ)) (z w : ℍ) :
    height (ofInt (splitSp γ₁ γ₂) • diagZ z w) = (γ₁ • z).im * (γ₂ • w).im := by
  rw [height_smul, height_diagZ, j_splitSp, ModularGroup.im_smul_eq_div_normSq,
    ModularGroup.im_smul_eq_div_normSq, map_mul]
  ring

/-! ## The Plücker point of a split Lagrangian: a Segre point on the hyperplane `x = 0` -/

theorem gMat_splitSp (γ₁ γ₂ : SL(2, ℤ)) (r : Fin 2) (k : Fin 2 ⊕ Fin 2) :
    gMat (splitSp γ₁ γ₂).1 r k =
      Sum.elim (fun k ↦ if r = k then ![γ₁ 1 0, γ₂ 1 0] r else 0)
        (fun k ↦ if r = k then ![γ₁ 1 1, γ₂ 1 1] r else 0) k := by
  rcases k with k | k <;> simp [gMat, splitSp, toBlocks₂₁, toBlocks₂₂, diagonal_apply]

/-- **The Plücker coordinates of `L₁ ⊕ L₂`** are those of `(c₁, d₁) ⊗ (c₂, d₂)`:
`p₁₂ = c₁c₂, p₁₃ = 0, p₁₄ = c₁d₂, p₂₃ = −d₁c₂, p₂₄ = 0, p₃₄ = d₁d₂`. -/
theorem pl2_splitSp (γ₁ γ₂ : SL(2, ℤ)) :
    pl2 (splitSp γ₁ γ₂) 0 1 (by decide) = γ₁ 1 0 * γ₂ 1 0 ∧
    pl2 (splitSp γ₁ γ₂) 0 2 (by decide) = 0 ∧
    pl2 (splitSp γ₁ γ₂) 0 3 (by decide) = γ₁ 1 0 * γ₂ 1 1 ∧
    pl2 (splitSp γ₁ γ₂) 1 2 (by decide) = -(γ₁ 1 1 * γ₂ 1 0) ∧
    pl2 (splitSp γ₁ γ₂) 1 3 (by decide) = 0 ∧
    pl2 (splitSp γ₁ γ₂) 2 3 (by decide) = γ₁ 1 1 * γ₂ 1 1 := by
  have e0 : eSum 2 0 = Sum.inl 0 := rfl
  have e1 : eSum 2 1 = Sum.inl 1 := rfl
  have e2 : eSum 2 2 = Sum.inr 0 := rfl
  have e3 : eSum 2 3 = Sum.inr 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [pl2_eq _ (by decide)]
    simp [pairMinor_eq, e0, e1, e2, e3, gMat_splitSp]

/-- **Orthogonally: the split points lie on the hyperplane `x = 0`** of the `(3, 2)` lattice, where
`Q = x² + yz + uw` restricts to `yz + uw`, of signature `(2, 2)`: the Segre quadric
`ℙ¹ × ℙ¹`, the shadow of `SL(2) × SL(2) → SO(2, 2)`. -/
theorem pt5_splitSp (γ₁ γ₂ : SL(2, ℤ)) :
    pt5 (splitSp γ₁ γ₂) = ![0, γ₁ 1 0 * γ₂ 1 0, γ₁ 1 1 * γ₂ 1 1, γ₁ 1 0 * γ₂ 1 1,
      -(γ₁ 1 1 * γ₂ 1 0)] := by
  obtain ⟨h01, h02, h03, h12, -, h23⟩ := pl2_splitSp γ₁ γ₂
  rw [pt5, h01, h02, h03, h12, h23]

/-! ## Coprime pairs and their split Lagrangians -/

/-- A matrix of `SL(2, ℤ)` with bottom row `v`. -/
noncomputable def mkSL (v : gammaSet 1 1 0) : SL(2, ℤ) := (exists_SL2_row v).choose

theorem mkSL_row (v : gammaSet 1 1 0) (k : Fin 2) : mkSL v 1 k = v.1 k :=
  congrFun (exists_SL2_row v).choose_spec k

/-- `v ↦ −v` on coprime pairs. -/
def negG (v : gammaSet 1 1 0) : gammaSet 1 1 0 :=
  ⟨-v.1, by
    rw [mem_gammaSet_one]
    exact ((mem_gammaSet_one v.1).mp v.2).neg_neg⟩

/-- The Plücker point of the split Lagrangian `L₁ ⊕ L₂` with bottom rows `v₁`, `v₂`. -/
noncomputable def splitPl (v₁ v₂ : gammaSet 1 1 0) : pluckerSet 2 :=
  ⟨plucker (splitSp (mkSL v₁) (mkSL v₂)).1, _, rfl⟩

theorem plucker_neg_gMat {γ γ' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ}
    (h : gMat γ' = -gMat γ) : plucker γ' = plucker γ := by
  funext J
  have : (gMat γ').submatrix id (eSum 2) = (-1 : ℤ) • (gMat γ).submatrix id (eSum 2) := by
    rw [h]; ext; simp
  simp only [plucker, this, compound_smul]
  norm_num

/-- **`L₁ ⊕ L₂` does not see the sign**: `(−v₁, −v₂)` gives the same Plücker point. -/
theorem splitPl_neg (v₁ v₂ : gammaSet 1 1 0) : splitPl (negG v₁) (negG v₂) = splitPl v₁ v₂ := by
  apply Subtype.ext
  apply plucker_neg_gMat
  ext r k
  rw [Matrix.neg_apply, gMat_splitSp, gMat_splitSp]
  rcases k with k | k <;> fin_cases r <;> fin_cases k <;> simp [mkSL_row, negG]

/-- Two coprime pairs with `det = 0` agree up to sign. -/
theorem eq_or_eq_neg_of_det {v v' : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1))
    (hv' : IsCoprime (v' 0) (v' 1)) (h : v 0 * v' 1 = v 1 * v' 0) : v' = v ∨ v' = -v := by
  obtain ⟨a, b, hab⟩ := hv
  set t := a * v' 0 + b * v' 1
  have h0 : v' 0 = t * v 0 := by linear_combination (-(v' 0)) * hab - b * h
  have h1 : v' 1 = t * v 1 := by linear_combination (-(v' 1)) * hab + a * h
  have ht : IsUnit t := by
    obtain ⟨c, d, hcd⟩ := hv'
    exact isUnit_iff_exists_inv.mpr ⟨c * v 0 + d * v 1, by rw [h0, h1] at hcd; linear_combination hcd⟩
  rcases Int.isUnit_iff.mp ht with ht | ht
  · left; funext k; fin_cases k <;> simp [h0, h1, ht]
  · right; funext k; fin_cases k <;> simp [h0, h1, ht]

theorem ne_zero_of_coprime {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
  intro h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [h0, h1] at hv
  exact not_isCoprime_zero_zero hv

/-- **A split Plücker point determines `(v₁, v₂)` up to a common sign.** -/
theorem splitPl_eq_iff {v₁ v₂ v₁' v₂' : gammaSet 1 1 0}
    (h : splitPl v₁ v₂ = splitPl v₁' v₂') :
    (v₁'.1 = v₁.1 ∧ v₂'.1 = v₂.1) ∨ (v₁'.1 = -v₁.1 ∧ v₂'.1 = -v₂.1) := by
  have hp : ∀ (i j : Fin 4) (hij : i ≠ j),
      pl2 (splitSp (mkSL v₁) (mkSL v₂)) i j hij = pl2 (splitSp (mkSL v₁') (mkSL v₂')) i j hij :=
    fun i j hij ↦ congrFun (congrArg Subtype.val h) _
  obtain ⟨a01, -, a03, a12, -, a23⟩ := pl2_splitSp (mkSL v₁) (mkSL v₂)
  obtain ⟨b01, -, b03, b12, -, b23⟩ := pl2_splitSp (mkSL v₁') (mkSL v₂')
  have q01 := hp 0 1 (by decide); have q03 := hp 0 3 (by decide)
  have q12 := hp 1 2 (by decide); have q23 := hp 2 3 (by decide)
  rw [a01, b01] at q01; rw [a03, b03] at q03; rw [a12, b12] at q12; rw [a23, b23] at q23
  simp only [mkSL_row] at q01 q03 q12 q23
  set c₁ := v₁.1 0; set d₁ := v₁.1 1; set c₂ := v₂.1 0; set d₂ := v₂.1 1
  set c₁' := v₁'.1 0; set d₁' := v₁'.1 1; set c₂' := v₂'.1 0; set d₂' := v₂'.1 1
  have hc1 := (mem_gammaSet_one v₁.1).mp v₁.2
  have hc2 := (mem_gammaSet_one v₂.1).mp v₂.2
  have hc1' := (mem_gammaSet_one v₁'.1).mp v₁'.2
  have hc2' := (mem_gammaSet_one v₂'.1).mp v₂'.2
  have n2' := ne_zero_of_coprime hc2'
  have n1 := ne_zero_of_coprime hc1
  have n2 := ne_zero_of_coprime hc2
  have k1 : (c₁ * d₁' - d₁ * c₁') * (c₂' ^ 2 + d₂' ^ 2) = 0 := by
    linear_combination c₂' * (c₁ * q12 + d₁ * q01) + d₂' * (d₁ * q03 - c₁ * q23)
  have r1 : c₁ * d₁' = d₁ * c₁' := by
    have := (mul_eq_zero.mp k1).resolve_right n2'; linarith
  have k2 : (c₂ * d₂' - d₂ * c₂') * (c₁ ^ 2 + d₁ ^ 2) = 0 := by
    linear_combination c₁ * (d₂' * q01 - c₂' * q03) + d₁ * (-(d₂' * q12) - c₂' * q23)
  have r2 : c₂ * d₂' = d₂ * c₂' := by
    have := (mul_eq_zero.mp k2).resolve_right n1; linarith
  have mixed : ∀ ε₁ ε₂ : ℤ, ε₁ * ε₂ = -1 → c₁' = ε₁ * c₁ → d₁' = ε₁ * d₁ → c₂' = ε₂ * c₂ →
      d₂' = ε₂ * d₂ → False := by
    intro ε₁ ε₂ hε f0 f1 g0 g1
    rw [f0, g0] at q01; rw [f0, g1] at q03; rw [f1, g0] at q12; rw [f1, g1] at q23
    have x1 : c₁ * c₂ = 0 := by
      have : 2 * (c₁ * c₂) = 0 := by linear_combination q01 + c₁ * c₂ * hε
      linarith
    have x2 : c₁ * d₂ = 0 := by
      have : 2 * (c₁ * d₂) = 0 := by linear_combination q03 + c₁ * d₂ * hε
      linarith
    have x3 : d₁ * c₂ = 0 := by
      have : 2 * (d₁ * c₂) = 0 := by linear_combination -q12 + d₁ * c₂ * hε
      linarith
    have x4 : d₁ * d₂ = 0 := by
      have : 2 * (d₁ * d₂) = 0 := by linear_combination q23 + d₁ * d₂ * hε
      linarith
    have : (c₁ ^ 2 + d₁ ^ 2) * (c₂ ^ 2 + d₂ ^ 2) = 0 := by
      linear_combination (c₁ * c₂) * x1 + (c₁ * d₂) * x2 + (d₁ * c₂) * x3 + (d₁ * d₂) * x4
    rcases mul_eq_zero.mp this with h | h
    · exact n1 h
    · exact n2 h
  have ev : ∀ {u u' : Fin 2 → ℤ}, u' = u ∨ u' = -u → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      u' 0 = ε * u 0 ∧ u' 1 = ε * u 1 := by
    intro u u' h
    rcases h with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp, by simp⟩
  have e1 := eq_or_eq_neg_of_det hc1 hc1' r1
  have e2 := eq_or_eq_neg_of_det hc2 hc2' r2
  obtain ⟨ε₁, hε₁, f0, f1⟩ := ev e1
  obtain ⟨ε₂, hε₂, g0, g1⟩ := ev e2
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · left; exact ⟨by funext k; fin_cases k <;> simp [f0, f1],
      by funext k; fin_cases k <;> simp [g0, g1]⟩
  · exact (mixed 1 (-1) (by norm_num) f0 f1 g0 g1).elim
  · exact (mixed (-1) 1 (by norm_num) f0 f1 g0 g1).elim
  · right; exact ⟨by funext k; fin_cases k <;> simp [f0, f1],
      by funext k; fin_cases k <;> simp [g0, g1]⟩

/-! ## The split part of `E₂` at `diag(z, w)` -/

/-- A sign for nonzero vectors: `v` is positive if its first nonzero entry is. -/
def posBit (v : Fin 2 → ℤ) : Bool := decide (0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1))

theorem posBit_negG (v : gammaSet 1 1 0) : posBit (negG v).1 = !posBit v.1 := by
  have hv := ne_zero_of_coprime ((mem_gammaSet_one v.1).mp v.2)
  simp only [posBit, negG, Pi.neg_apply]
  by_cases h0 : v.1 0 = 0
  · have h1 : v.1 1 ≠ 0 := fun h1 ↦ hv (by rw [h0, h1]; norm_num)
    rcases h1.lt_or_gt with h | h <;> simp [h0, h, not_lt.mpr h.le]
  · rcases (Ne.lt_or_gt h0) with h | h <;> simp [h0, h, not_lt.mpr h.le]

/-- The Plücker points of the split Lagrangians `L₁ ⊕ L₂`. -/
noncomputable def splitSet : Set (pluckerSet 2) :=
  Set.range fun x : gammaSet 1 1 0 × gammaSet 1 1 0 ↦ splitPl x.1 x.2

/-- Pairs of coprime rows ↔ split points × a sign. -/
noncomputable def splitEquiv :
    gammaSet 1 1 0 × gammaSet 1 1 0 ≃ splitSet × Bool :=
  Equiv.ofBijective (fun x ↦ (⟨splitPl x.1 x.2, x, rfl⟩, posBit x.1.1)) <| by
    constructor
    · rintro ⟨v₁, v₂⟩ ⟨v₁', v₂'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hp, hb⟩ := h
      rcases splitPl_eq_iff (congrArg Subtype.val hp) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext (Subtype.ext e1.symm) (Subtype.ext e2.symm)
      · exfalso
        have : v₁' = negG v₁ := Subtype.ext e1
        rw [this, posBit_negG] at hb
        cases h : posBit v₁.1 <;> simp [h] at hb
    · rintro ⟨⟨p, ⟨v₁, v₂⟩, rfl⟩, b⟩
      by_cases hb : posBit v₁.1 = b
      · exact ⟨(v₁, v₂), by simp [hb]⟩
      · refine ⟨(negG v₁, negG v₂), ?_⟩
        simp only [Prod.mk.injEq]
        refine ⟨Subtype.ext (by simp [splitPl_neg]), ?_⟩
        rw [posBit_negG]
        cases b <;> cases h : posBit v₁.1 <;> simp_all

/-- **The term of a split Lagrangian is the product of the genus-one terms.** -/
theorem pluckerQ_splitPl (s : ℝ) (z w : ℍ) (v₁ v₂ : gammaSet 1 1 0) :
    pluckerQ (diagZ z w) (splitPl v₁ v₂) ^ (-s) =
      TauTrack.epsteinTerm s z v₁ * TauTrack.epsteinTerm s w v₂ := by
  have r : ∀ v : gammaSet 1 1 0, (mkSL v).1 1 = v.1 := fun v ↦ funext (mkSL_row v)
  show pluckerQ (diagZ z w) (plucker (splitSp (mkSL v₁) (mkSL v₂)).1) ^ (-s) = _
  rw [siegelEpstein_term, height_splitSp, ← r v₁, ← r v₂, TauTrack.epsteinTerm_bottomRow,
    TauTrack.epsteinTerm_bottomRow, Real.mul_rpow (mkSL v₁ • z).im_pos.le (mkSL v₂ • w).im_pos.le]

theorem summable_epsteinTerm_gammaSet {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Summable fun v : gammaSet 1 1 0 ↦ ‖TauTrack.epsteinTerm s z v‖ := by
  simp_rw [Real.norm_eq_abs]
  exact ((TauTrack.summable_epsteinTerm hs z).subtype _).abs

/-- **The split part of `E₂`**: `Σ_{L₁ ⊕ L₂} det Im(γ · diag(z, w))^s`. -/
noncomputable def splitPart (s : ℝ) (z w : ℍ) : ℝ :=
  ∑' p : splitSet, pluckerQ (diagZ z w) p ^ (-s)

/-- **`E_1(z, s) · E_1(w, s) = 2 · (split part of E₂ at diag(z, w))`**, for `s > 1`: the
Lagrangians `L₁ ⊕ L₂` of `ℤ² ⊕ ℤ²`, each counted once, carry the product of the two genus-one
orbit sums (the factor `2` is the common sign `(v₁, v₂) ~ (−v₁, −v₂)`). -/
theorem coprimeEisenstein_mul_eq_splitPart {s : ℝ} (hs : 1 < s) (z w : ℍ) :
    TauTrack.coprimeEisenstein s z * TauTrack.coprimeEisenstein s w = 2 * splitPart s z w := by
  set F : splitSet × Bool → ℝ := fun y ↦ pluckerQ (diagZ z w) y.1 ^ (-s)
  have hterm : ∀ x, F (splitEquiv x) =
      TauTrack.epsteinTerm s z x.1 * TauTrack.epsteinTerm s w x.2 := fun x ↦
    pluckerQ_splitPl s z w x.1 x.2
  have hprod := tsum_mul_tsum_of_summable_norm (summable_epsteinTerm_gammaSet hs z)
    (summable_epsteinTerm_gammaSet hs w)
  have hsum : Summable fun x : gammaSet 1 1 0 × gammaSet 1 1 0 ↦
      TauTrack.epsteinTerm s z x.1 * TauTrack.epsteinTerm s w x.2 :=
    summable_mul_of_summable_norm (f := fun v : gammaSet 1 1 0 ↦ TauTrack.epsteinTerm s z v)
      (g := fun v : gammaSet 1 1 0 ↦ TauTrack.epsteinTerm s w v)
      (summable_epsteinTerm_gammaSet hs z) (summable_epsteinTerm_gammaSet hs w)
  have hF : Summable F := by
    rw [← splitEquiv.summable_iff]; exact hsum.congr fun x ↦ (hterm x).symm
  rw [TauTrack.coprimeEisenstein, TauTrack.coprimeEisenstein, hprod]
  rw [show (fun x : gammaSet 1 1 0 × gammaSet 1 1 0 ↦
      TauTrack.epsteinTerm s z x.1 * TauTrack.epsteinTerm s w x.2) = F ∘ splitEquiv from
    funext fun x ↦ (hterm x).symm]
  rw [show (∑' x, (F ∘ splitEquiv) x) = ∑' y, F y from splitEquiv.tsum_eq F,
    hF.tsum_prod' fun q ↦ (Summable.of_finite)]
  simp only [F, tsum_fintype, Fintype.sum_bool, splitPart]
  rw [← tsum_mul_left]
  exact tsum_congr fun q ↦ by ring

/-- **`E_1(z, s) E_1(w, s) ≤ 2 E₂(diag(z, w), s)`** for `s > 3`: the split part is part of `E₂`. -/
theorem coprimeEisenstein_mul_le_siegelEpstein {s : ℝ} (hs : 3 < s) (z w : ℍ) :
    TauTrack.coprimeEisenstein s z * TauTrack.coprimeEisenstein s w ≤
      2 * siegelEpstein 2 s (diagZ z w) := by
  rw [coprimeEisenstein_mul_eq_splitPart (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Summable.tsum_subtype_le (fun p : pluckerSet 2 ↦ pluckerQ (diagZ z w) p ^ (-s)) splitSet
    (fun p ↦ (Real.rpow_pos_of_pos (pluckerQ_pos _ p.2) _).le)
    (summable_siegelEpstein (by rw [show Nat.choose (2 + 2) 2 = 6 from rfl]; norm_num; linarith) _)

open NumberField in
/-- **At the period point `diag(i, i)` of `E_i × E_i`**: `ζ(2s)² · split(s) = 8 ζ_{ℚ(i)}(s)²`. -/
theorem splitPart_I {s : ℝ} (hs : 1 < s) :
    riemannZeta (2 * s) ^ 2 * (splitPart s UpperHalfPlane.I UpperHalfPlane.I : ℂ) =
      8 * dedekindZeta (CyclotomicField 4 ℚ) s ^ 2 := by
  have h := siegelEpstein_one_I hs
  rw [siegelEpstein_one] at h
  have hm := coprimeEisenstein_mul_eq_splitPart hs UpperHalfPlane.I UpperHalfPlane.I
  have hm' : ((TauTrack.coprimeEisenstein s UpperHalfPlane.I : ℂ)) ^ 2 =
      2 * (splitPart s UpperHalfPlane.I UpperHalfPlane.I : ℂ) := by
    rw [sq]; exact_mod_cast hm
  linear_combination (riemannZeta (2 * s) * (TauTrack.coprimeEisenstein s UpperHalfPlane.I : ℂ) +
    4 * dedekindZeta (CyclotomicField 4 ℚ) s) * h / 2 - riemannZeta (2 * s) ^ 2 * hm' / 2

open NumberField Ideal in
/-- **The central object's Tate classes are the split part of genus two at `E_i × E_i`**: for real
`s > 2`, `(Σ_𝔞 N𝔞^{1−s})² = ζ(2s − 2)² · split(s − 1)/8` at `diag(i, i)`. So the four Tate
classes of `L(H²/ℚ(i), s) = (Σ_𝔞 N𝔞^{1−s})⁴ L(ψ, s) L(ψ̄, s)` contribute the square of the
split genus-two orbit sum at the period point of `E_i × E_i`. -/
theorem idealLSeries_absNorm_sq_eq_splitPart {s : ℝ} (hs : 2 < s) :
    TauTrack.GaussianSurface.idealLSeries (CyclotomicField 4 ℚ) (fun I ↦ (absNorm I : ℂ)) s ^ 2 =
      riemannZeta (2 * (s - 1 : ℝ)) ^ 2 *
        (splitPart (s - 1) UpperHalfPlane.I UpperHalfPlane.I : ℂ) / 8 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [TauTrack.GaussianSurface.idealLSeries_absNorm, splitPart_I (by linarith)]
  push_cast
  ring

/-! ## The automorphy factor is a pairing of Plücker vectors (the Kähler potential, orthogonally) -/

section Pairing

variable {m : ℕ}

/-- The Plücker vector of the period frame `[Z; 1]` (its `m × m` minors). -/
noncomputable def periodPl (Z : Matrix (Fin m) (Fin m) ℂ) : Set.powersetCard (Fin (m + m)) m → ℂ :=
  fun J ↦ ((fromRows Z 1).submatrix (eSum m) id).compound m J (univCard m)

/-- **`det(CZ + D) = ⟨p(γ), π(Z)⟩`**: the automorphy factor is the Cauchy–Binet pairing of the
Plücker point of the bottom rows of `γ` with the Plücker point of the period frame of `Z`. -/
theorem j_eq_sum_plucker (γ : symplecticGroup (Fin m) ℤ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    j (ofInt γ).1 Z = ∑ J, (plucker γ.1 J : ℂ) * periodPl Z J := by
  have hden : den (ofInt γ).1 Z = (gMat γ.1).map (Int.cast : ℤ → ℂ) * fromRows Z 1 := by
    rw [gMat, fromCols_map]
    erw [fromCols_mul_fromRows]
    rw [Matrix.mul_one, den]
    congr 2
  have hGF : (gMat γ.1).map (Int.cast : ℤ → ℂ) * fromRows Z 1 =
      ((gMat γ.1).map (Int.cast : ℤ → ℂ)).submatrix id (eSum m) *
        (fromRows Z 1).submatrix (eSum m) id := by
    rw [submatrix_mul_equiv]; rfl
  have hG : (((gMat γ.1).map (Int.cast : ℤ → ℂ)).submatrix id (eSum m)).compound m =
      (((gMat γ.1).submatrix id (eSum m)).compound m).map (Int.castRingHom ℂ) := by
    rw [← compound_map]; rfl
  rw [j, hden, hGF, ← compound_self_fin_apply _ (univCard m) (univCard m), compound_mul,
    Matrix.mul_apply, hG]
  simp only [map_apply, eq_intCast, plucker, periodPl]

/-- **The orbit sum, orthogonally**: `det Im(γZ) = det Y / |⟨p(γ), π(Z)⟩|²`, so
`E_m(Z, s) = Σ_p (det Y / |⟨p, π(Z)⟩|²)^s`, and the Kähler potential `−log det Im` along the orbit is
`−log det Y + log |⟨p, π(Z)⟩|²`. -/
theorem height_smul_eq_pairing (γ : symplecticGroup (Fin m) ℤ) (Z : SiegelUpperHalfSpace (Fin m)) :
    height (ofInt γ • Z) = height Z / Complex.normSq (∑ J, (plucker γ.1 J : ℂ) * periodPl Z.1 J) := by
  rw [height_smul, j_eq_sum_plucker]

end Pairing

end TauTrack.Siegel
