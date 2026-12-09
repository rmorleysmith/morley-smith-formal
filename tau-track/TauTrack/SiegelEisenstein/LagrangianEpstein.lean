module

public import TauTrack.Siegel.HeightMax
public import Mathlib.Algebra.Module.ZLattice.Summable


/-!
# The Lagrangian orbit sum in every genus (S62 stage (g))

In genus one, `E(z, s) = Σ_{gcd(c,d)=1} (y/|cz + d|²)^s` runs over the coprime pairs `(c, d)`,
the bottom rows of `SL(2, ℤ)`, that is the points of `ℙ¹(ℚ) = LG(1, 2)(ℚ)`. In genus `m` the bottom
rows `(C D)` of `Sp(2m, ℤ)` span the primitive Lagrangian sublattices of `ℤ^{2m}`, and their
Plücker vectors `p(γ) ∈ ℤ^{C(2m, m)}` (the `m × m` minors) are integral points of the Lagrangian
Grassmannian `LG(m, 2m)`. HeightMax's Cauchy–Binet identity gives `det Im(γZ) = 1/q_Z(p(γ))`
with `q_Z` positive definite (the Plücker form). So the Siegel Eisenstein series is an Epstein
zeta function restricted to the Lagrangian Grassmannian.

* `pluckerSet m`: the Plücker points; `pluckerQ Z`: the Plücker form.
* `pluckerQ_plucker`: **`q_Z(p(γ)) = 1/det Im(γZ)`**.
* `plucker_mul`: **`p(γδ) = p(γ)·δ^{(m)}`** (Cauchy–Binet, `δ^{(m)}` the `m`-th compound), so
  `Sp(2m, ℤ)` permutes the Plücker points linearly (`pluckerPerm`).
* `siegelEpstein m s Z := Σ_p q_Z(p)^{−s}`, with terms `det Im(γZ)^s` (`siegelEpstein_term`).
* `siegelEpstein_smul`: **`E_m(γZ, s) = E_m(Z, s)`** for every `γ ∈ Sp(2m, ℤ)`.
* `summable_siegelEpstein`: absolute convergence for `s > C(2m, m)/2`, from
  `summable_norm_intVec_rpow` (Mathlib's lattice sums).
* Genus two, `q32_pt5`: the Plücker point of a Lagrangian satisfies one linear relation
  `p₁₃ + p₂₄ = 0` (`pl2_isotropic`, which is `ω(row₁, row₂) = 0`) and the Plücker relation
  (`pl2_plucker`). So it is an isotropic vector `(p₁₃, p₁₂, p₃₄, p₁₄, p₂₃)` of
  `Q = x² + yz + uw`, a form of signature `(3, 2)` on `ℤ⁵`. `LG(2, 4)` is a quadric threefold, and
  `E₂(Z, s)` is an orbit sum over isotropic vectors of an orthogonal lattice: the arithmetic face
  of `Sp(4) ≅ Spin(3, 2)`, the twin roads of S49.

Genus one is `SiegelEisenstein/LagrangianGenusOne.lean` (`E_1 = coprimeEisenstein`); the `𝔽_p`-points of
`LG(m, 2m)` are counted in `SiegelEisenstein/LagrangianPoints.lean`.

The reading of Siegel Eisenstein series as height zeta functions of flag varieties is
Franke–Manin–Tschinkel (1989); this file builds it for `LG(m, 2m)` on the corpus's Plücker form.

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only.
* The convergence bound `s > C(2m, m)/2` is crude: it sums over all of `ℤ^{C(2m, m)}`. The true
  abscissa is `s > (m + 1)/2` (the Lagrangian points are thin). Needs a count of Lagrangians of
  bounded height (Schmidt, or the Siegel–Weil route). Hard.
* Not shown: `pluckerSet m` is in bijection with `P(ℤ)\Sp(2m, ℤ)` up to sign (each Lagrangian
  has one Plücker point up to `±1`). Moderate: the row space is determined by the Plücker point.
* Not shown: the split part. At `Z = diag(z, w)` the Lagrangians `L₁ ⊕ L₂` contribute
  `E_1(z, s)E_1(w, s)` to `E_2`; `BlockDiagonal.lean` has the embedding and the action, but on
  `Fin 1 ⊕ Fin 1` rather than `Fin 2`. Moderate (reindexing).
* Not shown: meromorphic continuation and the pole (Langlands). The genus-one pole and residue
  `3/π` are in `Siegel/Volume.lean`. Hard.
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

section Lattice
open Submodule
/-- **`Σ_{x ∈ ℤ^ι} ‖x‖^r` converges for `r < −|ι|`** (sup norm), from Mathlib's lattice sums. -/
theorem summable_norm_intVec_rpow {ι : Type*} [Fintype ι] {r : ℝ} (hr : r < -(Fintype.card ι)) :
    Summable fun x : ι → ℤ ↦ ‖(fun i ↦ (x i : ℝ))‖ ^ r := by
  classical
  set b := Pi.basisFun ℝ ι
  set L := span ℤ (Set.range b)
  have hmem : ∀ x : ι → ℤ, (fun i ↦ (x i : ℝ)) ∈ L := fun x ↦ by
    have e : (fun i ↦ (x i : ℝ)) = ∑ i, x i • b i := by
      ext j; simp [b, Pi.single_apply]
    rw [e]
    exact sum_mem fun i _ ↦ zsmul_mem (subset_span (Set.mem_range_self i)) _
  let f : (ι → ℤ) → L := fun x ↦ ⟨_, hmem x⟩
  have hf : Function.Injective f := fun x y h ↦ by
    funext i
    have : (x i : ℝ) = y i := congrFun (congrArg Subtype.val h) i
    exact_mod_cast this
  have hrank : Module.finrank ℤ L = Fintype.card ι := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
  have hs := ZLattice.summable_norm_rpow L r (by rw [hrank]; exact hr)
  exact (hs.comp_injective hf).congr fun x ↦ rfl

end Lattice

variable {m : ℕ}

/-- The Plücker points of the primitive Lagrangian bottom rows: `p(γ)` for `γ ∈ Sp(2m, ℤ)`. -/
noncomputable def pluckerSet (m : ℕ) : Set (Set.powersetCard (Fin (m + m)) m → ℤ) :=
  Set.range fun γ : symplecticGroup (Fin m) ℤ ↦ plucker γ.1

/-- A chosen factor `Y = Rᵀ R` of the imaginary part. -/
noncomputable def factorR (Z : SiegelUpperHalfSpace (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  (exists_factor Z.2.2).choose

/-- The Plücker form of `Z` at an integral vector. -/
noncomputable def pluckerQ (Z : SiegelUpperHalfSpace (Fin m))
    (p : Set.powersetCard (Fin (m + m)) m → ℤ) : ℝ :=
  qInt (pluckerForm (Z.1.map Complex.re) (factorR Z)) p

/-- **`q_Z(p(γ)) = 1 / det Im(γ Z)`.** -/
theorem pluckerQ_plucker (Z : SiegelUpperHalfSpace (Fin m)) (γ : symplecticGroup (Fin m) ℤ) :
    pluckerQ Z (plucker γ.1) = 1 / height (ofInt γ • Z) := by
  obtain ⟨hR, hYR⟩ := (exists_factor Z.2.2).choose_spec
  rw [height_smul_eq_inv _ Z hR hYR, ofInt_val, det_HHt_eq_qInt, one_div_one_div]
  rfl

theorem pluckerQ_pos (Z : SiegelUpperHalfSpace (Fin m)) {p} (hp : p ∈ pluckerSet m) :
    0 < pluckerQ Z p := by
  obtain ⟨γ, rfl⟩ := hp
  rw [pluckerQ_plucker]
  have : 0 < height (ofInt γ • Z) := (ofInt γ • Z).2.2.det_pos
  positivity

theorem gMat_mul {R : Type*} [CommRing R] (M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    gMat (M * N) = gMat M * N := by
  ext i k
  simp only [gMat, fromCols, Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₂₁, toBlocks₂₂,
    of_apply]
  rcases k with k | k <;> simp

/-- **Cauchy–Binet: the Plücker vector is linear in right multiplication**,
`p(γ δ) = p(γ) · δ^{(m)}` with `δ^{(m)}` the `m`-th compound. -/
theorem plucker_mul (γ δ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) :
    plucker (γ * δ) = plucker γ ᵥ* (δ.submatrix (eSum m) (eSum m)).compound m := by
  funext J
  have h : (gMat (γ * δ)).submatrix id (eSum m) =
      (gMat γ).submatrix id (eSum m) * δ.submatrix (eSum m) (eSum m) := by
    rw [gMat_mul, ← submatrix_mul_equiv _ _ id (eSum m) (eSum m)]
  simp only [plucker, h, compound_mul, vecMul, dotProduct, Matrix.mul_apply]

/-- The compound of `γ`, reindexed to the Plücker coordinates. -/
noncomputable def compoundSp (γ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) :
    Matrix (Set.powersetCard (Fin (m + m)) m) (Set.powersetCard (Fin (m + m)) m) ℤ :=
  (γ.submatrix (eSum m) (eSum m)).compound m

theorem compoundSp_mul (γ δ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) :
    compoundSp (γ * δ) = compoundSp γ * compoundSp δ := by
  rw [compoundSp, compoundSp, compoundSp, ← compound_mul, submatrix_mul_equiv]

theorem compoundSp_one : compoundSp (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) = 1 := by
  rw [compoundSp, submatrix_one_equiv, compound_one]

theorem plucker_mul_mem (δ γ : symplecticGroup (Fin m) ℤ) :
    plucker δ.1 ᵥ* compoundSp γ.1 ∈ pluckerSet m :=
  ⟨δ * γ, by show plucker (δ.1 * γ.1) = _; rw [plucker_mul]; rfl⟩

/-- **`Sp(2m, ℤ)` permutes the Plücker points**: `p ↦ p · γ^{(m)}`. -/
noncomputable def pluckerPerm (γ : symplecticGroup (Fin m) ℤ) : pluckerSet m ≃ pluckerSet m where
  toFun p := ⟨p.1 ᵥ* compoundSp γ.1, by
    obtain ⟨δ, hδ⟩ := p.2; rw [← hδ]; exact plucker_mul_mem δ γ⟩
  invFun p := ⟨p.1 ᵥ* compoundSp (γ⁻¹).1, by
    obtain ⟨δ, hδ⟩ := p.2; rw [← hδ]; exact plucker_mul_mem δ γ⁻¹⟩
  left_inv p := Subtype.ext <| by
    have h : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    simp only [vecMul_vecMul, ← compoundSp_mul, h, compoundSp_one, vecMul_one]
  right_inv p := Subtype.ext <| by
    have h : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    simp only [vecMul_vecMul, ← compoundSp_mul, h, compoundSp_one, vecMul_one]

theorem pluckerQ_smul (γ : symplecticGroup (Fin m) ℤ) (Z : SiegelUpperHalfSpace (Fin m))
    (p : pluckerSet m) : pluckerQ (ofInt γ • Z) p = pluckerQ Z (pluckerPerm γ p) := by
  obtain ⟨p, δ, rfl⟩ := p
  have e : (pluckerPerm γ ⟨_, δ, rfl⟩ : _ → ℤ) = plucker (δ * γ).1 := by
    show plucker δ.1 ᵥ* compoundSp γ.1 = plucker (δ.1 * γ.1)
    rw [plucker_mul]; rfl
  rw [e, pluckerQ_plucker, pluckerQ_plucker, smul_smul, ← map_mul]

/-- **The genus-`m` Lagrangian orbit sum** `E_m(Z, s) = Σ_p q_Z(p)^{−s}` over the Plücker points of
the primitive Lagrangian bottom rows. Each term is `det Im(γZ)^s` (`siegelEpstein_term`). -/
noncomputable def siegelEpstein (m : ℕ) (s : ℝ) (Z : SiegelUpperHalfSpace (Fin m)) : ℝ :=
  ∑' p : pluckerSet m, pluckerQ Z p ^ (-s)

theorem siegelEpstein_term (s : ℝ) (Z : SiegelUpperHalfSpace (Fin m))
    (γ : symplecticGroup (Fin m) ℤ) :
    pluckerQ Z (plucker γ.1) ^ (-s) = height (ofInt γ • Z) ^ s := by
  have : 0 < height (ofInt γ • Z) := (ofInt γ • Z).2.2.det_pos
  rw [pluckerQ_plucker, one_div, Real.inv_rpow this.le, Real.rpow_neg this.le, inv_inv]

/-- **`E_m(γZ, s) = E_m(Z, s)` for every `γ ∈ Sp(2m, ℤ)`.** -/
theorem siegelEpstein_smul (s : ℝ) (γ : symplecticGroup (Fin m) ℤ)
    (Z : SiegelUpperHalfSpace (Fin m)) :
    siegelEpstein m s (ofInt γ • Z) = siegelEpstein m s Z := by
  rw [siegelEpstein, siegelEpstein]
  exact (tsum_congr fun p ↦ by rw [pluckerQ_smul]).trans
    ((pluckerPerm γ).tsum_eq fun p ↦ pluckerQ Z p ^ (-s))

theorem card_pluckerIndex (m : ℕ) :
    Fintype.card (Set.powersetCard (Fin (m + m)) m) = (m + m).choose m := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **`E_m(Z, s)` converges absolutely for `s > C(2m, m)/2`**: the Plücker form is bounded below
by `μ‖p‖²` and the Plücker points are integral vectors in `ℤ^{C(2m, m)}`. -/
theorem summable_siegelEpstein {s : ℝ} (hs : ((m + m).choose m : ℝ) / 2 < s)
    (Z : SiegelUpperHalfSpace (Fin m)) :
    Summable fun p : pluckerSet m ↦ pluckerQ Z p ^ (-s) := by
  obtain ⟨hR, -⟩ := (exists_factor Z.2.2).choose_spec
  obtain ⟨μ, hμ, hb⟩ := exists_lower_bound (posDef_pluckerForm hR (X := Z.1.map Complex.re))
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hg := ((summable_norm_intVec_rpow (ι := Set.powersetCard (Fin (m + m)) m)
    (r := -(2 * s)) (by rw [card_pluckerIndex]; linarith)).subtype (· ∈ pluckerSet m)).mul_left
    (μ ^ (-s))
  refine hg.of_nonneg_of_le (fun p ↦ (Real.rpow_pos_of_pos (pluckerQ_pos Z p.2) _).le)
    fun p ↦ ?_
  have hq := pluckerQ_pos Z p.2
  have hle : μ * ‖castv p.1‖ ^ 2 ≤ pluckerQ Z p := hb (castv p.1)
  have hv : 0 < ‖castv p.1‖ := by
    rcases (norm_nonneg (castv p.1)).lt_or_eq with h | h
    · exact h
    · have h0 : castv p.1 = 0 := norm_eq_zero.mp h.symm
      have : pluckerQ Z p = 0 := by simp [pluckerQ, qInt, h0]
      linarith
  calc pluckerQ Z p ^ (-s) ≤ (μ * ‖castv p.1‖ ^ 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = μ ^ (-s) * ‖castv p.1‖ ^ (-(2 * s)) := by
        rw [Real.mul_rpow hμ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
        norm_num
    _ = _ := rfl

/-! ## Genus two: the Lagrangian Grassmannian is a quadric of signature `(3, 2)` -/

section GenusTwo

/-- The Plücker coordinate `p_{ij}` of the bottom rows of `γ ∈ Sp(4, ℤ)`, columns ordered
`(c₁, c₂, d₁, d₂)`. -/
noncomputable def pl2 (γ : symplecticGroup (Fin 2) ℤ) (i j : Fin 4) (hij : i ≠ j) : ℤ :=
  plucker γ.1 ⟨{i, j}, Finset.card_pair hij⟩

theorem pl2_eq (γ : symplecticGroup (Fin 2) ℤ) {i j : Fin 4} (hij : i < j) :
    pl2 γ i j hij.ne = ((gMat γ.1).submatrix id (eSum 2)).pairMinor (0, 1) (i, j) := by
  rw [pl2, plucker]
  exact compound_two_eq_pairMinor _ (by decide) hij (by decide) rfl

theorem rows_lagrangian_int (γ : symplecticGroup (Fin 2) ℤ) :
    γ.1 (Sum.inr 0) (Sum.inl 0) * γ.1 (Sum.inr 1) (Sum.inr 0) +
        γ.1 (Sum.inr 0) (Sum.inl 1) * γ.1 (Sum.inr 1) (Sum.inr 1) =
      γ.1 (Sum.inr 0) (Sum.inr 0) * γ.1 (Sum.inr 1) (Sum.inl 0) +
        γ.1 (Sum.inr 0) (Sum.inr 1) * γ.1 (Sum.inr 1) (Sum.inl 1) := by
  have h := congrFun (congrFun (rows_lagrangian (ofInt γ).2) 0) 1
  simp only [ofInt_val, Matrix.mul_apply, Fin.sum_univ_two, toBlocks₂₁, toBlocks₂₂,
    transpose_apply, of_apply, map_apply] at h
  exact_mod_cast h

/-- **The Lagrangian condition is one linear relation**: `p₁₃ + p₂₄ = 0` (`ω(row₁, row₂) = 0`). -/
theorem pl2_isotropic (γ : symplecticGroup (Fin 2) ℤ) :
    pl2 γ 0 2 (by decide) + pl2 γ 1 3 (by decide) = 0 := by
  rw [pl2_eq γ (by decide : (0 : Fin 4) < 2), pl2_eq γ (by decide : (1 : Fin 4) < 3)]
  have e0 : eSum 2 0 = Sum.inl 0 := rfl
  have e1 : eSum 2 1 = Sum.inl 1 := rfl
  have e2 : eSum 2 2 = Sum.inr 0 := rfl
  have e3 : eSum 2 3 = Sum.inr 1 := rfl
  simp only [pairMinor_eq, submatrix_apply, id, e0, e1, e2, e3, gMat, fromCols_apply_inl,
    fromCols_apply_inr, toBlocks₂₁, toBlocks₂₂, of_apply]
  linear_combination rows_lagrangian_int γ

/-- **The Plücker relation** `p₁₂p₃₄ − p₁₃p₂₄ + p₁₄p₂₃ = 0` (the Grassmannian `G(2, 4)`). -/
theorem pl2_plucker (γ : symplecticGroup (Fin 2) ℤ) :
    pl2 γ 0 1 (by decide) * pl2 γ 2 3 (by decide) - pl2 γ 0 2 (by decide) * pl2 γ 1 3 (by decide)
      + pl2 γ 0 3 (by decide) * pl2 γ 1 2 (by decide) = 0 := by
  rw [pl2_eq γ (by decide : (0 : Fin 4) < 1), pl2_eq γ (by decide : (2 : Fin 4) < 3),
    pl2_eq γ (by decide : (0 : Fin 4) < 2), pl2_eq γ (by decide : (1 : Fin 4) < 3),
    pl2_eq γ (by decide : (0 : Fin 4) < 3), pl2_eq γ (by decide : (1 : Fin 4) < 2)]
  simp only [pairMinor_eq]
  ring

/-- The quadratic form `Q(x, y, z, u, w) = x² + yz + uw` on `ℤ⁵`: a square plus two hyperbolic
planes, of signature `(3, 2)`. -/
def q32 (v : Fin 5 → ℤ) : ℤ := v 0 ^ 2 + v 1 * v 2 + v 3 * v 4

/-- The point of `ℤ⁵` of a Lagrangian bottom row: `(p₁₃, p₁₂, p₃₄, p₁₄, p₂₃)`; the sixth
coordinate is `p₂₄ = −p₁₃`. -/
noncomputable def pt5 (γ : symplecticGroup (Fin 2) ℤ) : Fin 5 → ℤ :=
  ![pl2 γ 0 2 (by decide), pl2 γ 0 1 (by decide), pl2 γ 2 3 (by decide), pl2 γ 0 3 (by decide),
    pl2 γ 1 2 (by decide)]

/-- **Genus two, orthogonally**: the Plücker point of every primitive Lagrangian bottom row of
`Sp(4, ℤ)` is an isotropic vector of the `(3, 2)` form, `Q(pt₅ γ) = 0`. So the genus-two orbit
sum `E₂(Z, s)` runs over primitive isotropic vectors of a lattice of signature `(3, 2)`: the
Lagrangian Grassmannian `LG(2, 4)` is a quadric threefold, the shadow of `Sp(4) ≅ Spin(3, 2)`. -/
theorem q32_pt5 (γ : symplecticGroup (Fin 2) ℤ) : q32 (pt5 γ) = 0 := by
  have h1 := pl2_isotropic γ
  have h2 := pl2_plucker γ
  simp only [q32, pt5]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_succ]
  have : pl2 γ 1 3 (by decide) = -pl2 γ 0 2 (by decide) := by linarith
  rw [this] at h2
  linear_combination h2

end GenusTwo

end TauTrack.Siegel
