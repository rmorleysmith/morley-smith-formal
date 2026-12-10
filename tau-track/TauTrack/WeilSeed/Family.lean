module

public import TauTrack.WeilSeed.Transport

/-!
# A connected family of Weil type through the seeds, polarised by one `K`-rational form

S48's `weil_algebraic_of_semiregularTransport` and S51's `weil_algebraic_of_seed` ask for a family
`Fam` of members that is connected, consists of invertible members, contains the seed, and is
polarised by one hermitian form with entries in `K = ℚ(√−d)`. This file exhibits two such
families, one inside the other.

* `seedForm d k = −i√d·Ω`, where `Ω` is the standard alternating matrix: a hermitian form with
  entries in `ℚ(√−d)` (`isKRational_seedForm`).
* **The seeds.** `seedFamily k`: the members `seedP Z`, `Z` in the Siegel upper half-space.
  `isPolarisedBy_seedForm`: every seed is polarised by `seedForm d k` (`d > 0`): the three
  conditions are the Riemann relations of the torus `ℂ^k/(ℤ^k + Zℤ^k)`.
  `isPreconnected_seedFamily`, `weil_algebraic_on_seedFamily`.
* **The whole family.** `weilP W = [[−Wᴴ, −W], [1, 1]]` for `W` in `WeilHalfSpace k`, the matrices
  with `−i(W − Wᴴ)` positive definite. For symmetric `W = Z` it is the seed (`seedP_eq_weilP`).
  - `isPolarisedBy_of_eigen`: a polarisation can be read in the basis of eigenvectors of the
    complex structure: `K = PᴴHP` must satisfy `J₀ᴴKJ₀ = K` and `−i·K·J₀ > 0`.
  - `conjTranspose_mul_J_mul_weilP`: in that basis the form is block diagonal, with blocks
    `W − Wᴴ` and `Wᴴ − W`.
  - `isPolarisedBy_weilP`: **every member is polarised by `seedForm d k`.**
  - `isPreconnected_weilFamily`: **the family is connected** (its parameter space is convex).
  - `weil_algebraic_on_weilFamily`: **the transport theorem fires on this family**: if the two
    Weil classes are algebraic at one seed and have semiregular transport along the family, they
    are algebraic at every member. "Connected", "invertible", "polarised" and "`K`-rational" are
    proved; the seed and the transport remain hypotheses.

S52 step 5 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

namespace TauTrack.WeilSeed

open Matrix Complex TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.WeilClasses TauTrack.Siegel TauTrack.WeilSeed
open scoped ComplexOrder

variable {k : ℕ}

/-- **The hermitian form of the seeds**: `−i√d·Ω`, with `Ω` the standard alternating matrix. -/
noncomputable def seedForm (d : ℝ) (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
  (-(I * (Real.sqrt d : ℂ))) • cx (Matrix.J (Fin k) ℝ)

/-- The entries of `seedForm d k` are `0` and `±√−d`: it is `K`-rational for `K = ℚ(√−d)`. -/
theorem isKRational_seedForm {d : ℚ} (hd : 0 < d) : IsKRational d (seedForm d k) := by
  refine ⟨hd, fun i j => ?_⟩
  rcases i with i | i <;> rcases j with j | j
  · exact ⟨0, 0, by simp [seedForm, cx, Matrix.J]⟩
  · by_cases h : i = j
    · exact ⟨0, 1, by simp [seedForm, cx, Matrix.J, h]⟩
    · exact ⟨0, 0, by simp [seedForm, cx, Matrix.J, h]⟩
  · by_cases h : i = j
    · exact ⟨0, -1, by simp [seedForm, cx, Matrix.J, h]⟩
    · exact ⟨0, 0, by simp [seedForm, cx, Matrix.J, h]⟩
  · exact ⟨0, 0, by simp [seedForm, cx, Matrix.J]⟩

theorem cx_real_smul {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) (A : Matrix n n ℝ) :
    cx (c • A) = (c : ℂ) • cx A := by
  ext i j
  simp [cx]

theorem cx_neg' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : cx (-A) = -cx A := by
  ext i j
  simp [cx]

/-- **Every seed is polarised by `−i√d·Ω`.** -/
theorem isPolarisedBy_seedForm {d : ℝ} (hd : 0 < d) (Z : SiegelUpperHalfSpace (Fin k)) :
    IsPolarisedBy (seedForm d k) (seedP Z) := by
  have hX : (Z.1.map Complex.re).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by simpa using congrArg Complex.re (Z.2.1.apply i j)
  have hYs : (Z.1.map Complex.im).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by simpa using congrArg Complex.im (Z.2.1.apply i j)
  have hY : (Z.1.map Complex.im).PosDef := Z.2.2
  have hYu : IsUnit (Z.1.map Complex.im).det := hY.det_pos.ne'.isUnit
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hstar : star (-(I * (Real.sqrt d : ℂ))) = I * (Real.sqrt d : ℂ) := by
    simp [Complex.conj_ofReal]
  refine ⟨?_, ?_, ?_⟩
  · rw [IsHermitian, seedForm, conjTranspose_smul, cx_conjTranspose, ← cx_transpose, J_transpose,
      cx_neg', hstar, smul_neg, neg_smul]
  · rw [jfam_seedP, TauTrack.CyclesOnTori.siegelJ, seedForm]
    change (cx (complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im)))ᴴ * _ *
      cx (complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im)) = _
    rw [cx_conjTranspose, ← cx_transpose, Matrix.mul_smul, Matrix.smul_mul, ← cx_mul, ← cx_mul,
      transpose_mul_J_mul_complexStructure hX hYs hYu]
  · have hΩJ : Matrix.J (Fin k) ℝ * complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im) =
        -metricMatrix (Z.1.map Complex.re) (Z.1.map Complex.im) := by
      rw [← metricMatrix_mul_complexStructure (X := Z.1.map Complex.re) hYu, Matrix.mul_assoc,
        complexStructure_mul_self hYu, Matrix.mul_neg, Matrix.mul_one]
    have hc : -I * -(I * (Real.sqrt d : ℂ)) = -(Real.sqrt d : ℂ) := by
      linear_combination (Real.sqrt d : ℂ) * I_sq
    have e : (-I) • (seedForm d k * Jfam k k (seedP Z)) =
        cx (Real.sqrt d • metricMatrix (Z.1.map Complex.re) (Z.1.map Complex.im)) := by
      rw [jfam_seedP, TauTrack.CyclesOnTori.siegelJ, seedForm]
      change (-I) • ((-(I * (Real.sqrt d : ℂ))) • cx (Matrix.J (Fin k) ℝ) *
        cx (complexStructure (Z.1.map Complex.re) (Z.1.map Complex.im))) = _
      rw [Matrix.smul_mul, smul_smul, ← cx_mul, hΩJ, cx_neg', hc, cx_real_smul, neg_smul, smul_neg,
        neg_neg]
    rw [e, posDef_cx_iff]
    exact (posDef_metricMatrix hX hY).smul hsq

/-- **The family of seeds**: the members `seedP Z`, `Z` in the Siegel upper half-space. -/
noncomputable def seedFamily (k : ℕ) : Set (Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) :=
  Set.range (seedP (k := k))

/-- The Siegel upper half-space is convex. -/
theorem convex_isSiegel : Convex ℝ {M : Matrix (Fin k) (Fin k) ℂ | IsSiegel M} := by
  rw [convex_iff_forall_pos]
  intro A hA B hB a b ha hb _
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have h : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact (hA.2.smul ha).add (hB.2.smul hb)

/-- **The family of seeds is connected.** -/
theorem isPreconnected_seedFamily : IsPreconnected (seedFamily k) := by
  have himage : seedFamily k =
      (fun M : Matrix (Fin k) (Fin k) ℂ ↦ fromBlocks (-(M.map (starRingEnd ℂ))) (-M) 1 1) ''
        {M | IsSiegel M} := by
    ext P
    constructor
    · rintro ⟨Z, rfl⟩
      exact ⟨Z.1, Z.2, rfl⟩
    · rintro ⟨M, hM, rfl⟩
      exact ⟨⟨M, hM⟩, rfl⟩
  rw [himage]
  refine (convex_isSiegel.isPreconnected).image _ (Continuous.continuousOn ?_)
  exact Continuous.matrix_fromBlocks ((continuous_id.matrix_map Complex.continuous_conj).neg)
    continuous_neg continuous_const continuous_const

/-- **The transport theorem on the family of seeds.** For `K = ℚ(√−d)`, `d > 0`: if the two Weil
classes are algebraic at one seed `seedP Z₀` and have semiregular transport along the seeds, they
are algebraic at every seed `seedP Z`. Connectedness, invertibility, the polarisation and its
rationality are proved, not assumed. -/
theorem weil_algebraic_on_seedFamily {d : ℚ} (hd : 0 < d) (Z₀ : SiegelUpperHalfSpace (Fin k))
    {Alg : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ → Set (WClass k k)}
    (hseed : weilRe k k ∈ Alg (seedP Z₀) ∧ weilIm k k ∈ Alg (seedP Z₀))
    (hRe : SemiregularTransport d (seedForm d k) (seedFamily k) Alg (weilRe k k))
    (hIm : SemiregularTransport d (seedForm d k) (seedFamily k) Alg (weilIm k k))
    (Z : SiegelUpperHalfSpace (Fin k)) :
    weilRe k k ∈ Alg (seedP Z) ∧ weilIm k k ∈ Alg (seedP Z) :=
  weil_algebraic_of_seed Z₀ (by rintro _ ⟨W, rfl⟩; exact isUnit_det_seedP W)
    isPreconnected_seedFamily ⟨Z₀, rfl⟩ (isKRational_seedForm hd)
    (by rintro _ ⟨W, rfl⟩; exact isPolarisedBy_seedForm (by exact_mod_cast hd) W) hseed hRe hIm (seedP Z) ⟨Z, rfl⟩

/-- **The hypotheses of the transport are met on the family of seeds**: for the two Weil classes,
every antecedent of `SemiregularTransport` except the seed holds. -/
theorem transport_antecedents {d : ℚ} (hd : 0 < d) :
    IsKRational d (seedForm d k) ∧ IsPreconnected (seedFamily k) ∧
      (∀ P ∈ seedFamily k, IsPolarisedBy (seedForm d k) P) ∧
      (∀ P ∈ seedFamily k, IsHodgeAt P (weilRe k k) ∧ IsHodgeAt P (weilIm k k)) :=
  ⟨isKRational_seedForm hd, isPreconnected_seedFamily,
    by rintro _ ⟨W, rfl⟩; exact isPolarisedBy_seedForm (by exact_mod_cast hd) W,
    by rintro _ ⟨W, rfl⟩; exact (isHodgeAt_weil_iff (isUnit_det_seedP W)).2 rfl⟩

/-! ## The whole family of Weil type through the seeds -/

/-- **The member of parameter `W`**: `[[−Wᴴ, −W], [1, 1]]`. For symmetric `W = Z` it is the seed
`seedP Z` (`seedP_eq_weilP`). -/
noncomputable def weilP (W : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
  fromBlocks (-Wᴴ) (-W) 1 1

/-- **The parameter space**: the matrices `W` with `−i(W − Wᴴ)` positive definite (the hermitian
imaginary part of `W` is positive). It has complex dimension `k²`; the Siegel upper half-space is
its symmetric part. -/
def WeilHalfSpace (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℂ) := {W | ((-I) • (W - Wᴴ)).PosDef}

/-- **The family of Weil type**: the members `weilP W`, `W` in the parameter space. -/
noncomputable def weilFamily (k : ℕ) : Set (Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) :=
  weilP '' WeilHalfSpace k

theorem conjTranspose_of_isSiegel {Z : Matrix (Fin k) (Fin k) ℂ} (hZ : IsSiegel Z) :
    Zᴴ = Z.map (starRingEnd ℂ) := by
  ext i j
  simp [conjTranspose_apply, hZ.1.apply i j]

/-- The seeds are the members with symmetric parameter. -/
theorem seedP_eq_weilP (Z : SiegelUpperHalfSpace (Fin k)) : seedP Z = weilP Z.1 := by
  rw [weilP, conjTranspose_of_isSiegel Z.2]
  rfl

theorem isSiegel_mem_weilHalfSpace {Z : Matrix (Fin k) (Fin k) ℂ} (hZ : IsSiegel Z) :
    Z ∈ WeilHalfSpace k := by
  have e : (-I) • (Z - Zᴴ) = cx ((2 : ℝ) • Z.map Complex.im) := by
    rw [conjTranspose_of_isSiegel hZ]
    ext i j
    apply Complex.ext <;> simp [cx]
    ring
  change ((-I) • (Z - Zᴴ)).PosDef
  rw [e, posDef_cx_iff]
  exact hZ.2.smul (by norm_num)

theorem seedFamily_subset_weilFamily : seedFamily k ⊆ weilFamily k := by
  rintro _ ⟨Z, rfl⟩
  exact ⟨Z.1, isSiegel_mem_weilHalfSpace Z.2, (seedP_eq_weilP Z).symm⟩

theorem det_weilP (W : Matrix (Fin k) (Fin k) ℂ) : (weilP W).det = (W - Wᴴ).det := by
  rw [weilP, det_fromBlocks_one₂₂]
  congr 1
  rw [Matrix.mul_one]
  abel

theorem isUnit_det_weilP {W : Matrix (Fin k) (Fin k) ℂ} (hW : W ∈ WeilHalfSpace k) :
    IsUnit (weilP W).det := by
  have hW' : ((-I) • (W - Wᴴ)).PosDef := hW
  have h : ((-I) • (W - Wᴴ)).det ≠ 0 := hW'.det_pos.ne'
  rw [det_smul] at h
  rw [det_weilP, isUnit_iff_ne_zero]
  exact (mul_ne_zero_iff.mp h).2

/-- A block-diagonal matrix with positive definite blocks is positive definite. -/
theorem posDef_fromBlocks_diag {A D : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (IsHermitian.fromBlocks hA.isHermitian conjTranspose_zero hD.isHermitian) fun x hx ↦ ?_
  have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  have hval : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks]
  rw [hval]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := by
      intro h2
      apply hx
      rw [hx', h1, h2]
      ext (i | i) <;> rfl
    rw [h1]
    simpa using hD.dotProduct_mulVec_pos h2
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)

/-- **A polarisation read in eigen-coordinates.** For invertible `P`, the member `P` is polarised
by `H` when the form `K = PᴴHP`, written in the basis of eigenvectors of the complex structure,
commutes with `J₀` in the sense `J₀ᴴKJ₀ = K` and `−i·K·J₀` is positive definite. -/
theorem isPolarisedBy_of_eigen {H P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ}
    (hP : IsUnit P.det) (hH : H.IsHermitian)
    (h1 : (J0 k k)ᴴ * (Pᴴ * H * P) * J0 k k = Pᴴ * H * P)
    (h2 : ((-I) • (Pᴴ * H * P * J0 k k)).PosDef) : IsPolarisedBy H P := by
  have hPQ : P * P⁻¹ = 1 := mul_nonsing_inv _ hP
  have hJ : Jfam k k P = P * J0 k k * P⁻¹ := rfl
  have hQP : (P⁻¹)ᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPQ, conjTranspose_one]
  refine ⟨hH, ?_, ?_⟩
  · rw [hJ]
    calc (P * J0 k k * P⁻¹)ᴴ * H * (P * J0 k k * P⁻¹)
        = (P⁻¹)ᴴ * ((J0 k k)ᴴ * (Pᴴ * H * P) * J0 k k) * P⁻¹ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (P⁻¹)ᴴ * Pᴴ * H * (P * P⁻¹) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = H := by rw [hQP, hPQ, Matrix.one_mul, Matrix.mul_one]
  · have e : (-I) • (H * Jfam k k P) = (P⁻¹)ᴴ * ((-I) • (Pᴴ * H * P * J0 k k)) * P⁻¹ := by
      rw [hJ, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc H * (P * J0 k k * P⁻¹) = (P⁻¹)ᴴ * Pᴴ * H * (P * J0 k k * P⁻¹) := by
            rw [hQP, Matrix.one_mul]
        _ = (P⁻¹)ᴴ * (Pᴴ * H * P * J0 k k) * P⁻¹ := by simp only [Matrix.mul_assoc]
    rw [e]
    refine h2.conjTranspose_mul_mul_same (Function.LeftInverse.injective (g := P.mulVec) fun x ↦ ?_)
    rw [mulVec_mulVec, hPQ, one_mulVec]

theorem cx_J : cx (Matrix.J (Fin k) ℝ) = fromBlocks 0 (-1) 1 0 := by
  ext (i | i) (j | j)
  · simp [cx, Matrix.J]
  · simp only [cx, Matrix.J, map_apply, fromBlocks_apply₁₂]
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  · simp only [cx, Matrix.J, map_apply, fromBlocks_apply₂₁]
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  · simp [cx, Matrix.J]

/-- The form of the seeds in the eigen-coordinates of the member `W`: block diagonal, with blocks
`W − Wᴴ` and `Wᴴ − W`. -/
theorem conjTranspose_mul_J_mul_weilP (W : Matrix (Fin k) (Fin k) ℂ) :
    (weilP W)ᴴ * cx (Matrix.J (Fin k) ℝ) * weilP W = fromBlocks (W - Wᴴ) 0 0 (Wᴴ - W) := by
  rw [cx_J, weilP, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_neg, conjTranspose_conjTranspose, conjTranspose_one, Matrix.mul_zero,
    Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg]
  congr 1 <;> abel

/-- **Every member of the family is polarised by `−i√d·Ω`.** -/
theorem isPolarisedBy_weilP {d : ℝ} (hd : 0 < d) {W : Matrix (Fin k) (Fin k) ℂ}
    (hW : W ∈ WeilHalfSpace k) : IsPolarisedBy (seedForm d k) (weilP W) := by
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hstar : star (-(I * (Real.sqrt d : ℂ))) = I * (Real.sqrt d : ℂ) := by
    simp [Complex.conj_ofReal]
  have hH : (seedForm d k).IsHermitian := by
    rw [IsHermitian, seedForm, conjTranspose_smul, cx_conjTranspose, ← cx_transpose, J_transpose,
      cx_neg', hstar, smul_neg, neg_smul]
  have hK : (weilP W)ᴴ * seedForm d k * weilP W =
      (-(I * (Real.sqrt d : ℂ))) • fromBlocks (W - Wᴴ) 0 0 (Wᴴ - W) := by
    rw [seedForm, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul_J_mul_weilP]
  have hJ0 : J0 k k = fromBlocks (I • (1 : Matrix (Fin k) (Fin k) ℂ)) 0 0 ((-I) • 1) :=
    J0_eq_fromBlocks
  have hJ0' : (J0 k k)ᴴ = fromBlocks ((-I) • (1 : Matrix (Fin k) (Fin k) ℂ)) 0 0 (I • 1) := by
    rw [hJ0, fromBlocks_conjTranspose]
    simp [conjTranspose_smul]
  refine isPolarisedBy_of_eigen (isUnit_det_weilP hW) hH ?_ ?_
  · rw [hK, hJ0', hJ0, Matrix.mul_smul, Matrix.smul_mul, fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, smul_smul, smul_zero]
    congr 1 <;> simp
  · have e : (-I) • ((weilP W)ᴴ * seedForm d k * weilP W * J0 k k) =
        fromBlocks (Real.sqrt d • ((-I) • (W - Wᴴ))) 0 0 (Real.sqrt d • ((-I) • (W - Wᴴ))) := by
      rw [hK, hJ0, Matrix.smul_mul, fromBlocks_multiply, smul_smul, fromBlocks_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add, smul_smul, smul_zero]
      congr 1
      · ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        linear_combination (I * (Real.sqrt d : ℂ) * (W - Wᴴ) i j) * I_sq
      · ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.real_smul]
        linear_combination (I * (Real.sqrt d : ℂ) * (W i j - Wᴴ i j)) * I_sq
    rw [e]
    have hW' : ((-I) • (W - Wᴴ)).PosDef := hW
    exact posDef_fromBlocks_diag (hW'.smul hsq) (hW'.smul hsq)

/-- The parameter space is convex. -/
theorem convex_weilHalfSpace : Convex ℝ (WeilHalfSpace k) := by
  rw [convex_iff_forall_pos]
  intro A hA B hB a b ha hb _
  have h : (-I) • ((a • A + b • B) - (a • A + b • B)ᴴ) =
      a • ((-I) • (A - Aᴴ)) + b • ((-I) • (B - Bᴴ)) := by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial]
    module
  change ((-I) • ((a • A + b • B) - (a • A + b • B)ᴴ)).PosDef
  rw [h]
  have hA' : ((-I) • (A - Aᴴ)).PosDef := hA
  have hB' : ((-I) • (B - Bᴴ)).PosDef := hB
  exact (hA'.smul ha).add (hB'.smul hb)

/-- **The family of Weil type is connected.** -/
theorem isPreconnected_weilFamily : IsPreconnected (weilFamily k) := by
  refine (convex_weilHalfSpace.isPreconnected).image _ (Continuous.continuousOn ?_)
  exact Continuous.matrix_fromBlocks (continuous_id.matrix_conjTranspose.neg) continuous_neg
    continuous_const continuous_const

/-- **The transport theorem on the family of Weil type.** For `K = ℚ(√−d)`, `d > 0`: if the two
Weil classes are algebraic at one seed `seedP Z₀` (the member `X × X̂`) and have semiregular
transport along the family, they are algebraic at every member `weilP W`. The family has dimension
`k²` and contains every seed; connectedness, invertibility, the polarisation and its rationality
are proved. What remains assumed is the seed and the transport. -/
theorem weil_algebraic_on_weilFamily {d : ℚ} (hd : 0 < d) (Z₀ : SiegelUpperHalfSpace (Fin k))
    {Alg : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ → Set (WClass k k)}
    (hseed : weilRe k k ∈ Alg (seedP Z₀) ∧ weilIm k k ∈ Alg (seedP Z₀))
    (hRe : SemiregularTransport d (seedForm d k) (weilFamily k) Alg (weilRe k k))
    (hIm : SemiregularTransport d (seedForm d k) (weilFamily k) Alg (weilIm k k))
    {W : Matrix (Fin k) (Fin k) ℂ} (hW : W ∈ WeilHalfSpace k) :
    weilRe k k ∈ Alg (weilP W) ∧ weilIm k k ∈ Alg (weilP W) :=
  weil_algebraic_of_seed Z₀ (by rintro _ ⟨V, hV, rfl⟩; exact isUnit_det_weilP hV)
    isPreconnected_weilFamily (seedFamily_subset_weilFamily ⟨Z₀, rfl⟩) (isKRational_seedForm hd)
    (by rintro _ ⟨V, hV, rfl⟩; exact isPolarisedBy_weilP (by exact_mod_cast hd) hV) hseed hRe hIm (weilP W)
    ⟨W, hW, rfl⟩

end TauTrack.WeilSeed
