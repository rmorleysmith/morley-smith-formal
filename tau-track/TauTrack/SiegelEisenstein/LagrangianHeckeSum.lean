module

public import TauTrack.SiegelEisenstein.LagrangianHecke

/-!
# The non-split Plücker sum as a sum of Hecke kernels

`LagrangianHecke` sent a Plücker point of `Sp(4, ℤ)` with `x ≠ 0` to its Hecke matrix
`M = !![b, a; d, c]`, a primitive integral matrix of determinant `x²`, and showed the map onto. Here
we finish the classification and regroup the sum.

* `split_of_plX_eq_zero`, `mem_splitSet_iff`: **a point with `x = 0` is split**, so the split points
  `L₁ ⊕ L₂` are exactly `{x = 0}`. The proof: `det M = 0` and `M` primitive force `M = u vᵀ` with
  `u, v` primitive (`exists_outer_of_det_zero`), and `(u, v)` are the bottom rows of `γ₁, γ₂`.
* `fiberEquiv`: for `x ≠ 0`, **the fibre `{qx = x}` is in bijection with the primitive matrices of
  determinant `x²`**, the double coset `SL(2, ℤ) diag(1, x²) SL(2, ℤ)`.
* `heckeKernel κ n z w = Σ_{M prim, det M = n} (M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀)^{−κ}`. In Zagier's
  coordinates `(a, b, c, d) = (M₁₁, M₁₀, M₀₁, M₀₀)` this is `(c zw + d z + a w + b)^{−κ}` over
  `ad − bc = n`, the primitive part of the kernel `ω_n` of Zagier (1977).
* `hasSum_heat_kernel`: **for `k > 6`, the corrected `τ²` coefficient of the Plücker series is
  `Σ_{x ∈ ℤ} (k + 1)(2k − 1) x² K_{k+2, x²}(z, w)`.** The split points drop out because of `x²`.

## Status (29 Nov 2026)

Done: the classification `{x = 0} = split`, `{x ≠ 0} ≅ ⊔ₓ primitive det-`x²` matrices`, and the
regrouped `τ²` coefficient. The spectral expansion of `K_{κ,n}` is in `LagrangianSpectral`.
-/

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace TauTrack.Siegel
/-- A vector parallel to a primitive vector is an integral multiple of it. -/
theorem exists_mul_of_parallel {v r : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1))
    (h : r 0 * v 1 - r 1 * v 0 = 0) : ∃ t : ℤ, r = t • v := by
  obtain ⟨α, β, hab⟩ := hv
  refine ⟨α * r 0 + β * r 1, ?_⟩
  funext i; fin_cases i
  · simp; linear_combination (-(r 0)) * hab + β * h
  · simp; linear_combination (-(r 1)) * hab - α * h

/-- No prime divides both entries ⇒ coprime. -/
theorem isCoprime_of_no_prime {a b : ℤ} (h : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  exact h p hp ⟨(Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left a b),
    (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right a b)⟩

/-- A nonzero vector is a multiple of a primitive one. -/
theorem exists_primitive_mul {w : Fin 2 → ℤ} (hw : w ≠ 0) :
    ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧ ∃ g : ℤ, g ≠ 0 ∧ w = g • v := by
  have hg : 0 < Int.gcd (w 0) (w 1) := by
    rw [Int.gcd_pos_iff]
    by_contra h; push Not at h
    exact hw (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  obtain ⟨g, a, b, hg0, hab, ha, hb⟩ := Int.exists_gcd_one' hg
  refine ⟨![a, b], by simpa [Int.isCoprime_iff_gcd_eq_one] using hab, g, by exact_mod_cast hg0.ne', ?_⟩
  funext i; fin_cases i
  · simp [ha, mul_comm]
  · simp [hb, mul_comm]

/-- **A primitive integral matrix of rank one is an outer product of two primitive vectors.** -/
theorem exists_outer_of_det_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = 0)
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1 ∧ (p : ℤ) ∣ M 1 0 ∧
      (p : ℤ) ∣ M 1 1)) :
    ∃ u v : Fin 2 → ℤ, IsCoprime (u 0) (u 1) ∧ IsCoprime (v 0) (v 1) ∧
      ∀ i j, M i j = u i * v j := by
  rw [det_fin_two] at hdet
  -- a nonzero row
  have hM : M 0 ≠ 0 ∨ M 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hprim 2 Nat.prime_two
    simp [show M 0 0 = 0 from congrFun h.1 0, show M 0 1 = 0 from congrFun h.1 1,
      show M 1 0 = 0 from congrFun h.2 0, show M 1 1 = 0 from congrFun h.2 1]
  obtain ⟨w, hw, hpar0, hpar1⟩ : ∃ w : Fin 2 → ℤ, w ≠ 0 ∧ M 0 0 * w 1 - M 0 1 * w 0 = 0 ∧
      M 1 0 * w 1 - M 1 1 * w 0 = 0 := by
    rcases hM with h | h
    · exact ⟨M 0, h, by ring, by linear_combination -hdet⟩
    · exact ⟨M 1, h, by linear_combination hdet, by ring⟩
  obtain ⟨v, hv, g, hg0, rfl⟩ := exists_primitive_mul hw
  simp only [Pi.smul_apply, smul_eq_mul] at hpar0 hpar1
  have h0 : M 0 0 * v 1 - M 0 1 * v 0 = 0 := by
    have : g * (M 0 0 * v 1 - M 0 1 * v 0) = 0 := by linear_combination hpar0
    exact (mul_eq_zero.mp this).resolve_left hg0
  have h1 : M 1 0 * v 1 - M 1 1 * v 0 = 0 := by
    have : g * (M 1 0 * v 1 - M 1 1 * v 0) = 0 := by linear_combination hpar1
    exact (mul_eq_zero.mp this).resolve_left hg0
  obtain ⟨t0, ht0⟩ := exists_mul_of_parallel (r := M 0) hv h0
  obtain ⟨t1, ht1⟩ := exists_mul_of_parallel (r := M 1) hv h1
  have he : ∀ i j, M i j = ![t0, t1] i * v j := by
    intro i j; fin_cases i
    · simpa using congrFun ht0 j
    · simpa using congrFun ht1 j
  refine ⟨![t0, t1], v, isCoprime_of_no_prime fun p hp ⟨h0', h1'⟩ ↦ hprim p hp ?_, hv, he⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
  rw [he 0 0, he 0 1, he 1 0, he 1 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨dvd_mul_of_dvd_left h0' _, dvd_mul_of_dvd_left h0' _, dvd_mul_of_dvd_left h1' _,
    dvd_mul_of_dvd_left h1' _⟩

/-! ## The converse: `x = 0` means split -/

open EisensteinSeries in
/-- **A Lagrangian with `x = 0` is split**: its Plücker point is that of `L₁ ⊕ L₂` (the converse of
`pt5_splitSp`). -/
theorem split_of_plX_eq_zero (γ : symplecticGroup (Fin 2) ℤ) (h : plX γ = 0) :
    ∃ v₁ v₂ : gammaSet 1 1 0, plucker γ.1 = (splitPl v₁ v₂).1 := by
  have hdet : (heckeM γ).det = 0 := by rw [det_heckeM, h]; ring
  obtain ⟨u, v, hu, hv, huv⟩ := exists_outer_of_det_zero hdet (heckeM_prim γ)
  let v₁ : gammaSet 1 1 0 := ⟨![u 0, u 1], (mem_gammaSet_one _).mpr (by simpa using hu)⟩
  let v₂ : gammaSet 1 1 0 := ⟨![v 1, v 0], (mem_gammaSet_one _).mpr (by simpa using hv.symm)⟩
  refine ⟨v₁, v₂, plucker_eq_of_heckeM_eq ?_ ?_⟩
  · rw [h, plX, (pl2_splitSp _ _).2.1]
  · obtain ⟨h01, -, h03, h12, -, h23⟩ := pl2_splitSp (mkSL v₁) (mkSL v₂)
    have r1 := mkSL_row v₁; have r2 := mkSL_row v₂
    ext i j; fin_cases i <;> fin_cases j
    · rw [huv]; simp [heckeM, plB, h03, r1, r2, v₁, v₂]
    · rw [huv]; simp [heckeM, plA, h01, r1, r2, v₁, v₂]
    · rw [huv]; simp [heckeM, plD, h23, r1, r2, v₁, v₂]
    · rw [huv]; simp [heckeM, plC, h12, r1, r2, v₁, v₂]

/-- **The split points are exactly the Plücker points with `x = 0`.** -/
theorem mem_splitSet_iff (p : pluckerSet 2) : p ∈ splitSet ↔ qx p.1 = 0 := by
  constructor
  · rintro ⟨⟨v₁, v₂⟩, rfl⟩
    exact (pl2_splitSp (mkSL v₁) (mkSL v₂)).2.1
  · intro h
    obtain ⟨γ, hγ⟩ := p.2
    obtain ⟨v₁, v₂, e⟩ := split_of_plX_eq_zero γ (by rw [← h, ← hγ]; rfl)
    exact ⟨(v₁, v₂), Subtype.ext (e.symm.trans hγ)⟩

/-! ## Each fibre `x ≠ 0` is the set of primitive matrices of determinant `x²` -/

/-- Primitive integral `2 × 2` matrices (no prime divides every entry). -/
def IsPrimMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1 ∧ (p : ℤ) ∣ M 1 0 ∧ (p : ℤ) ∣ M 1 1)

/-- The primitive matrices of determinant `n`. -/
def primMats (n : ℤ) : Type := {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = n ∧ IsPrimMat M}

/-- The Hecke matrix of an index vector. -/
def heckeMp (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![qb p, qa p; qd p, qc p]

theorem heckeMp_plucker (γ : symplecticGroup (Fin 2) ℤ) : heckeMp (plucker γ.1) = heckeM γ := rfl

theorem heckeMp_mem (p : pluckerSet 2) : (heckeMp p.1).det = qx p.1 ^ 2 ∧ IsPrimMat (heckeMp p.1) := by
  obtain ⟨γ, hγ⟩ := p.2
  rw [← hγ, heckeMp_plucker]
  exact ⟨det_heckeM γ, heckeM_prim γ⟩

/-- **The fibre over `x ≠ 0` is in bijection with the primitive matrices of determinant `x²`**, the
Hecke double coset `SL(2, ℤ) diag(1, x²) SL(2, ℤ)`. -/
noncomputable def fiberEquiv {x : ℤ} (hx : x ≠ 0) :
    {p : pluckerSet 2 // qx p.1 = x} ≃ primMats (x ^ 2) :=
  Equiv.ofBijective (fun p ↦ ⟨heckeMp p.1.1, (heckeMp_mem p.1).1.trans (by rw [p.2]), (heckeMp_mem p.1).2⟩) <| by
    constructor
    · rintro ⟨⟨p, hp⟩, hpx⟩ ⟨⟨p', hp'⟩, hpx'⟩ h
      obtain ⟨γ, rfl⟩ := hp
      obtain ⟨γ', rfl⟩ := hp'
      have hM : heckeM γ = heckeM γ' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (plucker_eq_of_heckeM_eq (hpx.trans hpx'.symm) hM))
    · rintro ⟨M, hdet, hprim⟩
      obtain ⟨γ, hγx, hγM⟩ := heckeM_surj hx hdet hprim
      exact ⟨⟨⟨plucker γ.1, γ, rfl⟩, hγx⟩, Subtype.ext hγM⟩

/-- The pairing at `diag(z, w)` in terms of the Hecke matrix. -/
theorem Lfun_heckeMp (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (z w : ℂ) :
    Lfun p z 0 w = heckeMp p 0 1 * (z * w) + heckeMp p 0 0 * z + heckeMp p 1 1 * w +
      heckeMp p 1 0 := by
  simp [Lfun, heckeMp]

/-- **The Hecke kernel of weight `κ` and degree `n`**:
`K_{κ,n}(z, w) = Σ_{M prim, det M = n} (M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀)^{−κ}`. -/
noncomputable def heckeKernel (κ : ℕ) (n : ℤ) (z w : ℂ) : ℂ :=
  ∑' M : primMats n, ((M.1 0 1 : ℂ) * (z * w) + M.1 0 0 * z + M.1 1 1 * w + M.1 1 0) ^ (-(κ : ℤ))

/-- **The corrected `τ²` coefficient as a sum of Hecke kernels**: for `k > 6`,
`½ ∂_τ² E_k − (1/k) ∂_z ∂_w E_k = Σ_{x ∈ ℤ} (k + 1)(2k − 1) x² K_{k+2, x²}(z, w)` at `τ = 0`. -/
theorem hasSum_heat_kernel {k : ℕ} (hk : 6 < k) (z w : UpperHalfPlane) :
    HasSum (fun x : ℤ ↦ ((k : ℂ) + 1) * (2 * k - 1) * (x : ℂ) ^ 2 * heckeKernel (k + 2) (x ^ 2) z w)
      (deriv (deriv (fun τ ↦ holPl k z τ w)) 0 / 2 -
        (1 / k) * deriv (fun z' ↦ deriv (fun w' ↦ holPl k z' 0 w') w) z) := by
  have h := hasSum_heat hk z w
  set f : pluckerSet 2 → ℂ := fun p ↦
    ((k : ℂ) + 1) * (2 * k - 1) * (qx p.1 : ℂ) ^ 2 * Lfun p.1 z 0 w ^ (-(k : ℤ) - 2)
  have hs := ((Equiv.sigmaFiberEquiv fun p : pluckerSet 2 ↦ qx p.1).hasSum_iff.mpr h)
  refine (hs.sigma fun x ↦ (h.summable.subtype _).hasSum).congr_fun ?_
  intro x
  show _ = ∑' p : {p : pluckerSet 2 // qx p.1 = x}, f p
  by_cases hx : x = 0
  · subst hx
    simp only [f]
    rw [tsum_congr fun p : {p : pluckerSet 2 // qx p.1 = 0} ↦ by rw [p.2]]
    simp
  · rw [← (fiberEquiv hx).symm.tsum_eq, heckeKernel, ← tsum_mul_left]
    refine tsum_congr fun M ↦ ?_
    set p := (fiberEquiv hx).symm M
    have hM : heckeMp p.1.1 = M.1 := by
      have := (fiberEquiv hx).apply_symm_apply M
      exact congrArg Subtype.val this
    simp only [f, p.2, Lfun_heckeMp, hM]
    congr 1
    rw [show (-(k : ℤ) - 2) = -((k + 2 : ℕ) : ℤ) by push_cast; ring]

end TauTrack.Siegel
