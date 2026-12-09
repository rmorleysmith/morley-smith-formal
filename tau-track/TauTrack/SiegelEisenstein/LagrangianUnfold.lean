module

public import TauTrack.SiegelEisenstein.LagrangianCusp
public import TauTrack.RankinSelberg.CosetSum

/-!
# S3: unfolding the Hecke kernel over the cusp

The route to the spectral expansion of `K_{κ,n}(z, w) = Σ_{M prim, det M = n} L_M(z, w)^{−κ}` taken
here is Zagier's (1977): unfold over `Γ∞ \ SL(2, ℤ)` in `z`, so that the Petersson product with a
cusp form becomes a strip integral (Fourier coefficients in `x`, a Gamma integral in `y`), instead of
an integral over all of `ℍ` against a reproducing kernel. The strip machinery is the corpus's
(`RankinSelberg/Unfolding.lean`, `RankinSelberg/Identity.lean`), and Lipschitz's formula is Mathlib's
`EisensteinSeries.qExpansion_identity`.

* `seedSet n`: the primitive matrices of determinant `n` in Hermite form, `M₀₁ = 0`, `M₀₀ > 0`, for
  which `L_M(z, w) = M₀₀ z + M₁₁ w + M₁₀` is linear in `z`.
* `unfoldMap`, `unfoldEquiv`: **`(v, M') ↦ γ_vᵀ M'` is a bijection `Pairs × seedSet n ≃ primMats n`**,
  `γ_v = pairLift v` the corpus's lift of a coprime pair to `SL(2, ℤ)`. Surjective: `v = ±` the
  primitive vector along the second column of `M`, the sign making `M'₀₀ > 0`
  (`seed_entries`). Injective: `γ_vγ_u⁻¹` must be upper unipotent, so `v = u`.
* `seedKernel`, `heckeKernel_unfold`: **`K(z, w) = Σ_{(c, d) coprime} (cz + d)^{−κ} H(γ_{(c,d)} z, w)`**
  with the seed `H(z, w) = Σ_{M ∈ seedSet n} (M₀₀ z + M₁₁ w + M₁₀)^{−κ}`.

## Status (29 Nov 2026)

Done: the unfolding bijection and the unfolded kernel. Next (in order): the Fourier expansion of
`H` in `z` by Lipschitz, `H(z, w) = (−2πi)^κ/(κ − 1)! Σ_{ad = n, a > 0} a^{−κ}
Σ_{b mod a, (a, b, d) = 1} Σ_{m ≥ 1} m^{κ−1} e(m(z + (dw + b)/a))`; the strip integral
`⟨K(·, w), f⟩ = ∫_{strip} H(z, w) \overline{f(z)} y^κ dμ` (complex-valued unfolding, dominated by the
corpus's nonnegative one); the resulting Hecke eigenvalue; the eigenbasis expansion.
-/

@[expose] public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace TauTrack.Siegel

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row isCoprime_pair)

/-- **The seed set**: primitive matrices of determinant `n` in Hermite form, `M₀₁ = 0`, `M₀₀ > 0`;
their pairing `M₀₀ z + M₁₁ w + M₁₀` is linear in `z`. -/
def seedSet (n : ℤ) : Type := {M : primMats n // M.1 0 1 = 0 ∧ 0 < M.1 0 0}

theorem SL_entries (g : SL(2, ℤ)) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) = !![g 0 0, g 0 1; g 1 0, g 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem inv_entries (g : SL(2, ℤ)) :
    ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- The unfolding map `(v, M') ↦ γ_vᵀ M'`, `γ_v = pairLift v` with bottom row `v`. -/
noncomputable def unfoldMap (n : ℤ) (q : Pairs × seedSet n) : primMats n :=
  ⟨((pairLift q.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * q.2.1.1,
    mul_mem_primMats_left q.2.1.2 (transpose_inv' (pairLift q.1))
      (by rw [det_transpose]; exact (pairLift q.1).2)⟩

theorem unfoldMap_injective {n : ℤ} (hn : n ≠ 0) : Function.Injective (unfoldMap n) := by
  rintro ⟨v, M₁, h1, p1⟩ ⟨u, M₂, h2, p2⟩ h
  have hM := congrArg Subtype.val h
  simp only [unfoldMap] at hM
  set γv := pairLift v
  set γu := pairLift u
  set B : SL(2, ℤ) := γv * γu⁻¹
  -- `M₂ = Bᵀ M₁`
  have hB : M₂.1 = (B : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M₁.1 := by
    have := congrArg (fun A ↦ ((γu⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * A) hM
    simp only [← Matrix.mul_assoc, transpose_inv' γu, Matrix.one_mul] at this
    rw [← this, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
  have hdet1 := M₁.2.1
  rw [Matrix.det_fin_two, h1] at hdet1
  have h11 : M₁.1 1 1 ≠ 0 := fun h0 ↦ hn (by rw [← hdet1, h0]; ring)
  have e01 := congrArg (fun A ↦ A 0 1) hB
  have e00 := congrArg (fun A ↦ A 0 0) hB
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, h1] at e01 e00
  rw [h2] at e01
  have hB10 : B 1 0 = 0 := by
    have : B 1 0 * M₁.1 1 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h11
  rw [hB10, zero_mul, add_zero] at e00
  have hdB := det_SL B
  rw [hB10, mul_zero, sub_zero] at hdB
  have hB00 : B 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdB with h | h
    · exact h
    · exfalso; rw [h] at e00; linarith
  have hB11 : B 1 1 = 1 := by rw [hB00, one_mul] at hdB; exact hdB
  -- `γv = B γu` has the bottom row of `γu`
  have hrow : (γv : Matrix (Fin 2) (Fin 2) ℤ) 1 = (γu : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
    have : γv = B * γu := by simp [B]
    rw [this, Matrix.SpecialLinearGroup.coe_mul]
    funext j
    simp [Matrix.mul_apply, Fin.sum_univ_two, hB10, hB11]
  have hvu : v = u := Subtype.ext (by rw [← pairLift_row v, ← pairLift_row u]; exact hrow)
  subst hvu
  have hγ : γu = γv := rfl
  rw [hγ] at hM
  have : M₁.1 = M₂.1 := by
    have := congrArg (fun A ↦ ((γv⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * A) hM
    simpa only [← Matrix.mul_assoc, transpose_inv' γv, Matrix.one_mul] using this
  have e : M₁ = M₂ := Subtype.ext this
  subst e
  rfl

theorem pairLift_10 (v : Pairs) : (pairLift v : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (v : Fin 2 → ℤ) 0 :=
  congrFun (pairLift_row v) 0

theorem pairLift_11 (v : Pairs) : (pairLift v : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (v : Fin 2 → ℤ) 1 :=
  congrFun (pairLift_row v) 1

theorem seed_entries (v : Pairs) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ((((pairLift v)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M) 0 1 =
        (v : Fin 2 → ℤ) 1 * M 0 1 - (v : Fin 2 → ℤ) 0 * M 1 1 ∧
      ((((pairLift v)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M) 0 0 =
        (v : Fin 2 → ℤ) 1 * M 0 0 - (v : Fin 2 → ℤ) 0 * M 1 0 := by
  rw [inv_entries, ← pairLift_10, ← pairLift_11]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

theorem unfoldMap_surjective {n : ℤ} (hn : n ≠ 0) : Function.Surjective (unfoldMap n) := by
  intro M
  have hdet := M.2.1
  rw [Matrix.det_fin_two] at hdet
  have hcol : (![M.1 0 1, M.1 1 1] : Fin 2 → ℤ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp at h0 h1
    exact hn (by rw [← hdet, h0, h1]; ring)
  obtain ⟨pq, hpq, g, -, hg⟩ := exists_primitive_mul hcol
  have e01 : M.1 0 1 = g * pq 0 := by simpa using congrFun hg 0
  have e11 : M.1 1 1 = g * pq 1 := by simpa using congrFun hg 1
  -- the two candidate pairs `±pq`
  have key : ∀ v : Pairs, ((v : Fin 2 → ℤ) = pq ∨ (v : Fin 2 → ℤ) = -pq) →
      0 < (v : Fin 2 → ℤ) 1 * M.1 0 0 - (v : Fin 2 → ℤ) 0 * M.1 1 0 →
      ∃ q, unfoldMap n q = M := by
    intro v hv hpos
    set N := (((pairLift v)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ
    obtain ⟨h01, h00⟩ := seed_entries v M.1
    have hmem := mul_mem_primMats_left M.2 (transpose_inv (pairLift v))
      (by rw [det_transpose]; exact ((pairLift v)⁻¹).2)
    refine ⟨(v, ⟨⟨N * M.1, hmem⟩, ?_, ?_⟩), ?_⟩
    · show (N * M.1) 0 1 = 0
      rw [h01, e01, e11]
      rcases hv with hv | hv <;> rw [hv]
      · ring
      · simp only [Pi.neg_apply]; ring
    · show 0 < (N * M.1) 0 0
      rw [h00]; exact hpos
    · apply Subtype.ext
      show ((pairLift v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * (N * M.1) = M.1
      rw [← Matrix.mul_assoc, transpose_inv, Matrix.one_mul]
  have hcp : IsCoprime (pq 0) (pq 1) := hpq
  let vp : Pairs := ⟨pq, (EisensteinSeries.mem_gammaSet_one _).mpr hcp⟩
  let vm : Pairs := ⟨-pq, (EisensteinSeries.mem_gammaSet_one _).mpr (by exact hcp.neg_neg)⟩
  have ht : pq 1 * M.1 0 0 - pq 0 * M.1 1 0 ≠ 0 := by
    intro h0
    apply hn
    rw [← hdet, e01, e11]
    linear_combination g * h0
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · exact key vm (Or.inr rfl) (by simp [vm]; linarith)
  · exact key vp (Or.inl rfl) hpos

/-- The unfolding bijection `Pairs × seedSet n ≃ primMats n`. -/
noncomputable def unfoldEquiv {n : ℤ} (hn : n ≠ 0) : Pairs × seedSet n ≃ primMats n :=
  Equiv.ofBijective (unfoldMap n) ⟨unfoldMap_injective hn, unfoldMap_surjective hn⟩

/-- **The seed kernel** `H(z, w) = Σ_{M Hermite} (M₀₀ z + M₁₁ w + M₁₀)^{−κ}`, periodic in `z`. -/
noncomputable def seedKernel (κ : ℕ) (n : ℤ) (z w : ℂ) : ℂ :=
  ∑' M : seedSet n, pairM M.1.1 z w ^ (-(κ : ℤ))

/-- **The kernel unfolded over the cusp**: `K(z, w) = Σ_{(c, d) coprime} (cz + d)^{−κ} H(γ z, w)`,
`γ` with bottom row `(c, d)`. The `PSL(2, ℤ)/Γ∞` cosets are the pairs up to sign; the seed's sign
condition `M₀₀ > 0` absorbs the sign. -/
theorem heckeKernel_unfold {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (z w : ℍ) :
    heckeKernel κ (x ^ 2) z w = ∑' v : Pairs,
      (((pairLift v) 1 0 : ℂ) * z + (pairLift v) 1 1) ^ (-(κ : ℤ)) *
        seedKernel κ (x ^ 2) ((pairLift v • z : ℍ) : ℂ) w := by
  have hn : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  set e := unfoldEquiv hn
  set f : primMats (x ^ 2) → ℂ := fun M ↦ pairM M.1 z w ^ (-(κ : ℤ))
  have hf : Summable f := (summable_heckeKernel hκ hx z w).of_norm
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  have hterm : ∀ q : Pairs × seedSet (x ^ 2), f (e q) =
      (((pairLift q.1) 1 0 : ℂ) * z + (pairLift q.1) 1 1) ^ (-(κ : ℤ)) *
        pairM q.2.1.1 ((pairLift q.1 • z : ℍ) : ℂ) w ^ (-(κ : ℤ)) := by
    rintro ⟨v, M'⟩
    have hj := denom_SL_ne_zero (pairLift v) z
    have h := pairM_smul_left M'.1.1 (pairLift v) z w
    rw [eq_div_iff hj] at h
    show pairM (((pairLift v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M'.1.1) z w ^ (-(κ : ℤ)) = _
    rw [← h, mul_zpow, mul_comm]
  rw [heckeKernel_eq, ← e.tsum_eq]
  change ∑' q, (f ∘ e) q = _
  rw [hfe.tsum_prod' (fun v ↦ hfe.prod_factor v)]
  refine tsum_congr fun v ↦ ?_
  rw [seedKernel, ← tsum_mul_left]
  exact tsum_congr fun M' ↦ hterm (v, M')

end TauTrack.Siegel
