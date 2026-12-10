module

public import TauTrack.Hub.SiegelLinks

/-!
# The stabiliser of `iI₂` in `Sp(4, ℤ)` has 32 elements

`stabiliser_iff` (`SiegelLinks`) identifies `{M ∈ Sp(2g, ℤ) : Q̃(M) = 0}` with the unitary Gaussian
matrices `U = X + iY` (`M = (X Y; −Y X)`). For `g = 2`:

* `entry_mem` : an entry of a unitary Gaussian matrix lies in `{0, ±1, ±i}`;
* `ncard_unitary_two`: **there are 32 unitary `2 × 2` matrices over `ℤ[i]`** (the monomial matrices,
  `2!·4²`; counted by `decide` over entries in `{0, ±1, ±i}`);
* `ncard_stabiliser_two`: **`#{M ∈ Sp(4, ℤ) : Q̃(M) = 0} = 32`**, the automorphism group of
  `E_i × E_i` with its product polarisation.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

/-- The five Gaussian integers of norm at most one. -/
def S5 : Fin 5 → GaussianInt := ![0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩]

theorem S5_injective : Function.Injective S5 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [S5, Zsqrtd.ext_iff] at h)

/-- The unitarity test on index matrices. -/
def isUnitary (f : Fin 2 → Fin 2 → Fin 5) : Bool :=
  let u := fun i j => S5 (f i j)
  decide ((u 0 0 * star (u 0 0) + u 0 1 * star (u 0 1) = 1) ∧
    (u 1 0 * star (u 1 0) + u 1 1 * star (u 1 1) = 1) ∧
    (u 0 0 * star (u 1 0) + u 0 1 * star (u 1 1) = 0))

theorem card_isUnitary :
    (Finset.univ.filter fun f : Fin 2 → Fin 2 → Fin 5 => isUnitary f = true).card = 32 := by
  decide

theorem unitary_entries {U : Matrix (Fin 2) (Fin 2) GaussianInt} (hU : U * Uᴴ = 1) :
    U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1) = 1 ∧
      U 1 0 * star (U 1 0) + U 1 1 * star (U 1 1) = 1 ∧
      U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0 := by
  have h00 : (U * Uᴴ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 0 := by rw [hU]
  have h11 : (U * Uᴴ) 1 1 = (1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1 := by rw [hU]
  have h01 : (U * Uᴴ) 0 1 = (1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1 := by rw [hU]
  rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
    Matrix.one_apply_eq] at h00 h11
  rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  exact ⟨h00, h11, h01⟩

theorem norm_le_one_of_add {z w : GaussianInt} (h : z * star z + w * star w = 1) :
    ∃ k, S5 k = z := by
  have hre := congrArg Zsqrtd.re h
  simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at hre
  have a1 : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg w.re, sq_nonneg w.im]
  have a2 : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re, sq_nonneg w.re, sq_nonneg w.im]
  have a3 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have r1 : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> nlinarith
  have r2 : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
  obtain ⟨x, y⟩ := z
  simp only at r1 r2 a3
  obtain ⟨r1a, r1b⟩ := r1
  obtain ⟨r2a, r2b⟩ := r2
  interval_cases x <;> interval_cases y <;> simp at a3 <;>
    first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩

/-- **32 unitary `2 × 2` Gaussian matrices.** -/
theorem ncard_unitary_two : {U : Matrix (Fin 2) (Fin 2) GaussianInt | U * Uᴴ = 1}.ncard = 32 := by
  classical
  set g : (Fin 2 → Fin 2 → Fin 5) → Matrix (Fin 2) (Fin 2) GaussianInt := fun f => of fun i j => S5 (f i j)
  have hg : Function.Injective g := by
    intro f f' h
    funext i j
    exact S5_injective (congrFun (congrFun h i) j)
  have hU : ∀ f, (g f * (g f)ᴴ = 1 ↔ isUnitary f = true) := by
    intro f
    simp only [isUnitary, decide_eq_true_eq]
    constructor
    · intro h; exact unitary_entries h
    · rintro ⟨h1, h2, h3⟩
      have h3' : S5 (f 1 0) * star (S5 (f 0 0)) + S5 (f 1 1) * star (S5 (f 0 1)) = 0 := by
        have := congrArg star h3
        simpa [star_add, star_mul, star_star, mul_comm] using this
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply]
      simp only [g, of_apply]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      · rw [h1, Matrix.one_apply_eq]
      · rw [h3, Matrix.one_apply_ne (by decide)]
      · rw [h3', Matrix.one_apply_ne (by decide)]
      · rw [h2, Matrix.one_apply_eq]
  have hset : {U : Matrix (Fin 2) (Fin 2) GaussianInt | U * Uᴴ = 1} =
      ↑((Finset.univ.filter fun f => isUnitary f = true).image g) := by
    ext U
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := unitary_entries h
      have e : ∀ i j, ∃ k, S5 k = U i j := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact norm_le_one_of_add h1
        · exact norm_le_one_of_add (by rwa [add_comm] at h1)
        · exact norm_le_one_of_add h2
        · exact norm_le_one_of_add (by rwa [add_comm] at h2)
      choose f hf using e
      have hgf : g f = U := Matrix.ext fun i j => hf i j
      exact ⟨f, (hU f).1 (hgf ▸ h), hgf⟩
    · rintro ⟨f, hf, rfl⟩
      exact (hU f).2 hf
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hg, card_isUnitary]

/-- **The stabiliser of `iI₂` in `Sp(4, ℤ)` has 32 elements.** -/
theorem ncard_stabiliser_two :
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ | M ∈ symplecticGroup (Fin 2) ℤ ∧
      Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = 0}.ncard = 32 := by
  rw [← ncard_unitary_two]
  refine Set.ncard_congr (fun M _ => mk M.toBlocks₁₁ M.toBlocks₁₂) ?_ ?_ ?_
  · rintro M ⟨hM, hQ⟩
    rw [← fromBlocks_toBlocks M] at hM
    exact ((stabiliser_iff _ _ _ _).1 ⟨hM, hQ⟩).2.2
  · rintro M M' ⟨hM, hQ⟩ ⟨hM', hQ'⟩ h
    rw [← fromBlocks_toBlocks M] at hM
    rw [← fromBlocks_toBlocks M'] at hM'
    obtain ⟨hD, hC, -⟩ := (stabiliser_iff _ _ _ _).1 ⟨hM, hQ⟩
    obtain ⟨hD', hC', -⟩ := (stabiliser_iff _ _ _ _).1 ⟨hM', hQ'⟩
    obtain ⟨e1, e2⟩ := mk_inj.1 h
    rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks M', hD, hC, hD', hC', e1, e2]
  · intro U hU
    refine ⟨fromBlocks (U.map Zsqrtd.re) (U.map Zsqrtd.im) (-U.map Zsqrtd.im) (U.map Zsqrtd.re), ?_, ?_⟩
    · have hmk : mk (U.map Zsqrtd.re) (U.map Zsqrtd.im) = U :=
        Matrix.ext fun i j => Zsqrtd.ext rfl rfl
      obtain ⟨h1, h2⟩ := (stabiliser_iff _ _ _ _).2 ⟨rfl, rfl, hmk ▸ hU⟩
      refine ⟨h1, ?_⟩
      rw [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      exact h2
    · exact Matrix.ext fun i j => Zsqrtd.ext rfl rfl

end TauTrack.Hub.SiegelCayley
