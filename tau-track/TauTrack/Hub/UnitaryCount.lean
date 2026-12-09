module

public import TauTrack.Hub.SiegelCount

/-!
# Unitary Gaussian matrices in every genus: `#U_g(ℤ[i]) = 4^g · g!`

`ncard_unitary_two` (`SiegelStabiliser`) counts the 32 unitary `2 × 2` matrices over `ℤ[i]` by `decide`. Here
the count is proved for every finite index type `g`:

* `exists_eq_one_of_sum`: nonnegative integers with sum `1` are `1` once and `0` elsewhere;
* `row_unit`: a row of a unitary Gaussian matrix has exactly one nonzero entry, and it is a unit;
* `unitary_eq_monomial`: **every unitary Gaussian matrix is monomial**, `U_{ij} = [σ(i) = j]·u_i` with
  `σ` a permutation and `u_i ∈ {±1, ±i}`;
* `ncard_unitary`: **`#{U ∈ M_g(ℤ[i]) : UUᴴ = 1} = 4^g · g!`**;
* `ncard_stabiliser`: **`#{M ∈ Sp(2g, ℤ) : Q̃(M) = 0} = 4^g · g!`**, the automorphism group of `E_iᵍ` with its
  product polarisation (`μ₄ ≀ S_g`);
* `ncard_fibre`: **every fibre of `M ↦ (E, 𝒱)` on `Sp(2g, ℤ)` has `4^g · g!` elements.**

So `#{M ∈ Sp(2g, ℤ) : E(M) = E} = 4^g · g! · #{𝒱(M) : E(M) = E}` in every genus, and for a split energy
`E_a ⊕ E_b` the ratio of fibre sizes is `4^{a+b}(a+b)!/(4^a a! · 4^b b!) = C(a + b, a)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- The four units of `ℤ[i]`. -/
def unitS4 : Fin 4 → GaussianInt := ![1, -1, ⟨0, 1⟩, ⟨0, -1⟩]

theorem unitS4_injective : Function.Injective unitS4 := by decide

theorem unitS4_mul_star (k : Fin 4) : unitS4 k * star (unitS4 k) = 1 := by
  fin_cases k <;> decide

theorem unitS4_ne_zero (k : Fin 4) : unitS4 k ≠ 0 := by
  fin_cases k <;> decide

theorem exists_unitS4 {z : GaussianInt} (h : z * star z = 1) : ∃ k, unitS4 k = z := by
  obtain ⟨k, rfl⟩ := norm_le_one_of_add (z := z) (w := 0) (by rw [star_zero, mul_zero, add_zero]; exact h)
  fin_cases k
  · exact absurd h (by decide)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

/-- Nonnegative integers with sum `1`: one of them is `1`, the others `0`. -/
theorem exists_eq_one_of_sum {f : g → ℤ} (h0 : ∀ j, 0 ≤ f j) (h : ∑ j, f j = 1) :
    ∃ j, f j = 1 ∧ ∀ j', j' ≠ j → f j' = 0 := by
  have hpos : ∃ j, 0 < f j := by
    by_contra hc
    push Not at hc
    have : ∑ j, f j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hc j) (h0 j)
    omega
  obtain ⟨j, hj⟩ := hpos
  have hs := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
  have hr : 0 ≤ ∑ x ∈ Finset.univ.erase j, f x := Finset.sum_nonneg fun x _ => h0 x
  have hfj : f j = 1 := by omega
  refine ⟨j, hfj, fun j' hj' => ?_⟩
  have hz : ∑ x ∈ Finset.univ.erase j, f x = 0 := by omega
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => h0 x).1 hz j'
    (Finset.mem_erase.2 ⟨hj', Finset.mem_univ _⟩)

/-- **A row of a unitary Gaussian matrix has exactly one nonzero entry, a unit.** -/
theorem row_unit {U : Matrix g g GaussianInt} (hU : U * Uᴴ = 1) (i : g) :
    ∃ j, U i j * star (U i j) = 1 ∧ ∀ j', j' ≠ j → U i j' = 0 := by
  have h0 : (U * Uᴴ) i i = (1 : Matrix g g GaussianInt) i i := by rw [hU]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h0
  simp only [conjTranspose_apply] at h0
  have hn : ∑ j, (U i j).norm = 1 := by
    have : ((∑ j, (U i j).norm : ℤ) : GaussianInt) = 1 := by
      rw [Int.cast_sum]
      simp only [Zsqrtd.norm_eq_mul_conj]
      exact h0
    exact_mod_cast this
  obtain ⟨j, hj, hj'⟩ := exists_eq_one_of_sum (fun j => GaussianInt.norm_nonneg _) hn
  refine ⟨j, ?_, fun j' hne => GaussianInt.norm_eq_zero.1 (hj' j' hne)⟩
  rw [← Zsqrtd.norm_eq_mul_conj, hj, Int.cast_one]

/-- The monomial matrix `U_{ij} = [σ(i) = j]·u_i`. -/
def monomialU (σ : Equiv.Perm g) (u : g → Fin 4) : Matrix g g GaussianInt :=
  of fun i j => if σ i = j then unitS4 (u i) else 0

theorem monomialU_unitary (σ : Equiv.Perm g) (u : g → Fin 4) :
    monomialU σ u * (monomialU σ u)ᴴ = 1 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp only [monomialU, conjTranspose_apply, of_apply, Matrix.one_apply]
    by_cases h : i = k
    · subst h
      simp [unitS4_mul_star]
    · rw [ite_eq_right (σ.injective.ne (Ne.symm h)), ite_eq_right h, star_zero, mul_zero]
  · intro j _ hj
    simp only [monomialU, of_apply, ite_eq_right (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem monomialU_injective :
    Function.Injective (fun p : Equiv.Perm g × (g → Fin 4) => monomialU p.1 p.2) := by
  rintro ⟨σ, u⟩ ⟨σ', u'⟩ h
  simp only at h
  have e : ∀ i, monomialU σ u i (σ i) = monomialU σ' u' i (σ i) := fun i => by rw [h]
  have hσ : ∀ i, σ' i = σ i := by
    intro i
    have ei := e i
    simp only [monomialU, of_apply] at ei
    by_contra hne
    rw [ite_eq_right hne] at ei
    exact unitS4_ne_zero _ ei
  have hu : ∀ i, u i = u' i := by
    intro i
    have ei := e i
    simp only [monomialU, of_apply, hσ i] at ei
    exact unitS4_injective ei
  exact Prod.ext (Equiv.ext fun i => (hσ i).symm) (funext hu)

/-- **Every unitary Gaussian matrix is monomial with unit entries.** -/
theorem unitary_eq_monomialU {U : Matrix g g GaussianInt} (hU : U * Uᴴ = 1) :
    ∃ σ : Equiv.Perm g, ∃ u : g → Fin 4, monomialU σ u = U := by
  have hUc : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hU
  choose σ hσ1 hσ0 using row_unit hU
  have hne : ∀ i, U i (σ i) ≠ 0 := fun i h0 => by
    have := hσ1 i
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hinj : Function.Injective σ := by
    intro i i' h
    obtain ⟨i0, -, hi0⟩ := row_unit hUc (σ i)
    have a : ∀ k, Uᴴ (σ k) k ≠ 0 := fun k => by
      rw [conjTranspose_apply]
      exact fun h0 => hne k (star_eq_zero.1 h0)
    by_contra hii
    by_cases e : i = i0
    · subst e
      exact a i' (h ▸ hi0 i' (Ne.symm hii))
    · exact a i (hi0 i e)
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  choose u hu using fun i => exists_unitS4 (hσ1 i)
  refine ⟨τ, u, Matrix.ext fun i j => ?_⟩
  simp only [monomialU, of_apply, τ, Equiv.ofBijective_apply]
  split_ifs with h
  · rw [hu, h]
  · exact (hσ0 i j (Ne.symm h)).symm

/-- **`#U_g(ℤ[i]) = 4^g · g!`.** -/
theorem ncard_unitary :
    {U : Matrix g g GaussianInt | U * Uᴴ = 1}.ncard = 4 ^ Fintype.card g * (Fintype.card g).factorial := by
  have hset : {U : Matrix g g GaussianInt | U * Uᴴ = 1} =
      Set.range (fun p : Equiv.Perm g × (g → Fin 4) => monomialU p.1 p.2) := by
    ext U
    constructor
    · intro hU
      obtain ⟨σ, u, h⟩ := unitary_eq_monomialU hU
      exact ⟨(σ, u), h⟩
    · rintro ⟨⟨σ, u⟩, rfl⟩
      exact monomialU_unitary σ u
  rw [hset, Set.ncard_range_of_injective monomialU_injective, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, mul_comm]

/-- **`#{M ∈ Sp(2g, ℤ) : Q̃(M) = 0} = 4^g · g!`**: the automorphisms of `E_iᵍ` with its product
polarisation, `μ₄ ≀ S_g`. -/
theorem ncard_stabiliser :
    {M : Matrix (g ⊕ g) (g ⊕ g) ℤ | M ∈ symplecticGroup g ℤ ∧
      Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = 0}.ncard =
      4 ^ Fintype.card g * (Fintype.card g).factorial := by
  rw [← ncard_unitary]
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

/-- **Every fibre of `M ↦ (E, 𝒱)` on `Sp(2g, ℤ)` has `4^g · g!` elements.** Hence
`#{M ∈ Sp(2g, ℤ) : E(M) = E} = 4^g · g! · #{𝒱(M) : E(M) = E}`. -/
theorem ncard_fibre (γ : symplecticGroup g ℤ) :
    {M | M ∈ symplecticGroup g ℤ ∧ energyM M = energyM γ.1 ∧ VtM M = VtM γ.1}.ncard =
      4 ^ Fintype.card g * (Fintype.card g).factorial := by
  have hl : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  rw [fibre_eq_image, Set.ncard_image_of_injective _ ?_]
  · exact ncard_stabiliser
  · intro x y h
    have := congrArg ((γ⁻¹).1 * ·) h
    simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul] using this

/-- **Fibre sizes across a split `g = a + b`**: `#U_{a+b} = C(a + b, a) · #U_a · #U_b`. In genus three with
`3 = 2 + 1` the factor is `3`, so `N₃ = 3 N₂ N₁` on block energies. -/
theorem ncard_unitary_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    {U : Matrix (m ⊕ n) (m ⊕ n) GaussianInt | U * Uᴴ = 1}.ncard =
      (Fintype.card m + Fintype.card n).choose (Fintype.card m) *
        {U : Matrix m m GaussianInt | U * Uᴴ = 1}.ncard *
        {U : Matrix n n GaussianInt | U * Uᴴ = 1}.ncard := by
  rw [ncard_unitary, ncard_unitary, ncard_unitary, Fintype.card_sum,
    ← Nat.add_choose_mul_factorial_mul_factorial (Fintype.card m) (Fintype.card n), pow_add,
    Nat.choose_symm_add]
  ring

end TauTrack.Hub.SiegelCayley
