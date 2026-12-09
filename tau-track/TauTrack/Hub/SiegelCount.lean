module

public import TauTrack.Hub.SiegelStabiliser

/-!
# Counting the frames of a given energy: the symmetric square root `𝒱 = P̃Q̃ᵀ`

For `M = (A B; C D) ∈ Sp(2g, ℤ)` with Cayley frame `P̃, Q̃` (`SiegelCayley`) and energy `E = Q̃Q̃ᴴ`, put
`𝒱 = P̃Q̃ᵀ` (`Vt`). This file proves:

* `transpose_relations`: from `Mᵀ ∈ Sp(2g, ℤ)`, `P̃ᴴP̃ − Q̃ᵀQ̄̃ = 4` and `P̃ᴴQ̃ = Q̃ᵀP̄̃`;
* `Vt_transpose`: **`𝒱` is symmetric**;
* `Vt_mul_conjTranspose`: **`𝒱𝒱ᴴ = E(E + 4)`**;
* `energy_mul_Vt`: **`E𝒱 = 𝒱Ē`**;
* `Vt_sub_conj_energy`: **`𝒱 ≡ Ē (mod 2)`**; `Vt_sub_energy`: **`𝒱 ≡ E (mod 2)`** (as `E ≡ Ē`,
  `sub_map_star`), the genus-two form of `v ≡ n (mod 2)`;
* `Vt_halve`: **if `E = 2E'` then `𝒱 = 2𝒱'` with `𝒱'𝒱'ᴴ = E'(E' + 2)`**: the parity condition is used up;
* `parity_criterion_two`: for `E = (a b; b̄ c)` in genus two, **`c·(b − b̄) ∈ 2·(b̄, c − a, b)`**, i.e.
  `c·Im b` lies in the Gaussian ideal `(b, b̄, c − a)`: a condition on `E` alone, necessary for `N(E) > 0`;
* `energy_Vt_commutator`: **`E𝒱 − 𝒱E = −2i·𝒱·Im E`**;
* `parity_class_relations`: for `𝒱 = E + 2W` symmetric with `E𝒱 = 𝒱Ē`, **`Wᵀ = W + i·Im E` and
  `EW = WĒ − iE·Im E`**: the parity criterion in every genus, linear in `W`;
* `norm_mod_four`: for any symmetric `𝒱 = E + 2W` with `E𝒱 = 𝒱Ē`, **`𝒱𝒱ᴴ ≡ E² ≡ E(E + 4) (mod 4)`**,
  with the quotient written out: parity forces the norm equation mod 4, in every genus;
* `Pt_gram`, `Qt_gram`: for the Gram matrix `S = MMᵀ`, **`P̃(S) = E + 2` and `Q̃(S) = 𝒱`**. So `(E, 𝒱)` is the
  Cayley frame of `S`, and `S` is the point `M(iI_g)` written as a positive symplectic matrix;
* `energy_Vt_eq_iff`: `(E, 𝒱)(M) = (E, 𝒱)(M')` exactly when `MMᵀ = M'M'ᵀ`;
* `orthogonal_iff_Qt_eq_zero`: for `k ∈ Sp(2g, ℤ)`, `kkᵀ = 1` exactly when `Q̃(k) = 0`;
* `fibre_eq_image`, `ncard_fibre_two`: **the fibre `{M' ∈ Sp(2g, ℤ) : (E, 𝒱)(M') = (E, 𝒱)(M)}` is the
  coset `M·U_g(ℤ[i])`; in genus two it has exactly 32 elements.**

Hence `#{M ∈ Sp(4, ℤ) : E(M) = E} = 32 · #{𝒱(M) : E(M) = E}`, and every `𝒱(M)` lies in
`{𝒱 ∈ Sym₂(ℤ[i]) : 𝒱𝒱ᴴ = E(E + 4), E𝒱 = 𝒱Ē, 𝒱 ≡ Ē (2)}`. In genus one `𝒱 = v` is a Gaussian integer with
`|v|² = n(n + 4)` and `v ≡ n (mod 2)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The symmetric square root `𝒱 = P̃Q̃ᵀ`. -/
def Vt (A B C D : Matrix n n ℤ) : Matrix n n GaussianInt := Pt A B C D * (Qt A B C D)ᵀ

theorem Pt_transpose (A B C D : Matrix n n ℤ) : Pt Aᵀ Cᵀ Bᵀ Dᵀ = (Pt A B C D)ᴴ := by
  rw [Pt, Pt, mk_conjTranspose, mk_inj, transpose_add, transpose_sub]
  exact ⟨rfl, by abel⟩

theorem Qt_transpose (A B C D : Matrix n n ℤ) : Qt Aᵀ Cᵀ Bᵀ Dᵀ = (Qt A B C D)ᵀ := by
  rw [Qt, Qt, mk_transpose, mk_inj, transpose_sub, transpose_neg, transpose_add]
  exact ⟨rfl, by abel⟩

theorem conjTranspose_map_star (X : Matrix n n GaussianInt) : (X.map star)ᴴ = Xᵀ :=
  Matrix.ext fun i j => by simp

theorem map_star_conjTranspose (X : Matrix n n GaussianInt) : Xᴴ.map star = Xᵀ :=
  Matrix.ext fun i j => by simp

theorem map_star_mul (X Y : Matrix n n GaussianInt) : (X * Y).map star = X.map star * Y.map star :=
  Matrix.ext fun i j => by simp [Matrix.mul_apply, star_sum]

/-- **The transposed relations**, from `Mᵀ ∈ Sp(2g, ℤ)`. -/
theorem transpose_relations (A B C D : Matrix n n ℤ)
    (hM : fromBlocks A B C D ∈ symplecticGroup n ℤ) :
    (Pt A B C D)ᴴ * Pt A B C D - (Qt A B C D)ᵀ * (Qt A B C D).map star = 4 ∧
      (Pt A B C D)ᴴ * Qt A B C D = (Qt A B C D)ᵀ * (Pt A B C D).map star := by
  have hT : fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ ∈ symplecticGroup n ℤ := by
    rw [← fromBlocks_transpose]; exact SymplecticGroup.transpose_mem hM
  obtain ⟨h1, h2⟩ := (cayley_relations_iff _ _ _ _).2 ((mem_symplecticGroup_iff _ _ _ _).1 hT)
  rw [Pt_transpose, Qt_transpose] at h1 h2
  rw [conjTranspose_conjTranspose] at h1
  exact ⟨h1, h2⟩

section Relations

variable {A B C D : Matrix n n ℤ} (hM : fromBlocks A B C D ∈ symplecticGroup n ℤ)
include hM

/-- **`𝒱` is symmetric.** -/
theorem Vt_transpose : (Vt A B C D)ᵀ = Vt A B C D := by
  obtain ⟨-, h⟩ := (cayley_relations_iff A B C D).2 ((mem_symplecticGroup_iff A B C D).1 hM)
  rw [Vt, transpose_mul, transpose_transpose, h]

/-- **`𝒱𝒱ᴴ = E(E + 4)`.** -/
theorem Vt_mul_conjTranspose :
    Vt A B C D * (Vt A B C D)ᴴ =
      Qt A B C D * (Qt A B C D)ᴴ * (Qt A B C D * (Qt A B C D)ᴴ + 4) := by
  obtain ⟨h1, -⟩ := (cayley_relations_iff A B C D).2 ((mem_symplecticGroup_iff A B C D).1 hM)
  obtain ⟨t1, -⟩ := transpose_relations A B C D hM
  set P := Pt A B C D
  set Q := Qt A B C D
  have hq : Qᵀ * Q.map star = Pᴴ * P - 4 := by rw [← t1]; abel
  have hp : P * Pᴴ = Q * Qᴴ + 4 := by rw [← h1]; abel
  have e : (Qᵀ)ᴴ = Q.map star := rfl
  calc Vt A B C D * (Vt A B C D)ᴴ = P * (Qᵀ * Q.map star) * Pᴴ := by
        rw [Vt, conjTranspose_mul, e]; simp only [Matrix.mul_assoc]; rfl
    _ = (P * Pᴴ) * (P * Pᴴ) - 4 * (P * Pᴴ) := by rw [hq]; noncomm_ring
    _ = _ := by rw [hp]; noncomm_ring

/-- **`E𝒱 = 𝒱Ē`.** -/
theorem energy_mul_Vt :
    Qt A B C D * (Qt A B C D)ᴴ * Vt A B C D =
      Vt A B C D * (Qt A B C D * (Qt A B C D)ᴴ).map star := by
  obtain ⟨-, h2⟩ := (cayley_relations_iff A B C D).2 ((mem_symplecticGroup_iff A B C D).1 hM)
  obtain ⟨-, t2⟩ := transpose_relations A B C D hM
  set P := Pt A B C D
  set Q := Qt A B C D
  have h3 : Qᴴ * P = Pᵀ * Q.map star := by
    have := congrArg conjTranspose t2
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_map_star,
      show (Qᵀ)ᴴ = Q.map star from rfl] at this
  rw [Vt, map_star_mul, map_star_conjTranspose]
  calc Q * Qᴴ * (P * Qᵀ) = Q * (Qᴴ * P) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = (Q * Pᵀ) * (Q.map star * Qᵀ) := by rw [h3]; simp only [Matrix.mul_assoc]
    _ = P * Qᵀ * (Q.map star * Qᵀ) := by rw [← h2]

end Relations

/-- **`𝒱 ≡ Ē (mod 2)`**: `𝒱 − Ē = 2(D − iC)Q̃ᵀ`. -/
theorem Vt_sub_conj_energy (A B C D : Matrix n n ℤ) :
    Vt A B C D - (Qt A B C D * (Qt A B C D)ᴴ).map star =
      (2 : GaussianInt) • (mk D (-C) * (Qt A B C D)ᵀ) := by
  rw [Vt, map_star_mul, map_star_conjTranspose, ← sub_mul, P_sub_conj_Q, smul_mul_assoc]

/-- A Gaussian matrix is congruent to its conjugate mod 2: `Z − Z̄ = 2i·Im Z`. -/
theorem sub_map_star (Z : Matrix n n GaussianInt) :
    Z - Z.map star = (2 : GaussianInt) • mk 0 (Z.map Zsqrtd.im) :=
  Matrix.ext fun i j => by
    refine Zsqrtd.ext ?_ ?_
    · simp [Matrix.sub_apply, Matrix.smul_apply]
    · simp [Matrix.sub_apply, Matrix.smul_apply]; ring

/-- **`𝒱 ≡ E (mod 2)`**: the parity condition, with `E` in place of `Ē`. In genus one, `v ≡ n (mod 2)`. -/
theorem Vt_sub_energy (A B C D : Matrix n n ℤ) :
    Vt A B C D - Qt A B C D * (Qt A B C D)ᴴ =
      (2 : GaussianInt) • (mk D (-C) * (Qt A B C D)ᵀ -
        mk 0 ((Qt A B C D * (Qt A B C D)ᴴ).map Zsqrtd.im)) := by
  rw [smul_sub, ← Vt_sub_conj_energy, ← sub_map_star]; abel

/-- **Halving.** If `E = 2E'`, then `𝒱 = 2𝒱'` with `𝒱'𝒱'ᴴ = E'(E' + 2)`: the parity condition is used up
and the shift `4` becomes `2`. -/
theorem Vt_halve {A B C D : Matrix n n ℤ} (hM : fromBlocks A B C D ∈ symplecticGroup n ℤ)
    {E' : Matrix n n GaussianInt} (hE : Qt A B C D * (Qt A B C D)ᴴ = (2 : GaussianInt) • E') :
    ∃ V' : Matrix n n GaussianInt, Vt A B C D = (2 : GaussianInt) • V' ∧ V' * V'ᴴ = E' * (E' + 2) := by
  set X := mk D (-C) * (Qt A B C D)ᵀ - mk 0 ((Qt A B C D * (Qt A B C D)ᴴ).map Zsqrtd.im)
  refine ⟨E' + X, ?_, ?_⟩
  · rw [smul_add, ← hE, ← Vt_sub_energy]; abel
  · have h := Vt_mul_conjTranspose hM
    have hV : Vt A B C D = (2 : GaussianInt) • (E' + X) := by
      rw [smul_add, ← hE, ← Vt_sub_energy]; abel
    rw [hV, hE] at h
    have h4 : (4 : Matrix n n GaussianInt) = (2 : GaussianInt) • (2 : Matrix n n GaussianInt) := by
      rw [two_smul]; norm_num
    apply smul_right_injective _ (two_ne_zero : (2 : GaussianInt) ≠ 0)
    apply smul_right_injective _ (two_ne_zero : (2 : GaussianInt) ≠ 0)
    simp only
    calc (2 : GaussianInt) • (2 : GaussianInt) • ((E' + X) * (E' + X)ᴴ)
        = ((2 : GaussianInt) • (E' + X)) * ((2 : GaussianInt) • (E' + X))ᴴ := by
          rw [conjTranspose_smul, smul_mul_smul_comm, smul_smul]; norm_num
      _ = _ := h
      _ = (2 : GaussianInt) • (2 : GaussianInt) • (E' * (E' + 2)) := by
          rw [h4, ← smul_add, smul_mul_smul_comm, smul_smul]

/-- **The parity criterion (genus two).** Write `E = (a b; b̄ c)`. For `M ∈ Sp(4, ℤ)`,
`c·(b − b̄) = 2(b̄X + (c − a)Y − bZ)` for some Gaussian integers `X, Y, Z`: the `(0,1)` entry of
`E𝒱 = 𝒱Ē` (`bz = b̄x + (c − a)y`) with `𝒱 = E + 2(X ⋆; Y Z)` (`Vt_sub_energy`, `Vt_transpose`). -/
theorem parity_criterion_two {A B C D : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : fromBlocks A B C D ∈ symplecticGroup (Fin 2) ℤ) :
    ∃ X Y Z : GaussianInt,
      (Qt A B C D * (Qt A B C D)ᴴ) 1 1 *
          ((Qt A B C D * (Qt A B C D)ᴴ) 0 1 - (Qt A B C D * (Qt A B C D)ᴴ) 1 0) =
        2 * ((Qt A B C D * (Qt A B C D)ᴴ) 1 0 * X +
          ((Qt A B C D * (Qt A B C D)ᴴ) 1 1 - (Qt A B C D * (Qt A B C D)ᴴ) 0 0) * Y -
          (Qt A B C D * (Qt A B C D)ᴴ) 0 1 * Z) := by
  set E := Qt A B C D * (Qt A B C D)ᴴ with hEdef
  set V := Vt A B C D
  set W := mk D (-C) * (Qt A B C D)ᵀ - mk 0 (E.map Zsqrtd.im)
  have hpar : V - E = (2 : GaussianInt) • W := Vt_sub_energy A B C D
  have hV : ∀ i j, V i j = E i j + 2 * W i j := by
    intro i j
    have := congrFun (congrFun hpar i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    linear_combination this
  have hsym : V 0 1 = V 1 0 := by
    have := congrFun (congrFun (Vt_transpose hM) 1) 0
    simpa [Matrix.transpose_apply] using this
  have hH := energy_isHermitian A B C D
  have h10 : star (E 0 1) = E 1 0 := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h11 : star (E 1 1) = E 1 1 := by
    have := congrFun (congrFun hH 1) 1
    simpa [Matrix.conjTranspose_apply] using this
  have hc : (E * V) 0 1 = (V * E.map star) 0 1 := congrFun (congrFun (energy_mul_Vt hM) 0) 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.map_apply, h10, h11] at hc
  refine ⟨W 0 0, W 1 0, W 1 1, ?_⟩
  rw [hV 0 0, hV 1 1, hsym, hV 1 0] at hc
  linear_combination hc

/-- **The commutator of the pair `(E, 𝒱)`**: `E𝒱 − 𝒱E = −2i·𝒱·Im E`. It is controlled by the
cross-coupling `Im E` alone. -/
theorem energy_Vt_commutator {A B C D : Matrix n n ℤ} (hM : fromBlocks A B C D ∈ symplecticGroup n ℤ) :
    Qt A B C D * (Qt A B C D)ᴴ * Vt A B C D - Vt A B C D * (Qt A B C D * (Qt A B C D)ᴴ) =
      -((2 : GaussianInt) • (Vt A B C D * mk 0 ((Qt A B C D * (Qt A B C D)ᴴ).map Zsqrtd.im))) := by
  rw [energy_mul_Vt hM, ← Matrix.mul_sub, ← neg_sub, Matrix.mul_neg, sub_map_star, Matrix.mul_smul]

/-! ### `(E, 𝒱)` is the Cayley frame of the Gram matrix `S = MMᵀ` -/

/-- The Gram matrix `S = MMᵀ` in blocks. -/
def gramBlocks (A B C D : Matrix n n ℤ) :
    Matrix n n ℤ × Matrix n n ℤ × Matrix n n ℤ × Matrix n n ℤ :=
  (A * Aᵀ + B * Bᵀ, A * Cᵀ + B * Dᵀ, C * Aᵀ + D * Bᵀ, C * Cᵀ + D * Dᵀ)

theorem two_smul_cancel {X Y : Matrix n n GaussianInt}
    (h : (2 : GaussianInt) • X = (2 : GaussianInt) • Y) : X = Y :=
  smul_right_injective _ (two_ne_zero : (2 : GaussianInt) ≠ 0) h

/-- **The parity class in every genus.** Let `E` be Hermitian and `𝒱` symmetric with `E𝒱 = 𝒱Ē` and
`𝒱 = E + 2W`. Then `Wᵀ = W + JE` and `EW = W(E − 2JE) − E·JE`, with `JZ = i·Im Z`. These are linear
equations for `W` over `ℤ[i]` with coefficients from `E` alone: **the parity criterion in genus `g`**
(in genus two it is `parity_criterion_two`). -/
theorem parity_class_relations {E V W : Matrix n n GaussianInt} (hE : Eᴴ = E) (hV : Vᵀ = V)
    (hc : E * V = V * E.map star) (hW : V - E = (2 : GaussianInt) • W) :
    Wᵀ = W + mk 0 (E.map Zsqrtd.im) ∧
      E * W = W * (E - (2 : GaussianInt) • mk 0 (E.map Zsqrtd.im)) - E * mk 0 (E.map Zsqrtd.im) := by
  set JE := mk 0 (E.map Zsqrtd.im)
  have hVE : V = E + (2 : GaussianInt) • W := by rw [← hW]; abel
  have hEt : Eᵀ = E.map star := by rw [← map_star_conjTranspose, hE]
  have hEbar : E.map star = E - (2 : GaussianInt) • JE := by rw [← sub_map_star]; abel
  refine ⟨?_, ?_⟩
  · apply two_smul_cancel
    have h := hV
    rw [hVE, transpose_add, transpose_smul, hEt, hEbar] at h
    rw [smul_add]
    calc (2 : GaussianInt) • Wᵀ = E + (2 : GaussianInt) • W - (E - (2 : GaussianInt) • JE) := by
          rw [← h]; abel
      _ = _ := by abel
  · apply two_smul_cancel
    have h := hc
    rw [hVE, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, hEbar,
      Matrix.mul_sub E E, mul_smul_comm] at h
    calc (2 : GaussianInt) • (E * W) = (E * E + (2 : GaussianInt) • (E * W)) - E * E := by abel
      _ = _ := by rw [h, smul_sub]; abel

/-- **Parity forces the norm equation mod 4** (every genus). Let `E` be Hermitian and `𝒱` symmetric with
`E𝒱 = 𝒱Ē` and `𝒱 = E + 2W` (the parity class). Then
`𝒱𝒱ᴴ = E² + 4(WE − W·JE − E·JE − E·JW + WWᴴ)`, with `JZ = i·Im Z`. So `𝒱𝒱ᴴ ≡ E² ≡ E(E + 4) (mod 4)`
for **every** parity-compatible `𝒱`, not only for those of a frame. In the field picture
(`CS-FRAMES` §11.9) this is `N(w₀) ≡ m (mod 4)` for every good `w₀`, the input for Hensel's lemma at 2. -/
theorem norm_mod_four {E V W : Matrix n n GaussianInt} (hE : Eᴴ = E) (hV : Vᵀ = V)
    (hc : E * V = V * E.map star) (hW : V - E = (2 : GaussianInt) • W) :
    V * Vᴴ - E * E = (4 : GaussianInt) •
      (W * E - W * mk 0 (E.map Zsqrtd.im) - E * mk 0 (E.map Zsqrtd.im) -
        E * mk 0 (W.map Zsqrtd.im) + W * Wᴴ) := by
  set JE := mk 0 (E.map Zsqrtd.im)
  set JW := mk 0 (W.map Zsqrtd.im)
  have hVE : V = E + (2 : GaussianInt) • W := by rw [← hW]; abel
  have hEbar : E.map star = E - (2 : GaussianInt) • JE := by rw [← sub_map_star]; abel
  obtain ⟨hWt, hEW⟩ := parity_class_relations hE hV hc hW
  have hWbar : W.map star = W - (2 : GaussianInt) • JW := by rw [← sub_map_star]; abel
  have hJE : JE.map star = -JE := by
    simp only [JE, mk_map_star]
    exact Matrix.ext fun i j => Zsqrtd.ext (by simp) (by simp)
  -- `Wᴴ = W − 2·JW − JE`
  have hWH : Wᴴ = W - (2 : GaussianInt) • JW - JE := by
    have : Wᴴ = (Wᵀ).map star := Matrix.ext fun i j => by simp
    rw [this, hWt, Matrix.map_add, hWbar, hJE]
    · abel
    · simp
  have hVH : (E + (2 : GaussianInt) • W)ᴴ = E + (2 : GaussianInt) • Wᴴ := by
    rw [conjTranspose_add, conjTranspose_smul, hE]; congr 1
  rw [hVE, hVH, hWH]
  have hEW0 : E * W - (W * (E - (2 : GaussianInt) • JE) - E * JE) = 0 := sub_eq_zero.mpr hEW
  rw [← sub_eq_zero]
  have key : (E + (2 : GaussianInt) • W) * (E + (2 : GaussianInt) •
      (W - (2 : GaussianInt) • JW - JE)) - E * E -
      (4 : GaussianInt) • (W * E - W * JE - E * JE - E * JW +
        W * (W - (2 : GaussianInt) • JW - JE)) =
      (2 : GaussianInt) • (E * W - (W * (E - (2 : GaussianInt) • JE) - E * JE)) := by
    simp only [ofNat_smul_eq_nsmul GaussianInt]
    noncomm_ring
  rw [key, hEW0, smul_zero]

section Gram

variable {A B C D : Matrix n n ℤ} (hM : fromBlocks A B C D ∈ symplecticGroup n ℤ)
include hM

/-- **`P̃(MMᵀ) = E + 2`.** -/
theorem Pt_gram :
    Pt (A * Aᵀ + B * Bᵀ) (A * Cᵀ + B * Dᵀ) (C * Aᵀ + D * Bᵀ) (C * Cᵀ + D * Dᵀ) =
      Qt A B C D * (Qt A B C D)ᴴ + 2 := by
  obtain ⟨h1, -⟩ := (cayley_relations_iff A B C D).2 ((mem_symplecticGroup_iff A B C D).1 hM)
  apply two_smul_cancel
  have hp : Pt A B C D * (Pt A B C D)ᴴ = Qt A B C D * (Qt A B C D)ᴴ + 4 := by rw [← h1]; abel
  rw [P_mul A B C D Aᵀ Cᵀ Bᵀ Dᵀ, Pt_transpose, Qt_transpose,
    show ((Qt A B C D)ᵀ).map star = (Qt A B C D)ᴴ from rfl, two_smul, hp]
  have : (4 : Matrix n n GaussianInt) = 2 + 2 := by norm_num
  rw [this]; abel

/-- **`Q̃(MMᵀ) = 𝒱`.** -/
theorem Qt_gram :
    Qt (A * Aᵀ + B * Bᵀ) (A * Cᵀ + B * Dᵀ) (C * Aᵀ + D * Bᵀ) (C * Cᵀ + D * Dᵀ) = Vt A B C D := by
  obtain ⟨-, h2⟩ := (cayley_relations_iff A B C D).2 ((mem_symplecticGroup_iff A B C D).1 hM)
  apply two_smul_cancel
  rw [Q_mul A B C D Aᵀ Cᵀ Bᵀ Dᵀ, Pt_transpose, Qt_transpose, map_star_conjTranspose, ← h2, Vt,
    two_smul]

end Gram

/-- **`(E, 𝒱)` determines `S = MMᵀ`, and conversely.** -/
theorem energy_Vt_eq_iff {A B C D A' B' C' D' : Matrix n n ℤ}
    (hM : fromBlocks A B C D ∈ symplecticGroup n ℤ)
    (hM' : fromBlocks A' B' C' D' ∈ symplecticGroup n ℤ) :
    (Qt A B C D * (Qt A B C D)ᴴ = Qt A' B' C' D' * (Qt A' B' C' D')ᴴ ∧
        Vt A B C D = Vt A' B' C' D') ↔
      fromBlocks A B C D * (fromBlocks A B C D)ᵀ = fromBlocks A' B' C' D' * (fromBlocks A' B' C' D')ᵀ := by
  rw [gram_fromBlocks, gram_fromBlocks]
  constructor
  · rintro ⟨hE, hV⟩
    have hP : Pt (A * Aᵀ + B * Bᵀ) (A * Cᵀ + B * Dᵀ) (C * Aᵀ + D * Bᵀ) (C * Cᵀ + D * Dᵀ) =
        Pt (A' * A'ᵀ + B' * B'ᵀ) (A' * C'ᵀ + B' * D'ᵀ) (C' * A'ᵀ + D' * B'ᵀ) (C' * C'ᵀ + D' * D'ᵀ) := by
      rw [Pt_gram hM, Pt_gram hM', hE]
    have hQ : Qt (A * Aᵀ + B * Bᵀ) (A * Cᵀ + B * Dᵀ) (C * Aᵀ + D * Bᵀ) (C * Cᵀ + D * Dᵀ) =
        Qt (A' * A'ᵀ + B' * B'ᵀ) (A' * C'ᵀ + B' * D'ᵀ) (C' * A'ᵀ + D' * B'ᵀ) (C' * C'ᵀ + D' * D'ᵀ) := by
      rw [Qt_gram hM, Qt_gram hM', hV]
    obtain ⟨e1, e2, e3, e4⟩ := cayley_injective hP hQ
    rw [e1, e2, e3, e4]
  · intro h
    obtain ⟨e1, e2, e3, e4⟩ := Matrix.fromBlocks_inj.1 h
    have hP := Pt_gram hM
    have hQ := Qt_gram hM
    rw [e1, e2, e3, e4, Pt_gram hM'] at hP
    rw [e1, e2, e3, e4, Qt_gram hM'] at hQ
    exact ⟨(add_right_cancel hP).symm, hQ.symm⟩

/-! ### Orthogonal symplectic matrices are the stabiliser -/

/-- **For `k ∈ Sp(2g, ℤ)`, `kkᵀ = 1` exactly when `Q̃(k) = 0`.** -/
theorem orthogonal_iff_Qt_eq_zero {A B C D : Matrix n n ℤ}
    (hM : fromBlocks A B C D ∈ symplecticGroup n ℤ) :
    fromBlocks A B C D * (fromBlocks A B C D)ᵀ = 1 ↔ Qt A B C D = 0 := by
  constructor
  · intro h
    set k := fromBlocks A B C D
    have hJ : k * Matrix.J n ℤ * kᵀ = Matrix.J n ℤ := SymplecticGroup.mem_iff.1 hM
    have hk : kᵀ * k = 1 := mul_eq_one_comm.1 h
    have hc : k * Matrix.J n ℤ = Matrix.J n ℤ * k := by
      calc k * Matrix.J n ℤ = k * Matrix.J n ℤ * (kᵀ * k) := by rw [hk, Matrix.mul_one]
        _ = Matrix.J n ℤ * k := by rw [← Matrix.mul_assoc, hJ]
    simp only [k, Matrix.J, fromBlocks_multiply] at hc
    simp only [mul_zero, mul_neg, mul_one, zero_add, add_zero, zero_mul, neg_mul, one_mul] at hc
    obtain ⟨c1, c2, -, -⟩ := Matrix.fromBlocks_inj.1 hc
    rw [Qt, mk_zero, mk_inj]
    constructor
    · rw [neg_inj.1 c2, sub_self]
    · rw [c1, neg_add_cancel, neg_zero]
  · intro hQ
    have h0 : Qt A B C D * (Qt A B C D)ᴴ = Qt (1 : Matrix n n ℤ) 0 0 1 * (Qt (1 : Matrix n n ℤ) 0 0 1)ᴴ ∧
        Vt A B C D = Vt (1 : Matrix n n ℤ) 0 0 1 := by
      have e : Qt (1 : Matrix n n ℤ) 0 0 1 = 0 := by rw [Qt, mk_zero, mk_inj]; simp
      rw [Vt, Vt, hQ, e]; simp
    have h1 : fromBlocks (1 : Matrix n n ℤ) 0 0 1 ∈ symplecticGroup n ℤ := by
      rw [fromBlocks_one]; exact (symplecticGroup n ℤ).one_mem
    rw [(energy_Vt_eq_iff hM h1).1 h0, fromBlocks_one, transpose_one, Matrix.mul_one]

/-! ### The fibres of `M ↦ (E, 𝒱)` -/

/-- The energy of a symplectic matrix, read off its blocks. -/
def energyM (M : Matrix (n ⊕ n) (n ⊕ n) ℤ) : Matrix n n GaussianInt :=
  Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
    (Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)ᴴ

/-- `𝒱` of a symplectic matrix, read off its blocks. -/
def VtM (M : Matrix (n ⊕ n) (n ⊕ n) ℤ) : Matrix n n GaussianInt :=
  Vt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂

theorem energyM_VtM_eq_iff {M M' : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hM : M ∈ symplecticGroup n ℤ)
    (hM' : M' ∈ symplecticGroup n ℤ) :
    (energyM M = energyM M' ∧ VtM M = VtM M') ↔ M * Mᵀ = M' * M'ᵀ := by
  rw [← fromBlocks_toBlocks M] at hM
  rw [← fromBlocks_toBlocks M'] at hM'
  have h := energy_Vt_eq_iff hM hM'
  rwa [fromBlocks_toBlocks, fromBlocks_toBlocks] at h

theorem orthogonal_iff_Qt_eq_zero' {k : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hk : k ∈ symplecticGroup n ℤ) :
    k * kᵀ = 1 ↔ Qt k.toBlocks₁₁ k.toBlocks₁₂ k.toBlocks₂₁ k.toBlocks₂₂ = 0 := by
  rw [← fromBlocks_toBlocks k] at hk
  have h := orthogonal_iff_Qt_eq_zero hk
  rwa [fromBlocks_toBlocks] at h

/-- **The fibre of `M ↦ (E, 𝒱)` through `γ` is the coset `γ · U_g(ℤ[i])`.** -/
theorem fibre_eq_image (γ : symplecticGroup n ℤ) :
    {M | M ∈ symplecticGroup n ℤ ∧ energyM M = energyM γ.1 ∧ VtM M = VtM γ.1} =
      (γ.1 * ·) '' {k | k ∈ symplecticGroup n ℤ ∧
        Qt k.toBlocks₁₁ k.toBlocks₁₂ k.toBlocks₂₁ k.toBlocks₂₂ = 0} := by
  have hl : (γ⁻¹).1 * γ.1 = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel γ)
  have hr : γ.1 * (γ⁻¹).1 = 1 := by
    exact congrArg Subtype.val (mul_inv_cancel γ)
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hM, hE, hV⟩
    have hS := (energyM_VtM_eq_iff hM γ.2).1 ⟨hE, hV⟩
    have hk : (γ⁻¹).1 * M ∈ symplecticGroup n ℤ := (symplecticGroup n ℤ).mul_mem (γ⁻¹).2 hM
    refine ⟨(γ⁻¹).1 * M, ⟨hk, (orthogonal_iff_Qt_eq_zero' hk).1 ?_⟩, ?_⟩
    · calc (γ⁻¹).1 * M * ((γ⁻¹).1 * M)ᵀ = (γ⁻¹).1 * (M * Mᵀ) * ((γ⁻¹).1)ᵀ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = ((γ⁻¹).1 * γ.1) * ((γ⁻¹).1 * γ.1)ᵀ := by
            rw [hS, transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hl, transpose_one, Matrix.mul_one]
    · rw [← Matrix.mul_assoc, hr, Matrix.one_mul]
  · rintro ⟨k, ⟨hk, hQ⟩, rfl⟩
    have hM : γ.1 * k ∈ symplecticGroup n ℤ := (symplecticGroup n ℤ).mul_mem γ.2 hk
    refine ⟨hM, (energyM_VtM_eq_iff hM γ.2).2 ?_⟩
    have ho := (orthogonal_iff_Qt_eq_zero' hk).2 hQ
    calc γ.1 * k * (γ.1 * k)ᵀ = γ.1 * (k * kᵀ) * γ.1ᵀ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = γ.1 * γ.1ᵀ := by rw [ho, Matrix.mul_one]

/-- **Genus two: every fibre of `M ↦ (E, 𝒱)` on `Sp(4, ℤ)` has exactly 32 elements.** Hence
`#{M ∈ Sp(4, ℤ) : E(M) = E} = 32 · #{𝒱(M) : M ∈ Sp(4, ℤ), E(M) = E}`. -/
theorem ncard_fibre_two (γ : symplecticGroup (Fin 2) ℤ) :
    {M | M ∈ symplecticGroup (Fin 2) ℤ ∧ energyM M = energyM γ.1 ∧ VtM M = VtM γ.1}.ncard = 32 := by
  have hl : (γ⁻¹).1 * γ.1 = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel γ)
  rw [fibre_eq_image, Set.ncard_image_of_injective _ ?_]
  · exact ncard_stabiliser_two
  · intro x y h
    have := congrArg ((γ⁻¹).1 * ·) h
    simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul] using this

end TauTrack.Hub.SiegelCayley
