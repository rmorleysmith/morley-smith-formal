module

public import TauTrack.Hub.SiegelCount

/-!
# Frames of block energies, in every genus

A *frame* of an energy `E ∈ Herm_g(ℤ[i])` is a `𝒱 ∈ M_g(ℤ[i])` with `𝒱ᵀ = 𝒱`, `E𝒱 = 𝒱Ē`,
`𝒱𝒱ᴴ = E(E + 4)` and `𝒱 ≡ E (mod 2)` (`IsFrame`); every `M ∈ Sp(2g, ℤ)` gives one (`isFrame_Vt`). Genus
one sits in genus two, and genus two in genus three, through block energies `E_a ⊕ E_b`. This file proves:

* `aeval_mul_of_intertwine`: if `AX = XB` then `p(A)X = Xp(B)` for every polynomial `p`;
* `intertwine_eq_zero` (**Sylvester**): over a domain, `AX = XB` and `det χ_A(B) ≠ 0` force `X = 0`;
* `isFrame_fromBlocks_iff`: a block-diagonal `𝒱_a ⊕ 𝒱_b` is a frame of `E_a ⊕ E_b` exactly when each block
  is a frame;
* `isFrame_eq_fromBlocks`: **if `E_a` and `E_b` share no eigenvalue (`det χ_{E_a}(Ē_b) ≠ 0`), every frame of
  `E_a ⊕ E_b` is block diagonal**;
* `frames_fromBlocks`, `ncard_frames_fromBlocks`: **the frames of `E_a ⊕ E_b` are the products, and
  `#𝒱(E_a ⊕ E_b) = #𝒱(E_a)·#𝒱(E_b)`**; `ncard_frames_fromBlocks_scalar`: the case `E_b = k·1`, `k ∉ spec E_a`;
* `unit_smul_frame_eqs`, `parity_unit_orbit`, `parity_unit_orbit_diag`: units `u ∈ μ₄` act on the first three
  equations; **if both `𝒱` and `i𝒱` satisfy the parity then `E ≡ 0 (mod 1 + i)`**, so with an odd diagonal
  entry of `E` the parity keeps exactly the pair `±𝒱` of each orbit `μ₄𝒱`;
* `mem_symplecticGroup_blocks`, `Pt_blocks`, `Qt_blocks`, `energy_blocks`, `Vt_blocks`: the block embedding
  `Sp(2a, ℤ) × Sp(2b, ℤ) → Sp(2(a + b), ℤ)` (Witt's restriction, Garrett's pullback on the group side)
  carries energies and frames to block sums;
* `fromBlocks_mem_realFrames`, `realFrames_fromBlocks_between`: realised frames of the blocks give realised
  frames of `E_a ⊕ E_b`, and, with no common eigenvalue, every realised frame of `E_a ⊕ E_b` is a product of
  frames of the blocks.

With `UnitaryCount` (`#U_g(ℤ[i]) = 4^g·g!`, `ncard_unitary_sum`) this gives `N_{a+b}(E_a ⊕ E_b) =
C(a + b, a)·N_a(E_a)·N_b(E_b)` whenever every frame of each block is realised; in genus three, `N₃ = 3N₂N₁`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix Polynomial

section Intertwine

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

theorem pow_mul_of_intertwine {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R}
    (h : A * X = X * B) (k : ℕ) : A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

theorem aeval_mul_of_intertwine {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R}
    (h : A * X = X * B) (q : R[X]) : aeval A q * X = X * aeval B q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, Matrix.one_mul, Matrix.smul_mul,
      pow_mul_of_intertwine h, Matrix.mul_smul]

/-- **Sylvester's lemma.** If `AX = XB` and `det χ_A(B) ≠ 0` (no common eigenvalue), then `X = 0`. -/
theorem intertwine_eq_zero [IsDomain R] {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R}
    (h : A * X = X * B) (hAB : (aeval B A.charpoly).det ≠ 0) : X = 0 := by
  have h0 : X * aeval B A.charpoly = 0 := by
    rw [← aeval_mul_of_intertwine h, aeval_self_charpoly, Matrix.zero_mul]
  have h1 : (aeval B A.charpoly).det • X = 0 :=
    calc (aeval B A.charpoly).det • X = X * ((aeval B A.charpoly).det • (1 : Matrix n n R)) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = X * (aeval B A.charpoly * (aeval B A.charpoly).adjugate) := by rw [mul_adjugate]
      _ = 0 := by rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]
  exact (smul_eq_zero.1 h1).resolve_left hAB

/-- For a scalar matrix, `det p(c·1) = p(c)^g`. -/
theorem det_aeval_smul_one (c : R) (p : R[X]) :
    (aeval (c • (1 : Matrix n n R)) p).det = p.eval c ^ Fintype.card n := by
  rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply_eq_algebraMap_eval,
    Algebra.algebraMap_eq_smul_one, det_smul, det_one, mul_one]

end Intertwine

/-! ### Frames of an energy, in every genus -/

section Frames

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- The frame equations for an energy `E`: `𝒱` symmetric, `E𝒱 = 𝒱Ē`, `𝒱𝒱ᴴ = E(E + 4)`, `𝒱 ≡ E (mod 2)`. -/
def IsFrame (E V : Matrix g g GaussianInt) : Prop :=
  Vᵀ = V ∧ E * V = V * E.map star ∧ V * Vᴴ = E * (E + 4) ∧ ∃ W, V - E = (2 : GaussianInt) • W

/-- **Every symplectic matrix gives a frame of its energy.** -/
theorem isFrame_Vt {A B C D : Matrix g g ℤ} (hM : fromBlocks A B C D ∈ symplecticGroup g ℤ) :
    IsFrame (Qt A B C D * (Qt A B C D)ᴴ) (Vt A B C D) :=
  ⟨Vt_transpose hM, energy_mul_Vt hM, Vt_mul_conjTranspose hM, ⟨_, Vt_sub_energy A B C D⟩⟩

/-- The realised frames of an energy: `𝒱(M)` for `M ∈ Sp(2g, ℤ)` with `E(M) = E`. -/
def realFrames (E : Matrix g g GaussianInt) : Set (Matrix g g GaussianInt) :=
  {V | ∃ M ∈ symplecticGroup g ℤ, energyM M = E ∧ VtM M = V}

theorem realFrames_subset (E : Matrix g g GaussianInt) : realFrames E ⊆ {V | IsFrame E V} := by
  rintro V ⟨M, hM, rfl, rfl⟩
  rw [← fromBlocks_toBlocks M] at hM
  exact isFrame_Vt hM

/-- **Units act on the frame equations.** For `u ∈ ℤ[i]` with `u·ū = 1`, `u𝒱` is symmetric, commutes
with the energy in the same way, and has the same norm `u𝒱(u𝒱)ᴴ = 𝒱𝒱ᴴ`. Only the parity can change. -/
theorem unit_smul_frame_eqs {E V : Matrix g g GaussianInt} {u : GaussianInt} (hu : u * star u = 1)
    (hT : Vᵀ = V) (hC : E * V = V * E.map star) :
    (u • V)ᵀ = u • V ∧ E * (u • V) = (u • V) * E.map star ∧ (u • V) * (u • V)ᴴ = V * Vᴴ := by
  refine ⟨by rw [transpose_smul, hT], by rw [Matrix.mul_smul, hC, Matrix.smul_mul], ?_⟩
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, one_smul]

/-- **Parity sees half of each unit orbit.** If both `𝒱 ≡ E` and `i𝒱 ≡ E (mod 2)`, then
`E ≡ 0 (mod 1 + i)`: `E = (1 + i)(iW − W′)`. -/
theorem parity_unit_orbit {E V W W' : Matrix g g GaussianInt} (h1 : V - E = (2 : GaussianInt) • W)
    (h2 : (⟨0, 1⟩ : GaussianInt) • V - E = (2 : GaussianInt) • W') :
    E = (⟨1, 1⟩ : GaussianInt) • ((⟨0, 1⟩ : GaussianInt) • W - W') := by
  have hi : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by decide
  have h11 : (⟨1, 1⟩ : GaussianInt) = 1 + ⟨0, 1⟩ := by decide
  apply two_smul_cancel
  calc (2 : GaussianInt) • E
      = (1 + ⟨0, 1⟩ : GaussianInt) • ((⟨0, 1⟩ : GaussianInt) • (V - E) - ((⟨0, 1⟩ : GaussianInt) • V - E)) := by
        match_scalars <;> first | ring1 | linear_combination hi
    _ = _ := by rw [h1, h2, h11]; module

/-- Consequently, if `E` has an odd (real) diagonal entry, `𝒱` and `i𝒱` are never both `≡ E (mod 2)`. -/
theorem parity_unit_orbit_diag {E V W W' : Matrix g g GaussianInt} (h1 : V - E = (2 : GaussianInt) • W)
    (h2 : (⟨0, 1⟩ : GaussianInt) • V - E = (2 : GaussianInt) • W') (k : g) (hk : (E k k).im = 0) :
    Even (E k k).re := by
  have h : E k k = ((⟨1, 1⟩ : GaussianInt) • ((⟨0, 1⟩ : GaussianInt) • W - W')) k k := by
    rw [← parity_unit_orbit h1 h2]
  rw [Matrix.smul_apply, smul_eq_mul] at h
  rw [h] at hk ⊢
  set z := ((⟨0, 1⟩ : GaussianInt) • W - W') k k
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hk ⊢
  exact ⟨z.re, by linarith⟩

end Frames

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem fromBlocks_four : fromBlocks (4 : Matrix m m GaussianInt) 0 0 (4 : Matrix n n GaussianInt) = 4 := by
  rw [← diagonal_ofNat, ← diagonal_ofNat, fromBlocks_diagonal, ← diagonal_ofNat]
  congr 1
  ext (i | i) <;> rfl

theorem fromBlocks_map_star (X : Matrix m m GaussianInt) (Y : Matrix n n GaussianInt) :
    (fromBlocks X 0 0 Y).map star = fromBlocks (X.map star) 0 0 (Y.map star) := by
  rw [fromBlocks_map]
  simp

theorem exists_two_smul_fromBlocks {X : Matrix m m GaussianInt} {Y : Matrix n n GaussianInt} :
    (∃ W, fromBlocks X 0 0 Y = (2 : GaussianInt) • W) ↔
      (∃ Wa, X = (2 : GaussianInt) • Wa) ∧ ∃ Wb, Y = (2 : GaussianInt) • Wb := by
  constructor
  · rintro ⟨W, h⟩
    refine ⟨⟨W.toBlocks₁₁, ?_⟩, ⟨W.toBlocks₂₂, ?_⟩⟩
    · calc X = (fromBlocks X 0 0 Y).toBlocks₁₁ := rfl
        _ = _ := by rw [h]; rfl
    · calc Y = (fromBlocks X 0 0 Y).toBlocks₂₂ := rfl
        _ = _ := by rw [h]; rfl
  · rintro ⟨⟨Wa, ha⟩, ⟨Wb, hb⟩⟩
    exact ⟨fromBlocks Wa 0 0 Wb, by simp only [fromBlocks_smul, smul_zero, ha, hb]⟩

theorem fromBlocks_sub_diag {R : Type*} [AddGroup R] (X X' : Matrix m m R) (Y Y' : Matrix n n R) :
    fromBlocks X 0 0 Y - fromBlocks X' 0 0 Y' = fromBlocks (X - X') 0 0 (Y - Y') :=
  Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> simp

/-- **A block-diagonal `𝒱` is a frame of a block energy exactly when each block is a frame.** -/
theorem isFrame_fromBlocks_iff {Ea Va : Matrix m m GaussianInt} {Eb Vb : Matrix n n GaussianInt} :
    IsFrame (fromBlocks Ea 0 0 Eb) (fromBlocks Va 0 0 Vb) ↔ IsFrame Ea Va ∧ IsFrame Eb Vb := by
  simp only [IsFrame, fromBlocks_transpose, transpose_zero, fromBlocks_inj, fromBlocks_map_star,
    fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_zero, ← fromBlocks_four,
    fromBlocks_add, fromBlocks_sub_diag, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    exists_two_smul_fromBlocks, true_and]
  tauto

/-- **Sylvester for frames.** If `det χ_{E_a}(Ē_b) ≠ 0` (no common eigenvalue), every frame of the block
energy `E_a ⊕ E_b` is block diagonal. -/
theorem isFrame_eq_fromBlocks {Ea : Matrix m m GaussianInt} {Eb : Matrix n n GaussianInt}
    (hAB : (aeval (Eb.map star) Ea.charpoly).det ≠ 0) {V : Matrix (m ⊕ n) (m ⊕ n) GaussianInt}
    (hV : IsFrame (fromBlocks Ea 0 0 Eb) V) : V = fromBlocks V.toBlocks₁₁ 0 0 V.toBlocks₂₂ := by
  obtain ⟨hT, hC, -, -⟩ := hV
  rw [← fromBlocks_toBlocks V] at hT hC
  rw [fromBlocks_transpose, fromBlocks_inj] at hT
  rw [fromBlocks_map_star, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hC
  obtain ⟨-, h12, -, -⟩ := hC
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h12
  have h0 : V.toBlocks₁₂ = 0 := intertwine_eq_zero h12 hAB
  have h0' : V.toBlocks₂₁ = 0 := by rw [← hT.2.2.1, h0, transpose_zero]
  conv_lhs => rw [← fromBlocks_toBlocks V, h0, h0']

/-- The frames of a block energy are the products of frames of the blocks. -/
theorem frames_fromBlocks {Ea : Matrix m m GaussianInt} {Eb : Matrix n n GaussianInt}
    (hAB : (aeval (Eb.map star) Ea.charpoly).det ≠ 0) :
    {V | IsFrame (fromBlocks Ea 0 0 Eb) V} =
      (fun p : Matrix m m GaussianInt × Matrix n n GaussianInt => fromBlocks p.1 0 0 p.2) ''
        ({Va | IsFrame Ea Va} ×ˢ {Vb | IsFrame Eb Vb}) := by
  ext V
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · intro hV
    have h := isFrame_eq_fromBlocks hAB hV
    rw [h, isFrame_fromBlocks_iff] at hV
    exact ⟨_, _, hV, h.symm⟩
  · rintro ⟨Va, Vb, h, rfl⟩
    exact isFrame_fromBlocks_iff.2 h

/-- **Block energies: the frame count is multiplicative**, `#𝒱(E_a ⊕ E_b) = #𝒱(E_a) · #𝒱(E_b)`, whenever
`E_a` and `E_b` share no eigenvalue. -/
theorem ncard_frames_fromBlocks {Ea : Matrix m m GaussianInt} {Eb : Matrix n n GaussianInt}
    (hAB : (aeval (Eb.map star) Ea.charpoly).det ≠ 0) :
    {V | IsFrame (fromBlocks Ea 0 0 Eb) V}.ncard =
      {Va | IsFrame Ea Va}.ncard * {Vb | IsFrame Eb Vb}.ncard := by
  rw [frames_fromBlocks hAB, Set.ncard_image_of_injective _ ?_, Set.ncard_prod]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h1, -, -, h4⟩ := fromBlocks_inj.1 h
  exact Prod.ext h1 h4

/-- **Scalar block** (genus `g + 1` from genus `g` and an integer energy `k`, repeated): the count factors
whenever `k` is not an eigenvalue of `E_a`. -/
theorem ncard_frames_fromBlocks_scalar {Ea : Matrix m m GaussianInt} {k : ℤ}
    (hk : Ea.charpoly.eval (k : GaussianInt) ≠ 0) :
    {V | IsFrame (fromBlocks Ea 0 0 ((k : GaussianInt) • (1 : Matrix n n GaussianInt))) V}.ncard =
      {Va | IsFrame Ea Va}.ncard *
        {Vb | IsFrame ((k : GaussianInt) • (1 : Matrix n n GaussianInt)) Vb}.ncard := by
  apply ncard_frames_fromBlocks
  have h : ((k : GaussianInt) • (1 : Matrix n n GaussianInt)).map star = (k : GaussianInt) • 1 := by
    ext i j : 1
    by_cases hij : i = j <;> simp [hij]
  rw [h, det_aeval_smul_one]
  exact pow_ne_zero _ hk

/-! ### The group side: `Sp(2a) × Sp(2b) ⊂ Sp(2(a + b))` -/

theorem mk_fromBlocks_diag (Xa Ya : Matrix m m ℤ) (Xb Yb : Matrix n n ℤ) :
    mk (fromBlocks Xa 0 0 Xb) (fromBlocks Ya 0 0 Yb) = fromBlocks (mk Xa Ya) 0 0 (mk Xb Yb) :=
  Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> rfl

variable {Aa Ba Ca Da : Matrix m m ℤ} {Ab Bb Cb Db : Matrix n n ℤ}

/-- The block sum of two symplectic matrices is symplectic. -/
theorem mem_symplecticGroup_blocks (ha : fromBlocks Aa Ba Ca Da ∈ symplecticGroup m ℤ)
    (hb : fromBlocks Ab Bb Cb Db ∈ symplecticGroup n ℤ) :
    fromBlocks (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb)
      (fromBlocks Da 0 0 Db) ∈ symplecticGroup (m ⊕ n) ℤ := by
  rw [mem_symplecticGroup_iff] at ha hb ⊢
  simp only [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, fromBlocks_sub_diag, ← fromBlocks_one, fromBlocks_inj,
    true_and]
  tauto

theorem Pt_blocks :
    Pt (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb) (fromBlocks Da 0 0 Db) =
      fromBlocks (Pt Aa Ba Ca Da) 0 0 (Pt Ab Bb Cb Db) := by
  simp only [Pt, fromBlocks_add, fromBlocks_sub_diag, add_zero, mk_fromBlocks_diag]

theorem Qt_blocks :
    Qt (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb) (fromBlocks Da 0 0 Db) =
      fromBlocks (Qt Aa Ba Ca Da) 0 0 (Qt Ab Bb Cb Db) := by
  simp only [Qt, fromBlocks_add, fromBlocks_sub_diag, add_zero, fromBlocks_neg, neg_zero,
    mk_fromBlocks_diag]

/-- **The energy of a block sum is the block sum of the energies.** -/
theorem energy_blocks :
    Qt (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb) (fromBlocks Da 0 0 Db) *
        (Qt (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb)
          (fromBlocks Da 0 0 Db))ᴴ =
      fromBlocks (Qt Aa Ba Ca Da * (Qt Aa Ba Ca Da)ᴴ) 0 0 (Qt Ab Bb Cb Db * (Qt Ab Bb Cb Db)ᴴ) := by
  rw [Qt_blocks, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero, fromBlocks_multiply]
  simp

/-- **`𝒱` of a block sum is the block sum of the `𝒱`s.** -/
theorem Vt_blocks :
    Vt (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb) (fromBlocks Da 0 0 Db) =
      fromBlocks (Vt Aa Ba Ca Da) 0 0 (Vt Ab Bb Cb Db) := by
  rw [Vt, Pt_blocks, Qt_blocks, fromBlocks_transpose, transpose_zero, transpose_zero,
    fromBlocks_multiply]
  simp [Vt]

/-- **Witt's restriction, on frames**: block sums of realised frames are realised frames of the block
energy. -/
theorem fromBlocks_mem_realFrames {Ea Va : Matrix m m GaussianInt} {Eb Vb : Matrix n n GaussianInt}
    (ha : Va ∈ realFrames Ea) (hb : Vb ∈ realFrames Eb) :
    fromBlocks Va 0 0 Vb ∈ realFrames (fromBlocks Ea 0 0 Eb) := by
  obtain ⟨Ma, hMa, rfl, rfl⟩ := ha
  obtain ⟨Mb, hMb, rfl, rfl⟩ := hb
  rw [← fromBlocks_toBlocks Ma] at hMa
  rw [← fromBlocks_toBlocks Mb] at hMb
  refine ⟨fromBlocks (fromBlocks Ma.toBlocks₁₁ 0 0 Mb.toBlocks₁₁) (fromBlocks Ma.toBlocks₁₂ 0 0 Mb.toBlocks₁₂)
    (fromBlocks Ma.toBlocks₂₁ 0 0 Mb.toBlocks₂₁) (fromBlocks Ma.toBlocks₂₂ 0 0 Mb.toBlocks₂₂),
    mem_symplecticGroup_blocks hMa hMb, ?_, ?_⟩
  · rw [energyM, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, energy_blocks]
    rfl
  · rw [VtM, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Vt_blocks]
    rfl

/-- With no common eigenvalue, the realised frames of `E_a ⊕ E_b` lie between the products of realised
frames and the products of all frames. The two ends agree when every frame of each block is realised
(genus `≤ 3`, CS-FRAMES §11.10), and in every genus by Eichler's unique decomposition of `ℤ^{2g}`. -/
theorem realFrames_fromBlocks_between {Ea : Matrix m m GaussianInt} {Eb : Matrix n n GaussianInt}
    (hAB : (aeval (Eb.map star) Ea.charpoly).det ≠ 0) :
    (fun p : Matrix m m GaussianInt × Matrix n n GaussianInt => fromBlocks p.1 0 0 p.2) ''
        (realFrames Ea ×ˢ realFrames Eb) ⊆ realFrames (fromBlocks Ea 0 0 Eb) ∧
      realFrames (fromBlocks Ea 0 0 Eb) ⊆
        (fun p : Matrix m m GaussianInt × Matrix n n GaussianInt => fromBlocks p.1 0 0 p.2) ''
          ({Va | IsFrame Ea Va} ×ˢ {Vb | IsFrame Eb Vb}) := by
  refine ⟨?_, fun V hV => ?_⟩
  · rintro _ ⟨⟨Va, Vb⟩, ⟨ha, hb⟩, rfl⟩
    exact fromBlocks_mem_realFrames ha hb
  · rw [← frames_fromBlocks hAB]
    exact realFrames_subset _ hV

end Blocks

end TauTrack.Hub.SiegelCayley
