module

public import TauTrack.Hub.FrameComplex

/-!
# Frames at `ρ`: the Eisenstein `E₈` and the Coxeter–Todd lattice

At `i` a frame is a symmetric symplectic `S` (`S J S = J`), and `K = J·S` is a complex structure with
`K² = −1` (`Hub/FrameComplex.lean`). At `ρ = e^{2πi/3}` the base point `ρ·1` of the Siegel space has real
Gram matrix `S = G₀/√3` with `G₀ = (2 −1; −1 2)`, so the integral object is `G = √3·S`. A **hexagonal
frame** is an integral symmetric `G` with `G J G = 3J` and `G ≡ J (mod 2)`; then `W = (JG − 1)/2` is an
integral symplectic isometry of `G` with `W² + W + 1 = 0`, and `(ℤ^{2g}, G, W)` is a unimodular Hermitian
`ℤ[ω]`-lattice (`G = Tr h`, `J = Tr(h/√−3)` up to sign): a principal polarization on `E_ρ^g`. The realised
frames are the `Sp(2g, ℤ)`-orbit `M G₀ Mᵀ` of the base point: the standard lattice `ℤ[ω]^g`.

* `hexBase`, `IsHexFrame`, `hexRealFrames`, `isHexFrame_hexBase`, `IsHexFrame.conj`,
  `hexRealFrames_subset`: definitions, and the orbit of the base point consists of frames;
* `exists_norm_two_of_mem_hexRealFrames`: **a realised frame has a vector of norm `2`** (an elliptic
  factor `E_ρ`, a vector of Hermitian norm `1`);
* `not_isHexFrame_of_mul_eq_one`, `e8_not_isHexFrame`: **a unimodular Gram matrix is never a hexagonal
  frame** (a frame has `det G = ±3^g`). So no basis of `E₈` is a frame at `ρ`;
* `e8Eis`, `e8Eis_cube`, `e8Eis_isometry`, `e8EisForm_normal`: the Eisenstein `E₈`. An integral
  isometry `W` of the Cartan matrix of `E₈` with `W² + W + 1 = 0` makes `E₈` a `ℤ[ω]`-lattice of rank 4;
  its Riemann form `C(2W + 1)` has elementary divisors `(1, 1, 3, 3)`. **The Eisenstein `E₈` is a
  `(1, 1, 3, 3)`-polarized `E_ρ⁴`, not a principally polarized one**;
* `eisNorm_sum_ne_three`, `k12Frame`, `isHexFrame_k12Frame`, `k12Frame_norm_ne_two`,
  `k12Frame_not_mem_hexRealFrames`: **the Coxeter–Todd lattice `K₁₂` is a hexagonal frame in genus six
  that is not realised.** Its vectors are `y ∈ ℤ[ω]⁶` with all `y_i` congruent mod `θ = √−3` and
  `Σ y_i ≡ 0 (mod 3)`, with norm `Σ |y_i|²/3`; a vector of norm `1` would have `Σ |y_i|² = 3`, and both
  shapes (one `|y_i|² = 3`, or three units) break a congruence.

Classical: the lattice is Feit's `U₆` (*Some lattices over `ℚ(√−3)`*, 1978), the Coxeter–Todd lattice with
its Eisenstein structure (automorphism group Mitchell's `G₃₄ = 6·PSU₄(3)·2`), and the principally
polarized sixfold is Grushevsky's Coxeter–Todd abelian sixfold (arXiv:2611.02013), which is not a
Jacobian and has no vanishing even thetanull. Account in `docs/CS-FRAMES.md` §11.18.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

section HexFrame

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- The base point `ρ·1` as an integral Gram matrix: `G₀ = (2 −1; −1 2)`, `S = G₀/√3`. -/
def hexBase (g : Type*) [DecidableEq g] : Matrix (g ⊕ g) (g ⊕ g) ℤ :=
  fromBlocks (2 • 1) (-1) (-1) (2 • 1)

/-- **Hexagonal frames**: `G` symmetric, `G J G = 3J`, `G ≡ J (mod 2)`. -/
def IsHexFrame (G : Matrix (g ⊕ g) (g ⊕ g) ℤ) : Prop :=
  Gᵀ = G ∧ G * J g ℤ * G = (3 : ℤ) • J g ℤ ∧ ∃ W, G - J g ℤ = (2 : ℤ) • W

/-- The realised hexagonal frames: the `Sp(2g, ℤ)`-orbit `M G₀ Mᵀ` of the base point. -/
def hexRealFrames (g : Type*) [Fintype g] [DecidableEq g] : Set (Matrix (g ⊕ g) (g ⊕ g) ℤ) :=
  {G | ∃ M ∈ symplecticGroup g ℤ, G = M * hexBase g * Mᵀ}

theorem isHexFrame_hexBase : IsHexFrame (hexBase g) := by
  refine ⟨?_, ?_, ⟨fromBlocks 1 0 (-1) 1, ?_⟩⟩
  · simp [hexBase, fromBlocks_transpose]
  · simp only [hexBase, J, fromBlocks_multiply, fromBlocks_smul]
    congr 1 <;> simp <;> norm_num
  · simp only [hexBase, J, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> norm_num

/-- **`Sp(2g, ℤ)` acts on hexagonal frames** by `G ↦ M G Mᵀ`. -/
theorem IsHexFrame.conj {G M : Matrix (g ⊕ g) (g ⊕ g) ℤ} (hG : IsHexFrame G)
    (hM : M ∈ symplecticGroup g ℤ) : IsHexFrame (M * G * Mᵀ) := by
  obtain ⟨hT, hJ, W, hW⟩ := hG
  have h1 := SymplecticGroup.mem_iff.1 hM
  have h2 := SymplecticGroup.mem_iff'.1 hM
  refine ⟨?_, ?_, ⟨M * W * Mᵀ, ?_⟩⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
  · calc M * G * Mᵀ * J g ℤ * (M * G * Mᵀ) = M * G * (Mᵀ * J g ℤ * M) * G * Mᵀ := by
          simp only [Matrix.mul_assoc]
      _ = M * (G * J g ℤ * G) * Mᵀ := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = (3 : ℤ) • J g ℤ := by rw [hJ, Matrix.mul_smul, Matrix.smul_mul, h1]
  · calc M * G * Mᵀ - J g ℤ = M * (G - J g ℤ) * Mᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul, h1]
      _ = (2 : ℤ) • (M * W * Mᵀ) := by rw [hW, Matrix.mul_smul, Matrix.smul_mul]

theorem hexRealFrames_subset : hexRealFrames g ⊆ {G | IsHexFrame G} := by
  rintro G ⟨M, hM, rfl⟩
  exact isHexFrame_hexBase.conj hM

/-- **A realised frame has a vector of norm `2`**: if `G = M G₀ Mᵀ`, then `x = J M J e` has
`Mᵀ x = −e` and `xᵀ G x = G₀(e, e) = 2`. -/
theorem exists_norm_two_of_mem_hexRealFrames {G : Matrix (g ⊕ g) (g ⊕ g) ℤ} (hG : G ∈ hexRealFrames g)
    (i : g) : ∃ x, x ⬝ᵥ (G *ᵥ x) = 2 := by
  obtain ⟨M, hM, rfl⟩ := hG
  have h2 := SymplecticGroup.mem_iff'.1 hM
  set e : g ⊕ g → ℤ := Pi.single (Sum.inl i) 1 with he
  refine ⟨(J g ℤ * M * J g ℤ) *ᵥ e, ?_⟩
  have hx : Mᵀ *ᵥ ((J g ℤ * M * J g ℤ) *ᵥ e) = -e := by
    rw [mulVec_mulVec, show Mᵀ * (J g ℤ * M * J g ℤ) = (Mᵀ * J g ℤ * M) * J g ℤ by
      simp only [Matrix.mul_assoc], h2, J_squared, neg_mulVec, one_mulVec]
  generalize (J g ℤ * M * J g ℤ) *ᵥ e = y at hx ⊢
  rw [← mulVec_mulVec, hx, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hx]
  simp only [he, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_single_one,
    single_one_dotProduct, hexBase]
  simp [Matrix.ofNat_apply]

/-- **A unimodular Gram matrix is not a hexagonal frame**: from `G J G = 3J` and `H G = 1`,
`J = 3·H J H`, but `J` has an entry `−1`. -/
theorem not_isHexFrame_of_mul_eq_one [Nonempty g] {G H : Matrix (g ⊕ g) (g ⊕ g) ℤ} (hGH : H * G = 1) :
    ¬ IsHexFrame G := by
  rintro ⟨-, hJ, -⟩
  have hGH' : G * H = 1 := mul_eq_one_comm.1 hGH
  have key : J g ℤ = (3 : ℤ) • (H * J g ℤ * H) := by
    calc J g ℤ = (H * G) * J g ℤ * (G * H) := by rw [hGH, hGH', Matrix.one_mul, Matrix.mul_one]
      _ = H * (G * J g ℤ * G) * H := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨i⟩ := ‹Nonempty g›
  have := congrFun (congrFun key (Sum.inl i)) (Sum.inr i)
  simp [J] at this
  omega

end HexFrame

section E8

/-- The inverse of the Cartan matrix of `E₈` (it is unimodular). -/
def e8CartanInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2;
    5, 8, 10, 15, 12, 9, 6, 3;
    7, 10, 14, 20, 16, 12, 8, 4;
    10, 15, 20, 30, 24, 18, 12, 6;
    8, 12, 16, 24, 20, 15, 10, 5;
    6, 9, 12, 18, 15, 12, 8, 4;
    4, 6, 8, 12, 10, 8, 6, 3;
    2, 3, 4, 6, 5, 4, 3, 2]

theorem e8CartanInv_mul : e8CartanInv * CartanMatrix.E 8 = 1 := by decide

/-- **No basis of `E₈` is a hexagonal frame**, for any splitting of the coordinates as `g ⊕ g`. -/
theorem e8_not_isHexFrame {g : Type*} [Fintype g] [DecidableEq g] [Nonempty g] (e : g ⊕ g ≃ Fin 8)
    {P Q : Matrix (Fin 8) (Fin 8) ℤ} (hPQ : Q * P = 1) :
    ¬ IsHexFrame (reindex e.symm e.symm (Pᵀ * CartanMatrix.E 8 * P)) := by
  have hPQ' : P * Q = 1 := mul_eq_one_comm.1 hPQ
  refine not_isHexFrame_of_mul_eq_one (H := reindex e.symm e.symm (Q * e8CartanInv * Qᵀ)) ?_
  have h : Q * e8CartanInv * Qᵀ * (Pᵀ * CartanMatrix.E 8 * P) = 1 := by
    calc Q * e8CartanInv * Qᵀ * (Pᵀ * CartanMatrix.E 8 * P)
        = Q * e8CartanInv * (P * Q)ᵀ * CartanMatrix.E 8 * P := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Q * (e8CartanInv * CartanMatrix.E 8) * P := by
          rw [hPQ', transpose_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e8CartanInv_mul, Matrix.mul_one, hPQ]
  rw [reindex_apply, reindex_apply, submatrix_mul_equiv, h, submatrix_one_equiv]

/-- **The Eisenstein structure on `E₈`**, on the simple roots: the product of the Coxeter elements of
four orthogonal `A₂` subsystems. -/
def e8Eis : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, 1, 0, 0, 0, 1, -2;
    0, -1, 1, -1, 1, 0, 1, -3;
    -1, -1, 1, -1, 1, 0, 2, -4;
    -1, -1, 2, -2, 1, 1, 2, -6;
    0, -1, 1, -1, 0, 1, 2, -5;
    0, 0, 1, -1, 0, 0, 2, -4;
    0, 0, 0, 0, 0, 0, 1, -3;
    0, 0, 0, 0, 0, 0, 1, -2]

/-- `W² + W + 1 = 0`: `E₈` is a `ℤ[ω]`-module (free of rank 4, `W` has no fixed vector). -/
theorem e8Eis_cube : e8Eis * e8Eis + e8Eis + 1 = 0 := by decide

/-- `W` is an isometry of `E₈`. -/
theorem e8Eis_isometry : e8Eisᵀ * CartanMatrix.E 8 * e8Eis = CartanMatrix.E 8 := by decide

/-- The Riemann form of the Eisenstein `E₈`: `C·(2W + 1) = C·θ`, alternating. -/
def e8EisForm : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8 * (2 • e8Eis + 1)

theorem e8EisForm_transpose : e8EisFormᵀ = -e8EisForm := by decide

/-- A symplectic basis for `C·θ` on `E₈`. -/
def e8EisBasis : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, -1, 1, 1, 0, -1, 2;
    0, 1, -2, 1, 1, 0, -1, 1;
    0, 2, -2, 2, 1, 0, 0, 2;
    0, 3, -2, 2, 1, 0, 0, 3;
    0, 3, -1, 2, 1, 0, 1, 3;
    0, 2, -1, 2, 1, 0, 0, 2;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 1, 0, 0]

theorem e8EisBasis_unimodular :
    !![1, -1, 2, -1, 0, -1, 1, 0;
      0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, -1, 0, 0, 1, 0, 0;
      0, -1, 1, 0, -1, 1, 0, 0;
      0, 2, -1, -2, 2, 0, 0, 0;
      0, 1, 0, 0, 1, -2, 0, 1;
      0, 0, 1, -1, 1, -1, 0, 0;
      0, 0, -1, 1, 0, 0, -1, 0] * e8EisBasis = 1 := by decide

/-- **The Eisenstein `E₈` has polarization type `(1, 1, 3, 3)`**: in the basis `e8EisBasis`, the form
`C·θ` is `(0 −D; D 0)` with `D = diag(1, 1, 3, 3)`. -/
theorem e8EisForm_normal :
    e8EisBasisᵀ * e8EisForm * e8EisBasis =
      !![0, 0, 0, 0, -1, 0, 0, 0;
        0, 0, 0, 0, 0, -1, 0, 0;
        0, 0, 0, 0, 0, 0, -3, 0;
        0, 0, 0, 0, 0, 0, 0, -3;
        1, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 3, 0, 0, 0, 0, 0;
        0, 0, 0, 3, 0, 0, 0, 0] := by
  decide

end E8

section K12

/-- **Norms of Eisenstein integers.** For `N = a² − ab + b²` (the norm of `a + bω`): `N ≥ 0`; `N = 0`
only at `0`; `N ≡ (a + b)² (mod 3)`; and `9 ∣ N` when `3 ∣ a, b`. -/
theorem eisNorm_facts (a b : ℤ) :
    0 ≤ a ^ 2 - a * b + b ^ 2 ∧ (a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0) ∧
      (3 ∣ a + b → 3 ∣ a ^ 2 - a * b + b ^ 2) ∧ (¬ 3 ∣ a + b → (a ^ 2 - a * b + b ^ 2) % 3 = 1) ∧
      (3 ∣ a → 3 ∣ b → 9 ∣ a ^ 2 - a * b + b ^ 2) := by
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  have hz : ∀ x y : ZMod 3, x + y = 0 → x ^ 2 - x * y + y ^ 2 = 0 := by decide
  have hu : ∀ x y : ZMod 3, x + y ≠ 0 → x ^ 2 - x * y + y ^ 2 = 1 := by decide
  refine ⟨by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b], fun h => ?_, fun h => ?_, fun h => ?_,
    fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c ^ 2 - c * d + d ^ 2, by subst hc hd; ring⟩⟩
  · have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    subst hb; exact ⟨by nlinarith, rfl⟩
  · have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) 3).mpr (by exact_mod_cast h)
    push_cast at h'
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - a * b + b ^ 2) 3).mp (by push_cast; exact hz _ _ h')
    exact_mod_cast this
  · have h' : ((a + b : ℤ) : ZMod 3) ≠ 0 := fun h0 =>
      h (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) 3).mp h0)
    push_cast at h'
    have h1 := hu _ _ h'
    have h2 : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by push_cast; exact h1
    rw [ZMod.intCast_eq_intCast_iff'] at h2
    simpa using h2

/-- **`K₁₂` has no vector of Hermitian norm `1`.** If `y_i = a_i + b_i ω` are all congruent mod `θ`
and `Σ y_i ≡ 0 (mod 3)`, then `Σ |y_i|² ≠ 3`: if `θ ∤ y_i` every `|y_i|² ≡ 1 (mod 3)` and the sum is
`≥ 6`; if `θ ∣ y_i` the sum is `3` only for one `|y_i|² = 3`, which `Σ y_i ≡ 0 (mod 3)` forbids. -/
theorem eisNorm_sum_ne_three (a b : Fin 6 → ℤ) (hs : ∀ i, 3 ∣ (a i + b i) - (a 0 + b 0))
    (ha : 3 ∣ ∑ i, a i) (hb : 3 ∣ ∑ i, b i) : ∑ i, (a i ^ 2 - a i * b i + b i ^ 2) ≠ 3 := by
  intro hsum
  set N : Fin 6 → ℤ := fun i => a i ^ 2 - a i * b i + b i ^ 2 with hN
  have hsum' : ∑ i, N i = 3 := hsum
  have hF := fun i => eisNorm_facts (a i) (b i)
  have hpos : ∀ i, 0 ≤ N i := fun i => (hF i).1
  by_cases h : 3 ∣ a 0 + b 0
  · have h3 : ∀ i, 3 ∣ N i := fun i => (hF i).2.2.1 (by have := hs i; omega)
    obtain ⟨k, hk⟩ : ∃ k, N k ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hsum'
    have hzero : ∀ j ≠ k, a j = 0 ∧ b j = 0 := by
      intro j hj
      have hle : N j + N k ≤ ∑ i, N i := by
        rw [← Finset.sum_pair hj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hpos i)
      exact (hF j).2.1 (show N j = 0 by have := hpos j; have := hpos k; have := h3 j; have := h3 k; omega)
    have hak : ∑ i, a i = a k := Finset.sum_eq_single k (fun j _ hj => (hzero j hj).1) (by simp)
    have hbk : ∑ i, b i = b k := Finset.sum_eq_single k (fun j _ hj => (hzero j hj).2) (by simp)
    have hNk : ∑ i, N i = N k := Finset.sum_eq_single k
      (fun j _ hj => by simp [N, (hzero j hj).1, (hzero j hj).2]) (by simp)
    have h9 : 9 ∣ N k := (hF k).2.2.2.2 (hak ▸ ha) (hbk ▸ hb)
    omega
  · have h1 : ∀ i, 1 ≤ N i := fun i => by
      have h' : N i % 3 = 1 := (hF i).2.2.2.1 (by have := hs i; omega)
      have := hpos i
      omega
    have hle : ∑ _i : Fin 6, (1 : ℤ) ≤ ∑ i, N i := Finset.sum_le_sum fun i _ => h1 i
    simp at hle
    omega

/-- **The Coxeter–Todd lattice as a hexagonal frame in genus six**: the Gram matrix of `Tr h` in a
symplectic basis of `K₁₂` (every basis vector has norm `4`, a minimal vector). -/
def k12Frame : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℤ :=
  fromBlocks
    !![4, 2, -2, 2, 2, 0;
      2, 4, 0, 0, 0, -2;
      -2, 0, 4, -2, -2, -2;
      2, 0, -2, 4, 2, 2;
      2, 0, -2, 2, 4, 2;
      0, -2, -2, 2, 2, 4]
    !![1, 2, -2, 2, 2, 0;
      0, 1, 0, 2, 2, 0;
      -2, 0, 1, -2, -2, 2;
      2, 2, -2, 1, 0, 0;
      2, 2, -2, 0, 1, 0;
      2, 0, 0, 0, 0, -1]
    !![1, 0, -2, 2, 2, 2;
      2, 1, 0, 2, 2, 0;
      -2, 0, 1, -2, -2, 0;
      2, 2, -2, 1, 0, 0;
      2, 2, -2, 0, 1, 0;
      0, 0, 2, 0, 0, -1]
    !![4, 0, 0, 0, 0, 0;
      0, 4, -2, 0, 0, 2;
      0, -2, 4, 0, 0, 0;
      0, 0, 0, 4, 2, -2;
      0, 0, 0, 2, 4, -2;
      0, 2, 0, -2, -2, 4]

theorem isHexFrame_k12Frame : IsHexFrame k12Frame :=
  ⟨by decide, by decide, ⟨fromBlocks
        (!![2, 1, -1, 1, 1, 0;
        1, 2, 0, 0, 0, -1;
        -1, 0, 2, -1, -1, -1;
        1, 0, -1, 2, 1, 1;
        1, 0, -1, 1, 2, 1;
        0, -1, -1, 1, 1, 2])
        (!![1, 1, -1, 1, 1, 0;
        0, 1, 0, 1, 1, 0;
        -1, 0, 1, -1, -1, 1;
        1, 1, -1, 1, 0, 0;
        1, 1, -1, 0, 1, 0;
        1, 0, 0, 0, 0, 0])
        (!![0, 0, -1, 1, 1, 1;
        1, 0, 0, 1, 1, 0;
        -1, 0, 0, -1, -1, 0;
        1, 1, -1, 0, 0, 0;
        1, 1, -1, 0, 0, 0;
        0, 0, 1, 0, 0, -1])
        (!![2, 0, 0, 0, 0, 0;
        0, 2, -1, 0, 0, 1;
        0, -1, 2, 0, 0, 0;
        0, 0, 0, 2, 1, -1;
        0, 0, 0, 1, 2, -1;
        0, 1, 0, -1, -1, 2]), by decide⟩⟩

/-- The coordinates `a_i` (`y_i = a_i + b_i ω`) in `ℤ[ω]⁶` of `x` in the basis of `k12Frame`. -/
def k12A (x : Fin 6 ⊕ Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![-x (.inl 1) + 2 * x (.inl 4) + x (.inl 5) + x (.inr 1) - x (.inr 2) - x (.inr 3),
    -x (.inl 1) + 2 * x (.inl 3) + x (.inl 5) + x (.inr 1) - x (.inr 2) - x (.inr 4),
    -x (.inl 1) + x (.inr 1) - x (.inr 3) - x (.inr 4) + 2 * x (.inr 5),
    -x (.inl 1) - 2 * x (.inl 2) + x (.inl 5) - x (.inr 1) + x (.inr 3) + x (.inr 4) - 2 * x (.inr 5),
    2 * x (.inl 0) + x (.inl 1) - x (.inl 5) - x (.inr 0) + x (.inr 1) - x (.inr 2) + x (.inr 3) + x (.inr 4),
    x (.inl 0) - x (.inl 2) + x (.inl 3) + x (.inl 4) + x (.inl 5) + x (.inr 0)]

/-- The coordinates `b_i` (`y_i = a_i + b_i ω`) in `ℤ[ω]⁶` of `x` in the basis of `k12Frame`. -/
def k12B (x : Fin 6 ⊕ Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![-x (.inl 1) + x (.inl 4) + x (.inl 5) - x (.inr 3) + x (.inr 4),
    -x (.inl 1) + x (.inl 3) + x (.inl 5) + x (.inr 3) - x (.inr 4),
    -x (.inl 1) - x (.inl 5) - x (.inr 2) - x (.inr 3) - x (.inr 4) + x (.inr 5),
    -x (.inl 1) - x (.inl 2) + x (.inl 5) - x (.inr 1) - x (.inr 2) - x (.inr 5),
    x (.inl 0) + x (.inr 0),
    2 * x (.inl 0) + x (.inl 1) - 2 * x (.inl 2) + 2 * x (.inl 3) + 2 * x (.inl 4) + x (.inl 5) + 2 * x (.inr 0) + x (.inr 1) - x (.inr 2) + x (.inr 3) + x (.inr 4)]

/-- **The norm of `k12Frame` is the Eisenstein norm, scaled**: `3·xᵀGx = 2·Σ |y_i|²`. -/
theorem three_mul_k12Frame_norm (x : Fin 6 ⊕ Fin 6 → ℤ) :
    3 * (x ⬝ᵥ (k12Frame *ᵥ x)) =
      2 * ∑ i, (k12A x i ^ 2 - k12A x i * k12B x i + k12B x i ^ 2) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_six, k12Frame, k12A, k12B]
  ring

/-- **`K₁₂` has no vector of norm `2`.** The coordinates of the basis in `ℤ[ω]⁶` give
`3·xᵀGx = 2·Σ (a_i² − a_i b_i + b_i²)` with `a, b` integral linear forms in `x` satisfying the
congruences of `eisNorm_sum_ne_three`. -/
theorem k12Frame_norm_ne_two (x : Fin 6 ⊕ Fin 6 → ℤ) : x ⬝ᵥ (k12Frame *ᵥ x) ≠ 2 := by
  intro h
  refine eisNorm_sum_ne_three (k12A x) (k12B x) (fun i => ?_) ?_ ?_ ?_
  · fin_cases i <;> simp [k12A, k12B] <;> omega
  · simp [k12A, Fin.sum_univ_six]; omega
  · simp [k12B, Fin.sum_univ_six]; omega
  · have := three_mul_k12Frame_norm x
    omega

/-- **The Coxeter–Todd frame is not realised**: `(E_ρ⁶, K₁₂)` is not the product polarization. -/
theorem k12Frame_not_mem_hexRealFrames : k12Frame ∉ hexRealFrames (Fin 6) := fun h => by
  obtain ⟨x, hx⟩ := exists_norm_two_of_mem_hexRealFrames h 0
  exact k12Frame_norm_ne_two x hx

end K12

end TauTrack.Hub.SiegelCayley
