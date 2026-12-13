module

public import TauTrack.GrossZagier.QuaternionBrandtSystem
public import TauTrack.GrossZagier.TunnellWaldspurger
public import Mathlib.Tactic

/-!
# Quaternionic Böcherer Bridge: Genus-2 Representation Counts, Yoshida Coefficients, & `L`-Values

This module establishes the arithmetic and quaternionic half (S87 Bridge 3b) of the genus-2
Yoshida–Böcherer correspondence at levels `11`, `32`, and `37`:

1. **Genus-2 Gram representations, `GL(2, ℤ)` invariance, and free `SL(2, ℤ)` orbits**:
   - `quatRep2Set G T` and `quatRep2 G T`: pairs `(X₀, X₁) ∈ (ℤ⁴)²` with Gram matrix `T` under `G`.
   - Uniform Cauchy–Schwarz coordinate bound `(N : ℤ) * (x k) ^ 2 ≤ A k k * (x ⬝ᵥ G *ᵥ x)` whenever
     `G * A = diag(N)` (`N > 0`) for symmetric positive-definite `G`, proving `finite_quatRep2Set`
     and computable finite-box evaluation `quatRep2_eq_boxCount`.
   - `quatRep2_conj_int` / `quatRep2_conj_sl2`: `GL(2, ℤ)` and `SL(2, ℤ)` conjugation invariance.
   - `sl2_free_on_posDet` and `card_autSL2_dvd_quatRep2`: `SL(2, ℤ)` acts freely on
     `quatRep2Set G T` whenever `0 < T.det`, so `#autSL2(T) ∣ quatRep2 G T`.

2. **Master Principal Genus-2 Unit-Embedding Theorem**:
   - Canonical (`principalMatCan D`) and Gauss-reduced (`principalMatRed D`) binary matrices of
     discriminant `D < 0` (`4 ∣ D ^ 2 - D`), explicit `SL(2, ℤ)` equivalence via `reduceSL2 D`,
     and `quatRep2_principalMatRed_eq_Can`.
   - `quatRep2OrderEquiv`: explicit bijection `quatRep2Set G (principalMatCan D) ≃ Oˣ × embSet b D`
     for any definite quaternion order `O` with `2 · nrd = xᵀ G x`, yielding
     `quatRep2_order_principalMat : quatRep2 G (principalMatRed D) = Nat.card Oˣ * #(embSet b D)`.
   - `quatRep2_ideal_principalMat_eq_zero`: vanishing of `quatRep2` at `principalMatCan D` and
     `principalMatRed D` across all four non-principal connecting ideal lattices `gram12` (`11`),
     `gramI12` (`32`), `gramB` (`37`), and `gramD` (`37`).

3. **Exact Yoshida Genus-2 Fourier Coefficients & Unconditional Böcherer Central `L`-Values**:
   - Level `11` (`11a1`): `yoshidaCoeff11 (principalMatRed D) = grossM11 D`,
     `bocherer_central_L_11`, and `L_twist_eta11_eq_zero_iff_yoshidaCoeff11`.
   - Level `32` (`32a`): `yoshidaCoeff32 (principalMatRed (-n)) = (tunnellSeries 1).coeff n`
     for all `n ≡ 3 (mod 8)`, `bocherer_central_L_32`, and
     `L_twist_eta32_eq_zero_iff_yoshidaCoeff32`.
   - Level `37` (`37b1`): `yoshidaCoeff37b (principalMatRed D) = grossM D`,
     `bocherer_central_L_37b`, and `L_twist_cusp37b_eq_zero_iff_yoshidaCoeff37b`.
   - Level `37` (`37a1`): `yoshidaCoeff37a (principalMatRed D) = embC D` (non-zero whenever `O_D`
     embeds into `R₂`, contrasting with `37a1`'s vanishing genus-1 ternary lift), plus explicit
     multi-class `Cl(-15) ≅ ℤ/2ℤ` and `Cl(-23) ≅ ℤ/3ℤ` character-sum witnesses where the untwisted
     Böcherer sums vanish (`L(37a1, 1) = 0`) while the genus-character and cubic-character sums
     are non-zero (`2` and `3/2`).
-/

@[expose] public section

open Quaternion Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries Finset
open scoped MatrixGroups BigOperators Matrix

namespace TauTrack.GrossZagier.BochererBridge

open TauTrack.GrossZagier
open TauTrack.ParityDescent TauTrack.LevelThirtySeven TauTrack.EtaQuotients TauTrack.ManinSymbols
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.GrossZagier.TunnellWaldspurger
open TauTrack.GrossZagier.TunnellQuaternions (gramR1 gramR2 gramI12 eta32FormGamma0)
open TauTrack.GrossZagier.QuadraticTwistChar (chiD)

/-! ## Section 1: Genus-2 Gram Representations, `GL(2, ℤ)` Invariance, & Free `SL(2, ℤ)` Action -/

/-- The set of pairs `X : Fin 2 → (Fin 4 → ℤ)` of integer quaternary vectors having genus-2
Gram matrix `T` with respect to `G`: `⟪X i, G X j⟫ = T i j` for all `i, j : Fin 2`. -/
def quatRep2Set (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    Set (Fin 2 → (Fin 4 → ℤ)) :=
  {X | ∀ i j : Fin 2, dotProduct (X i) (G.mulVec (X j)) = T i j}

/-- The genus-2 integer Gram representation count `r_G^{(2)}(T) = #(quatRep2Set G T)`. -/
noncomputable def quatRep2 (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  (quatRep2Set G T).ncard

/-- `quatRep2 G T` equals `Nat.card` of the corresponding representation subtype. -/
theorem quatRep2_eq_card_subtype (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    quatRep2 G T =
      Nat.card {X : Fin 2 → (Fin 4 → ℤ) //
        ∀ i j : Fin 2, dotProduct (X i) (G.mulVec (X j)) = T i j} := by
  unfold quatRep2 quatRep2Set
  exact (Nat.card_coe_set_eq _).symm

/-- Bridge between `TauTrack.LevelThirtySeven.qf` and `dotProduct x (G.mulVec x)`. -/
theorem qf_eq_dotProduct_mulVec (G : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
    qf G (x 0) (x 1) (x 2) (x 3) = dotProduct x (G.mulVec x) := by
  simp [qf, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- Symmetry of the bilinear pairing `x ⬝ᵥ G *ᵥ y` when `G` is symmetric. -/
theorem dotProduct_mulVec_comm {G : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    (x y : Fin 4 → ℤ) :
    dotProduct x (G.mulVec y) = dotProduct y (G.mulVec x) := by
  have h01 : G 1 0 = G 0 1 := hsymm.apply 0 1
  have h02 : G 2 0 = G 0 2 := hsymm.apply 0 2
  have h03 : G 3 0 = G 0 3 := hsymm.apply 0 3
  have h12 : G 2 1 = G 1 2 := hsymm.apply 1 2
  have h13 : G 3 1 = G 1 3 := hsymm.apply 1 3
  have h23 : G 3 2 = G 2 3 := hsymm.apply 2 3
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, h01, h02, h03, h12, h13, h23]
  ring

/-- If `G` is positive definite over `ℚ` and `G * A = diag(N)` with `0 < N`, then every diagonal
entry `A k k` is strictly positive. -/
theorem diag_adj_pos_of_mul_diagonal {G A : Matrix (Fin 4) (Fin 4) ℤ}
    {N : ℕ} (hN : 0 < N) (hmul : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    (k : Fin 4) : 0 < A k k := by
  let u : Fin 4 → ℚ := fun r ↦ (A r k : ℚ)
  have hGA : ∀ i : Fin 4, ∑ j, ((G i j : ℤ) : ℚ) * u j = if i = k then (N : ℚ) else 0 := by
    intro i
    have h := congrFun (congrFun hmul i) k
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
    have hq := congrArg (Int.cast : ℤ → ℚ) h
    simpa [u] using hq
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hk := hGA k
    simp only [hu0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ↓reduceIte] at hk
    have hN0 : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
    linarith
  have hpu := hpos u hu_ne
  simp only [hGA, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpu
  have hN_rat : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hAkk_rat : (0 : ℚ) < (A k k : ℚ) := by nlinarith
  exact_mod_cast hAkk_rat

/-- **Uniform Cauchy–Schwarz coordinate bound**: whenever `G` is symmetric positive-definite over
`ℚ` and `G * A = diag(N)` with `0 < N`, every `x : Fin 4 → ℤ` and `k : Fin 4` satisfy
`(N : ℤ) * (x k) ^ 2 ≤ A k k * (x ⬝ᵥ G *ᵥ x)`. -/
theorem coord_sq_le_of_mul_diagonal {G A : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    {N : ℕ} (hN : 0 < N) (hmul : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    (x : Fin 4 → ℤ) (k : Fin 4) :
    (N : ℤ) * (x k) ^ 2 ≤ A k k * dotProduct x (G.mulVec x) := by
  have hAkk : 0 < A k k := diag_adj_pos_of_mul_diagonal hN hmul hpos k
  have hGA : ∀ i : Fin 4,
      ∑ j, ((G i j : ℤ) : ℚ) * (A j k : ℚ) = if i = k then (N : ℚ) else 0 := by
    intro i
    have h := congrFun (congrFun hmul i) k
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
    have hq := congrArg (Int.cast : ℤ → ℚ) h
    simpa using hq
  have hAG : ∀ j : Fin 4,
      ∑ i, (A i k : ℚ) * ((G i j : ℤ) : ℚ) = if j = k then (N : ℚ) else 0 := by
    intro j
    have h := hGA j
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm.apply i j]
    ring
  let v : Fin 4 → ℚ := fun r ↦ (A k k : ℚ) * (x r : ℚ) - (x k : ℚ) * (A r k : ℚ)
  have hpsd : 0 ≤ ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le
  have hGv : ∀ i : Fin 4, ∑ j, ((G i j : ℤ) : ℚ) * v j =
      (A k k : ℚ) * (∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ)) -
        (x k : ℚ) * (if i = k then (N : ℚ) else 0) := by
    intro i
    have hsplit : ∑ j, ((G i j : ℤ) : ℚ) * v j =
        (A k k : ℚ) * (∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ)) -
          (x k : ℚ) * (∑ j, ((G i j : ℤ) : ℚ) * (A j k : ℚ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [v]
      ring
    rw [hsplit, hGA i]
  have hAx : ∑ i, (A i k : ℚ) * (∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ)) =
      (N : ℚ) * (x k : ℚ) := by
    calc ∑ i, (A i k : ℚ) * (∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ))
        = ∑ i, ∑ j, ((A i k : ℚ) * ((G i j : ℤ) : ℚ)) * (x j : ℚ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j, (∑ i, (A i k : ℚ) * ((G i j : ℤ) : ℚ)) * (x j : ℚ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (N : ℚ) * (x k : ℚ) := by
            simp only [hAG, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hQ : ((dotProduct x (G.mulVec x) : ℤ) : ℚ) =
      ∑ i, (x i : ℚ) * ∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ) := by
    simp [dotProduct, Matrix.mulVec]
  have hexp : ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j =
      (A k k : ℚ) * ((A k k : ℚ) * ((dotProduct x (G.mulVec x) : ℤ) : ℚ) -
        (N : ℚ) * (x k : ℚ) ^ 2) := by
    simp only [hGv]
    have hsum : ∑ i, v i * ((A k k : ℚ) * ∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ) -
          (x k : ℚ) * if i = k then (N : ℚ) else 0) =
        (A k k : ℚ) ^ 2 * (∑ i, (x i : ℚ) * ∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ)) -
        (A k k : ℚ) * (x k : ℚ) * (∑ i, (x i : ℚ) * if i = k then (N : ℚ) else 0) -
        (A k k : ℚ) * (x k : ℚ) * (∑ i, (A i k : ℚ) * ∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ)) +
        (x k : ℚ) ^ 2 * (∑ i, (A i k : ℚ) * if i = k then (N : ℚ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v]
      ring
    rw [hsum, ← hQ, hAx]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hexp] at hpsd
  have hAkk_rat : (0 : ℚ) < (A k k : ℚ) := by exact_mod_cast hAkk
  have hle_rat :
      (N : ℚ) * (x k : ℚ) ^ 2 ≤ (A k k : ℚ) * ((dotProduct x (G.mulVec x) : ℤ) : ℚ) := by
    nlinarith
  exact_mod_cast hle_rat

/-- **Uniform finiteness of `quatRep2Set G T`** for every symmetric positive-definite `G` satisfying
`G * A = diag(N)` (`0 < N`, `∀ k, 0 ≤ A k k`). -/
theorem finite_quatRep2Set {G A : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    {N : ℕ} (hN : 0 < N) (hmul : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (hA : ∀ k : Fin 4, 0 ≤ A k k)
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    (T : Matrix (Fin 2) (Fin 2) ℤ) :
    (quatRep2Set G T).Finite := by
  classical
  let M : ℕ := ∑ i : Fin 2, ∑ k : Fin 4, (A k k * T i i).toNat
  let Box : Finset (Fin 2 → Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(M : ℤ)) M
  refine Box.finite_toSet.subset fun X hX ↦ ?_
  simp only [Box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i k
  have hcs := coord_sq_le_of_mul_diagonal hsymm hN hmul hpos (X i) k
  rw [hX i i] at hcs
  have hAk0 : 0 ≤ A k k := hA k
  have h1 : (X i k) ^ 2 ≤ (N : ℤ) * (X i k) ^ 2 := by
    have hN1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    nlinarith [sq_nonneg (X i k)]
  have hle_part : (A k k * T i i).toNat ≤ M := by
    have h_inner : (A k k * T i i).toNat ≤ ∑ k' : Fin 4, (A k' k' * T i i).toNat :=
      Finset.single_le_sum (f := fun k' : Fin 4 ↦ (A k' k' * T i i).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    exact h_inner.trans
      (Finset.single_le_sum (f := fun i' : Fin 2 ↦ ∑ k' : Fin 4, (A k' k' * T i' i').toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hsq_M : (X i k) ^ 2 ≤ (M : ℤ) := by
    have htoNat : A k k * T i i ≤ ((A k k * T i i).toNat : ℤ) := by omega
    have hpartZ : ((A k k * T i i).toNat : ℤ) ≤ (M : ℤ) := by exact_mod_cast hle_part
    linarith [hAk0]
  constructor <;> nlinarith [sq_nonneg (X i k - 1), sq_nonneg (X i k + 1)]

/-- Right linear-combination action `(X · U) j = ∑ i, U i j • X i` of `2 × 2` integer matrices on
pairs of quaternary vectors. -/
def actMat2 (U : Matrix (Fin 2) (Fin 2) ℤ) (X : Fin 2 → (Fin 4 → ℤ)) : Fin 2 → (Fin 4 → ℤ) :=
  fun j ↦ ∑ i : Fin 2, U i j • X i

theorem actMat2_one (X : Fin 2 → (Fin 4 → ℤ)) : actMat2 1 X = X := by
  ext j k
  fin_cases j <;> simp [actMat2, Fin.sum_univ_two, Matrix.one_apply]

theorem actMat2_mul (U V : Matrix (Fin 2) (Fin 2) ℤ) (X : Fin 2 → (Fin 4 → ℤ)) :
    actMat2 (U * V) X = actMat2 V (actMat2 U X) := by
  ext j k
  simp [actMat2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem mem_quatRep2Set_actMat2 {G : Matrix (Fin 4) (Fin 4) ℤ} {T : Matrix (Fin 2) (Fin 2) ℤ}
    (U : Matrix (Fin 2) (Fin 2) ℤ) {X : Fin 2 → (Fin 4 → ℤ)} (hX : X ∈ quatRep2Set G T) :
    actMat2 U X ∈ quatRep2Set G (Uᵀ * T * U) := by
  intro p q
  have h00 := hX 0 0
  have h01 := hX 0 1
  have h10 := hX 1 0
  have h11 := hX 1 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h00 h01 h10 h11
  simp only [actMat2, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (U 0 p * U 0 q) * h00 + (U 0 p * U 1 q) * h01 +
    (U 1 p * U 0 q) * h10 + (U 1 p * U 1 q) * h11

/-- Explicit bijection `quatRep2Set G T ≃ quatRep2Set G (Uᵀ * T * U)` for any invertible `2 × 2`
integer matrix `U` with two-sided inverse `V`. -/
def quatRep2SetConjEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    {U V : Matrix (Fin 2) (Fin 2) ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    quatRep2Set G T ≃ quatRep2Set G (Uᵀ * T * U) where
  toFun X := ⟨actMat2 U X.1, mem_quatRep2Set_actMat2 U X.2⟩
  invFun Y := ⟨actMat2 V Y.1, by
    have h := mem_quatRep2Set_actMat2 V Y.2
    have hmat : Vᵀ * (Uᵀ * T * U) * V = T := by
      calc Vᵀ * (Uᵀ * T * U) * V
          = (U * V)ᵀ * T * (U * V) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = T := by rw [hUV, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hmat] at h⟩
  left_inv X := Subtype.ext (by dsimp only; rw [← actMat2_mul, hUV, actMat2_one])
  right_inv Y := Subtype.ext (by dsimp only; rw [← actMat2_mul, hVU, actMat2_one])

/-- **`GL(2, ℤ)` conjugation invariance of `quatRep2`**: for integer `2 × 2` matrices `U, V` with
`U * V = 1` and `V * U = 1`, `quatRep2 G (Uᵀ * T * U) = quatRep2 G T`. -/
theorem quatRep2_conj_int (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    {U V : Matrix (Fin 2) (Fin 2) ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    quatRep2 G (Uᵀ * T * U) = quatRep2 G T := by
  rw [quatRep2, quatRep2, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (quatRep2SetConjEquiv G T hUV hVU).symm

/-- **`SL(2, ℤ)` conjugation invariance of `quatRep2`**. -/
theorem quatRep2_conj_sl2 (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (γ : SL(2, ℤ)) :
    quatRep2 G ((γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
      quatRep2 G T := by
  refine quatRep2_conj_int G T (V := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ?_ ?_
  · rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  · rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

/-- **Freeness of the `SL(2, ℤ)` action on positive-determinant pairs**: if `0 < T.det` and
`X ∈ quatRep2Set G T`, then `(fun j ↦ ∑ i, γ i j • X i) = X` forces `γ = 1`. -/
theorem sl2_free_on_posDet {G : Matrix (Fin 4) (Fin 4) ℤ} {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : 0 < T.det) {X : Fin 2 → (Fin 4 → ℤ)} (hX : X ∈ quatRep2Set G T)
    (γ : SL(2, ℤ))
    (hfix : (fun j ↦ ∑ i : Fin 2, (γ : Matrix (Fin 2) (Fin 2) ℤ) i j • X i) = X) :
    γ = 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ)
  have hTγ : ∀ k j : Fin 2, T k 0 * M 0 j + T k 1 * M 1 j = T k j := by
    intro k j
    have hj : X j = ∑ i : Fin 2, M i j • X i := (congrFun hfix j).symm
    have hkj : dotProduct (X k) (G.mulVec (X j)) = T k j := hX k j
    have hk0 : dotProduct (X k) (G.mulVec (X 0)) = T k 0 := hX k 0
    have hk1 : dotProduct (X k) (G.mulVec (X 1)) = T k 1 := hX k 1
    rw [hj] at hkj
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_four,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hkj hk0 hk1
    linear_combination hkj - M 0 j * hk0 - M 1 j * hk1
  have hdet : 0 < T 0 0 * T 1 1 - T 0 1 * T 1 0 := by
    simpa [Matrix.det_fin_two] using hT
  have e00 := hTγ 0 0
  have e10 := hTγ 1 0
  have e01 := hTγ 0 1
  have e11 := hTγ 1 1
  have g00 : M 0 0 = 1 := by
    have h : (T 0 0 * T 1 1 - T 0 1 * T 1 0) * (M 0 0 - 1) = 0 := by
      linear_combination T 1 1 * e00 - T 0 1 * e10
    nlinarith
  have g10 : M 1 0 = 0 := by
    have h : (T 0 0 * T 1 1 - T 0 1 * T 1 0) * M 1 0 = 0 := by
      linear_combination T 0 0 * e10 - T 1 0 * e00
    nlinarith
  have g01 : M 0 1 = 0 := by
    have h : (T 0 0 * T 1 1 - T 0 1 * T 1 0) * M 0 1 = 0 := by
      linear_combination T 1 1 * e01 - T 0 1 * e11
    nlinarith
  have g11 : M 1 1 = 1 := by
    have h : (T 0 0 * T 1 1 - T 0 1 * T 1 0) * (M 1 1 - 1) = 0 := by
      linear_combination T 0 0 * e11 - T 1 0 * e01
    nlinarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact g00
  · exact g01
  · exact g10
  · exact g11

/-- The `SL(2, ℤ)`-stabilizer (proper automorphism set) of a `2 × 2` matrix `T`. -/
def autSL2 (T : Matrix (Fin 2) (Fin 2) ℤ) : Set SL(2, ℤ) :=
  {γ : SL(2, ℤ) | (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T * (γ : Matrix (Fin 2) (Fin 2) ℤ) = T}

/-- `autSL2 T` as a subgroup of `SL(2, ℤ)`. -/
def autSL2Subgroup (T : Matrix (Fin 2) (Fin 2) ℤ) : Subgroup SL(2, ℤ) where
  carrier := autSL2 T
  one_mem' := by
    show (1 : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T * (1 : Matrix (Fin 2) (Fin 2) ℤ) = T
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    set A : Matrix (Fin 2) (Fin 2) ℤ := (a : Matrix (Fin 2) (Fin 2) ℤ)
    set B : Matrix (Fin 2) (Fin 2) ℤ := (b : Matrix (Fin 2) (Fin 2) ℤ)
    show ((a * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T *
        ((a * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = T
    change Aᵀ * T * A = T at ha
    change Bᵀ * T * B = T at hb
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change (A * B)ᵀ * T * (A * B) = T
    rw [Matrix.transpose_mul]
    calc Bᵀ * Aᵀ * T * (A * B)
        = Bᵀ * (Aᵀ * T * A) * B := by simp only [Matrix.mul_assoc]
      _ = T := by rw [ha, hb]
  inv_mem' {a} ha := by
    set A : Matrix (Fin 2) (Fin 2) ℤ := (a : Matrix (Fin 2) (Fin 2) ℤ)
    set Ainv : Matrix (Fin 2) (Fin 2) ℤ := ((a⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
    change Ainvᵀ * T * Ainv = T
    change Aᵀ * T * A = T at ha
    have hmul : A * Ainv = 1 := by
      dsimp only [A, Ainv]
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have htr : (A * Ainv)ᵀ = Ainvᵀ * Aᵀ := Matrix.transpose_mul A Ainv
    calc Ainvᵀ * T * Ainv
        = Ainvᵀ * (Aᵀ * T * A) * Ainv := by rw [ha]
      _ = (Ainvᵀ * Aᵀ) * T * (A * Ainv) := by simp only [Matrix.mul_assoc]
      _ = T := by rw [← htr, hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Orbit–stabilizer divisibility**: whenever `0 < T.det` and `autSL2 T` is finite,
`Nat.card (autSL2 T)` divides `quatRep2 G T`. -/
theorem card_autSL2_dvd_quatRep2 (G : Matrix (Fin 4) (Fin 4) ℤ) {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : 0 < T.det) (hfin : (autSL2 T).Finite) :
    Nat.card (autSL2 T) ∣ quatRep2 G T := by
  let H := autSL2Subgroup T
  have : Finite H := hfin
  let instAct : MulAction H (quatRep2Set G T) :=
    { smul := fun g X ↦
        ⟨actMat2 (g⁻¹ : H).1.1 X.1, by
          have hg : (g⁻¹ : H).1.1ᵀ * T * (g⁻¹ : H).1.1 = T := (g⁻¹ : H).2
          have hmem := mem_quatRep2Set_actMat2 (g⁻¹ : H).1.1 X.2
          rwa [hg] at hmem⟩
      one_smul := fun X ↦ Subtype.ext (by
        show actMat2 (1⁻¹ : H).1.1 X.1 = X.1
        have h1 : (1⁻¹ : H).1.1 = 1 := by simp
        rw [h1]
        exact actMat2_one X.1)
      mul_smul := fun g₁ g₂ X ↦ Subtype.ext (by
        show actMat2 ((g₁ * g₂)⁻¹ : H).1.1 X.1 =
          actMat2 (g₁⁻¹ : H).1.1 (actMat2 (g₂⁻¹ : H).1.1 X.1)
        have hinv : ((g₁ * g₂)⁻¹ : H).1.1 = (g₂⁻¹ : H).1.1 * (g₁⁻¹ : H).1.1 := by
          rw [mul_inv_rev]
          rfl
        rw [hinv, actMat2_mul]) }
  have hcardH : Nat.card H = Nat.card (autSL2 T) := rfl
  rw [quatRep2, ← Nat.card_coe_set_eq, ← hcardH]
  refine @natCard_dvd_of_free_mulAction H (quatRep2Set G T) _ _ instAct fun g X hgX ↦ ?_
  have hfix : actMat2 (g⁻¹ : H).1.1 X.1 = X.1 := congrArg Subtype.val hgX
  have hginv1 : (g⁻¹ : H).1 = 1 := sl2_free_on_posDet hT X.2 (g⁻¹ : H).1 hfix
  have hginvH : (g⁻¹ : H) = 1 := Subtype.ext hginv1
  exact inv_eq_one.mp hginvH

/-! ## Section 2: Master Principal Genus-2 Unit-Embedding Theorem & Connecting-Ideal Vanishing -/

/-- The canonical principal binary matrix `!![2, D; D, (D ^ 2 - D) / 2]` of discriminant `D`. -/
def principalMatCan (D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2, D; D, (D ^ 2 - D) / 2]

/-- The Gauss-reduced principal binary matrix `!![2, b; b, (|D| + b ^ 2) / 2]` (`b = |D| % 2`)
of negative discriminant `D < 0`. -/
def principalMatRed (D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let b := D.natAbs % 2
  !![2, (b : ℤ); (b : ℤ), ((D.natAbs : ℤ) + (b : ℤ) ^ 2) / 2]

/-- Every fundamental discriminant `D` satisfies `4 ∣ D ^ 2 - D`. -/
theorem four_dvd_sq_sub_of_isFundamentalDiscr {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    4 ∣ D ^ 2 - D := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, _⟩ | ⟨hmod, _, _⟩
  · have h1 : D % 4 = 1 := hmod
    exact ⟨D * ((D - 1) / 4), by
      have hk : 4 * ((D - 1) / 4) = D - 1 := by omega
      linear_combination -D * hk⟩
  · have h0 : D % 4 = 0 := hmod
    exact ⟨(D / 4) * (D - 1), by
      have hk : 4 * (D / 4) = D := by omega
      linear_combination -(D - 1) * hk⟩

/-- Determinant of `principalMatCan D`: `det !![2, D; D, (D ^ 2 - D) / 2] = -D`. -/
theorem det_principalMatCan {D : ℤ} (hD4 : 4 ∣ D ^ 2 - D) :
    (principalMatCan D).det = -D := by
  obtain ⟨m, hm⟩ := hD4
  have hdiv : (D ^ 2 - D) / 2 = 2 * m := by omega
  simp only [principalMatCan, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hdiv]
  linarith [sq D]

/-- The upper-triangular `SL(2, ℤ)` matrix `!![1, ((|D| % 2) - D) / 2; 0, 1]` conjugating
`principalMatCan D` to `principalMatRed D`. -/
def reduceSL2 (D : ℤ) : SL(2, ℤ) :=
  ⟨!![1, (((D.natAbs % 2 : ℕ) : ℤ) - D) / 2; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- `(reduceSL2 D)ᵀ * principalMatCan D * (reduceSL2 D) = principalMatRed D` for `D < 0` with
`4 ∣ D ^ 2 - D`. -/
theorem reduceSL2_conj_principalMatCan {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    (reduceSL2 D : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * principalMatCan D *
        (reduceSL2 D : Matrix (Fin 2) (Fin 2) ℤ) =
      principalMatRed D := by
  obtain ⟨m, hm⟩ := hD4
  have hD_abs : |D| = -D := abs_of_neg hD_neg
  set b : ℤ := |D| % 2
  set k : ℤ := (b - D) / 2
  have hk2 : D + 2 * k = b := by omega
  have hdivCan : (D ^ 2 - D) / 2 = 2 * m := by omega
  have h11 : (k * 2 + D) * k + (k * D + (D ^ 2 - D) / 2) = (|D| + b ^ 2) / 2 := by
    rw [hdivCan]
    have h2 : 2 * ((k * 2 + D) * k + (k * D + 2 * m)) = |D| + b ^ 2 := by
      have hsq : (D + 2 * k) ^ 2 = b ^ 2 := by rw [hk2]
      linarith
    omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reduceSL2, principalMatCan, principalMatRed, Matrix.mul_apply, Fin.sum_univ_two]
  · exact (by linarith : 2 * k + D = b)
  · exact (by linarith : k * 2 + D = b)
  · exact h11

/-- Determinant of `principalMatRed D` for `D < 0`: `det (principalMatRed D) = D.natAbs`. -/
theorem det_principalMatRed {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    (principalMatRed D).det = D.natAbs := by
  rw [← reduceSL2_conj_principalMatCan hD_neg hD4, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, (reduceSL2 D).prop, det_principalMatCan hD4]
  have hD_abs : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
  linarith

/-- Explicit `SL(2, ℤ)` equivalence between `principalMatCan D` and `principalMatRed D`. -/
theorem exists_sl2_principalMatCan_eq_Red {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * principalMatCan D *
          (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        principalMatRed D :=
  ⟨reduceSL2 D, reduceSL2_conj_principalMatCan hD_neg hD4⟩

/-- `quatRep2` agrees on the Gauss-reduced and canonical principal discriminant-`D` matrices. -/
theorem quatRep2_principalMatRed_eq_Can (G : Matrix (Fin 4) (Fin 4) ℤ) {D : ℤ}
    (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    quatRep2 G (principalMatRed D) = quatRep2 G (principalMatCan D) := by
  rw [← reduceSL2_conj_principalMatCan hD_neg hD4]
  exact quatRep2_conj_sl2 G (principalMatCan D) (reduceSL2 D)

/-! ### Polarization and Quaternion-Order Genus-2 Bijection -/

/-- **Polarization identity**: if `2 * nrd (ofCoord b x) = x ⬝ᵥ G *ᵥ x` for a symmetric matrix `G`,
then `(x ⬝ᵥ G *ᵥ y : ℚ) = 2 * (ofCoord b x * star (ofCoord b y)).re`. -/
theorem dotProduct_mulVec_eq_two_mul_re_mul_star {c₁ c₃ : ℚ}
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (hnrd : ∀ x : Fin 4 → ℤ, 2 * nrd (ofCoord b x) = ((dotProduct x (G.mulVec x) : ℤ) : ℚ))
    (x y : Fin 4 → ℤ) :
    ((dotProduct x (G.mulVec y) : ℤ) : ℚ) = 2 * (ofCoord b x * star (ofCoord b y)).re := by
  have hquat : ∀ p q : ℍ[ℚ, c₁, 0, c₃],
      2 * nrd (p + q) - 2 * nrd p - 2 * nrd q = 4 * (p * star q).re := by
    intro p q
    simp [nrd]
    ring
  have hbil : dotProduct (x + y) (G.mulVec (x + y)) -
      dotProduct x (G.mulVec x) - dotProduct y (G.mulVec y) =
      2 * dotProduct x (G.mulVec y) := by
    have hcomm := dotProduct_mulVec_comm hsymm y x
    have hexp : dotProduct (x + y) (G.mulVec (x + y)) =
        dotProduct x (G.mulVec x) + dotProduct x (G.mulVec y) +
          dotProduct y (G.mulVec x) + dotProduct y (G.mulVec y) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    linarith
  have hsum := hnrd (x + y)
  rw [ofCoord_add] at hsum
  have hx := hnrd x
  have hy := hnrd y
  have hq := hquat (ofCoord b x) (ofCoord b y)
  have hbil_rat : ((dotProduct (x + y) (G.mulVec (x + y)) : ℤ) : ℚ) -
      ((dotProduct x (G.mulVec x) : ℤ) : ℚ) - ((dotProduct y (G.mulVec y) : ℤ) : ℚ) =
      2 * ((dotProduct x (G.mulVec y) : ℤ) : ℚ) := by
    exact_mod_cast hbil
  linarith

/-- Any subring `O ⊂ ℍ[ℚ, c₁, 0, c₃]` (`c₁ < 0`, `c₃ < 0`) closed under `star` whose elements have
half-integral reduced norm (`2 * nrd q ∈ ℤ`) automatically has non-negative integer reduced norms
`nrd q ∈ ℕ`. -/
theorem exists_nrd_eq_nat_of_two_mul_nrd_int {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (O : Subring ℍ[ℚ, c₁, 0, c₃]) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hO : (O : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (hstar : ∀ q ∈ O, star q ∈ O)
    (G : Matrix (Fin 4) (Fin 4) ℤ)
    (hnrd : ∀ x : Fin 4 → ℤ, 2 * nrd (ofCoord b x) = ((dotProduct x (G.mulVec x) : ℤ) : ℚ)) :
    ∀ q ∈ O, ∃ k : ℕ, nrd q = k := by
  intro q hq
  have hq_range : q ∈ Set.range (ofCoord b) := by rwa [← hO]
  obtain ⟨x, rfl⟩ := hq_range
  set m : ℤ := dotProduct x (G.mulVec x)
  have hm : 2 * nrd (ofCoord b x) = (m : ℚ) := hnrd x
  have hprod_mem : ofCoord b x * star (ofCoord b x) ∈ O :=
    O.mul_mem hq (hstar _ hq)
  have hprod_range : ofCoord b x * star (ofCoord b x) ∈ Set.range (ofCoord b) := by
    rwa [← hO]
  obtain ⟨y, hy⟩ := hprod_range
  set M : ℤ := dotProduct y (G.mulVec y)
  have hM : 2 * nrd (ofCoord b x * star (ofCoord b x)) = (M : ℚ) := by
    rw [← hy]
    exact hnrd y
  rw [nrd_mul_quat, nrd_star_quat] at hM
  have hsq_rat : ((m ^ 2 : ℤ) : ℚ) = ((2 * M : ℤ) : ℚ) := by
    push_cast
    linear_combination -(2 * nrd (ofCoord b x) + (m : ℚ)) * hm + 2 * hM
  have hsq : m ^ 2 = 2 * M := by exact_mod_cast hsq_rat
  have heven : Even m := by
    have h2 : Even (m * m) := ⟨M, by linarith⟩
    exact (Int.even_mul.mp h2).elim id id
  obtain ⟨t, ht⟩ := heven
  have hnrd_eq : nrd (ofCoord b x) = (t : ℚ) := by
    rw [ht] at hm
    push_cast at hm
    linarith
  have ht_nonneg : 0 ≤ t := by
    have h0 : (0 : ℚ) ≤ (t : ℚ) := by
      rw [← hnrd_eq]
      exact nrd_nonneg_of_neg hc₁ hc₃ _
    exact_mod_cast h0
  exact ⟨t.toNat, by rw [hnrd_eq]; exact_mod_cast (Int.toNat_of_nonneg ht_nonneg).symm⟩

/-- **Explicit Genus-2 Quaternion-Order Bijection**: for a definite quaternion order `O` with
injective `ℤ`-basis `b` and `2 · nrd (ofCoord b x) = x ⬝ᵥ G *ᵥ x`, representations of the canonical
principal matrix `principalMatCan D` (`D < 0`, `4 ∣ D ^ 2 - D`) correspond bijectively to pairs
`(u, z) ∈ Oˣ × embSet b D` via `(u, z) ↦ (u, u · ofCoord b z)`. -/
noncomputable def quatRep2OrderEquiv {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (O : Subring ℍ[ℚ, c₁, 0, c₃]) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hb : Function.Injective (ofCoord b))
    (hO : (O : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (hstar : ∀ q ∈ O, star q ∈ O)
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (hnrd : ∀ x : Fin 4 → ℤ, 2 * nrd (ofCoord b x) = ((dotProduct x (G.mulVec x) : ℤ) : ℚ))
    {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    quatRep2Set G (principalMatCan D) ≃ Oˣ × embSet b D := by
  have hint := exists_nrd_eq_nat_of_two_mul_nrd_int hc₁ hc₃ O b hO hstar G hnrd
  let eU := unitsEquivNrdOne O hstar hint
  have hmem_ofCoord : ∀ x : Fin 4 → ℤ, ofCoord b x ∈ O := fun x ↦ by
    rw [← SetLike.mem_coe, hO]
    exact ⟨x, rfl⟩
  have hrange : ∀ q : O, (q : ℍ[ℚ, c₁, 0, c₃]) ∈ Set.range (ofCoord b) := fun q ↦ by
    rw [← hO]
    exact q.2
  let coordOf : O → (Fin 4 → ℤ) := fun q ↦ (hrange q).choose
  have ofCoord_coordOf : ∀ q : O, ofCoord b (coordOf q) = (q : ℍ[ℚ, c₁, 0, c₃]) :=
    fun q ↦ (hrange q).choose_spec
  have coordOf_mk : ∀ (x : Fin 4 → ℤ) (hx : ofCoord b x ∈ O),
      coordOf ⟨ofCoord b x, hx⟩ = x := fun x hx ↦ hb (ofCoord_coordOf ⟨ofCoord b x, hx⟩)
  have hre_comm : ∀ a d : ℍ[ℚ, c₁, 0, c₃], (a * d).re = (d * a).re := fun a d ↦ by
    simp; ring
  have hstar_mul_self : ∀ a : ℍ[ℚ, c₁, 0, c₃], nrd a = 1 → star a * a = 1 := fun a ha ↦ by
    have hcomm : star a * a = a * star a := by ext <;> simp <;> ring
    rw [hcomm, mul_star_eq_nrd, ha]
    simp
  have hdiv_rat : (((D ^ 2 - D) / 2 : ℤ) : ℚ) / 2 = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
    obtain ⟨m, hm⟩ := hD4
    have h1 : (D ^ 2 - D) / 2 = 2 * m := by omega
    have hm_rat : (D : ℚ) ^ 2 - (D : ℚ) = 4 * (m : ℚ) := by exact_mod_cast hm
    rw [h1, hm_rat]
    push_cast
    ring
  refine
    { toFun := fun X ↦
        let u : ℍ[ℚ, c₁, 0, c₃] := ofCoord b (X.1 0)
        let v : ℍ[ℚ, c₁, 0, c₃] := ofCoord b (X.1 1)
        have hu_mem : u ∈ O := hmem_ofCoord (X.1 0)
        have hv_mem : v ∈ O := hmem_ofCoord (X.1 1)
        have hnrd_u : nrd u = 1 := by
          have h00 : dotProduct (X.1 0) (G.mulVec (X.1 0)) = 2 := X.2 0 0
          have h2 := hnrd (X.1 0)
          rw [h00] at h2
          push_cast at h2
          dsimp only [u]
          linarith
        let u_unit : Oˣ := eU.symm ⟨⟨u, hu_mem⟩, hnrd_u⟩
        let y : ℍ[ℚ, c₁, 0, c₃] := star u * v
        have hy_mem : y ∈ O := O.mul_mem (hstar u hu_mem) hv_mem
        let z : Fin 4 → ℤ := coordOf ⟨y, hy_mem⟩
        have hz : z ∈ embSet b D := by
          rw [embSet, Set.mem_ofPred_eq, root_iff _ (by exact_mod_cast hD_neg),
            ofCoord_coordOf ⟨y, hy_mem⟩]
          have h01 : ((dotProduct (X.1 0) (G.mulVec (X.1 1)) : ℤ) : ℚ) = (D : ℚ) := by
            exact_mod_cast X.2 0 1
          rw [dotProduct_mulVec_eq_two_mul_re_mul_star b G hsymm hnrd] at h01
          have hre_y : 2 * y.re = (D : ℚ) := by
            have heq_re : y.re = (u * star v).re := by
              dsimp only [y, u, v]
              simp
            rw [heq_re, ← h01]
          have hnrd_v : nrd v = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
            have h11 : ((dotProduct (X.1 1) (G.mulVec (X.1 1)) : ℤ) : ℚ) =
                (((D ^ 2 - D) / 2 : ℤ) : ℚ) := by
              exact_mod_cast X.2 1 1
            have h2 := hnrd (X.1 1)
            dsimp only [v]
            rw [← hdiv_rat]
            linarith
          have hnrd_y : nrd y = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
            dsimp only [y]
            rw [nrd_mul_quat, nrd_star_quat, hnrd_u, one_mul, hnrd_v]
          exact ⟨hre_y, hnrd_y⟩
        (u_unit, ⟨z, hz⟩)
      invFun := fun p ↦
        let u_unit : Oˣ := p.1
        let z : Fin 4 → ℤ := p.2.1
        let u : ℍ[ℚ, c₁, 0, c₃] := ((u_unit : O) : ℍ[ℚ, c₁, 0, c₃])
        let y : ℍ[ℚ, c₁, 0, c₃] := ofCoord b z
        have hu_mem : u ∈ O := (u_unit : O).2
        have hy_mem : y ∈ O := hmem_ofCoord z
        have hnrd_u : nrd u = 1 := (eU u_unit).2
        let X₀ : Fin 4 → ℤ := coordOf (u_unit : O)
        let X₁ : Fin 4 → ℤ := coordOf ⟨u * y, O.mul_mem hu_mem hy_mem⟩
        ⟨![X₀, X₁], by
          obtain ⟨hre_y, hnrd_y⟩ :=
            (root_iff y (D := (D : ℚ)) (by exact_mod_cast hD_neg)).mp p.2.2
          have hX₀ : ofCoord b X₀ = u := ofCoord_coordOf (u_unit : O)
          have hX₁ : ofCoord b X₁ = u * y := ofCoord_coordOf ⟨u * y, O.mul_mem hu_mem hy_mem⟩
          have h00 : dotProduct X₀ (G.mulVec X₀) = 2 := by
            have hq : ((dotProduct X₀ (G.mulVec X₀) : ℤ) : ℚ) = 2 := by
              rw [← hnrd X₀, hX₀, hnrd_u]
              norm_num
            exact_mod_cast hq
          have h01 : dotProduct X₀ (G.mulVec X₁) = D := by
            have hq : ((dotProduct X₀ (G.mulVec X₁) : ℤ) : ℚ) = (D : ℚ) := by
              rw [dotProduct_mulVec_eq_two_mul_re_mul_star b G hsymm hnrd, hX₀, hX₁, star_mul,
                hre_comm u (star y * star u), mul_assoc, hstar_mul_self u hnrd_u, mul_one]
              simpa using hre_y
            exact_mod_cast hq
          have h10 : dotProduct X₁ (G.mulVec X₀) = D := by
            rw [dotProduct_mulVec_comm hsymm, h01]
          have h11 : dotProduct X₁ (G.mulVec X₁) = (D ^ 2 - D) / 2 := by
            have hq : ((dotProduct X₁ (G.mulVec X₁) : ℤ) : ℚ) = (((D ^ 2 - D) / 2 : ℤ) : ℚ) := by
              rw [← hnrd X₁, hX₁, nrd_mul_quat, hnrd_u, one_mul, hnrd_y, ← hdiv_rat]
              ring
            exact_mod_cast hq
          intro i j
          fin_cases i <;> fin_cases j
          · exact h00
          · exact h01
          · exact h10
          · exact h11⟩
      left_inv := fun X ↦ by
        apply Subtype.ext
        funext i
        let u : ℍ[ℚ, c₁, 0, c₃] := ofCoord b (X.1 0)
        let v : ℍ[ℚ, c₁, 0, c₃] := ofCoord b (X.1 1)
        have hnrd_u : nrd u = 1 := by
          have h00 : dotProduct (X.1 0) (G.mulVec (X.1 0)) = 2 := X.2 0 0
          have h2 := hnrd (X.1 0)
          rw [h00] at h2
          push_cast at h2
          dsimp only [u]
          linarith
        have hus : u * star u = 1 := by
          rw [mul_star_eq_nrd, hnrd_u]
          simp
        fin_cases i
        · exact coordOf_mk (X.1 0) (hmem_ofCoord (X.1 0))
        · apply hb
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            ofCoord_coordOf]
          change u * (star u * v) = v
          rw [← mul_assoc, hus, one_mul]
      right_inv := fun ⟨u_unit, ⟨z, hz⟩⟩ ↦ by
        let u : ℍ[ℚ, c₁, 0, c₃] := ((u_unit : O) : ℍ[ℚ, c₁, 0, c₃])
        have hnrd_u : nrd u = 1 := (eU u_unit).2
        have hsu : star u * u = 1 := hstar_mul_self u hnrd_u
        apply Prod.ext
        · apply Units.ext
          apply Subtype.ext
          exact ofCoord_coordOf (u_unit : O)
        · apply Subtype.ext
          apply hb
          dsimp only
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, ofCoord_coordOf]
          change star u * (u * ofCoord b z) = ofCoord b z
          rw [← mul_assoc, hsu, one_mul] }

/-- **Master Principal Genus-2 Unit-Embedding Theorem (canonical form)**:
`quatRep2 G (principalMatCan D) = Nat.card Oˣ * (embSet b D).ncard`. -/
theorem quatRep2_order_principalMatCan {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (O : Subring ℍ[ℚ, c₁, 0, c₃]) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hb : Function.Injective (ofCoord b))
    (hO : (O : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (hstar : ∀ q ∈ O, star q ∈ O)
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (hnrd : ∀ x : Fin 4 → ℤ, 2 * nrd (ofCoord b x) = ((dotProduct x (G.mulVec x) : ℤ) : ℚ))
    {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    quatRep2 G (principalMatCan D) = Nat.card Oˣ * (embSet b D).ncard := by
  rw [quatRep2, ← Nat.card_coe_set_eq,
    Nat.card_congr (quatRep2OrderEquiv hc₁ hc₃ O b hb hO hstar G hsymm hnrd hD_neg hD4),
    Nat.card_prod, Nat.card_coe_set_eq]

/-- **Master Principal Genus-2 Unit-Embedding Theorem (Gauss-reduced form)**:
`quatRep2 G (principalMatRed D) = Nat.card Oˣ * (embSet b D).ncard`. -/
theorem quatRep2_order_principalMat {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (O : Subring ℍ[ℚ, c₁, 0, c₃]) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hb : Function.Injective (ofCoord b))
    (hO : (O : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (hstar : ∀ q ∈ O, star q ∈ O)
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (hnrd : ∀ x : Fin 4 → ℤ, 2 * nrd (ofCoord b x) = ((dotProduct x (G.mulVec x) : ℤ) : ℚ))
    {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    quatRep2 G (principalMatRed D) = Nat.card Oˣ * (embSet b D).ncard := by
  rw [quatRep2_principalMatRed_eq_Can G hD_neg hD4]
  exact quatRep2_order_principalMatCan hc₁ hc₃ O b hb hO hstar G hsymm hnrd hD_neg hD4

/-! ### Vanishing on Non-Principal Connecting Ideals -/

/-- If `G` represents no vector of norm `m` (`{x | x ⬝ᵥ G *ᵥ x = m} = ∅`), then `quatRep2 G T = 0`
for every binary matrix `T` with `T 0 0 = m`. -/
theorem quatRep2_eq_zero_of_shell_empty {G : Matrix (Fin 4) (Fin 4) ℤ} {m : ℤ}
    (hempty : {x : Fin 4 → ℤ | dotProduct x (G.mulVec x) = m} = ∅)
    {T : Matrix (Fin 2) (Fin 2) ℤ} (hT00 : T 0 0 = m) :
    quatRep2 G T = 0 := by
  have hset : quatRep2Set G T = ∅ := by
    ext X
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hX
    have h0 : X 0 ∈ ({x : Fin 4 → ℤ | dotProduct x (G.mulVec x) = m} : Set _) := by
      simp only [Set.mem_ofPred_eq, hX 0 0, hT00]
    rw [hempty] at h0
    exact h0
  rw [quatRep2, hset, Set.ncard_empty]

/-- Vanishing of `quatRep2` on both `principalMatCan D` and `principalMatRed D` whenever `G` has
no vectors of norm `2`. -/
theorem quatRep2_ideal_principalMat_eq_zero {G : Matrix (Fin 4) (Fin 4) ℤ}
    (hempty : {x : Fin 4 → ℤ | dotProduct x (G.mulVec x) = 2} = ∅) (D : ℤ) :
    quatRep2 G (principalMatCan D) = 0 ∧ quatRep2 G (principalMatRed D) = 0 :=
  ⟨quatRep2_eq_zero_of_shell_empty hempty rfl, quatRep2_eq_zero_of_shell_empty hempty rfl⟩

/-- Algebraic short-vector criterion: if `G * A = diag(N)` (`0 < N`, `G` symmetric positive
definite) and `A k k * m < N` for every `k : Fin 4` (`0 < m`), then `{x | x ⬝ᵥ G *ᵥ x = m} = ∅`. -/
theorem shell_empty_of_adj_mul_lt {G A : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    {N : ℕ} (hN : 0 < N) (hmul : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    {m : ℤ} (hm : 0 < m) (hlt : ∀ k : Fin 4, A k k * m < (N : ℤ)) :
    {x : Fin 4 → ℤ | dotProduct x (G.mulVec x) = m} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx0 : x = 0 := by
    funext k
    have hcs := coord_sq_le_of_mul_diagonal hsymm hN hmul hpos x k
    rw [hx] at hcs
    have hk := hlt k
    have hN_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hsq_lt : (x k) ^ 2 < 1 := by nlinarith
    have hbd := abs_le_of_sq_lt (b := 0) (by simpa using hsq_lt)
    show x k = 0
    omega
  rw [hx0] at hx
  simp [dotProduct, Matrix.mulVec] at hx
  omega

/-- Level `11` connecting ideal `gram12.G` has no integer vectors of norm `2` (`8 < 11`). -/
theorem shell_two_gram12_empty :
    {x : Fin 4 → ℤ | dotProduct x (gram12.G.mulVec x) = 2} = ∅ :=
  shell_empty_of_adj_mul_lt gram12.symm (by decide) gram12.mul gram12.pos (by decide)
    (fun k ↦ by fin_cases k <;> decide)

/-- Level `32` connecting ideal `gramI12.G` has no integer vectors of norm `2` (`16 < 32`). -/
theorem shell_two_gramI12_empty :
    {x : Fin 4 → ℤ | dotProduct x (gramI12.G.mulVec x) = 2} = ∅ :=
  shell_empty_of_adj_mul_lt gramI12.symm (by decide) gramI12.mul gramI12.pos (by decide)
    (fun k ↦ by fin_cases k <;> decide)

/-- Level `37` connecting ideal `gramB.G` has no integer vectors of norm `2` (`20 < 37`). -/
theorem shell_two_gramB_empty :
    {x : Fin 4 → ℤ | dotProduct x (gramB.G.mulVec x) = 2} = ∅ :=
  shell_empty_of_adj_mul_lt gramB.symm (by decide) gramB.mul gramB.pos (by decide)
    (fun k ↦ by fin_cases k <;> decide)

/-- Level `37` connecting bimodule `gramD.G` has no integer vectors of norm `2` (`24 < 37`). -/
theorem shell_two_gramD_empty :
    {x : Fin 4 → ℤ | dotProduct x (gramD.G.mulVec x) = 2} = ∅ :=
  shell_empty_of_adj_mul_lt gramD.symm (by decide) gramD.mul gramD.pos (by decide)
    (fun k ↦ by fin_cases k <;> decide)

/-! ## Section 3: Exact Yoshida Genus-2 Fourier Coefficients & Unconditional Böcherer `L`-Values -/

/-! ### Level 11 (`11a1`) -/

/-- The genus-2 Yoshida lift Fourier coefficient at level `11`:
`A₁₁(T) = (3 r_{O₁}^{(2)}(T) - 2 r_{O₂}^{(2)}(T) - r_{I₁₂}^{(2)}(T)) / 12`. -/
noncomputable def yoshidaCoeff11 (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  ((3 * (quatRep2 gram1.G T : ℤ) - 2 * (quatRep2 gram2.G T : ℤ) -
    (quatRep2 gram12.G T : ℤ) : ℤ) : ℚ) / 12

private theorem star_mem_O1_11 {q : B11} (hq : q ∈ O1) : star q ∈ O1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_O1, ofCoord_O1]
  ext <;> simp <;> ring

private theorem star_mem_O2_11 {q : B11} (hq : q ∈ O2) : star q ∈ O2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1 - x 2, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_O2, ofCoord_O2]
  ext <;> simp <;> ring

/-- At the canonical principal matrix `principalMatCan D` (`D < 0`, `4 ∣ D ^ 2 - D`),
`yoshidaCoeff11` equals Gross's weight-`3/2` coefficient `grossM11 D = e₁(D) - e₂(D)`. -/
theorem yoshidaCoeff11_principalMatCan {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    yoshidaCoeff11 (principalMatCan D) = (grossM11 D : ℚ) := by
  have h1 : quatRep2 gram1.G (principalMatCan D) = 4 * emb1 D := by
    rw [quatRep2_order_principalMatCan (by norm_num) (by norm_num) O1 basisO1
      ofCoord_O1_injective rfl (fun _ h ↦ star_mem_O1_11 h) gram1.G gram1.symm
      (fun x ↦ (two_mul_nrd_O1 x).trans (by exact_mod_cast qf_eq_dotProduct_mulVec gram1.G x))
      hD_neg hD4, card_units_O1]
    rfl
  have h2 : quatRep2 gram2.G (principalMatCan D) = 6 * emb2 D := by
    rw [quatRep2_order_principalMatCan (by norm_num) (by norm_num) O2 basisO2
      ofCoord_O2_injective rfl (fun _ h ↦ star_mem_O2_11 h) gram2.G gram2.symm
      (fun x ↦ (two_mul_nrd_O2 x).trans (by exact_mod_cast qf_eq_dotProduct_mulVec gram2.G x))
      hD_neg hD4, card_units_O2]
    rfl
  have h12 : quatRep2 gram12.G (principalMatCan D) = 0 :=
    (quatRep2_ideal_principalMat_eq_zero shell_two_gram12_empty D).1
  simp only [yoshidaCoeff11, h1, h2, h12, grossM11]
  push_cast
  ring

/-- **Level-11 Yoshida–Gross Principal Identity**: for every `D < 0` with `4 ∣ D ^ 2 - D`,
`yoshidaCoeff11 (principalMatRed D) = (grossM11 D : ℚ)`. -/
theorem yoshidaCoeff11_principalMat {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    yoshidaCoeff11 (principalMatRed D) = (grossM11 D : ℚ) := by
  simp only [yoshidaCoeff11, quatRep2_principalMatRed_eq_Can _ hD_neg hD4]
  exact yoshidaCoeff11_principalMatCan hD_neg hD4

/-! ### Level 32 (`32a`: Pizer Orders & Tunnell–Waldspurger–Böcherer) -/

/-- `#R₁ˣ = 6` for the level-`32` Pizer order `TunnellQuaternions.R1.toSubring`. -/
theorem card_units_R1_32 : Nat.card TunnellQuaternions.R1.toSubringˣ = 6 := by
  let e : TunnellQuaternions.R1ˣ ≃ TunnellQuaternions.R1.toSubringˣ :=
    { toFun := fun u ↦ ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
      invFun := fun u ↦ ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, TunnellQuaternions.card_units_R1]

/-- `#R₂ˣ = 2` for the level-`32` conjugate Pizer order `TunnellQuaternions.R2.toSubring`. -/
theorem card_units_R2_32 : Nat.card TunnellQuaternions.R2.toSubringˣ = 2 := by
  let e : TunnellQuaternions.R2ˣ ≃ TunnellQuaternions.R2.toSubringˣ :=
    { toFun := fun u ↦ ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
      invFun := fun u ↦ ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, TunnellQuaternions.card_units_R2]

/-- Two injective `ℤ`-bases generating the same quaternion lattice have identical `D`-embedding
counts `#(embSet b₁ D) = #(embSet b₂ D)`. -/
theorem ncard_embSet_eq_of_range_eq {c₁ c₃ : ℚ}
    {b₁ b₂ : Fin 4 → ℍ[ℚ, c₁, 0, c₃]}
    (hb₁ : Function.Injective (ofCoord b₁)) (hb₂ : Function.Injective (ofCoord b₂))
    (hrange : Set.range (ofCoord b₁) = Set.range (ofCoord b₂)) (D : ℤ) :
    (embSet b₁ D).ncard = (embSet b₂ D).ncard := by
  rw [← Set.ncard_image_of_injective (embSet b₁ D) hb₁,
    ← Set.ncard_image_of_injective (embSet b₂ D) hb₂]
  congr 1
  ext q
  simp only [Set.mem_image, embSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hq : ofCoord b₁ x ∈ Set.range (ofCoord b₂) := hrange ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hq
    exact ⟨y, by rwa [hy], hy⟩
  · rintro ⟨y, hy, rfl⟩
    have hq : ofCoord b₂ y ∈ Set.range (ofCoord b₁) := hrange.symm ▸ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hq
    exact ⟨x, by rwa [hx], hx⟩

private theorem ofCoord_R1_32_injective :
    Function.Injective (ofCoord TunnellQuaternions.basisR1) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [TunnellQuaternions.ofCoord_R1] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by rw [e1] at h0; linarith
    exact_mod_cast this
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by rw [e1] at h1; linarith
    exact_mod_cast this
  have e3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by rw [e1] at h2; linarith
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

private theorem ofCoord_R2_32_injective :
    Function.Injective (ofCoord TunnellQuaternions.basisR2) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [TunnellQuaternions.ofCoord_R2] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by rw [e1] at h0; linarith
    exact_mod_cast this
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by rw [e1] at h1; linarith
    exact_mod_cast this
  have e3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by rw [e1] at h2; linarith
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

private theorem star_mem_R1_32 {q : TunnellQuaternions.B2}
    (hq : q ∈ TunnellQuaternions.R1.toSubring) :
    star q ∈ TunnellQuaternions.R1.toSubring := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1, -x 1, -x 2, -x 3], ?_⟩
  rw [TunnellQuaternions.ofCoord_R1, TunnellQuaternions.ofCoord_R1]
  ext <;> simp <;> ring

private theorem star_mem_R2_32 {q : TunnellQuaternions.B2}
    (hq : q ∈ TunnellQuaternions.R2.toSubring) :
    star q ∈ TunnellQuaternions.R2.toSubring := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1, -x 1, -x 2, -x 3], ?_⟩
  rw [TunnellQuaternions.ofCoord_R2, TunnellQuaternions.ofCoord_R2]
  ext <;> simp <;> ring

/-- The genus-2 Yoshida lift Fourier coefficient at level `32`:
`A₃₂(T) = (r_{R₁}^{(2)}(T) - 3 r_{R₂}^{(2)}(T) + 2 r_{I₁₂}^{(2)}(T)) / 6`. -/
noncomputable def yoshidaCoeff32 (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gramR1.G T : ℤ) - 3 * (quatRep2 gramR2.G T : ℤ) +
    2 * (quatRep2 gramI12.G T : ℤ) : ℤ) : ℚ) / 6

/-- **Level-32 Yoshida–Tunnell Principal Identity**: for every `n : ℕ` with `n % 8 = 3`,
`yoshidaCoeff32 (principalMatRed (-n)) = ((tunnellSeries 1).coeff n : ℚ)`. -/
theorem yoshidaCoeff32_principalMat {n : ℕ} (hn8 : n % 8 = 3) :
    yoshidaCoeff32 (principalMatRed (-(n : ℤ))) =
      ((Siegel.Tunnell.tunnellSeries 1).coeff n : ℚ) := by
  have hD_neg : (-(n : ℤ)) < 0 := by omega
  have hD4 : 4 ∣ (-(n : ℤ)) ^ 2 - (-(n : ℤ)) := by
    refine ⟨16 * ((n / 8 : ℕ) : ℤ) ^ 2 + 14 * ((n / 8 : ℕ) : ℤ) + 3, ?_⟩
    have hn_eq : (n : ℤ) = 8 * ((n / 8 : ℕ) : ℤ) + 3 := by omega
    rw [hn_eq]
    ring
  have hr1 : quatRep2 gramR1.G (principalMatRed (-(n : ℤ))) = 6 * TunnellQuaternions.e1 n := by
    rw [quatRep2_order_principalMat (by norm_num) (by norm_num)
      TunnellQuaternions.R1.toSubring TunnellQuaternions.basisR1Red ofCoord_R1Red_injective
      TunnellQuaternions.range_ofCoord_basisR1Red.symm (fun _ h ↦ star_mem_R1_32 h)
      gramR1.G gramR1.symm
      (fun x ↦ (TunnellQuaternions.two_mul_nrd_R1Red x).trans
        (by exact_mod_cast qf_eq_dotProduct_mulVec gramR1.G x))
      hD_neg hD4, card_units_R1_32,
      ncard_embSet_eq_of_range_eq ofCoord_R1Red_injective ofCoord_R1_32_injective
        TunnellQuaternions.range_ofCoord_basisR1Red (-(n : ℤ))]
    rfl
  have hr2 : quatRep2 gramR2.G (principalMatRed (-(n : ℤ))) = 2 * TunnellQuaternions.e2 n := by
    rw [quatRep2_order_principalMat (by norm_num) (by norm_num)
      TunnellQuaternions.R2.toSubring TunnellQuaternions.basisR2Red ofCoord_R2Red_injective
      TunnellQuaternions.range_ofCoord_basisR2Red.symm (fun _ h ↦ star_mem_R2_32 h)
      gramR2.G gramR2.symm
      (fun x ↦ (TunnellQuaternions.two_mul_nrd_R2Red x).trans
        (by exact_mod_cast qf_eq_dotProduct_mulVec gramR2.G x))
      hD_neg hD4, card_units_R2_32,
      ncard_embSet_eq_of_range_eq ofCoord_R2Red_injective ofCoord_R2_32_injective
        TunnellQuaternions.range_ofCoord_basisR2Red (-(n : ℤ))]
    rfl
  have hr12 : quatRep2 gramI12.G (principalMatRed (-(n : ℤ))) = 0 :=
    (quatRep2_ideal_principalMat_eq_zero shell_two_gramI12_empty (-(n : ℤ))).2
  rw [yoshidaCoeff32, hr1, hr2, hr12,
    TunnellQuaternions.coeff_tunnellSeries_one_eq_emb_sub hn8]
  push_cast
  ring

/-- **Unconditional Böcherer Central `L`-Value Formula at Level `32` (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)`,
`√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) = (π² / 2) · ⟨f₃₂, f₃₂⟩ · A₃₂(principalMatRed (-n))²`. -/
theorem bocherer_central_L_32 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    (Real.sqrt (n : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      ((Real.pi : ℂ) ^ 2 / 2) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) *
        (yoshidaCoeff32 (principalMatRed (-(n : ℤ))) : ℂ) ^ 2 := by
  rw [tunnell_waldspurger_mod8_eq_3 hn_sq hn8 hD_fund, yoshidaCoeff32_principalMat hn8,
    Rat.cast_intCast]

/-- **Böcherer Vanishing Equivalence at Level `32` (`n ≡ 3 (mod 8)`)**:
`L(f₃₂ ⊗ χ_{-n}, 1) = 0 ↔ yoshidaCoeff32 (principalMatRed (-n)) = 0`. -/
theorem L_twist_eta32_eq_zero_iff_yoshidaCoeff32 {n : ℕ} (hn_sq : Squarefree n)
    (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 = 0 ↔
      yoshidaCoeff32 (principalMatRed (-(n : ℤ))) = 0 := by
  rw [L_twist_eta32_one_eq_zero_iff hn_sq hn8 hD_fund, yoshidaCoeff32_principalMat hn8,
    Int.cast_eq_zero]

/-! ### Level 37 (`37b1` Saito–Kurokawa–Yoshida Lift & `37a1` Diagonal Yoshida Lift) -/

private theorem star_mem_R1_37_local {q : B37} (hq : q ∈ R1) : star q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2 + x 3, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp <;> ring

private theorem star_mem_R2_37_local {q : B37} (hq : q ∈ R2) : star q ∈ R2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 1 + x 3, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R2, ofCoord_R2]
  ext <;> simp <;> ring

/-- The `37b1` genus-2 Saito–Kurokawa–Yoshida Fourier coefficient:
`A_{37b}(T) = (r_A^{(2)}(T) + r_B^{(2)}(T) - r_C^{(2)}(T) - r_D^{(2)}(T)) / 2`. -/
noncomputable def yoshidaCoeff37b (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gramA.G T : ℤ) + (quatRep2 gramB.G T : ℤ) -
    (quatRep2 gramC.G T : ℤ) - (quatRep2 gramD.G T : ℤ) : ℤ) : ℚ) / 2

/-- At `principalMatCan D` (`D < 0`, `4 ∣ D ^ 2 - D`), `yoshidaCoeff37b` equals `grossM D`. -/
theorem yoshidaCoeff37b_principalMatCan {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    yoshidaCoeff37b (principalMatCan D) = (grossM D : ℚ) := by
  have hA : quatRep2 gramA.G (principalMatCan D) = 2 * embA D := by
    rw [quatRep2_order_principalMatCan (by norm_num) (by norm_num) R1 basisR1
      ofCoord_R1_37_injective rfl (fun _ h ↦ star_mem_R1_37_local h) gramA.G gramA.symm
      (fun x ↦ (two_mul_nrd_R1 x).trans (by exact_mod_cast qf_eq_dotProduct_mulVec gramA.G x))
      hD_neg hD4, card_units_R1_37]
    rfl
  have hB : quatRep2 gramB.G (principalMatCan D) = 0 :=
    (quatRep2_ideal_principalMat_eq_zero shell_two_gramB_empty D).1
  have hC : quatRep2 gramC.G (principalMatCan D) = 2 * embC D := by
    rw [quatRep2_order_principalMatCan (by norm_num) (by norm_num) R2 basisR2
      ofCoord_R2_37_injective rfl (fun _ h ↦ star_mem_R2_37_local h) gramC.G gramC.symm
      (fun x ↦ (two_mul_nrd_R2 x).trans (by exact_mod_cast qf_eq_dotProduct_mulVec gramC.G x))
      hD_neg hD4, card_units_R2_37]
    rfl
  have hD : quatRep2 gramD.G (principalMatCan D) = 0 :=
    (quatRep2_ideal_principalMat_eq_zero shell_two_gramD_empty D).1
  simp only [yoshidaCoeff37b, hA, hB, hC, hD, grossM]
  push_cast
  ring

/-- **Level-37 (`37b1`) Yoshida–Gross Principal Identity**: for every `D < 0` with `4 ∣ D ^ 2 - D`,
`yoshidaCoeff37b (principalMatRed D) = (grossM D : ℚ)`. -/
theorem yoshidaCoeff37b_principalMat {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    yoshidaCoeff37b (principalMatRed D) = (grossM D : ℚ) := by
  simp only [yoshidaCoeff37b, quatRep2_principalMatRed_eq_Can _ hD_neg hD4]
  exact yoshidaCoeff37b_principalMatCan hD_neg hD4

/-! ### Diagonal `(37a1, 37a1)` Yoshida Lift & Multi-Class Character-Sum Böcherer Witnesses -/

/-- The `37a1` diagonal genus-2 Yoshida lift Fourier coefficient:
`A_{37a}(T) = (r_C^{(2)}(T) - r_D^{(2)}(T)) / 2`. -/
noncomputable def yoshidaCoeff37a (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gramC.G T : ℤ) - (quatRep2 gramD.G T : ℤ) : ℤ) : ℚ) / 2

/-- At `principalMatCan D` (`D < 0`, `4 ∣ D ^ 2 - D`), `yoshidaCoeff37a` equals `(embC D : ℚ)`. -/
theorem yoshidaCoeff37a_principalMatCan {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    yoshidaCoeff37a (principalMatCan D) = (embC D : ℚ) := by
  have hC : quatRep2 gramC.G (principalMatCan D) = 2 * embC D := by
    rw [quatRep2_order_principalMatCan (by norm_num) (by norm_num) R2 basisR2
      ofCoord_R2_37_injective rfl (fun _ h ↦ star_mem_R2_37_local h) gramC.G gramC.symm
      (fun x ↦ (two_mul_nrd_R2 x).trans (by exact_mod_cast qf_eq_dotProduct_mulVec gramC.G x))
      hD_neg hD4, card_units_R2_37]
    rfl
  have hD : quatRep2 gramD.G (principalMatCan D) = 0 :=
    (quatRep2_ideal_principalMat_eq_zero shell_two_gramD_empty D).1
  simp only [yoshidaCoeff37a, hC, hD]
  push_cast
  ring

/-- **Level-37 (`37a1`) Diagonal Yoshida Principal Identity**: for every `D < 0` with
`4 ∣ D ^ 2 - D`, `yoshidaCoeff37a (principalMatRed D) = (embC D : ℚ)` — non-zero whenever `O_D`
embeds into `R₂`, in contrast to `37a1`'s identically vanishing genus-1 ternary lift. -/
theorem yoshidaCoeff37a_principalMat {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    yoshidaCoeff37a (principalMatRed D) = (embC D : ℚ) := by
  simp only [yoshidaCoeff37a, quatRep2_principalMatRed_eq_Can _ hD_neg hD4]
  exact yoshidaCoeff37a_principalMatCan hD_neg hD4

/-- Coordinate bilinear pairing `x ⬝ᵥ G *ᵥ y` for kernel-evaluatable genus-2 box counts. -/
def bil4 (G : Matrix (Fin 4) (Fin 4) ℤ) (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) : ℤ :=
  a0 * (G 0 0 * b0 + G 0 1 * b1 + G 0 2 * b2 + G 0 3 * b3) +
  a1 * (G 1 0 * b0 + G 1 1 * b1 + G 1 2 * b2 + G 1 3 * b3) +
  a2 * (G 2 0 * b0 + G 2 1 * b1 + G 2 2 * b2 + G 2 3 * b3) +
  a3 * (G 3 0 * b0 + G 3 1 * b1 + G 3 2 * b2 + G 3 3 * b3)

theorem bil4_eq_dotProduct (G : Matrix (Fin 4) (Fin 4) ℤ) (x y : Fin 4 → ℤ) :
    bil4 G (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) = dotProduct x (G.mulVec y) := by
  simp [bil4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]

/-- Computable finite-box counter for `quatRep2 G T`, pruning on `(X 0)ᵀ G (X 0) = T 0 0` before
enumerating `X 1`. -/
def quatRep2BoxCount (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (b00 b01 b02 b03 b10 b11 b12 b13 : ℕ) : ℕ :=
  sumZ b00 fun a0 ↦ sumZ b01 fun a1 ↦ sumZ b02 fun a2 ↦ sumZ b03 fun a3 ↦
    if bil4 G a0 a1 a2 a3 a0 a1 a2 a3 = T 0 0 then
      sumZ b10 fun c0 ↦ sumZ b11 fun c1 ↦ sumZ b12 fun c2 ↦ sumZ b13 fun c3 ↦
        if bil4 G c0 c1 c2 c3 c0 c1 c2 c3 = T 1 1 ∧
           bil4 G a0 a1 a2 a3 c0 c1 c2 c3 = T 0 1 ∧
           bil4 G c0 c1 c2 c3 a0 a1 a2 a3 = T 1 0 then 1 else 0
    else 0

/-- **Finite-box evaluation of `quatRep2 G T`** whenever `A k k * T i i < N * (b_{ik} + 1) ^ 2`. -/
theorem quatRep2_eq_boxCount {G A : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    {N : ℕ} (hN : 0 < N) (hmul : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    (T : Matrix (Fin 2) (Fin 2) ℤ)
    (b00 b01 b02 b03 b10 b11 b12 b13 : ℕ)
    (hb00 : A 0 0 * T 0 0 < (N : ℤ) * ((b00 : ℤ) + 1) ^ 2)
    (hb01 : A 1 1 * T 0 0 < (N : ℤ) * ((b01 : ℤ) + 1) ^ 2)
    (hb02 : A 2 2 * T 0 0 < (N : ℤ) * ((b02 : ℤ) + 1) ^ 2)
    (hb03 : A 3 3 * T 0 0 < (N : ℤ) * ((b03 : ℤ) + 1) ^ 2)
    (hb10 : A 0 0 * T 1 1 < (N : ℤ) * ((b10 : ℤ) + 1) ^ 2)
    (hb11 : A 1 1 * T 1 1 < (N : ℤ) * ((b11 : ℤ) + 1) ^ 2)
    (hb12 : A 2 2 * T 1 1 < (N : ℤ) * ((b12 : ℤ) + 1) ^ 2)
    (hb13 : A 3 3 * T 1 1 < (N : ℤ) * ((b13 : ℤ) + 1) ^ 2) :
    quatRep2 G T = quatRep2BoxCount G T b00 b01 b02 b03 b10 b11 b12 b13 := by
  classical
  let F0 : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (-(b00 : ℤ)) b00 ×ˢ Finset.Icc (-(b01 : ℤ)) b01 ×ˢ
      Finset.Icc (-(b02 : ℤ)) b02 ×ˢ Finset.Icc (-(b03 : ℤ)) b03
  let F1 : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (-(b10 : ℤ)) b10 ×ˢ Finset.Icc (-(b11 : ℤ)) b11 ×ˢ
      Finset.Icc (-(b12 : ℤ)) b12 ×ˢ Finset.Icc (-(b13 : ℤ)) b13
  let pairOf : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) → (Fin 2 → Fin 4 → ℤ) :=
    fun ⟨u, v⟩ ↦ ![![u.1, u.2.1, u.2.2.1, u.2.2.2], ![v.1, v.2.1, v.2.2.1, v.2.2.2]]
  have hpair_inj : Function.Injective pairOf := by
    rintro ⟨⟨a0, a1, a2, a3⟩, ⟨c0, c1, c2, c3⟩⟩ ⟨⟨a0', a1', a2', a3'⟩, ⟨c0', c1', c2', c3'⟩⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have e00 := congrFun h0 0; have e01 := congrFun h0 1
    have e02 := congrFun h0 2; have e03 := congrFun h0 3
    have e10 := congrFun h1 0; have e11 := congrFun h1 1
    have e12 := congrFun h1 2; have e13 := congrFun h1 3
    simp [pairOf] at e00 e01 e02 e03 e10 e11 e12 e13
    subst e00 e01 e02 e03 e10 e11 e12 e13
    rfl
  let P : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) → Prop := fun ⟨u, v⟩ ↦
    bil4 G u.1 u.2.1 u.2.2.1 u.2.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2 = T 0 0 ∧
      (bil4 G v.1 v.2.1 v.2.2.1 v.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 = T 1 1 ∧
       bil4 G u.1 u.2.1 u.2.2.1 u.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 = T 0 1 ∧
       bil4 G v.1 v.2.1 v.2.2.1 v.2.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2 = T 1 0)
  have hbound : ∀ (i : Fin 2) (k : Fin 4) (b : ℕ) (X : Fin 2 → Fin 4 → ℤ),
      X ∈ quatRep2Set G T → A k k * T i i < (N : ℤ) * ((b : ℤ) + 1) ^ 2 →
      -(b : ℤ) ≤ X i k ∧ X i k ≤ b := by
    intro i k b X hX hb
    have hcs := coord_sq_le_of_mul_diagonal hsymm hN hmul hpos (X i) k
    rw [hX i i] at hcs
    have hN_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hsq : (X i k) ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith
    exact abs_le_of_sq_lt hsq
  have hset : quatRep2Set G T = pairOf '' (((F0 ×ˢ F1).filter P : Finset _) : Set _) := by
    ext X
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hX
      refine ⟨((X 0 0, X 0 1, X 0 2, X 0 3), (X 1 0, X 1 1, X 1 2, X 1 3)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [F0, Finset.mem_product, Finset.mem_Icc]
        exact ⟨hbound 0 0 b00 X hX hb00, hbound 0 1 b01 X hX hb01,
          hbound 0 2 b02 X hX hb02, hbound 0 3 b03 X hX hb03⟩
      · simp only [F1, Finset.mem_product, Finset.mem_Icc]
        exact ⟨hbound 1 0 b10 X hX hb10, hbound 1 1 b11 X hX hb11,
          hbound 1 2 b12 X hX hb12, hbound 1 3 b13 X hX hb13⟩
      · simp only [P, bil4_eq_dotProduct]
        exact ⟨hX 0 0, hX 1 1, hX 0 1, hX 1 0⟩
      · ext i k
        fin_cases i <;> fin_cases k <;> rfl
    · rintro ⟨⟨⟨a0, a1, a2, a3⟩, ⟨c0, c1, c2, c3⟩⟩, ⟨_, hP⟩, rfl⟩
      obtain ⟨h00, h11, h01, h10⟩ := hP
      intro i j
      rw [← bil4_eq_dotProduct]
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11
  rw [quatRep2, hset, Set.ncard_image_of_injective _ hpair_inj, Set.ncard_coe_finset,
    Finset.card_filter, Finset.sum_product]
  have hprune : ∑ u ∈ F0, ∑ v ∈ F1, (if P (u, v) then 1 else 0) =
      ∑ u ∈ F0,
        if bil4 G u.1 u.2.1 u.2.2.1 u.2.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2 = T 0 0 then
          ∑ v ∈ F1,
            if bil4 G v.1 v.2.1 v.2.2.1 v.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 = T 1 1 ∧
               bil4 G u.1 u.2.1 u.2.2.1 u.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 = T 0 1 ∧
               bil4 G v.1 v.2.1 v.2.2.1 v.2.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2 = T 1 0 then 1 else 0
        else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [P]
    by_cases hu : bil4 G u.1 u.2.1 u.2.2.1 u.2.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2 = T 0 0 <;>
      simp [hu]
  rw [hprune, quatRep2BoxCount]
  dsimp only [F0, F1]
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun a0 _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun a1 _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun a2 _ ↦ ?_
  rw [sumZ_eq]
  refine Finset.sum_congr rfl fun a3 _ ↦ ?_
  split_ifs with h0
  · rw [Finset.sum_product, sumZ_eq]
    refine Finset.sum_congr rfl fun c0 _ ↦ ?_
    rw [Finset.sum_product, sumZ_eq]
    refine Finset.sum_congr rfl fun c1 _ ↦ ?_
    rw [Finset.sum_product, sumZ_eq]
    refine Finset.sum_congr rfl fun c2 _ ↦ ?_
    rw [sumZ_eq]
  · rfl

/-- Level `37` lattice `gramC.G` (`R₂`) has no vectors of norm `4` (`r_C(4) = 0`). -/
theorem shell_four_gramC_empty :
    {x : Fin 4 → ℤ | dotProduct x (gramC.G.mulVec x) = 4} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h0 := coord_sq_le_of_mul_diagonal gramC.symm (by decide) gramC.mul gramC.pos x 0
  have h1 := coord_sq_le_of_mul_diagonal gramC.symm (by decide) gramC.mul gramC.pos x 1
  have h2 := coord_sq_le_of_mul_diagonal gramC.symm (by decide) gramC.mul gramC.pos x 2
  have h3 := coord_sq_le_of_mul_diagonal gramC.symm (by decide) gramC.mul gramC.pos x 3
  rw [hx] at h0 h1 h2 h3
  have ha0 : gramC.A 0 0 = 20 := rfl
  have ha1 : gramC.A 1 1 = 6 := rfl
  have ha2 : gramC.A 2 2 = 4 := rfl
  have ha3 : gramC.A 3 3 = 4 := rfl
  rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  norm_num at h0 h1 h2 h3
  have hx1 : x 1 = 0 := by
    have hbd := abs_le_of_sq_lt (b := 0) (y := x 1) (by push_cast; nlinarith)
    omega
  have hx2 : x 2 = 0 := by
    have hbd := abs_le_of_sq_lt (b := 0) (y := x 2) (by push_cast; nlinarith)
    omega
  have hx3 : x 3 = 0 := by
    have hbd := abs_le_of_sq_lt (b := 0) (y := x 3) (by push_cast; nlinarith)
    omega
  have hx0_bd : -1 ≤ x 0 ∧ x 0 ≤ 1 := by
    simpa using abs_le_of_sq_lt (b := 1) (y := x 0) (by push_cast; nlinarith)
  have hval : dotProduct x (gramC.G.mulVec x) = 2 * (x 0) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hx1, hx2, hx3, gramC]
    ring
  rw [hval] at hx
  rcases (by omega : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1) with hx0 | hx0 | hx0 <;>
    (rw [hx0] at hx; norm_num at hx)

/-! #### `Cl(-15) ≅ ℤ/2ℤ` Multi-Class Witnesses for `37a1` -/

/-- Principal class of `D = -15`: `yoshidaCoeff37a !![2, 1; 1, 8] = 2`. -/
theorem yoshidaCoeff37a_neg15_T1 : yoshidaCoeff37a !![2, 1; 1, 8] = 2 := by
  have hred : principalMatRed (-15) = !![2, 1; 1, 8] := by decide
  rw [← hred, yoshidaCoeff37a_principalMat (by decide) (by decide)]
  have hemb : embC (-(15 : ℕ)) = 2 :=
    (embC_eq (by decide) (by decide)).trans (by decide)
  simpa using congrArg (Nat.cast : ℕ → ℚ) hemb

/-- Non-principal class of `D = -15`: `yoshidaCoeff37a !![4, 1; 1, 4] = -2`. -/
theorem yoshidaCoeff37a_neg15_T2 : yoshidaCoeff37a !![4, 1; 1, 4] = -2 := by
  have hC : quatRep2 gramC.G !![4, 1; 1, 4] = 0 :=
    quatRep2_eq_zero_of_shell_empty shell_four_gramC_empty rfl
  have hD : quatRep2 gramD.G !![4, 1; 1, 4] = 4 := by
    rw [quatRep2_eq_boxCount gramD.symm (by decide) gramD.mul gramD.pos !![4, 1; 1, 4]
      1 1 0 0 1 1 0 0
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  simp only [yoshidaCoeff37a, hC, hD]
  norm_num

/-- **Untwisted `Cl(-15)` Böcherer sum for `37a1` vanishes**, reflecting
`L(37a1, 1) · L(37a1 ⊗ χ_{-15}, 1) = 0` (`L(37a1, 1) = 0`). -/
theorem bochererSum37a_neg15_trivial :
    yoshidaCoeff37a !![2, 1; 1, 8] / 2 + yoshidaCoeff37a !![4, 1; 1, 4] / 2 = 0 := by
  rw [yoshidaCoeff37a_neg15_T1, yoshidaCoeff37a_neg15_T2]
  norm_num

/-- **Genus-character `χ_gen = (+1, -1)` Böcherer sum for `37a1` at `D = -15` equals `2 ≠ 0`**,
reflecting `L(37a1 ⊗ χ_{-3}, 1) · L(37a1 ⊗ χ_5, 1) ≠ 0`. -/
theorem bochererSum37a_neg15_genus :
    yoshidaCoeff37a !![2, 1; 1, 8] / 2 - yoshidaCoeff37a !![4, 1; 1, 4] / 2 = 2 := by
  rw [yoshidaCoeff37a_neg15_T1, yoshidaCoeff37a_neg15_T2]
  norm_num

theorem bochererSum37a_neg15_genus_ne_zero :
    yoshidaCoeff37a !![2, 1; 1, 8] / 2 - yoshidaCoeff37a !![4, 1; 1, 4] / 2 ≠ 0 := by
  rw [bochererSum37a_neg15_genus]
  norm_num

/-! #### `Cl(-23) ≅ ℤ/3ℤ` Multi-Class Witnesses for `37a1` -/

/-- Principal class of `D = -23`: `yoshidaCoeff37a !![2, 1; 1, 12] = 2`. -/
theorem yoshidaCoeff37a_neg23_T1 : yoshidaCoeff37a !![2, 1; 1, 12] = 2 := by
  have hred : principalMatRed (-23) = !![2, 1; 1, 12] := by decide
  rw [← hred, yoshidaCoeff37a_principalMat (by decide) (by decide)]
  have hemb : embC (-(23 : ℕ)) = 2 :=
    (embC_eq (by decide) (by decide)).trans (by decide)
  simpa using congrArg (Nat.cast : ℕ → ℚ) hemb

/-- Second reduced class of `D = -23`: `yoshidaCoeff37a !![4, 1; 1, 6] = -1`. -/
theorem yoshidaCoeff37a_neg23_T2 : yoshidaCoeff37a !![4, 1; 1, 6] = -1 := by
  have hC : quatRep2 gramC.G !![4, 1; 1, 6] = 0 :=
    quatRep2_eq_zero_of_shell_empty shell_four_gramC_empty rfl
  have hD : quatRep2 gramD.G !![4, 1; 1, 6] = 2 := by
    rw [quatRep2_eq_boxCount gramD.symm (by decide) gramD.mul gramD.pos !![4, 1; 1, 6]
      1 1 0 0 1 1 1 0
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  simp only [yoshidaCoeff37a, hC, hD]
  norm_num

/-- Third (opposite) reduced class of `D = -23`: `yoshidaCoeff37a !![4, -1; -1, 6] = -1`. -/
theorem yoshidaCoeff37a_neg23_T3 : yoshidaCoeff37a !![4, -1; -1, 6] = -1 := by
  have hC : quatRep2 gramC.G !![4, -1; -1, 6] = 0 :=
    quatRep2_eq_zero_of_shell_empty shell_four_gramC_empty rfl
  have hD : quatRep2 gramD.G !![4, -1; -1, 6] = 2 := by
    rw [quatRep2_eq_boxCount gramD.symm (by decide) gramD.mul gramD.pos !![4, -1; -1, 6]
      1 1 0 0 1 1 1 0
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  simp only [yoshidaCoeff37a, hC, hD]
  norm_num

/-- **Untwisted `Cl(-23)` Böcherer sum for `37a1` vanishes**: `2/2 + (-1)/2 + (-1)/2 = 0`. -/
theorem bochererSum37a_neg23_trivial :
    yoshidaCoeff37a !![2, 1; 1, 12] / 2 + yoshidaCoeff37a !![4, 1; 1, 6] / 2 +
      yoshidaCoeff37a !![4, -1; -1, 6] / 2 = 0 := by
  rw [yoshidaCoeff37a_neg23_T1, yoshidaCoeff37a_neg23_T2, yoshidaCoeff37a_neg23_T3]
  norm_num

/-- **Cubic class-character `Cl(-23) ≅ ℤ/3ℤ` Böcherer sum for `37a1`**: for any primitive cube root
of unity `ω : ℂ` (`1 + ω + ω ^ 2 = 0`), the twisted sum equals `3 / 2 ≠ 0`. -/
theorem bochererSum37a_neg23_cubic {ω : ℂ} (hω : 1 + ω + ω ^ 2 = 0) :
    (yoshidaCoeff37a !![2, 1; 1, 12] : ℂ) / 2 +
      ω * ((yoshidaCoeff37a !![4, 1; 1, 6] : ℂ) / 2) +
      ω ^ 2 * ((yoshidaCoeff37a !![4, -1; -1, 6] : ℂ) / 2) = 3 / 2 := by
  rw [yoshidaCoeff37a_neg23_T1, yoshidaCoeff37a_neg23_T2, yoshidaCoeff37a_neg23_T3]
  push_cast
  linear_combination (-1 / 2 : ℂ) * hω

theorem bochererSum37a_neg23_cubic_ne_zero {ω : ℂ} (hω : 1 + ω + ω ^ 2 = 0) :
    (yoshidaCoeff37a !![2, 1; 1, 12] : ℂ) / 2 +
      ω * ((yoshidaCoeff37a !![4, 1; 1, 6] : ℂ) / 2) +
      ω ^ 2 * ((yoshidaCoeff37a !![4, -1; -1, 6] : ℂ) / 2) ≠ 0 := by
  rw [bochererSum37a_neg23_cubic hω]
  norm_num

end TauTrack.GrossZagier.BochererBridge
