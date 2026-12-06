module

public import TauTrack.Siegel.FundamentalDomain
public import TauTrack.Siegel.Generation
import Mathlib.Tactic

/-!
# Minkowski reduction over `ℝ`

Every positive definite real symmetric matrix `Y` has a Minkowski-reduced representative
`U Y Uᵀ`, `U ∈ GL(m, ℤ)` (Minkowski 1905).

* `exists_lower_bound`: a positive definite form satisfies `μ ‖v‖² ≤ vᵀ Y v` for some `μ > 0`. The
  form has a positive minimum on the unit sphere of the sup norm, which is compact.
* `finite_qInt_le`: **an ellipsoid `vᵀ Y v ≤ c` contains finitely many integral points.**
* `exists_min_of_finite_sublevel`: if a real function has finite sublevel sets, every nonempty
  family of its values has a least element. This is the discreteness used twice in reduction
  theory: here, and for the maximum of `det Im` on an orbit (`Siegel/HeightMax.lean`).
* `gcd_Ici_eq_one_iff`: `gcd(g_k, …, g_{m−1}) = 1` iff some `w` supported on `{k, …}` has
  `w ⬝ g = 1` (Bezout).
* `exists_lexMin`: some `U` is *lexicographically minimal*. For every `k`, the `k`-th row of `U`
  has the least value of the form among all `U'` that agree with `U` before row `k`. The rows are
  chosen one at a time, each a minimum by `exists_min_of_finite_sublevel`.
* `minkowskiFirst_of_lexMin`: for a lexicographically minimal `U`, `y_kk ≤ gᵀ Y' g` whenever
  `gcd(g_k, …) = 1`, with `Y' = U Y Uᵀ`. The proof completes `e_0, …, e_{k−1}, g` to a unimodular
  matrix (`Generation.exists_unit_mulVec_eq_single`). Multiplying `U` by it on the left keeps the
  rows before `k` and makes row `k` equal to `gᵀ U`.
* `exists_minkowskiReduced`: **Minkowski's reduction theorem**. The sign conditions
  `y_{k,k+1} ≥ 0` come from a diagonal `±1` matrix, chosen one entry at a time. It changes no
  value of the form and no gcd.

TauCeti's `IntegralLattice.IsPosSemidef.exists_isMinkowskiReduced` is the same statement for
integral lattices, where integer norms make the minima exist for free.

## Status (29 Nov 2026)

* Proved: existence of a reduced representative.
* Open: Minkowski's bound `y₁₁ ⋯ y_nn ≤ c_n det Y` for reduced `Y` (Minkowski 1905). It is the
  key input for the finitely many walls of `F_n` and for the finite volume of `F_n`. The usual
  proof is by induction on `n` with the successive minima. Medium hard; not tried.
* Open: a reduced form in the interior of the reduction domain is unique up to `±1`.
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

/-! ## Integral points in an ellipsoid -/

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integral vector as a real vector. -/
def castv (x : ι → ℤ) : ι → ℝ := fun i ↦ (x i : ℝ)

/-- The value `xᵀ A x` of a real form at an integral vector. -/
noncomputable def qInt (A : Matrix ι ι ℝ) (x : ι → ℤ) : ℝ := castv x ⬝ᵥ (A *ᵥ castv x)

theorem qform_smul (A : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    (c • v) ⬝ᵥ (A *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

theorem continuous_qform (A : Matrix ι ι ℝ) : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- **A positive definite form is bounded below by `μ ‖v‖²`.** -/
theorem exists_lower_bound {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ μ > 0, ∀ v : ι → ℝ, μ * ‖v‖ ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v) := fun v hv ↦ by
    simpa using hA.dotProduct_mulVec_pos hv
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    subst this; simp
  · obtain ⟨i₀⟩ := hι
    have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
      ⟨Pi.single i₀ 1, by simp [Pi.norm_single]⟩
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hne
      (continuous_qform A).continuousOn
    have hu0 : u ≠ 0 := by
      rintro rfl; simp at hu
    refine ⟨u ⬝ᵥ (A *ᵥ u), hpos u hu0, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    have h1 := hmin hw
    simp only [Set.mem_ofPred_eq, qform_smul] at h1
    have h2 : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * (v ⬝ᵥ (A *ᵥ v))) = v ⬝ᵥ (A *ᵥ v) := by
      field_simp
    calc (u ⬝ᵥ (A *ᵥ u)) * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * (v ⬝ᵥ (A *ᵥ v))) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = v ⬝ᵥ (A *ᵥ v) := by rw [mul_comm]; exact h2

/-- **An ellipsoid contains finitely many integral points.** -/
theorem finite_qInt_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : ℝ) :
    {x : ι → ℤ | qInt A x ≤ c}.Finite := by
  obtain ⟨μ, hμ, hb⟩ := exists_lower_bound hA
  set N : ℤ := ⌈c / μ⌉
  refine (Set.Finite.pi (t := fun _ : ι ↦ Set.Icc (-N) N) fun _ ↦ Set.finite_Icc _ _).subset ?_
  intro x hx i _
  have hx' : μ * ‖castv x‖ ^ 2 ≤ c := (hb _).trans hx
  have hi : ((x i : ℝ)) ^ 2 ≤ c / μ := by
    rw [le_div_iff₀ hμ]
    have : ‖(x i : ℝ)‖ ≤ ‖castv x‖ := norm_le_pi_norm (castv x) i
    have h0 : ‖(x i : ℝ)‖ ^ 2 ≤ ‖castv x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [Real.norm_eq_abs, sq_abs] at h0
    nlinarith
  have hsq : |x i| ≤ x i ^ 2 := by
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · have := Int.one_le_abs h; nlinarith [sq_abs (x i)]
  have hN : ((x i ^ 2 : ℤ) : ℝ) ≤ c / μ := by push_cast; exact hi
  have h1 : x i ^ 2 ≤ N := by
    have : ((x i ^ 2 : ℤ) : ℝ) ≤ (N : ℝ) := hN.trans (Int.le_ceil _)
    exact_mod_cast this
  have h2 := abs_le.mp (hsq.trans h1)
  exact ⟨h2.1, h2.2⟩

/-- If `f` has finite sublevel sets, every nonempty family of its values has a least element. -/
theorem exists_min_of_finite_sublevel {α β : Type*} (f : α → ℝ)
    (hf : ∀ c, {a | f a ≤ c}.Finite) (g : β → α) (P : β → Prop) (hP : ∃ b, P b) :
    ∃ b, P b ∧ ∀ b', P b' → f (g b) ≤ f (g b') := by
  obtain ⟨b₀, hb₀⟩ := hP
  let s : Set α := {a | f a ≤ f (g b₀) ∧ ∃ b, P b ∧ g b = a}
  have hs : s.Finite := (hf (f (g b₀))).subset fun a ha ↦ ha.1
  have hne : s.Nonempty := ⟨g b₀, le_rfl, b₀, hb₀, rfl⟩
  obtain ⟨a, ⟨-, b, hb, rfl⟩, hmin⟩ := Set.exists_min_image s f hs hne
  refine ⟨b, hb, fun b' hb' ↦ ?_⟩
  by_cases h : f (g b') ≤ f (g b₀)
  · exact hmin _ ⟨h, b', hb', rfl⟩
  · have := hmin _ ⟨le_rfl, b₀, hb₀, rfl⟩
    linarith [not_le.mp h]

end Finite

/-! ## The action of `GL(m, ℤ)` on forms -/

section Transform

variable {m : ℕ}

local notation "ιℝ" => RingHom.mapMatrix (Int.castRingHom ℝ)

/-- `U Y Uᵀ` for `U ∈ GL(m, ℤ)`. -/
noncomputable def transform (Y : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ιℝ U * Y * (ιℝ U)ᵀ

theorem castv_vecMul (v : Fin m → ℤ) (U : Matrix (Fin m) (Fin m) ℤ) :
    castv (v ᵥ* U) = castv v ᵥ* ιℝ U := by
  ext j
  simp [castv, vecMul, dotProduct]

theorem qInt_transform (Y : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℤ)
    (v : Fin m → ℤ) : qInt (transform Y U) v = qInt Y (v ᵥ* U) := by
  rw [qInt, qInt, castv_vecMul, transform, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    mulVec_transpose]

theorem qInt_single (A : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    qInt A (Pi.single k 1) = A k k := by
  have : castv (Pi.single k 1 : Fin m → ℤ) = Pi.single k 1 := by
    ext j; simp [castv, Pi.single_apply]
  rw [qInt, this, mulVec_single_one]
  simp

theorem transform_diag (Y : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin m) : transform Y U k k = qInt Y (U.row k) := by
  rw [show transform Y U k k = qInt (transform Y U) (Pi.single k 1) from (qInt_single _ k).symm,
    qInt_transform, single_one_vecMul]

theorem transform_mul (Y : Matrix (Fin m) (Fin m) ℝ) (V U : Matrix (Fin m) (Fin m) ℤ) :
    transform Y (V * U) = transform (transform Y U) V := by
  simp only [transform, map_mul, transpose_mul, Matrix.mul_assoc]

end Transform

/-! ## Bezout on the tail -/

theorem gcd_Ici_eq_one_iff {m : ℕ} (k : Fin m) (g : Fin m → ℤ) :
    (Finset.Ici k).gcd g = 1 ↔ ∃ w : Fin m → ℤ, (∀ j, j < k → w j = 0) ∧ w ⬝ᵥ g = 1 := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Finset.gcd_eq_sum_mul (Finset.Ici k) g
    refine ⟨fun j ↦ if k ≤ j then w j else 0, fun j hj ↦ by simp [not_le.mpr hj], ?_⟩
    rw [h] at hw
    rw [hw, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ k ≤ j)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun j ↦ ¬ k ≤ j),
        (if k ≤ x then w x else 0) * g x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [h2, add_zero]
    have h3 : Finset.univ.filter (fun j : Fin m ↦ k ≤ j) = Finset.Ici k := by
      ext j; simp
    rw [h3]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ite_eq_left (Finset.mem_Ici.mp hx), mul_comm]
  · rintro ⟨w, hw0, hw⟩
    have hd : (Finset.Ici k).gcd g ∣ 1 := by
      rw [← hw, dotProduct]
      refine Finset.dvd_sum fun j _ ↦ ?_
      by_cases hj : k ≤ j
      · exact Dvd.dvd.mul_left (Finset.gcd_dvd (Finset.mem_Ici.mpr hj)) _
      · simp [hw0 j (not_le.mp hj)]
    have hn : 0 ≤ (Finset.Ici k).gcd g :=
      Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
    exact Int.eq_one_of_dvd_one hn hd

/-! ## Lexicographic minima -/

section Lex

variable {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℝ}

/-- `U` is lexicographically minimal for `Y`: each row has the least value of the form among the
unimodular matrices agreeing with `U` before it. -/
def IsLexMin (Y : Matrix (Fin m) (Fin m) ℝ) (U : (Matrix (Fin m) (Fin m) ℤ)ˣ) : Prop :=
  ∀ j : Fin m, ∀ U' : (Matrix (Fin m) (Fin m) ℤ)ˣ, (∀ i, i < j → U'.1.row i = U.1.row i) →
    qInt Y (U.1.row j) ≤ qInt Y (U'.1.row j)

theorem exists_lexMin_aux (hY : Y.PosDef) (k : ℕ) :
    ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ, ∀ j : Fin m, j.1 < k →
      ∀ U' : (Matrix (Fin m) (Fin m) ℤ)ˣ, (∀ i, i < j → U'.1.row i = U.1.row i) →
        qInt Y (U.1.row j) ≤ qInt Y (U'.1.row j) := by
  induction k with
  | zero => exact ⟨1, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    by_cases hk : k < m
    · set jk : Fin m := ⟨k, hk⟩
      obtain ⟨U₁, hU₁, hmin⟩ := exists_min_of_finite_sublevel (qInt Y) (finite_qInt_le hY)
        (fun U' : (Matrix (Fin m) (Fin m) ℤ)ˣ ↦ U'.1.row jk)
        (fun U' ↦ ∀ i, i < jk → U'.1.row i = U.1.row i) ⟨U, fun _ _ ↦ rfl⟩
      refine ⟨U₁, fun j hj U' hU' ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
      · have hjlt : j < jk := hjk
        have e : U₁.1.row j = U.1.row j := hU₁ j hjlt
        rw [e]
        refine hU j hjk U' fun i hi ↦ (hU' i hi).trans (hU₁ i (hi.trans hjlt))
      · have hjeq : j = jk := Fin.ext hjk
        subst hjeq
        exact hmin U' fun i hi ↦ (hU' i hi).trans (hU₁ i hi)
    · exact ⟨U, fun j hj ↦ hU j (by omega)⟩

theorem exists_lexMin (hY : Y.PosDef) : ∃ U, IsLexMin Y U := by
  obtain ⟨U, hU⟩ := exists_lexMin_aux hY m
  exact ⟨U, fun j ↦ hU j j.2⟩

/-- The unimodular completion: if `gcd(g_k, …) = 1`, some `W ∈ GL(m, ℤ)` has rows
`e_0, …, e_{k−1}, g` in positions `0, …, k`. -/
theorem exists_completion (k : Fin m) (g : Fin m → ℤ) (hg : (Finset.Ici k).gcd g = 1) :
    ∃ W : (Matrix (Fin m) (Fin m) ℤ)ˣ, (∀ i, i < k → W.1.row i = Pi.single i 1) ∧ W.1.row k = g := by
  obtain ⟨w, hw0, hw⟩ := (gcd_Ici_eq_one_iff k g).mp hg
  have hcert : Generation.Cert (Finset.Iio k) g :=
    ⟨w, hw, fun j hj ↦ hw0 j (Finset.mem_Iio.mp hj)⟩
  obtain ⟨V, hV, hVg⟩ := Generation.exists_unit_mulVec_eq_single
    (by simp : k ∉ Finset.Iio k) g hcert
  -- `P = V⁻¹` fixes `e_i`, `i < k`, and sends `e_k` to `g`; `W = Pᵀ`.
  set P := V⁻¹
  have hPe : ∀ i, i < k → P.1 *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi ↦ by
    conv_lhs => rw [← hV i (Finset.mem_Iio.mpr hi)]
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hPg : P.1 *ᵥ Pi.single k 1 = g := by
    rw [← hVg, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  let W : (Matrix (Fin m) (Fin m) ℤ)ˣ :=
    ⟨P.1ᵀ, (P⁻¹).1ᵀ, by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      transpose_one], by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one]⟩
  have hrow : ∀ j, W.1.row j = P.1 *ᵥ Pi.single j 1 := fun j ↦ by
    rw [mulVec_single_one]; rfl
  exact ⟨W, fun i hi ↦ by rw [hrow, hPe i hi], by rw [hrow, hPg]⟩

theorem row_mul_of_single {W U : Matrix (Fin m) (Fin m) ℤ} {i : Fin m}
    (h : W.row i = Pi.single i 1) : (W * U).row i = U.row i := by
  rw [row_mul_eq_vecMul_row, h, single_one_vecMul]

/-- **A lexicographic minimum gives Minkowski's first condition.** -/
theorem minkowskiFirst_of_lexMin {U : (Matrix (Fin m) (Fin m) ℤ)ˣ} (hU : IsLexMin Y U)
    (k : Fin m) (g : Fin m → ℤ) (hg : (Finset.Ici k).gcd g = 1) :
    transform Y U.1 k k ≤ qInt (transform Y U.1) g := by
  obtain ⟨W, hWi, hWk⟩ := exists_completion k g hg
  have h := hU k (W * U) fun i hi ↦ by
    rw [Units.val_mul]; exact row_mul_of_single (hWi i hi)
  have hk : (W * U).1.row k = g ᵥ* U.1 := by
    rw [Units.val_mul, row_mul_eq_vecMul_row, hWk]
  rw [transform_diag, qInt_transform, ← hk]
  exact h

end Lex

/-! ## Signs -/

section Signs

variable {m : ℕ}

/-- Signs `d_0 = 1`, `d_{k+1} = ±1` with `d_k d_{k+1} y_k ≥ 0`. -/
noncomputable def signSeq (y : ℕ → ℝ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => if 0 ≤ (signSeq y k : ℝ) * y k then 1 else -1

theorem signSeq_sq (y : ℕ → ℝ) (k : ℕ) : signSeq y k * signSeq y k = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp only [signSeq]; split_ifs <;> norm_num

theorem signSeq_nonneg (y : ℕ → ℝ) (k : ℕ) :
    0 ≤ (signSeq y k : ℝ) * signSeq y (k + 1) * y k := by
  simp only [signSeq]
  split_ifs with h
  · simpa using h
  · push Not at h; push_cast; nlinarith

/-- The diagonal sign matrix as a unit. -/
def signUnit (d : Fin m → ℤ) (hd : ∀ i, d i * d i = 1) : (Matrix (Fin m) (Fin m) ℤ)ˣ :=
  ⟨diagonal d, diagonal d, by rw [diagonal_mul_diagonal]; simp [hd],
    by rw [diagonal_mul_diagonal]; simp [hd]⟩

theorem transform_diagonal_apply (A : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℤ) (i j : Fin m) :
    transform A (diagonal d) i j = (d i : ℝ) * d j * A i j := by
  simp [transform, Matrix.diagonal_map, Matrix.diagonal_transpose, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  ring

theorem qInt_transform_diagonal (A : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℤ) (g : Fin m → ℤ) :
    qInt (transform A (diagonal d)) g = qInt A (fun i ↦ d i * g i) := by
  rw [qInt_transform]
  congr 1
  ext i
  rw [vecMul_diagonal]
  ring

end Signs

/-- **Minkowski's reduction theorem over `ℝ`.** Every positive definite `Y` has a
Minkowski-reduced representative `U Y Uᵀ`, `U ∈ GL(m, ℤ)`. -/
theorem exists_minkowskiReduced {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.PosDef) :
    ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ, MinkowskiReduced (transform Y U.1) := by
  obtain ⟨U, hU⟩ := exists_lexMin hY
  set Y' := transform Y U.1
  let y : ℕ → ℝ := fun k ↦ if h : k + 1 < m then Y' ⟨k, by omega⟩ ⟨k + 1, h⟩ else 0
  let d : Fin m → ℤ := fun i ↦ signSeq y i.1
  have hd : ∀ i, d i * d i = 1 := fun i ↦ signSeq_sq y i.1
  refine ⟨signUnit d hd * U, ?_, ?_⟩
  · intro k g hg
    change transform Y (signUnit d hd * U).1 k k ≤ qInt (transform Y (signUnit d hd * U).1) g
    have e : transform Y (signUnit d hd * U).1 = transform Y' (diagonal d) := by
      rw [Units.val_mul, transform_mul]; rfl
    have hdk : ((d k : ℝ)) * d k = 1 := by exact_mod_cast hd k
    rw [e, qInt_transform_diagonal, transform_diagonal_apply, hdk, one_mul]
    · obtain ⟨w, hw0, hw⟩ := (gcd_Ici_eq_one_iff k g).mp hg
      have hg' : (Finset.Ici k).gcd (fun i ↦ d i * g i) = 1 := by
        refine (gcd_Ici_eq_one_iff k _).mpr ⟨fun i ↦ d i * w i, fun j hj ↦ by simp [hw0 j hj], ?_⟩
        rw [← hw, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        linear_combination (w i * g i) * hd i
      simpa using minkowskiFirst_of_lexMin hU k _ hg'
  · intro k l hkl
    have e : transform Y (signUnit d hd * U).1 = transform Y' (diagonal d) := by
      rw [Units.val_mul, transform_mul]; rfl
    rw [e, transform_diagonal_apply]
    have h : k.1 + 1 < m := hkl ▸ l.2
    have hyk : y k.1 = Y' k l := by
      simp only [y, dite_eq_left h]
      rw [show (⟨k.1 + 1, h⟩ : Fin m) = l from Fin.ext hkl.symm]
    have hl : d l = signSeq y (k.1 + 1) := by simp only [d, hkl]
    have := signSeq_nonneg y k.1
    rw [hl, ← hyk]
    exact this

end TauTrack.Siegel
