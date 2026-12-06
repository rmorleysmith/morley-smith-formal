module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.HeckeSymbol
import Mathlib.Tactic

/-!
# An explicit Hecke element for `T₂`

`heckeTwo : ℂ[ℳ₂]` is Popa–Zagier's element `T̃₂` (their eq. (15), as in TauCeti's
`PopaZagier.weight`), written out: nine matrices of determinant `2` with coefficients `±1/2`
and `−1`. `periodRelation_heckeTwo`: **it satisfies the period relation (A)**, with the explicit
witness `heckeTwoWitness`:

  `(1 − S)·T̃₂ − T₂^∞·(1 − S) = (1 − T)·y`.

So TauCeti's `PeriodRelation.periodAction_periodPolynomial` applies: `r_f ∣ T̃₂ = r_{T₂ f}`.

The witness was found by computer (`scripts/numerics/pz_witness.py`); the identity is checked
here term by term.

Batch S31(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix MulOpposite ModularGroup MonoidAlgebra
open scoped MatrixGroups RightActions
open TauCeti TauCeti.TraceFormulaMatrixModule

namespace TauTrack.Cohomology.HeckeTwo

/-- `!![a, b; c, d]` as a matrix of determinant `2`. -/
def mat (a b c d : ℤ) (h : a * d - b * c = 2) : TraceFormulaMatrix 2 :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

theorem val_mat (a b c d : ℤ) (h : a * d - b * c = 2) : (mat a b c d h).1 = !![a, b; c, d] :=
  rfl

/-- The class of `!![a, b; c, d]` in `ℳ₂`. -/
def m (a b c d : ℤ) (h : a * d - b * c = 2) : TraceFormulaMatrixModule 2 :=
  mk (mat a b c d h)

theorem m_eq {a b c d a' b' c' d' : ℤ} {h : a * d - b * c = 2} {h' : a' * d' - b' * c' = 2}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : m a b c d h = m a' b' c' d' h' := by
  subst ha hb hc hd
  rfl

theorem m_eq_neg {a b c d a' b' c' d' : ℤ} {h : a * d - b * c = 2}
    {h' : a' * d' - b' * c' = 2}
    (ha : a = -a') (hb : b = -b') (hc : c = -c') (hd : d = -d') :
    m a b c d h = m a' b' c' d' h' := by
  subst ha hb hc hd
  rw [m, m, mk_eq_iff]
  right
  apply FixedDetMatrices.ext'
  rw [TraceFormulaMatrix.val_neg, val_mat, val_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem S_smul_m (a b c d : ℤ) (h : a * d - b * c = 2) :
    (S : SL(2, ℤ)) • m a b c d h = m (-c) (-d) a b (by linarith) := by
  rw [m, m, smul_mk]
  congr 1
  apply FixedDetMatrices.ext'
  rw [FixedDetMatrices.smul_coe, ModularGroup.coe_S, val_mat, val_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem T_smul_m (a b c d : ℤ) (h : a * d - b * c = 2) :
    (T : SL(2, ℤ)) • m a b c d h = m (a + c) (b + d) c d (by linarith) := by
  rw [m, m, smul_mk]
  congr 1
  apply FixedDetMatrices.ext'
  rw [FixedDetMatrices.smul_coe, ModularGroup.coe_T, val_mat, val_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem m_op_S (a b c d : ℤ) (h : a * d - b * c = 2) :
    m a b c d h <• ((S : SL(2, ℤ)) : PSL(2, ℤ)) = m b (-a) d (-c) (by linarith) := by
  rw [m, m, op_smul_mk]
  congr 1
  apply FixedDetMatrices.ext'
  rw [val_traceFormulaMatrixRight, inv_inv, ModularGroup.coe_S, val_mat, val_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Popa–Zagier's Hecke element `T̃₂`.** -/
noncomputable def heckeTwo : ℂ[TraceFormulaMatrixModule 2] :=
  -(1 / 2 : ℂ) • single (m 1 1 (-1) 1 (by norm_num)) 1 +
    -(1 / 2 : ℂ) • single (m 0 2 (-1) 1 (by norm_num)) 1 +
    -(1 / 2 : ℂ) • single (m 0 2 (-1) 0 (by norm_num)) 1 +
    -(1 / 2 : ℂ) • single (m 0 1 (-2) 1 (by norm_num)) 1 +
    -(1 / 2 : ℂ) • single (m 0 1 (-2) 0 (by norm_num)) 1 +
    -(1 : ℂ) • single (m 1 (-1) 2 0 (by norm_num)) 1 +
    (1 / 2 : ℂ) • single (m 1 0 0 2 (by norm_num)) 1 +
    (1 / 2 : ℂ) • single (m 1 1 0 2 (by norm_num)) 1 +
    -(1 / 2 : ℂ) • single (m 2 (-1) 2 0 (by norm_num)) 1

/-- The witness of the period relation for `T̃₂`. -/
noncomputable def heckeTwoWitness : ℂ[TraceFormulaMatrixModule 2] :=
  (1 / 2 : ℂ) • single (m 1 1 (-1) 1 (by norm_num)) 1 +
    (1 : ℂ) • single (m 2 0 (-1) 1 (by norm_num)) 1 +
    -(1 / 2 : ℂ) • single (m 0 2 (-1) (-1) (by norm_num)) 1 +
    (1 / 2 : ℂ) • single (m 1 (-1) 0 2 (by norm_num)) 1 +
    (1 / 2 : ℂ) • single (m 2 0 (-2) 1 (by norm_num)) 1 +
    (1 / 2 : ℂ) • single (m 2 (-1) 0 1 (by norm_num)) 1 +
    (1 / 2 : ℂ) • single (m 0 1 (-2) 0 (by norm_num)) 1

theorem mk_mat_of_eq {B : TraceFormulaMatrix 2} {a b c d : ℤ} (h : a * d - b * c = 2)
    (h00 : B.1 0 0 = a) (h01 : B.1 0 1 = b) (h10 : B.1 1 0 = c) (h11 : B.1 1 1 = d) :
    mk B = m a b c d h := by
  rw [m, mk_eq_iff]
  left
  apply FixedDetMatrices.ext'
  rw [val_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- The three upper-triangular representatives of determinant `2`. -/
theorem mk_of_mem_reps_two {B : TraceFormulaMatrix 2} (hB : B ∈ FixedDetMatrices.reps 2) :
    mk B = m 2 0 0 1 (by norm_num) ∨ mk B = m 1 0 0 2 (by norm_num) ∨
      mk B = m 1 1 0 2 (by norm_num) := by
  obtain ⟨h10, h00, h01, h11⟩ := hB
  have hdet : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 2 := by
    have := B.2
    rwa [Matrix.det_fin_two] at this
  rw [h10, mul_zero, sub_zero] at hdet
  have hd : 0 < B.1 1 1 := by nlinarith
  rw [abs_of_nonneg h01, abs_of_pos hd] at h11
  have ha2 : B.1 0 0 ≤ 2 := by nlinarith
  have hd2 : B.1 1 1 ≤ 2 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a, B.1 0 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, B.1 0 1 = b := ⟨_, rfl⟩
  obtain ⟨d, hd'⟩ : ∃ d, B.1 1 1 = d := ⟨_, rfl⟩
  rw [ha, hd'] at hdet
  rw [ha] at h00 ha2
  rw [hb] at h01 h11
  rw [hd'] at h11 hd hd2
  interval_cases a <;> interval_cases d <;> interval_cases b <;> norm_num at hdet
  · exact Or.inr (Or.inl (mk_mat_of_eq _ ha hb h10 hd'))
  · exact Or.inr (Or.inr (mk_mat_of_eq _ ha hb h10 hd'))
  · exact Or.inl (mk_mat_of_eq _ ha hb h10 hd')

theorem mat_mem_reps (a b c d : ℤ) (h : a * d - b * c = 2) (hc : c = 0) (ha : 0 < a)
    (hb : 0 ≤ b) (hbd : |b| < |d|) : mat a b c d h ∈ FixedDetMatrices.reps 2 :=
  ⟨by simpa [mat] using hc, by simpa [mat] using ha, by simpa [mat] using hb,
    by simpa [mat] using hbd⟩

theorem upperTriangularReps_two :
    upperTriangularReps 2 =
      {m 2 0 0 1 (by norm_num), m 1 0 0 2 (by norm_num), m 1 1 0 2 (by norm_num)} := by
  ext x
  induction x using TraceFormulaMatrixModule.induction with
  | h A =>
    rw [mk_mem_upperTriangularReps]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact mk_of_mem_reps_two h
      · rw [← mk_neg]
        exact mk_of_mem_reps_two h
    · have key : ∀ (a b c d : ℤ) (h : a * d - b * c = 2), mat a b c d h ∈ FixedDetMatrices.reps 2 →
          mk A = m a b c d h → A ∈ FixedDetMatrices.reps 2 ∨ -A ∈ FixedDetMatrices.reps 2 := by
        intro a b c d h hmem hA
        rw [m, mk_eq_iff] at hA
        rcases hA with rfl | rfl
        · exact Or.inl hmem
        · right
          rwa [neg_neg]
      rintro (h | h | h)
      · exact key _ _ _ _ _ (mat_mem_reps _ _ _ _ _ rfl (by norm_num) le_rfl (by norm_num)) h
      · exact key _ _ _ _ _ (mat_mem_reps _ _ _ _ _ rfl (by norm_num) le_rfl (by norm_num)) h
      · exact key _ _ _ _ _ (mat_mem_reps _ _ _ _ _ rfl (by norm_num) (by norm_num) (by norm_num)) h

theorem m_ne {a b c d a' b' c' d' : ℤ} {h : a * d - b * c = 2} {h' : a' * d' - b' * c' = 2}
    (hne : (a, b, c, d) ≠ (a', b', c', d')) (hne' : (a, b, c, d) ≠ (-a', -b', -c', -d')) :
    m a b c d h ≠ m a' b' c' d' h' := by
  rw [m, m, Ne, mk_eq_iff, not_or]
  constructor
  · intro hA
    apply hne
    have e := congrArg (fun B : TraceFormulaMatrix 2 => B.1) hA
    simp only [val_mat] at e
    have e00 := congrFun (congrFun e 0) 0
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp at e00 e01 e10 e11
    rw [e00, e01, e10, e11]
  · intro hA
    apply hne'
    have e := congrArg (fun B : TraceFormulaMatrix 2 => B.1) hA
    simp only [val_mat, TraceFormulaMatrix.val_neg] at e
    have e00 := congrFun (congrFun e 0) 0
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp at e00 e01 e10 e11
    rw [e00, e01, e10, e11]

/-- `T₂^∞ = (2 0; 0 1) + (1 0; 0 2) + (1 1; 0 2)`. -/
theorem upperTriangularSum_two :
    upperTriangularSum ℂ 2 = (1 : ℂ) • single (m 2 0 0 1 (by norm_num)) 1 +
      (1 : ℂ) • single (m 1 0 0 2 (by norm_num)) 1 +
      (1 : ℂ) • single (m 1 1 0 2 (by norm_num)) 1 := by
  classical
  have hfin : (upperTriangularReps 2).toFinite.toFinset =
      {m 2 0 0 1 (by norm_num), m 1 0 0 2 (by norm_num), m 1 1 0 2 (by norm_num)} := by
    ext x
    rw [Set.Finite.mem_toFinset, upperTriangularReps_two]
    simp
  have h12 : m 2 0 0 1 (by norm_num) ≠ m 1 0 0 2 (by norm_num) := m_ne (by decide) (by decide)
  have h13 : m 2 0 0 1 (by norm_num) ≠ m 1 1 0 2 (by norm_num) := m_ne (by decide) (by decide)
  have h23 : m 1 0 0 2 (by norm_num) ≠ m 1 1 0 2 (by norm_num) := m_ne (by decide) (by decide)
  rw [upperTriangularSum_def, hfin, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  simp only [one_smul]
  abel

/-- **`T̃₂` satisfies Popa–Zagier's period relation (A).** -/
theorem periodRelation_heckeTwo : TraceFormulaMatrixModule.PeriodRelation ℂ 2 heckeTwo := by
  rw [TraceFormulaMatrixModule.periodRelation_iff]
  refine ⟨heckeTwoWitness, ?_⟩
  have hS0 : (S : SL(2, ℤ)) • m 1 1 (-1) 1 (by norm_num) = m 1 (-1) 1 1 (by norm_num) := by
    rw [S_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS1 : (S : SL(2, ℤ)) • m 0 2 (-1) 1 (by norm_num) = m 1 (-1) 0 2 (by norm_num) := by
    rw [S_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS2 : (S : SL(2, ℤ)) • m 0 2 (-1) 0 (by norm_num) = m 1 0 0 2 (by norm_num) := by
    rw [S_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS3 : (S : SL(2, ℤ)) • m 0 1 (-2) 1 (by norm_num) = m 2 (-1) 0 1 (by norm_num) := by
    rw [S_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS4 : (S : SL(2, ℤ)) • m 0 1 (-2) 0 (by norm_num) = m 2 0 0 1 (by norm_num) := by
    rw [S_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS5 : (S : SL(2, ℤ)) • m 1 (-1) 2 0 (by norm_num) = m 2 0 (-1) 1 (by norm_num) := by
    rw [S_smul_m]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS6 : (S : SL(2, ℤ)) • m 1 0 0 2 (by norm_num) = m 0 2 (-1) 0 (by norm_num) := by
    rw [S_smul_m]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS7 : (S : SL(2, ℤ)) • m 1 1 0 2 (by norm_num) = m 0 2 (-1) (-1) (by norm_num) := by
    rw [S_smul_m]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS8 : (S : SL(2, ℤ)) • m 2 (-1) 2 0 (by norm_num) = m 2 0 (-2) 1 (by norm_num) := by
    rw [S_smul_m]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR9 : m 2 0 0 1 (by norm_num) <• ((S : SL(2, ℤ)) : PSL(2, ℤ)) = m 0 2 (-1) 0 (by norm_num) := by
    rw [m_op_S]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR10 : m 1 0 0 2 (by norm_num) <• ((S : SL(2, ℤ)) : PSL(2, ℤ)) = m 0 1 (-2) 0 (by norm_num) := by
    rw [m_op_S]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR11 : m 1 1 0 2 (by norm_num) <• ((S : SL(2, ℤ)) : PSL(2, ℤ)) = m 1 (-1) 2 0 (by norm_num) := by
    rw [m_op_S]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT12 : (T : SL(2, ℤ)) • m 1 1 (-1) 1 (by norm_num) = m 0 2 (-1) 1 (by norm_num) := by
    rw [T_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT13 : (T : SL(2, ℤ)) • m 2 0 (-1) 1 (by norm_num) = m 1 1 (-1) 1 (by norm_num) := by
    rw [T_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT14 : (T : SL(2, ℤ)) • m 0 2 (-1) (-1) (by norm_num) = m 1 (-1) 1 1 (by norm_num) := by
    rw [T_smul_m]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT15 : (T : SL(2, ℤ)) • m 1 (-1) 0 2 (by norm_num) = m 1 1 0 2 (by norm_num) := by
    rw [T_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT16 : (T : SL(2, ℤ)) • m 2 0 (-2) 1 (by norm_num) = m 0 1 (-2) 1 (by norm_num) := by
    rw [T_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT17 : (T : SL(2, ℤ)) • m 2 (-1) 0 1 (by norm_num) = m 2 0 0 1 (by norm_num) := by
    rw [T_smul_m]; exact m_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT18 : (T : SL(2, ℤ)) • m 0 1 (-2) 0 (by norm_num) = m 2 (-1) 2 0 (by norm_num) := by
    rw [T_smul_m]; exact m_eq_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [upperTriangularSum_two]
  simp only [heckeTwo, heckeTwoWitness, LinearMap.sub_apply, one_apply_eq_self, map_add,
    map_smul, Representation.ofMulAction_single, hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hR9, hR10, hR11, hT12, hT13, hT14, hT15, hT16, hT17, hT18]
  module

end TauTrack.Cohomology.HeckeTwo
