module

public import TauTrack.CauchyDirichlet.Hecke
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# Linear algebra of the Cauchy and Dirichlet algebras: Toeplitz, divisor, shift and Hecke matrices

Every operation in `CauchyDirichlet/Basic.lean` and `CauchyDirichlet/Hecke.lean` restricts cleanly to finite
truncations `Fin N → R` as matrix–vector multiplication:

* **The Cauchy algebra** becomes the algebra of lower-triangular Toeplitz matrices `cauchyMatrix N f`,
  giving a ring homomorphism `cauchyMatrixHom N : R⟦X⟧ →+* Matrix (Fin N) (Fin N) R`.
* **The Dirichlet algebra** becomes the algebra of lower-triangular divisor matrices
  `(dirichletMatrix N g) i j = if (j + 1) ∣ (i + 1) then g ((i + 1) / (j + 1)) else 0`,
  giving a ring homomorphism `dirichletMatrixHom N : ArithmeticFunction R →+* Matrix (Fin N) (Fin N) R`.
  In particular `M_B(ζ) * M_B(μ) = 1` (`dirichletMatrix_zeta_mul_moebius`).
* **The `V_d`, `U_d` and `T_p` operators** become sparse matrices `vMatrix N d`, `uMatrix N d`, and
  `heckeMatrix N p k χp`, with `(g • F)|_{<N} = (∑_{d=1}^N g(d) • V_d) *ᵥ F|_{<N}` and the Eisenstein
  eigenvalue equation `heckeMatrix_qExpansion_E`.
-/

@[expose] public section

open PowerSeries ArithmeticFunction Finset Matrix ModularFormClass UpperHalfPlane
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma MatrixGroups

namespace TauTrack.CauchyDirichlet

section Truncation

variable {R : Type*} [CommRing R]

/-- The first `N` coefficients `(coeff 0 f, …, coeff (N - 1) f)` of a `q`-series. -/
noncomputable def truncVec (N : ℕ) (f : R⟦X⟧) : Fin N → R := fun i => coeff i.1 f

/-- The first `N` values `(f 1, …, f N)` of an arithmetic function. -/
def arithVec (N : ℕ) (f : ArithmeticFunction R) : Fin N → R := fun i => f (i.1 + 1)

@[simp] theorem truncVec_apply (N : ℕ) (f : R⟦X⟧) (i : Fin N) :
    truncVec N f i = coeff i.1 f := rfl

@[simp] theorem arithVec_apply (N : ℕ) (f : ArithmeticFunction R) (i : Fin N) :
    arithVec N f i = f (i.1 + 1) := rfl

end Truncation

/-! ## The Cauchy algebra: Toeplitz matrices -/

section CauchyMatrix

variable {R : Type*} [CommRing R]

/-- Lower-triangular Toeplitz matrix of `f : R⟦X⟧` on degrees `< N`. -/
noncomputable def cauchyMatrix (N : ℕ) (f : R⟦X⟧) : Matrix (Fin N) (Fin N) R :=
  fun i j => if j.1 ≤ i.1 then coeff (i.1 - j.1) f else 0

theorem cauchyMatrix_mulVec (N : ℕ) (f g : R⟦X⟧) :
    (cauchyMatrix N f).mulVec (truncVec N g) = truncVec N (f * g) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, cauchyMatrix, truncVec_apply, PowerSeries.coeff_mul]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => (i.1 - j.1, j.1)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact mem_antidiagonal.mpr (Nat.sub_add_cancel hj.2)
  · intro j₁ _ j₂ _ h
    ext
    exact (Prod.ext_iff.mp h).2
  · intro p hp
    have hp' := mem_antidiagonal.mp hp
    have hp2_le : p.2 ≤ i.1 := by omega
    have hpi : p.2 < N := lt_of_le_of_lt hp2_le i.2
    have hsub : i.1 - p.2 = p.1 := by omega
    refine ⟨⟨p.2, hpi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_le⟩, ?_⟩
    exact Prod.ext hsub rfl
  · intro j _
    rfl

theorem cauchyMatrix_zero (N : ℕ) : cauchyMatrix N (0 : R⟦X⟧) = 0 := by
  ext i j
  simp [cauchyMatrix]

theorem cauchyMatrix_one (N : ℕ) : cauchyMatrix N (1 : R⟦X⟧) = 1 := by
  ext i j
  simp only [cauchyMatrix, coeff_one, Matrix.one_apply]
  by_cases hle : j.1 ≤ i.1
  · simp only [hle, ↓reduceIte]
    by_cases hsub : i.1 - j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [hij]
    · have hij : i ≠ j := fun h => hsub (by simp [h])
      rw [ite_eq_right_iff.mpr fun h => (hsub h).elim, ite_eq_right_iff.mpr fun h => (hij h).elim]
  · have hij : i ≠ j := fun h => hle (by simp [h])
    simp [hle, hij]

theorem cauchyMatrix_add (N : ℕ) (f g : R⟦X⟧) :
    cauchyMatrix N (f + g) = cauchyMatrix N f + cauchyMatrix N g := by
  ext i j
  simp only [cauchyMatrix, Matrix.add_apply, map_add]
  split_ifs <;> simp

theorem cauchyMatrix_mul (N : ℕ) (f g : R⟦X⟧) :
    cauchyMatrix N (f * g) = cauchyMatrix N f * cauchyMatrix N g := by
  ext i k
  simp only [cauchyMatrix, Matrix.mul_apply]
  by_cases hki : k.1 ≤ i.1
  · simp only [hki, ↓reduceIte, PowerSeries.coeff_mul]
    have hcond : ∀ j : Fin N,
        (if j.1 ≤ i.1 then coeff (i.1 - j.1) f else 0) *
          (if k.1 ≤ j.1 then coeff (j.1 - k.1) g else 0) =
        if k.1 ≤ j.1 ∧ j.1 ≤ i.1 then coeff (i.1 - j.1) f * coeff (j.1 - k.1) g else 0 := by
      intro j
      by_cases h1 : k.1 ≤ j.1 <;> by_cases h2 : j.1 ≤ i.1 <;> simp [h1, h2]
    simp_rw [hcond, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => (i.1 - j.1, j.1 - k.1)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact mem_antidiagonal.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_filter] at hj₁ hj₂
      have h' := (Prod.ext_iff.mp h).1
      exact Fin.ext (by omega)
    · intro p hp
      have hp' := mem_antidiagonal.mp hp
      have hj_le : p.2 + k.1 ≤ i.1 := by omega
      have hjN : p.2 + k.1 < N := lt_of_le_of_lt hj_le i.2
      have hk_le : k.1 ≤ p.2 + k.1 := Nat.le_add_left k.1 p.2
      refine ⟨⟨p.2 + k.1, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hk_le, hj_le⟩⟩, ?_⟩
      dsimp only
      exact Prod.ext (by omega) (Nat.add_sub_cancel p.2 k.1)
    · intro j _
      rfl
  · simp only [hki, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : j.1 ≤ i.1
    · have h2 : ¬ k.1 ≤ j.1 := fun hk => hki (le_trans hk h1)
      simp [h1, h2]
    · simp [h1]

/-- Truncation to `Fin N` Cauchy Toeplitz matrices is a ring homomorphism `R⟦X⟧ →+* Matrix (Fin N) (Fin N) R`. -/
noncomputable def cauchyMatrixHom (N : ℕ) : R⟦X⟧ →+* Matrix (Fin N) (Fin N) R where
  toFun := cauchyMatrix N
  map_one' := cauchyMatrix_one N
  map_mul' := cauchyMatrix_mul N
  map_zero' := cauchyMatrix_zero N
  map_add' := cauchyMatrix_add N

end CauchyMatrix

/-! ## The Dirichlet algebra: divisor matrices and Möbius matrix inversion -/

section DirichletMatrix

variable {R : Type*} [CommRing R]

/-- Lower-triangular divisor matrix of an arithmetic function `g` on `1..N`. -/
def dirichletMatrix (N : ℕ) (g : ArithmeticFunction R) : Matrix (Fin N) (Fin N) R :=
  fun i j => if (j.1 + 1) ∣ (i.1 + 1) then g ((i.1 + 1) / (j.1 + 1)) else 0

theorem dirichletMatrix_mulVec (N : ℕ) (g f : ArithmeticFunction R) :
    (dirichletMatrix N g).mulVec (arithVec N f) = arithVec N (g * f) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, dirichletMatrix, arithVec_apply, ArithmeticFunction.mul_apply]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => ((i.1 + 1) / (j.1 + 1), j.1 + 1)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hj.2, Nat.succ_ne_zero _⟩
  · intro j₁ _ j₂ _ h
    ext
    have h' := (Prod.ext_iff.mp h).2
    omega
  · intro p hp
    obtain ⟨hp_mul, hp_ne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hb_pos : 0 < p.2 := Nat.pos_of_ne_zero (fun hb => by simp [hb] at hp_mul)
    have ha_pos : 0 < p.1 := Nat.pos_of_ne_zero (fun ha => by simp [ha] at hp_mul)
    have hb_le : p.2 ≤ i.1 + 1 := by
      calc p.2 = 1 * p.2 := (one_mul _).symm
        _ ≤ p.1 * p.2 := Nat.mul_le_mul_right _ ha_pos
        _ = i.1 + 1 := hp_mul
    have hjN : p.2 - 1 < N := by omega
    refine ⟨⟨p.2 - 1, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine ⟨p.1, ?_⟩
      dsimp
      rw [Nat.sub_add_cancel hb_pos, mul_comm, hp_mul]
    · ext <;> dsimp
      · rw [Nat.sub_add_cancel hb_pos, ← hp_mul, Nat.mul_div_cancel _ hb_pos]
      · exact Nat.sub_add_cancel hb_pos
  · intro j _
    rfl

theorem dirichletMatrix_zero (N : ℕ) : dirichletMatrix N (0 : ArithmeticFunction R) = 0 := by
  ext i j
  simp [dirichletMatrix]

theorem dirichletMatrix_one (N : ℕ) : dirichletMatrix N (1 : ArithmeticFunction R) = 1 := by
  ext i j
  simp only [dirichletMatrix, ArithmeticFunction.one_apply, Matrix.one_apply]
  by_cases hdvd : (j.1 + 1) ∣ (i.1 + 1)
  · simp only [hdvd, ↓reduceIte]
    by_cases hdiv : (i.1 + 1) / (j.1 + 1) = 1
    · have hij : i = j := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Nat.mul_div_cancel_left q (Nat.succ_pos _)] at hdiv
        subst hdiv
        exact Fin.ext (by omega)
      simp [hij]
    · have hij : i ≠ j := fun h => hdiv (by simp [h, Nat.div_self (Nat.succ_pos _)])
      rw [ite_eq_right_iff.mpr fun h => (hdiv h).elim, ite_eq_right_iff.mpr fun h => (hij h).elim]
  · have hij : i ≠ j := fun h => hdvd (by simp [h])
    simp [hdvd, hij]

theorem dirichletMatrix_add (N : ℕ) (g h : ArithmeticFunction R) :
    dirichletMatrix N (g + h) = dirichletMatrix N g + dirichletMatrix N h := by
  ext i j
  simp only [dirichletMatrix, Matrix.add_apply, add_apply]
  split_ifs <;> simp

theorem dirichletMatrix_mul (N : ℕ) (g h : ArithmeticFunction R) :
    dirichletMatrix N (g * h) = dirichletMatrix N g * dirichletMatrix N h := by
  ext i k
  simp only [dirichletMatrix, Matrix.mul_apply]
  by_cases hki : (k.1 + 1) ∣ (i.1 + 1)
  · simp only [hki, ↓reduceIte, ArithmeticFunction.mul_apply]
    have hcond : ∀ j : Fin N,
        (if (j.1 + 1) ∣ (i.1 + 1) then g ((i.1 + 1) / (j.1 + 1)) else 0) *
          (if (k.1 + 1) ∣ (j.1 + 1) then h ((j.1 + 1) / (k.1 + 1)) else 0) =
        if (k.1 + 1) ∣ (j.1 + 1) ∧ (j.1 + 1) ∣ (i.1 + 1) then
          g ((i.1 + 1) / (j.1 + 1)) * h ((j.1 + 1) / (k.1 + 1)) else 0 := by
      intro j
      by_cases h1 : (k.1 + 1) ∣ (j.1 + 1) <;> by_cases h2 : (j.1 + 1) ∣ (i.1 + 1) <;>
        simp [h1, h2]
    simp_rw [hcond, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => ((i.1 + 1) / (j.1 + 1), (j.1 + 1) / (k.1 + 1)))
      ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨b, hb⟩ := hj.2.1
      obtain ⟨a, ha⟩ := hj.2.2
      rw [Nat.mem_divisorsAntidiagonal]
      refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hki) (Nat.succ_pos _))⟩
      rw [ha, Nat.mul_div_cancel_left _ (Nat.succ_pos _), hb,
        Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      have hik2 : (k.1 + 1) * b * a / (k.1 + 1) = b * a := by
        rw [mul_assoc, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      rw [hik2]
      ring
    · intro j₁ hj₁ j₂ hj₂ eq
      rw [Finset.mem_filter] at hj₁ hj₂
      have h2 := (Prod.ext_iff.mp eq).2
      obtain ⟨b₁, hb₁⟩ := hj₁.2.1
      obtain ⟨b₂, hb₂⟩ := hj₂.2.1
      rw [hb₁, hb₂, Nat.mul_div_cancel_left _ (Nat.succ_pos _),
        Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at h2
      exact Fin.ext (by nlinarith)
    · intro p hp
      obtain ⟨hp_mul, hp_ne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp_ne_quot : (i.1 + 1) / (k.1 + 1) ≠ 0 :=
        Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hki) (Nat.succ_pos _))
      have ha_pos : 0 < p.1 :=
        Nat.pos_of_ne_zero (fun h => hp_ne_quot (by rw [← hp_mul, h, zero_mul]))
      have hb_pos : 0 < p.2 :=
        Nat.pos_of_ne_zero (fun h => hp_ne_quot (by rw [← hp_mul, h, mul_zero]))
      have hk_mul : (i.1 + 1) / (k.1 + 1) * (k.1 + 1) = i.1 + 1 := Nat.div_mul_cancel hki
      have hib : p.1 * (p.2 * (k.1 + 1)) = i.1 + 1 := by
        calc p.1 * (p.2 * (k.1 + 1)) = (p.1 * p.2) * (k.1 + 1) := by ring
          _ = (i.1 + 1) / (k.1 + 1) * (k.1 + 1) := by rw [hp_mul]
          _ = i.1 + 1 := hk_mul
      have hle : p.2 * (k.1 + 1) ≤ i.1 + 1 := by
        calc p.2 * (k.1 + 1) = 1 * (p.2 * (k.1 + 1)) := (one_mul _).symm
          _ ≤ p.1 * (p.2 * (k.1 + 1)) := Nat.mul_le_mul_right _ ha_pos
          _ = i.1 + 1 := hib
      have hpos : 0 < p.2 * (k.1 + 1) := Nat.mul_pos hb_pos (Nat.succ_pos _)
      have hjN : p.2 * (k.1 + 1) - 1 < N := by omega
      have hsub1 : (⟨p.2 * (k.1 + 1) - 1, hjN⟩ : Fin N).1 + 1 = p.2 * (k.1 + 1) :=
        Nat.sub_add_cancel hpos
      refine ⟨⟨p.2 * (k.1 + 1) - 1, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · exact ⟨p.2, by rw [hsub1, mul_comm]⟩
      · exact ⟨p.1, by rw [hsub1, mul_comm]; exact hib.symm⟩
      · refine Prod.ext ?_ ?_
        · dsimp only; rw [hsub1, ← hib, Nat.mul_div_cancel _ hpos]
        · dsimp only; rw [hsub1, Nat.mul_div_cancel _ (Nat.succ_pos _)]
    · intro j _
      rfl
  · simp only [hki, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : (j.1 + 1) ∣ (i.1 + 1)
    · have h2 : ¬ (k.1 + 1) ∣ (j.1 + 1) := fun hkj => hki (dvd_trans hkj h1)
      simp [h1, h2]
    · simp [h1]

/-- Truncation to `Fin N` Dirichlet divisor matrices is a ring homomorphism. -/
def dirichletMatrixHom (N : ℕ) : ArithmeticFunction R →+* Matrix (Fin N) (Fin N) R where
  toFun := dirichletMatrix N
  map_one' := dirichletMatrix_one N
  map_mul' := dirichletMatrix_mul N
  map_zero' := dirichletMatrix_zero N
  map_add' := dirichletMatrix_add N

/-- **Möbius inversion as exact matrix inverse**: `M_B(ζ) · M_B(μ) = 1`. -/
theorem dirichletMatrix_zeta_mul_moebius (N : ℕ) :
    dirichletMatrix N ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) *
      dirichletMatrix N (ArithmeticFunction.moebius : ArithmeticFunction ℤ) = 1 := by
  rw [← dirichletMatrix_mul, ArithmeticFunction.coe_zeta_mul_moebius, dirichletMatrix_one]

/-- Symmetrically, `M_B(μ) · M_B(ζ) = 1`. -/
theorem dirichletMatrix_moebius_mul_zeta (N : ℕ) :
    dirichletMatrix N (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
      dirichletMatrix N ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) = 1 := by
  rw [← dirichletMatrix_mul, ArithmeticFunction.moebius_mul_coe_zeta, dirichletMatrix_one]

end DirichletMatrix

/-! ## `V_d`, `U_d`, module action, and Hecke matrices `T_p` -/

section Operators

variable {R : Type*} [CommRing R]

/-- The `N × N` matrix of `V_d : F(q) ↦ F(q^d)`. -/
def vMatrix (N d : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => if i.1 = d * j.1 then 1 else 0

/-- The `N × N` matrix of `U_d : (∑ c_m q^m) ↦ ∑ c_{dm} q^m`. -/
def uMatrix (N d : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => if j.1 = d * i.1 then 1 else 0

theorem vMatrix_mulVec (N : ℕ) {d : ℕ} (hd : d ≠ 0) (F : R⟦X⟧) :
    (vMatrix N d : Matrix (Fin N) (Fin N) R).mulVec (truncVec N F) = truncVec N (V d F) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vMatrix, truncVec_apply, coeff_V]
  by_cases hdiv : d ∣ i.1
  · simp only [hdiv, ↓reduceIte]
    have hjN : i.1 / d < N := lt_of_le_of_lt (Nat.div_le_self _ _) i.2
    rw [Finset.sum_eq_single ⟨i.1 / d, hjN⟩]
    · simp [Nat.mul_div_cancel' hdiv]
    · intro j _ hne
      have hne' : i.1 ≠ d * j.1 := fun heq => hne (Fin.ext (by
        calc j.1 = d * j.1 / d := (Nat.mul_div_cancel_left j.1 (Nat.pos_of_ne_zero hd)).symm
          _ = i.1 / d := by rw [← heq]))
      simp [hne']
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · simp only [hdiv, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i.1 ≠ d * j.1 := fun heq => hdiv ⟨j.1, heq⟩
    simp [hne]

theorem uMatrix_mulVec_of_lt (N d : ℕ) (F : R⟦X⟧) (i : Fin N) (hi : d * i.1 < N) :
    ((uMatrix N d : Matrix (Fin N) (Fin N) R).mulVec (truncVec N F)) i = coeff i.1 (U d F) := by
  simp only [Matrix.mulVec, dotProduct, uMatrix, truncVec_apply, coeff_U]
  rw [Finset.sum_eq_single ⟨d * i.1, hi⟩]
  · simp
  · intro j _ hne
    have hne' : j.1 ≠ d * i.1 := fun h => hne (Fin.ext h)
    simp [hne']
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- **The Dirichlet algebra acts on `q`-series via `∑_{d=1}^N g(d) • V_d`**, in truncation
`Fin N`. -/
theorem dirichletAct_eq_sum_vMatrix (N : ℕ) (g : ArithmeticFunction R) {F : R⟦X⟧}
    (hF : constantCoeff F = 0) :
    truncVec N (dirichletAct g F) =
      (∑ d ∈ Finset.Icc 1 N, g d • (vMatrix N d : Matrix (Fin N) (Fin N) R)).mulVec
        (truncVec N F) := by
  ext i
  rw [truncVec_apply, coeff_dirichletAct_eq_sum_V]
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ d ∈ Finset.Icc 1 N,
      g d * ((vMatrix N d : Matrix (Fin N) (Fin N) R).mulVec (truncVec N F) i) =
      g d * coeff i.1 (V d F) := by
    intro d hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
    rw [vMatrix_mulVec N hd0 F, truncVec_apply]
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [hi0, Nat.divisors_zero, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
    have h0 : coeff 0 (V d F) = 0 := by
      rw [coeff_V]
      simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
      simpa using hF
    rw [h0, mul_zero]
  · refine Finset.sum_subset ?_ ?_
    · intro d hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        le_trans (Nat.le_of_dvd hipos (Nat.dvd_of_mem_divisors hd)) (Nat.le_of_lt i.2)⟩
    · intro d _ hnot
      have hndvd : ¬ d ∣ i.1 := fun hdvd => hnot (Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_of_gt hipos⟩)
      rw [coeff_V, ite_eq_right_iff.mpr fun h => (hndvd h).elim, mul_zero]

/-- The `N × N` matrix of the weight-`k` prime Hecke operator `T_p = U_p + χ(p) p^{k-1} V_p`. -/
noncomputable def heckeMatrix (N p : ℕ) (k : ℤ) (χp : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  uMatrix N p + (χp * (p : ℂ) ^ (k - 1)) • vMatrix N p

theorem heckeMatrix_mulVec_of_lt (N : ℕ) {p : ℕ} (hp : p.Prime) (k : ℤ) (F : ℂ⟦X⟧)
    (i : Fin N) (hi : p * i.1 < N) :
    ((heckeMatrix N p k 1).mulVec (truncVec N F)) i = coeff i.1 (heckeSeries k p F) := by
  rw [heckeMatrix, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
    uMatrix_mulVec_of_lt N p F i hi, vMatrix_mulVec N hp.ne_zero F, truncVec_apply,
    heckeSeries_prime k hp F, map_add, coeff_smul, one_mul]

/-- **The Eisenstein series `E_k` are exact eigenvectors of `heckeMatrix N p k 1`** on rows `p * i < N`. -/
theorem heckeMatrix_qExpansion_E (N : ℕ) {k : ℕ} (hk : 3 ≤ k) {p : ℕ} (hp : p.Prime)
    (i : Fin N) (hi : p * i.1 < N) :
    ((heckeMatrix N p k 1).mulVec (truncVec N (qExpansion 1 (ModularForm.E hk)))) i =
      (σ (k - 1) p : ℂ) * coeff i.1 (qExpansion 1 (ModularForm.E hk)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [heckeMatrix_mulVec_of_lt N hp k _ i hi, heckeSeries_qExpansion_E hk p, coeff_smul, smul_eq_mul]

end Operators

end TauTrack.CauchyDirichlet
