module

public import TauTrack.LevelThirtySeven.Theta

/-!
# Shell counts of the level-37 lattices, and the first coefficients of `form37a`

The `m`-th coefficient of the theta series of a lattice is the number of lattice points with
`Q = 2m`. This file counts them in Lean.

* `Gram37.coord_sq_le`: **the box.** For every vector `x`, `37·xᵢ² ≤ Q(x)·Aᵢᵢ`, where
  `A = 37·G⁻¹`. This is the Cauchy–Schwarz inequality for `Q`, between `x` and the `i`-th column of
  `G⁻¹`: their pairing is `xᵢ`, and `Q` of the column is `Aᵢᵢ/37`.
* `shellCount G b₀ b₁ b₂ b₃ n`: the number of integer points of the box `|xᵢ| ≤ bᵢ` with
  `xᵀGx = n`, as a function the kernel can evaluate.
* `Gram37.representationNumber_eq_shellCount`: if the box is large enough
  (`n·Aᵢᵢ < 37·(bᵢ + 1)²`), the representation number is the count over the box.
* `shells_gramC`, `shells_gramD`: the shells `Q = 2m`, `m ≤ 12`, of the lattices `C` and `D`.
* `qExpansion_form37a_coeff_eq`: **the coefficients of `form37a = (θ_C − θ_D)/2` up to `q¹²` are
  `0, 1, −2, −3, 2, −2, 6, −1, 0, 6, 4, −5, −6`.**
* `shells_gramA`, `shells_gramB`, `qExpansion_form37b_coeff_eq`: the same for `A`, `B` and
  `form37b = (θ_A − θ_B)/2`; `shells_add_eq`: the shells of `A` and `B` add up to those of `C` and
  `D`, up to `Q = 24`.

S52 step 3(b) (`docs/batches/S52-progress.md`, CS-L37).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.LevelThirtySeven

open TauCeti.IntegralLattice

/-- The quadratic form `xᵀGx` of a matrix of size 4, in coordinates. -/
def qf (G : Matrix (Fin 4) (Fin 4) ℤ) (a b c d : ℤ) : ℤ :=
  G 0 0 * a * a + G 1 1 * b * b + G 2 2 * c * c + G 3 3 * d * d +
    (G 0 1 + G 1 0) * a * b + (G 0 2 + G 2 0) * a * c + (G 0 3 + G 3 0) * a * d +
    (G 1 2 + G 2 1) * b * c + (G 1 3 + G 3 1) * b * d + (G 2 3 + G 3 2) * c * d

/-- The sum of `p` over the integers `−b, …, b`. -/
def sumZ (b : ℕ) (p : ℤ → ℕ) : ℕ := ∑ k ∈ Finset.range (2 * b + 1), p ((k : ℤ) - b)

/-- The number of integer points of the box `|xᵢ| ≤ bᵢ` with `xᵀGx = n`. -/
def shellCount (G : Matrix (Fin 4) (Fin 4) ℤ) (b0 b1 b2 b3 : ℕ) (n : ℤ) : ℕ :=
  sumZ b0 fun a ↦ sumZ b1 fun b ↦ sumZ b2 fun c ↦ sumZ b3 fun d ↦
    if qf G a b c d = n then 1 else 0

theorem sumZ_eq (b : ℕ) (p : ℤ → ℕ) : sumZ b p = ∑ a ∈ Finset.Icc (-(b : ℤ)) b, p a := by
  rw [sumZ]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - b) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k _ k' _ h
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    exact ⟨(a + b).toNat, by rw [Finset.mem_range]; omega, by omega⟩
  · intros
    rfl

namespace Gram37

variable (c : Gram37)

/-- `G·A = 37`, entry by entry, over `ℚ`. -/
theorem row_mul (k i : Fin 4) :
    ∑ j, ((c.G k j : ℤ) : ℚ) * ((c.A j i : ℤ) : ℚ) = if k = i then 37 else 0 := by
  have h := congrFun (congrFun c.mul k) i
  rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  exact h'

/-- The form in coordinates. -/
theorem form_lattice (x y : Fin 4 → ℚ) :
    c.lattice.form x y = ∑ i, x i * ∑ j, ((c.G i j : ℤ) : ℚ) * y j :=
  form_ofGramMatrix_basisFun_apply _ _ _ _

/-- **The box.** `37·xᵢ² ≤ Q(x)·Aᵢᵢ`: Cauchy–Schwarz between `x` and the `i`-th column of
`G⁻¹`. -/
theorem coord_sq_le (x : Fin 4 → ℚ) (i : Fin 4) :
    37 * x i ^ 2 ≤ c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
  set y : Fin 4 → ℚ := fun j ↦ ((c.A j i : ℤ) : ℚ) / 37 with hy
  have hGy : ∀ k, ∑ j, ((c.G k j : ℤ) : ℚ) * y j = if k = i then 1 else 0 := by
    intro k
    have h := c.row_mul k i
    simp only [hy, mul_div_assoc']
    rw [← Finset.sum_div, h]
    split_ifs <;> norm_num
  have hxy : c.lattice.form x y = x i := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hyy : c.lattice.form y y = ((c.A i i : ℤ) : ℚ) / 37 := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hy]
  have hyx : c.lattice.form y x = x i := by
    rw [← hxy]
    exact c.lattice.isSymm.eq y x
  have hs : ∀ z, 0 ≤ c.lattice.form z z := by
    intro z
    have hp := c.isPosDef_lattice
    rw [isPosDef_iff] at hp
    by_cases hz : z = 0
    · simp [hz]
    · exact (hp z hz).le
  have hcs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le c.lattice.form hs x y
  rw [hxy, hyx, hyy] at hcs
  linarith

/-- Integer coordinates on the lattice. -/
noncomputable def coordEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] c.lattice :=
  ofGramMatrixBasisFunEquiv c.G c.symm

theorem coe_coordEquiv (v : Fin 4 → ℤ) :
    (c.coordEquiv v : Fin 4 → ℚ) = fun j ↦ (v j : ℚ) :=
  coe_ofGramMatrixBasisFunEquiv_apply _ _ _

/-- The lattice point with integer coordinates `(a, b, c, d)`. -/
noncomputable def point (t : ℤ × ℤ × ℤ × ℤ) : c.lattice :=
  c.coordEquiv ![t.1, t.2.1, t.2.2.1, t.2.2.2]

theorem point_injective : Function.Injective c.point := by
  intro s t h
  have h' := c.coordEquiv.injective h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 := congrFun h' 2
  have h3 := congrFun h' 3
  simp at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

/-- The norm of a lattice point is `qf` of its coordinates. -/
theorem norm_point (t : ℤ × ℤ × ℤ × ℤ) :
    c.lattice.norm (c.point t : Fin 4 → ℚ) = (qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 : ℤ) := by
  rw [norm_apply, point, coe_coordEquiv, form_lattice]
  simp [Fin.sum_univ_four, qf]
  ring

/-- **The representation number is a count over a box**, when the box is large enough. -/
theorem representationNumber_eq_shellCount (n b0 b1 b2 b3 : ℕ)
    (h0 : (n : ℤ) * c.A 0 0 < 37 * ((b0 : ℤ) + 1) ^ 2)
    (h1 : (n : ℤ) * c.A 1 1 < 37 * ((b1 : ℤ) + 1) ^ 2)
    (h2 : (n : ℤ) * c.A 2 2 < 37 * ((b2 : ℤ) + 1) ^ 2)
    (h3 : (n : ℤ) * c.A 3 3 < 37 * ((b3 : ℤ) + 1) ^ 2) :
    c.lattice.representationNumber (n : ℚ) = shellCount c.G b0 b1 b2 b3 n := by
  classical
  set F : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-(b0 : ℤ)) b0 ×ˢ Finset.Icc (-(b1 : ℤ)) b1 ×ˢ Finset.Icc (-(b2 : ℤ)) b2 ×ˢ
      Finset.Icc (-(b3 : ℤ)) b3).filter fun t ↦ qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 = n with hF
  have hset : c.lattice.vectorsOfNorm (n : ℚ) = c.point '' (F : Set (ℤ × ℤ × ℤ × ℤ)) := by
    ext x
    simp only [mem_vectorsOfNorm, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hx
      set v := c.coordEquiv.symm x with hv
      have hpt : c.point (v 0, v 1, v 2, v 3) = x := by
        rw [point]
        have e : ![v 0, v 1, v 2, v 3] = v := by
          ext i
          fin_cases i <;> rfl
        rw [e, hv, LinearEquiv.apply_symm_apply]
      have hq : qf c.G (v 0) (v 1) (v 2) (v 3) = n := by
        have h := c.norm_point (v 0, v 1, v 2, v 3)
        rw [hpt, hx] at h
        exact_mod_cast h.symm
      have hcoord : ∀ i, ((x : Fin 4 → ℚ) i) = (v i : ℚ) := by
        intro i
        rw [← hpt, point, coe_coordEquiv]
        fin_cases i <;> rfl
      have hbound : ∀ i (b : ℕ), (n : ℤ) * c.A i i < 37 * ((b : ℤ) + 1) ^ 2 →
          -(b : ℤ) ≤ v i ∧ v i ≤ b := by
        intro i b hb
        have h := c.coord_sq_le (x : Fin 4 → ℚ) i
        rw [← norm_apply, hx, hcoord i] at h
        have h' : 37 * v i ^ 2 ≤ (n : ℤ) * c.A i i := by exact_mod_cast h
        have hlt : v i ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith
        have habs := abs_lt_of_sq_lt_sq hlt (by positivity)
        rw [abs_lt] at habs
        constructor <;> omega
      refine ⟨(v 0, v 1, v 2, v 3), ?_, hpt⟩
      rw [hF, Finset.mem_filter]
      refine ⟨?_, hq⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨hbound 0 b0 h0, hbound 1 b1 h1, hbound 2 b2 h2, hbound 3 b3 h3⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hF, Finset.mem_filter] at ht
      rw [c.norm_point t, ht.2]
      norm_cast
  rw [representationNumber_def, hset, Set.ncard_image_of_injective _ c.point_injective,
    Set.ncard_coe_finset, hF, Finset.card_filter, Finset.sum_product, shellCount, sumZ_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [sumZ_eq]

end Gram37

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `C`. -/
def shellsC : List ℕ := [1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12]

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `D`. -/
def shellsD : List ℕ := [1, 0, 4, 6, 2, 6, 2, 6, 10, 2, 8, 14, 24]

theorem shellCount_gramC : ∀ m : ℕ, m < 13 →
    shellCount gramC.G 3 1 1 1 (2 * (m : ℤ)) = shellsC.getD m 0 := by decide +kernel

theorem shellCount_gramD : ∀ m : ℕ, m < 13 →
    shellCount gramD.G 2 2 2 1 (2 * (m : ℤ)) = shellsD.getD m 0 := by decide +kernel

/-- **The shells of `C`**: `r_C(2m)` for `m ≤ 12`. -/
theorem shells_gramC (m : ℕ) (hm : m < 13) :
    gramC.lattice.representationNumber (2 * m) = shellsC.getD m 0 := by
  have h := gramC.representationNumber_eq_shellCount (2 * m) 3 1 1 1
    (by simp [gramC]; omega) (by simp [gramC]; omega) (by simp [gramC]; omega)
    (by simp [gramC]; omega)
  push_cast at h
  rw [h, shellCount_gramC m hm]

/-- **The shells of `D`**: `r_D(2m)` for `m ≤ 12`. -/
theorem shells_gramD (m : ℕ) (hm : m < 13) :
    gramD.lattice.representationNumber (2 * m) = shellsD.getD m 0 := by
  have h := gramD.representationNumber_eq_shellCount (2 * m) 2 2 2 1
    (by simp [gramD]; omega) (by simp [gramD]; omega) (by simp [gramD]; omega)
    (by simp [gramD]; omega)
  push_cast at h
  rw [h, shellCount_gramD m hm]

/-- The first thirteen coefficients of the form of 37a1. -/
def coeffs37a : List ℤ := [0, 1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6]

/-- **The `q`-expansion of `form37a = (θ_C − θ_D)/2` begins
`q − 2q² − 3q³ + 2q⁴ − 2q⁵ + 6q⁶ − q⁷ + 6q⁹ + 4q¹⁰ − 5q¹¹ − 6q¹²`.** -/
theorem qExpansion_form37a_coeff_eq (m : ℕ) (hm : m < 13) :
    (qExpansion 1 form37a).coeff m = (coeffs37a.getD m 0 : ℤ) := by
  rw [qExpansion_form37a_coeff, shells_gramC m hm, shells_gramD m hm]
  interval_cases m <;> simp [shellsC, shellsD, coeffs37a] <;> norm_num

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `A`. -/
def shellsA : List ℕ := [1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16]

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `B`. -/
def shellsB : List ℕ := [1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20]

theorem shellCount_gramA : ∀ m : ℕ, m < 13 →
    shellCount gramA.G 3 2 1 1 (2 * (m : ℤ)) = shellsA.getD m 0 := by decide +kernel

theorem shellCount_gramB : ∀ m : ℕ, m < 13 →
    shellCount gramB.G 2 2 2 1 (2 * (m : ℤ)) = shellsB.getD m 0 := by decide +kernel

/-- **The shells of `A`**: `r_A(2m)` for `m ≤ 12`. -/
theorem shells_gramA (m : ℕ) (hm : m < 13) :
    gramA.lattice.representationNumber (2 * m) = shellsA.getD m 0 := by
  have h := gramA.representationNumber_eq_shellCount (2 * m) 3 2 1 1
    (by simp [gramA]; omega) (by simp [gramA]; omega) (by simp [gramA]; omega)
    (by simp [gramA]; omega)
  push_cast at h
  rw [h, shellCount_gramA m hm]

/-- **The shells of `B`**: `r_B(2m)` for `m ≤ 12`. -/
theorem shells_gramB (m : ℕ) (hm : m < 13) :
    gramB.lattice.representationNumber (2 * m) = shellsB.getD m 0 := by
  have h := gramB.representationNumber_eq_shellCount (2 * m) 2 2 2 1
    (by simp [gramB]; omega) (by simp [gramB]; omega) (by simp [gramB]; omega)
    (by simp [gramB]; omega)
  push_cast at h
  rw [h, shellCount_gramB m hm]

/-- The first thirteen coefficients of the form of 37b1. -/
def coeffs37b : List ℤ := [0, 1, 0, 1, -2, 0, 0, -1, 0, -2, 0, 3, -2]

/-- **The `q`-expansion of `form37b = (θ_A − θ_B)/2` begins
`q + q³ − 2q⁴ − q⁷ − 2q⁹ + 3q¹¹ − 2q¹²`.** -/
theorem qExpansion_form37b_coeff_eq (m : ℕ) (hm : m < 13) :
    (qExpansion 1 form37b).coeff m = (coeffs37b.getD m 0 : ℤ) := by
  rw [qExpansion_form37b_coeff, shells_gramA m hm, shells_gramB m hm]
  interval_cases m <;> simp [shellsA, shellsB, coeffs37b] <;> norm_num

/-- `θ_A + θ_B` and `θ_C + θ_D` have the same shells up to `Q = 24`. -/
theorem shells_add_eq (m : ℕ) (hm : m < 13) :
    gramA.lattice.representationNumber (2 * m) + gramB.lattice.representationNumber (2 * m) =
      gramC.lattice.representationNumber (2 * m) + gramD.lattice.representationNumber (2 * m) := by
  rw [shells_gramA m hm, shells_gramB m hm, shells_gramC m hm, shells_gramD m hm]
  interval_cases m <;> rfl

end TauTrack.LevelThirtySeven
