module

public import TauTrack.LevelThirtySeven.ThetaRelation
public import TauTrack.CauchyDirichlet.Brandt
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import Mathlib.Tactic

/-!
# The supersingular module at 37: Brandt matrices from four theta series

The quaternion algebra `B = (−2, −37)` over `ℚ` is ramified at 37 and at infinity. Its maximal
orders have three left ideal classes `I₁, I₂, I₃`, all with `wᵢ = |O_R(Iᵢ)^×|/2 = 1`; the right
orders of `I₂` and `I₃` are conjugate. The lattices `Iᵢ⁻¹Iⱼ` with the norm form scaled to be even
of level 37 are the four lattices of S52: `L₁₁ = A` (the order `R₁`), `L₂₂ = L₃₃ = C` (the order
`R₂ ≅ R₃`), `L₁₂ = L₁₃ = B` and `L₂₃ = D` (this assignment is `[script]`; the orders `R₁`, `R₂` are
built in `GrossZagier/Orders37`). The Brandt matrix `B(m)` has entries `r_{Lᵢⱼ}(2m)/2`.

* `brandtMat a b c d = [[a, b, b], [b, c, d], [b, d, c]]`, and for `a + b = c + d`:
  `brandtMat_mulVec_one`, `brandtMat_mulVec_a`, `brandtMat_mulVec_b` (the eigenvectors
  `(1, 1, 1)`, `(0, 1, −1)`, `(2, −1, −1)` with eigenvalues `a + 2b`, `c − d`, `a − b`),
  `brandtMat_comm` (any two such matrices commute), `brandtMat_quad` (the spectral form of
  `vᵀ M v`).
* `even_representationNumber`: **`r_L(n)` is even for `n ≠ 0`** (negation has no fixed point on
  a shell), for every integral lattice.
* `halfRep c m = r_c(2m)/2`, and `halfRep_add_eq`: `a + b = c + d` for the four lattices at every
  `m` (from `representationNumber_add_eq`).
* `eis37 = (θ_A + 2θ_B)/2` and `eis37_eq`: **`eis37 = −(1/24)·(E₂(z) − 37·E₂(37z))`**, the
  Eisenstein series of `Γ₀(37)`, by the Sturm bound (seven coefficients).
* `halfRep_A_add_two_mul_B`: **`r_A(2m)/2 + r_B(2m) = σ₁⁽³⁷⁾(m) = Σ_{d ∣ m, 37 ∤ d} d`** for
  every `m`: the degree of the Brandt matrices (Eichler).
* `brandtTheta37 : BrandtSystem (Fin 3) ℕ`: **the theta-series Brandt matrices satisfy the three
  axioms of a Brandt system for every `m`**, with `w = (1, 1, 1)` and degree `σ₁⁽³⁷⁾(m)`.
* `brandtTheta37_two`, `brandtTheta37_three`: at `m = 2, 3` they are the tables of
  `CauchyDirichlet.brandt37`, which are thereby the Brandt matrices of the four lattices.
* `brandtTheta37_mulVec_a`, `brandtTheta37_mulVec_b`: **for every `m`, `(0, 1, −1)` and
  `(2, −1, −1)` are eigenvectors with eigenvalues the `m`-th coefficients of `37a1` and `37b1`**
  (`cusp37a`, `cusp37b`).
* `grossTheta v = Σ_m vᵀ B(m) v qᵐ` as a modular form of weight 2 on `Γ₀(37)`, and
  `grossTheta_eq`: **`grossTheta v = ((v₀+v₁+v₂)²/3)·E + ((v₁−v₂)²/2)·f_a + ((2v₀−v₁−v₂)²/6)·f_b`**:
  the height-pairing form of Gross (1987, §4), split by the Hecke eigenbasis.

Brandt matrices are Brandt's and Eichler's; the theta series of the `Iᵢ⁻¹Iⱼ` as the generating
series of the Brandt matrices, and `grossTheta`, are Gross's (*Heights and special values of
L-series*, 1987, §§ 2–4, `[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ArithmeticFunction.sigma Matrix

namespace TauTrack.GrossZagier

open TauCeti.IntegralLattice TauTrack.LevelThirtySeven TauTrack.ManinSymbols

/-! ## Brandt-shaped matrices -/

section Shape

variable {R : Type*}

/-- The matrix `[[a, b, b], [b, c, d], [b, d, c]]`: the shape of a Brandt matrix at 37, where the
last two ideal classes have conjugate right orders. -/
def brandtMat [Zero R] (a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a, b, b; b, c, d; b, d, c]

theorem brandtMat_transpose [Zero R] (a b c d : R) :
    Matrix.transpose (brandtMat a b c d) = brandtMat a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem brandtMat_mulVec_one [CommRing R] (a b c d : R) (h : a + b = c + d) :
    brandtMat a b c d *ᵥ ![1, 1, 1] = (a + 2 * b) • ![1, 1, 1] := by
  ext i
  fin_cases i <;> simp [brandtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    first | linear_combination | linear_combination (-1 : R) * h

theorem brandtMat_mulVec_a [CommRing R] (a b c d : R) :
    brandtMat a b c d *ᵥ ![0, 1, -1] = (c - d) • ![0, 1, -1] := by
  ext i
  fin_cases i <;> simp [brandtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem brandtMat_mulVec_b [CommRing R] (a b c d : R) (h : a + b = c + d) :
    brandtMat a b c d *ᵥ ![2, -1, -1] = (a - b) • ![2, -1, -1] := by
  ext i
  fin_cases i <;> simp [brandtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    first | linear_combination | linear_combination h

/-- **Two Brandt-shaped matrices with `a + b = c + d` commute** (they share the eigenbasis
`(1, 1, 1)`, `(0, 1, −1)`, `(2, −1, −1)`). -/
theorem brandtMat_comm [CommRing R] (a b c d a' b' c' d' : R) (h : a + b = c + d)
    (h' : a' + b' = c' + d') :
    brandtMat a b c d * brandtMat a' b' c' d' = brandtMat a' b' c' d' * brandtMat a b c d := by
  obtain rfl : a = c + d - b := by linear_combination h
  obtain rfl : a' = c' + d' - b' := by linear_combination h'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [brandtMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **The spectral form of `vᵀ M v`**: the three eigenvectors are orthogonal, of squared lengths
3, 2 and 6. -/
theorem brandtMat_quad (a b c d x y z : ℚ) (h : a + b = c + d) :
    ![x, y, z] ⬝ᵥ (brandtMat a b c d *ᵥ ![x, y, z]) =
      (x + y + z) ^ 2 / 3 * (a + 2 * b) + (y - z) ^ 2 / 2 * (c - d) +
        (2 * x - y - z) ^ 2 / 6 * (a - b) := by
  simp [brandtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination (-(y + z) ^ 2 / 2) * h

end Shape

/-! ## Representation numbers are even -/

/-- **`r_L(n)` is even for `n ≠ 0`**: negation is a fixed-point-free involution of the shell. -/
theorem even_representationNumber {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) {n : ℚ} (hn : n ≠ 0) : Even (L.representationNumber n) := by
  classical
  rw [representationNumber_def]
  by_cases hfin : (L.vectorsOfNorm n).Finite
  · have : Fintype (L.vectorsOfNorm n) := hfin.fintype
    let τ : Equiv.Perm (L.vectorsOfNorm n) :=
      { toFun := fun x ↦ ⟨-x.1, (neg_mem_vectorsOfNorm_iff x.1).mpr x.2⟩
        invFun := fun x ↦ ⟨-x.1, (neg_mem_vectorsOfNorm_iff x.1).mpr x.2⟩
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp }
    have hτ : τ ^ 2 = 1 := by
      ext x
      simp [sq, τ]
    have hs : τ.support = Finset.univ := by
      ext x
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      intro h
      exact neg_ne_self_of_mem_vectorsOfNorm hn x.2 (congrArg Subtype.val h)
    have h2 := Equiv.Perm.two_dvd_card_support hτ
    rw [hs, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h2
    exact even_iff_two_dvd.mpr h2
  · rw [Set.Infinite.ncard hfin]
    exact ⟨0, rfl⟩

/-! ## The theta-series Brandt matrices -/

/-- `r_c(2m)/2`: half the number of vectors with `Q = 2m`. -/
noncomputable def halfRep (c : Gram37) (m : ℕ) : ℕ := c.lattice.representationNumber (2 * m) / 2

theorem two_mul_halfRep (c : Gram37) {m : ℕ} (hm : m ≠ 0) :
    2 * halfRep c m = c.lattice.representationNumber (2 * m) :=
  Nat.two_mul_div_two_of_even (even_representationNumber _ (by positivity))

theorem halfRep_zero (c : Gram37) : halfRep c 0 = 0 := by
  simp [halfRep, c.representationNumber_lattice_zero]

/-- **`a + b = c + d`** for the halved representation numbers, at every `m`. -/
theorem halfRep_add_eq (m : ℕ) :
    halfRep gramA m + halfRep gramB m = halfRep gramC m + halfRep gramD m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [halfRep_zero]
  have h := representationNumber_add_eq m
  rw [← two_mul_halfRep gramA hm, ← two_mul_halfRep gramB hm, ← two_mul_halfRep gramC hm,
    ← two_mul_halfRep gramD hm] at h
  omega

/-- **The Brandt matrix `B(m)` at 37**, from the theta series of the four lattices. -/
noncomputable def brandt37M (m : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  brandtMat (halfRep gramA m : ℤ) (halfRep gramB m) (halfRep gramC m) (halfRep gramD m)

theorem halfRep_add_eq_int (m : ℕ) :
    (halfRep gramA m : ℤ) + halfRep gramB m = halfRep gramC m + halfRep gramD m := by
  exact_mod_cast halfRep_add_eq m

theorem brandt37M_comm (m n : ℕ) : brandt37M m * brandt37M n = brandt37M n * brandt37M m :=
  brandtMat_comm _ _ _ _ _ _ _ _ (halfRep_add_eq_int m) (halfRep_add_eq_int n)

theorem brandt37M_transpose (m : ℕ) : Matrix.transpose (brandt37M m) = brandt37M m :=
  brandtMat_transpose _ _ _ _

/-! ## The Eisenstein series -/

/-- The `m`-th `q`-coefficient as a `ℂ`-linear form on `M₂(Γ₀(37))`. -/
noncomputable def coeff37 (m : ℕ) : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 →ₗ[ℂ] ℂ where
  toFun f := (qExpansion 1 f).coeff m
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 37) f g, map_add]
  map_smul' a f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 37) a f, PowerSeries.coeff_smul, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]

theorem coeff37_apply (m : ℕ) (f : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2) :
    coeff37 m f = (qExpansion 1 f).coeff m := rfl

theorem coeff37_thetaForm (c : Gram37) (m : ℕ) :
    coeff37 m c.thetaForm = (c.lattice.representationNumber (2 * m) : ℂ) :=
  c.qExpansion_thetaForm_coeff m

/-- **The Sturm bound for modular forms of weight 2 on `Γ₀(37)`**: seven vanishing coefficients
force the form to be 0. -/
theorem modForm37_eq_zero_of_coeff (g : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2)
    (h : ∀ i < 7, coeff37 i g = 0) : g = 0 := by
  apply ModularForm.sturm_bound_finiteIndex_SL2Z
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index 37 (by decide)]
  refine lt_of_lt_of_le (b := ((7 : ℕ) : ℕ∞)) ?_
    (PowerSeries.nat_le_order _ _ fun i hi ↦ by exact_mod_cast h i hi)
  exact_mod_cast (by decide : ((2 : ℤ) * ((37 + 1 : ℕ) : ℤ)).toNat / 12 < 7)

/-- `(θ_A + 2θ_B)/2`: the genus average of the theta series (Siegel–Weil), with mass 3. -/
noncomputable def eis37 : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • (gramA.thetaForm + (2 : ℂ) • gramB.thetaForm)

theorem coeff37_eis37 (m : ℕ) :
    coeff37 m eis37 = ((gramA.lattice.representationNumber (2 * m) : ℂ) +
      2 * gramB.lattice.representationNumber (2 * m)) / 2 := by
  rw [eis37, map_smul, map_add, map_smul, coeff37_thetaForm, coeff37_thetaForm, smul_eq_mul,
    smul_eq_mul]
  ring

/-- `σ₁⁽³⁷⁾(m) = Σ_{d ∣ m, 37 ∤ d} d = σ₁(m) − 37·σ₁(m/37)`. -/
def sigma37 (m : ℕ) : ℤ := (σ 1 m : ℤ) - if 37 ∣ m then 37 * (σ 1 (m / 37) : ℤ) else 0

theorem coeff37_correctedE2 (m : ℕ) :
    coeff37 m (TauCeti.EisensteinSeries.correctedE2 37) =
      if m = 0 then -36 else -24 * (sigma37 m : ℂ) := by
  rw [coeff37_apply, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2, sigma37]
  by_cases h0 : m = 0
  · simp [h0]
    norm_num
  · by_cases h37 : 37 ∣ m
    · simp [h0, h37]
    · simp [h0, h37]

/-- **`(θ_A + 2θ_B)/2 = −(1/24)·(E₂(z) − 37·E₂(37z))`**: the genus average is the Eisenstein
series of `Γ₀(37)`. -/
theorem eis37_eq : eis37 = (-1 / 24 : ℂ) • TauCeti.EisensteinSeries.correctedE2 37 := by
  rw [← sub_eq_zero]
  apply modForm37_eq_zero_of_coeff
  intro i hi
  rw [map_sub, map_smul, coeff37_eis37, coeff37_correctedE2, shells_gramA i (by omega),
    shells_gramB i (by omega), smul_eq_mul]
  have hs : ∀ i < 7, (σ 1 i : ℕ) = [0, 1, 3, 4, 7, 6, 12].getD i 0 := by decide
  interval_cases i <;> simp [shellsA, shellsB, sigma37, hs] <;> norm_num

/-- **`r_A(2m) + 2·r_B(2m) = 2·σ₁⁽³⁷⁾(m)`** for `m ≥ 1`. -/
theorem representationNumber_A_add_two_mul_B {m : ℕ} (hm : m ≠ 0) :
    (gramA.lattice.representationNumber (2 * m) : ℤ) +
      2 * gramB.lattice.representationNumber (2 * m) = 2 * sigma37 m := by
  have h := congrArg (coeff37 m) eis37_eq
  rw [coeff37_eis37, map_smul, coeff37_correctedE2, ite_eq_right hm, smul_eq_mul] at h
  have h' : ((gramA.lattice.representationNumber (2 * m) : ℤ) +
      2 * gramB.lattice.representationNumber (2 * m) : ℂ) = ((2 * sigma37 m : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  exact_mod_cast h'

/-- **The degree of `B(m)`: `r_A(2m)/2 + r_B(2m) = σ₁⁽³⁷⁾(m)`** for every `m`. -/
theorem halfRep_A_add_two_mul_B (m : ℕ) :
    (halfRep gramA m : ℤ) + 2 * halfRep gramB m = sigma37 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [halfRep_zero, sigma37]
  have h := representationNumber_A_add_two_mul_B hm
  rw [← two_mul_halfRep gramA hm, ← two_mul_halfRep gramB hm] at h
  push_cast at h
  linarith

/-! ## The Brandt system -/

/-- **The theta-series Brandt matrices at 37 form a Brandt system**, for every `m`, with
`w = (1, 1, 1)` and degree `σ₁⁽³⁷⁾(m)`. -/
noncomputable def brandtTheta37 : CauchyDirichlet.BrandtSystem (Fin 3) ℕ where
  w := ![1, 1, 1]
  w_pos i := by fin_cases i <;> decide
  deg := sigma37
  B := brandt37M
  row_sum m i := by
    have h1 := halfRep_add_eq_int m
    have h2 := halfRep_A_add_two_mul_B m
    fin_cases i <;> simp [brandt37M, brandtMat, Fin.sum_univ_three] <;> linarith
  detailed_balance m i j := by
    fin_cases i <;> fin_cases j <;> simp [brandt37M, brandtMat]
  comm := brandt37M_comm

theorem halfRep_two :
    halfRep gramA 2 = 1 ∧ halfRep gramB 2 = 1 ∧ halfRep gramC 2 = 0 ∧ halfRep gramD 2 = 2 := by
  simp only [halfRep]
  rw [shells_gramA 2 (by norm_num), shells_gramB 2 (by norm_num), shells_gramC 2 (by norm_num),
    shells_gramD 2 (by norm_num)]
  decide

theorem halfRep_three :
    halfRep gramA 3 = 2 ∧ halfRep gramB 3 = 1 ∧ halfRep gramC 3 = 0 ∧ halfRep gramD 3 = 3 := by
  simp only [halfRep]
  rw [shells_gramA 3 (by norm_num), shells_gramB 3 (by norm_num), shells_gramC 3 (by norm_num),
    shells_gramD 3 (by norm_num)]
  decide

/-- **At `m = 2` the theta-series Brandt matrix is the table `brandt37.B false`.** -/
theorem brandtTheta37_two :
    brandtTheta37.B 2 = CauchyDirichlet.BrandtSystem.brandt37.B false := by
  obtain ⟨hA, hB, hC, hD⟩ := halfRep_two
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brandtTheta37, brandt37M, brandtMat, CauchyDirichlet.BrandtSystem.brandt37, hA, hB,
      hC, hD]

/-- **At `m = 3` the theta-series Brandt matrix is the table `brandt37.B true`.** -/
theorem brandtTheta37_three :
    brandtTheta37.B 3 = CauchyDirichlet.BrandtSystem.brandt37.B true := by
  obtain ⟨hA, hB, hC, hD⟩ := halfRep_three
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brandtTheta37, brandt37M, brandtMat, CauchyDirichlet.BrandtSystem.brandt37, hA, hB,
      hC, hD]

/-! ## Eigenvectors and the forms of `37a1` and `37b1` -/

/-- The eigenvalue on `(0, 1, −1)`: `(r_C(2m) − r_D(2m))/2`. -/
noncomputable def eigA (m : ℕ) : ℤ := (halfRep gramC m : ℤ) - halfRep gramD m

/-- The eigenvalue on `(2, −1, −1)`: `(r_A(2m) − r_B(2m))/2`. -/
noncomputable def eigB (m : ℕ) : ℤ := (halfRep gramA m : ℤ) - halfRep gramB m

/-- **`(1, 1, 1)` is an eigenvector of every `B(m)`, with eigenvalue `σ₁⁽³⁷⁾(m)`.** -/
theorem brandtTheta37_mulVec_one (m : ℕ) :
    brandtTheta37.B m *ᵥ ![1, 1, 1] = sigma37 m • ![1, 1, 1] := by
  rw [← halfRep_A_add_two_mul_B]
  exact brandtMat_mulVec_one _ _ _ _ (halfRep_add_eq_int m)

/-- **`(0, 1, −1)` is an eigenvector of every `B(m)`**, with eigenvalue `eigA m`. -/
theorem brandtTheta37_mulVec_a (m : ℕ) :
    brandtTheta37.B m *ᵥ ![0, 1, -1] = eigA m • ![0, 1, -1] :=
  brandtMat_mulVec_a _ _ _ _

/-- **`(2, −1, −1)` is an eigenvector of every `B(m)`**, with eigenvalue `eigB m`. -/
theorem brandtTheta37_mulVec_b (m : ℕ) :
    brandtTheta37.B m *ᵥ ![2, -1, -1] = eigB m • ![2, -1, -1] :=
  brandtMat_mulVec_b _ _ _ _ (halfRep_add_eq_int m)

/-- **The eigenvalue on `(0, 1, −1)` is the `m`-th coefficient of `37a1`.** -/
theorem qExpansion_cusp37a_coeff_eq_eigA (m : ℕ) :
    (qExpansion 1 cusp37a).coeff m = (eigA m : ℂ) := by
  rw [coe_cusp37a, qExpansion_form37a_coeff, eigA]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [halfRep_zero, gramC.representationNumber_lattice_zero,
      gramD.representationNumber_lattice_zero]
  rw [← two_mul_halfRep gramC hm, ← two_mul_halfRep gramD hm]
  push_cast
  ring

/-- **The eigenvalue on `(2, −1, −1)` is the `m`-th coefficient of `37b1`.** -/
theorem qExpansion_cusp37b_coeff_eq_eigB (m : ℕ) :
    (qExpansion 1 cusp37b).coeff m = (eigB m : ℂ) := by
  rw [coe_cusp37b, qExpansion_form37b_coeff, eigB]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [halfRep_zero, gramA.representationNumber_lattice_zero,
      gramB.representationNumber_lattice_zero]
  rw [← two_mul_halfRep gramA hm, ← two_mul_halfRep gramB hm]
  push_cast
  ring

/-! ## Gross's height-pairing form -/

/-- **`Σ_m vᵀ B(m) v qᵐ`** for `v = (x, y, z)`, as a modular form of weight 2 on `Γ₀(37)`: the
combination `(x²/2)·θ_A + x(y + z)·θ_B + ((y² + z²)/2)·θ_C + yz·θ_D`. Its constant term is
`(x + y + z)²/2`. -/
noncomputable def grossTheta (x y z : ℚ) : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 :=
  ((x ^ 2 / 2 : ℚ) : ℂ) • gramA.thetaForm + ((x * (y + z) : ℚ) : ℂ) • gramB.thetaForm +
    (((y ^ 2 + z ^ 2) / 2 : ℚ) : ℂ) • gramC.thetaForm + ((y * z : ℚ) : ℂ) • gramD.thetaForm

/-- **The coefficients of `grossTheta` are the values `vᵀ B(m) v`**, for `m ≥ 1`. -/
theorem coeff37_grossTheta (x y z : ℚ) {m : ℕ} (hm : m ≠ 0) :
    coeff37 m (grossTheta x y z) =
      ((![x, y, z] ⬝ᵥ ((brandtTheta37.B m).map (Int.cast : ℤ → ℚ) *ᵥ ![x, y, z]) : ℚ) : ℂ) := by
  rw [grossTheta, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    coeff37_thetaForm, coeff37_thetaForm, coeff37_thetaForm, coeff37_thetaForm,
    ← two_mul_halfRep gramA hm, ← two_mul_halfRep gramB hm, ← two_mul_halfRep gramC hm,
    ← two_mul_halfRep gramD hm]
  simp [brandtTheta37, brandt37M, brandtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **Gross's form split by the Hecke eigenbasis**:
`grossTheta v = ((x+y+z)²/3)·E + ((y−z)²/2)·f_a + ((2x−y−z)²/6)·f_b`, with `E = eis37` the
Eisenstein series and `f_a`, `f_b` the forms of `37a1`, `37b1`. -/
theorem grossTheta_eq (x y z : ℚ) :
    grossTheta x y z = (((x + y + z) ^ 2 / 3 : ℚ) : ℂ) • eis37 +
      (((y - z) ^ 2 / 2 : ℚ) : ℂ) • form37a + (((2 * x - y - z) ^ 2 / 6 : ℚ) : ℂ) • form37b := by
  ext τ
  have h := thetaForm_add_eq τ
  simp only [grossTheta, eis37, form37a, form37b, Gram37.halfDiff, FunLike.coe_add,
    FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  linear_combination (-((y : ℂ) + z) ^ 2 / 4) * h

end TauTrack.GrossZagier
