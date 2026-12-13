module

public import TauTrack.GrossZagier.GramPrime
public import TauTrack.GrossZagier.Brandt37
public import TauTrack.LevelEleven.Basic
public import TauTrack.LevelEleven.Dimension
public import Mathlib.Tactic

/-!
# The supersingular module at 11: Brandt matrices from three theta series

The quaternion algebra `(−1, −11)` over `ℚ` is ramified at 11 and at infinity. A maximal order
has two left ideal classes, with right orders `O₁ ∋ i` (`w₁ = |O₁^×|/2 = 2`) and `O₂ ∋ ω`, a cube
root of unity (`w₂ = 3`); the mass is `1/2 + 1/3 = 5/6 = (11 − 1)/12`. The lattices `O₁`, `O₂`
(with `2·nrd`) and `I = O₁α + 2O₁` (with `nrd`), a left `O₁`-ideal of norm 2 with right order
`O₂`, are `gram1`, `gram2`, `gram12` (`GrossZagier/Orders11` for the orders; `I` is `[script]`).
The Brandt matrix is `B(m) = [[r₁/4, r₁₂/6], [r₁₂/4, r₂/6]]` with `r = r(2m)`, that is
`B(m)ᵢⱼ = r_{Iᵢ⁻¹Iⱼ}(2m)/(2wⱼ)`.

* `gram1`, `gram2`, `gram12 : GramPrime 11`, and `shells1`, `shells2`, `shells12`: `r(2m)` for
  `m ≤ 3` (`1, 4, 4, 8`; `1, 6, 0, 6`; `1, 0, 12, 12`).
* `modForm11_eq_zero_of_coeff`: the Sturm bound for `M₂(Γ₀(11))` (three coefficients).
* `theta_relation11`: **`3θ₁ = 2θ₂ + θ₁₂`** (`dim M₂(Γ₀(11)) = 2`).
* `eis11_eq`: **`θ₁/4 + θ₁₂/6 = −(1/24)·(E₂(z) − 11·E₂(11z))`**, the Eisenstein series (the mass
  formula is its constant term `5/12`).
* `form11_eq`: **`(θ₁ − θ₁₂)/4 = η(z)²η(11z)²`**, the newform `11a1` (`eta11Form`).
* `representationNumber_one_sub_twelve`, `..._relation`, `..._eis`: the three coefficient
  identities for every `m`.
* `brandt11M m`: the Brandt matrices over `ℚ`; `brandt11M_mulVec_one`: **eigenvalue
  `σ₁⁽¹¹⁾(m)` on `(1, 1)`**; `brandt11M_mulVec_f`: **eigenvalue `a_m(11a1)` on `(2, −3)`**, for
  every `m`; `brandt11M_detailed_balance`: `wⱼ Bᵢⱼ = wᵢ Bⱼᵢ`; `brandt11M_two`, `brandt11M_three`:
  **at `m = 2, 3` they are `CauchyDirichlet.brandt11`.**
* `grossTheta11 c₁ c₂ = ½(c₁²θ₁ + 2c₁c₂θ₁₂ + c₂²θ₂) = Σ_m ⟨c, T_m c⟩qᵐ` and `grossTheta11_eq`:
  **`= (6/5)(c₁ + c₂)²·E + ((2c₁ − 3c₂)²/5)·f₁₁`.**

Brandt matrices, the mass formula and Gross's form are Brandt's, Eichler's and Gross's (1987,
`[memory]`). No novelty is claimed.

S79 stage G0 (`GrossZagier/Sheet`).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ArithmeticFunction.sigma Matrix

namespace TauTrack.GrossZagier

open TauCeti.IntegralLattice TauTrack.LevelThirtySeven TauTrack.ManinSymbols

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The maximal order `O₁ = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` of `(−1, −11)`, with `2·nrd`:
`(x² + xy + 3y²)` twice over. -/
def gram1 : GramPrime 11 where
  G := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 6, 0; 0, 1, 0, 6]
  A := !![6, 0, -1, 0; 0, 6, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 2) (d2 := 11 / 2) (d3 := 11 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 (1 / 2) 0 0 (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The maximal order `O₂` (six units), with `2·nrd`. -/
def gram2 : GramPrime 11 where
  G := !![2, -1, -1, 0; -1, 2, 1, 1; -1, 1, 8, 4; 0, 1, 4, 8]
  A := !![8, 4, 1, -1; 4, 8, 0, -1; 1, 0, 2, -1; -1, -1, -1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 3 / 2) (d2 := 22 / 3)
      (d3 := 11 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 2) 0 (1 / 3) (2 / 3) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The ideal `I` of norm 2 joining `O₁` to `O₂`, with `nrd` (no vector with `Q = 2`). -/
def gram12 : GramPrime 11 where
  G := !![4, 1, 2, 0; 1, 4, 1, 2; 2, 1, 4, 1; 0, 2, 1, 4]
  A := !![4, -1, -2, 1; -1, 4, 0, -2; -2, 0, 4, -1; 1, -2, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 4) (d1 := 15 / 4) (d2 := 44 / 15)
      (d3 := 11 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (1 / 2) 0 (2 / 15) (8 / 15) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-! ## Shells -/

/-- `r₁(2m)`, `m ≤ 3`. -/
def shells1 : List ℕ := [1, 4, 4, 8]

/-- `r₂(2m)`, `m ≤ 3`. -/
def shells2 : List ℕ := [1, 6, 0, 6]

/-- `r₁₂(2m)`, `m ≤ 3`. -/
def shells12 : List ℕ := [1, 0, 12, 12]

theorem shellCount_gram1 : ∀ m : ℕ, m < 4 →
    shellCount gram1.G 1 1 1 1 (2 * (m : ℤ)) = shells1.getD m 0 := by decide +kernel

theorem shellCount_gram2 : ∀ m : ℕ, m < 4 →
    shellCount gram2.G 2 2 1 1 (2 * (m : ℤ)) = shells2.getD m 0 := by decide +kernel

theorem shellCount_gram12 : ∀ m : ℕ, m < 4 →
    shellCount gram12.G 1 1 1 1 (2 * (m : ℤ)) = shells12.getD m 0 := by decide +kernel

theorem shells_gram1 (m : ℕ) (hm : m < 4) :
    gram1.lattice.representationNumber (2 * m) = shells1.getD m 0 := by
  have h := gram1.representationNumber_eq_shellCount (2 * m) 1 1 1 1
    (by simp [gram1]; omega) (by simp [gram1]; omega) (by simp [gram1]; omega)
    (by simp [gram1]; omega)
  push_cast at h
  rw [h, shellCount_gram1 m hm]

theorem shells_gram2 (m : ℕ) (hm : m < 4) :
    gram2.lattice.representationNumber (2 * m) = shells2.getD m 0 := by
  have h := gram2.representationNumber_eq_shellCount (2 * m) 2 2 1 1
    (by simp [gram2]; omega) (by simp [gram2]; omega) (by simp [gram2]; omega)
    (by simp [gram2]; omega)
  push_cast at h
  rw [h, shellCount_gram2 m hm]

theorem shells_gram12 (m : ℕ) (hm : m < 4) :
    gram12.lattice.representationNumber (2 * m) = shells12.getD m 0 := by
  have h := gram12.representationNumber_eq_shellCount (2 * m) 1 1 1 1
    (by simp [gram12]; omega) (by simp [gram12]; omega) (by simp [gram12]; omega)
    (by simp [gram12]; omega)
  push_cast at h
  rw [h, shellCount_gram12 m hm]

/-! ## Relations among the theta series -/

/-- The `m`-th `q`-coefficient as a `ℂ`-linear form on `M₂(Γ₀(11))`. -/
noncomputable def coeff11 (m : ℕ) : ModularForm ((Gamma0 11).map (mapGL ℝ)) 2 →ₗ[ℂ] ℂ where
  toFun f := (qExpansion 1 f).coeff m
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 11) f g, map_add]
  map_smul' a f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 11) a f, PowerSeries.coeff_smul, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]

theorem coeff11_apply (m : ℕ) (f : ModularForm ((Gamma0 11).map (mapGL ℝ)) 2) :
    coeff11 m f = (qExpansion 1 f).coeff m := rfl

theorem coeff11_thetaForm (c : GramPrime 11) (m : ℕ) :
    coeff11 m c.thetaForm = (c.lattice.representationNumber (2 * m) : ℂ) :=
  c.qExpansion_thetaForm_coeff m

/-- **The Sturm bound for `M₂(Γ₀(11))`**: three vanishing coefficients force the form to be 0. -/
theorem modForm11_eq_zero_of_coeff (g : ModularForm ((Gamma0 11).map (mapGL ℝ)) 2)
    (h : ∀ i < 3, coeff11 i g = 0) : g = 0 := by
  apply ModularForm.sturm_bound_finiteIndex_SL2Z
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index 11 (by decide)]
  refine lt_of_lt_of_le (b := ((3 : ℕ) : ℕ∞)) ?_
    (PowerSeries.nat_le_order _ _ fun i hi ↦ by exact_mod_cast h i hi)
  exact_mod_cast (by decide : ((2 : ℤ) * ((11 + 1 : ℕ) : ℤ)).toNat / 12 < 3)

/-- **`3θ₁ = 2θ₂ + θ₁₂`.** -/
theorem theta_relation11 :
    (3 : ℂ) • gram1.thetaForm = (2 : ℂ) • gram2.thetaForm + gram12.thetaForm := by
  rw [← sub_eq_zero]
  apply modForm11_eq_zero_of_coeff
  intro i hi
  rw [map_sub, map_add, map_smul, map_smul, coeff11_thetaForm, coeff11_thetaForm,
    coeff11_thetaForm, shells_gram1 i (by omega), shells_gram2 i (by omega),
    shells_gram12 i (by omega)]
  interval_cases i <;> simp [shells1, shells2, shells12] <;> norm_num

/-- The Eisenstein series `θ₁/4 + θ₁₂/6` (the genus average, mass `5/6`). -/
noncomputable def eis11 : ModularForm ((Gamma0 11).map (mapGL ℝ)) 2 :=
  (1 / 4 : ℂ) • gram1.thetaForm + (1 / 6 : ℂ) • gram12.thetaForm

/-- `σ₁⁽¹¹⁾(m) = Σ_{d ∣ m, 11 ∤ d} d`. -/
def sigma11 (m : ℕ) : ℤ := (σ 1 m : ℤ) - if 11 ∣ m then 11 * (σ 1 (m / 11) : ℤ) else 0

theorem coeff11_correctedE2 (m : ℕ) :
    coeff11 m (TauCeti.EisensteinSeries.correctedE2 11) =
      if m = 0 then -10 else -24 * (sigma11 m : ℂ) := by
  rw [coeff11_apply, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2, sigma11]
  by_cases h0 : m = 0
  · simp [h0]
    norm_num
  · by_cases h11 : 11 ∣ m
    · simp [h0, h11]
    · simp [h0, h11]

/-- **`θ₁/4 + θ₁₂/6 = −(1/24)·(E₂(z) − 11·E₂(11z))`.** -/
theorem eis11_eq : eis11 = (-1 / 24 : ℂ) • TauCeti.EisensteinSeries.correctedE2 11 := by
  rw [← sub_eq_zero]
  apply modForm11_eq_zero_of_coeff
  intro i hi
  rw [eis11, map_sub, map_add, map_smul, map_smul, map_smul, coeff11_thetaForm, coeff11_thetaForm,
    coeff11_correctedE2, shells_gram1 i (by omega), shells_gram12 i (by omega)]
  have hs : ∀ i < 3, (σ 1 i : ℕ) = [0, 1, 3].getD i 0 := by decide
  interval_cases i <;> simp [shells1, shells12, sigma11, hs] <;> norm_num

/-- `(θ₁ − θ₁₂)/4`. -/
noncomputable def form11 : ModularForm ((Gamma0 11).map (mapGL ℝ)) 2 :=
  (1 / 4 : ℂ) • (gram1.thetaForm - gram12.thetaForm)

/-- **`(θ₁ − θ₁₂)/4 = η(z)²η(11z)²`**, the newform of `11a1`. -/
theorem form11_eq : form11 = CuspForm.toModularFormₗ TauTrack.eta11Form := by
  apply TauTrack.eq_eta11Form_of_coeff
  intro i hi
  have e : (qExpansion 1 form11).coeff i = coeff11 i form11 := rfl
  rw [e, TauTrack.newform11_spec, form11, map_smul, map_sub, coeff11_thetaForm, coeff11_thetaForm,
    shells_gram1 i (by omega), shells_gram12 i (by omega), smul_eq_mul]
  have h0 := TauTrack.newform11_zero
  have h1 := TauTrack.newform11_one
  have h2 := TauTrack.newform11_two
  interval_cases i <;> simp [shells1, shells12, h0, h1, h2]
  norm_num

/-! ## The coefficient identities for every `m` -/

/-- **`r₁(2m) − r₁₂(2m) = 4·a_m(11a1)`.** -/
theorem representationNumber_one_sub_twelve (m : ℕ) :
    (gram1.lattice.representationNumber (2 * m) : ℤ) -
      gram12.lattice.representationNumber (2 * m) = 4 * TauTrack.newform11 m := by
  have h := congrArg (coeff11 m) form11_eq
  rw [form11, map_smul, map_sub, coeff11_thetaForm, coeff11_thetaForm, smul_eq_mul] at h
  have h' : (((gram1.lattice.representationNumber (2 * m) : ℤ) -
      gram12.lattice.representationNumber (2 * m) : ℤ) : ℂ) =
        ((4 * TauTrack.newform11 m : ℤ) : ℂ) := by
    have e : coeff11 m (CuspForm.toModularFormₗ TauTrack.eta11Form) =
        (TauTrack.newform11 m : ℂ) := TauTrack.newform11_spec m
    rw [e] at h
    push_cast
    linear_combination 4 * h
  exact_mod_cast h'

/-- **`3r₁(2m) = 2r₂(2m) + r₁₂(2m)`.** -/
theorem representationNumber_relation (m : ℕ) :
    3 * gram1.lattice.representationNumber (2 * m) =
      2 * gram2.lattice.representationNumber (2 * m) +
        gram12.lattice.representationNumber (2 * m) := by
  have h := congrArg (coeff11 m) theta_relation11
  rw [map_smul, map_add, map_smul, coeff11_thetaForm, coeff11_thetaForm, coeff11_thetaForm,
    smul_eq_mul, smul_eq_mul] at h
  exact_mod_cast h

/-- **`3r₁(2m) + 2r₁₂(2m) = 12·σ₁⁽¹¹⁾(m)`** for `m ≥ 1`. -/
theorem representationNumber_eis {m : ℕ} (hm : m ≠ 0) :
    3 * (gram1.lattice.representationNumber (2 * m) : ℤ) +
      2 * gram12.lattice.representationNumber (2 * m) = 12 * sigma11 m := by
  have h := congrArg (coeff11 m) eis11_eq
  rw [eis11, map_add, map_smul, map_smul, map_smul, coeff11_thetaForm, coeff11_thetaForm,
    coeff11_correctedE2, ite_eq_right hm, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  have h' : ((3 * (gram1.lattice.representationNumber (2 * m) : ℤ) +
      2 * gram12.lattice.representationNumber (2 * m) : ℤ) : ℂ) = ((12 * sigma11 m : ℤ) : ℂ) := by
    push_cast
    linear_combination 12 * h
  exact_mod_cast h'

/-! ## Brandt matrices -/

/-- **The Brandt matrix `B(m)` at 11**: `[[r₁/4, r₁₂/6], [r₁₂/4, r₂/6]]`, `r = r(2m)`. -/
noncomputable def brandt11M (m : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(gram1.lattice.representationNumber (2 * m) : ℚ) / 4,
      (gram12.lattice.representationNumber (2 * m) : ℚ) / 6;
    (gram12.lattice.representationNumber (2 * m) : ℚ) / 4,
      (gram2.lattice.representationNumber (2 * m) : ℚ) / 6]

/-- `wⱼ Bᵢⱼ = wᵢ Bⱼᵢ` with `w = (2, 3)`. -/
theorem brandt11M_detailed_balance (m : ℕ) (i j : Fin 2) :
    (![2, 3] j : ℚ) * brandt11M m i j = (![2, 3] i : ℚ) * brandt11M m j i := by
  fin_cases i <;> fin_cases j <;> simp [brandt11M] <;> ring

/-- **`(1, 1)` is an eigenvector of every `B(m)`, `m ≥ 1`, with eigenvalue `σ₁⁽¹¹⁾(m)`.** -/
theorem brandt11M_mulVec_one {m : ℕ} (hm : m ≠ 0) :
    brandt11M m *ᵥ ![1, 1] = (sigma11 m : ℚ) • ![1, 1] := by
  have h1 := representationNumber_relation m
  have h2 := representationNumber_eis hm
  have h1' : (3 * gram1.lattice.representationNumber (2 * m) : ℚ) =
      2 * gram2.lattice.representationNumber (2 * m) +
        gram12.lattice.representationNumber (2 * m) := by exact_mod_cast h1
  have h2' : (3 * (gram1.lattice.representationNumber (2 * m) : ℚ) +
      2 * gram12.lattice.representationNumber (2 * m)) = 12 * (sigma11 m : ℚ) := by
    exact_mod_cast h2
  ext i
  fin_cases i <;> simp [brandt11M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination h2' / 12
  · linear_combination h2' / 12 - h1' / 12

/-- **`(2, −3)` is an eigenvector of every `B(m)`, with eigenvalue `a_m(11a1)`.** -/
theorem brandt11M_mulVec_f (m : ℕ) :
    brandt11M m *ᵥ ![2, -3] = (TauTrack.newform11 m : ℚ) • ![2, -3] := by
  have h1 := representationNumber_relation m
  have h3 := representationNumber_one_sub_twelve m
  have h1' : (3 * gram1.lattice.representationNumber (2 * m) : ℚ) =
      2 * gram2.lattice.representationNumber (2 * m) +
        gram12.lattice.representationNumber (2 * m) := by exact_mod_cast h1
  have h3' : ((gram1.lattice.representationNumber (2 * m) : ℚ) -
      gram12.lattice.representationNumber (2 * m)) = 4 * (TauTrack.newform11 m : ℚ) := by
    exact_mod_cast h3
  ext i
  fin_cases i <;> simp [brandt11M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination h3' / 2
  · linear_combination h1' / 4 - 3 * h3' / 4

theorem brandt11M_two :
    brandt11M 2 = (CauchyDirichlet.BrandtSystem.brandt11.B false).map (Int.cast : ℤ → ℚ) := by
  rw [brandt11M, shells_gram1 2 (by norm_num), shells_gram2 2 (by norm_num),
    shells_gram12 2 (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shells1, shells2, shells12, CauchyDirichlet.BrandtSystem.brandt11] <;> norm_num

theorem brandt11M_three :
    brandt11M 3 = (CauchyDirichlet.BrandtSystem.brandt11.B true).map (Int.cast : ℤ → ℚ) := by
  rw [brandt11M, shells_gram1 3 (by norm_num), shells_gram2 3 (by norm_num),
    shells_gram12 3 (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shells1, shells2, shells12, CauchyDirichlet.BrandtSystem.brandt11] <;> norm_num

/-! ## Gross's height-pairing form at 11 -/

/-- **`Σ_m ⟨c, T_m c⟩ qᵐ`** for `c = c₁e₁ + c₂e₂` (`⟨eᵢ, eⱼ⟩ = wᵢδᵢⱼ`):
`½(c₁²θ₁ + 2c₁c₂θ₁₂ + c₂²θ₂)`. -/
noncomputable def grossTheta11 (c₁ c₂ : ℚ) : ModularForm ((Gamma0 11).map (mapGL ℝ)) 2 :=
  ((c₁ ^ 2 / 2 : ℚ) : ℂ) • gram1.thetaForm + ((c₁ * c₂ : ℚ) : ℂ) • gram12.thetaForm +
    ((c₂ ^ 2 / 2 : ℚ) : ℂ) • gram2.thetaForm

/-- **Gross's form split by the Hecke eigenbasis at 11**:
`grossTheta11 c₁ c₂ = (6/5)(c₁ + c₂)²·E + ((2c₁ − 3c₂)²/5)·f₁₁`. -/
theorem grossTheta11_eq (c₁ c₂ : ℚ) :
    grossTheta11 c₁ c₂ = ((6 / 5 * (c₁ + c₂) ^ 2 : ℚ) : ℂ) • eis11 +
      (((2 * c₁ - 3 * c₂) ^ 2 / 5 : ℚ) : ℂ) • form11 := by
  ext τ
  have h := congrArg (fun f : ModularForm ((Gamma0 11).map (mapGL ℝ)) 2 ↦ f τ) theta_relation11
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [grossTheta11, eis11, form11, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  linear_combination (-(c₂ : ℂ) ^ 2 / 4) * h

end TauTrack.GrossZagier
