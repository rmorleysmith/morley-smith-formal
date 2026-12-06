module

public import TauTrack.Manin.Level11Bilinear
import Mathlib.Tactic

/-!
# Eichler–Shimura at level 11, weight 2

Let `π(γ) = ∫_{i∞}^{γ i∞} f(z) dz` be the period homomorphism of `f = η(z)² η(11z)²` on `Γ₀(11)`
(`period11`). A **parabolic homomorphism** is a map `φ : Γ₀(11) → ℂ` with
`φ(γδ) = φ(γ) + φ(δ)` that vanishes on the stabilisers of the two cusps `∞` and `0`
(`IsParHom`); these form `H¹_par(Γ₀(11), ℂ)`. This file proves (`eichlerShimura`):

  every parabolic homomorphism is `α π + β π̄` for exactly one pair `(α, β) ∈ ℂ²`,

that is `H¹_par(Γ₀(11), ℂ) = ℂ π ⊕ ℂ π̄ ≅ S₂(Γ₀(11)) ⊕ conj S₂(Γ₀(11))`, the Hodge decomposition
`H¹ = H^{1,0} ⊕ H^{0,1}` of the curve `X₀(11)` of genus 1, read on group cohomology.

## The argument

* Every cusp is `γ ∞` or `γ 0` with `γ ∈ Γ₀(11)`, and never both (`exists_orbit`,
  `smul_zero_ne_infty`). A parabolic homomorphism `φ` therefore defines a function on cusps,
  `Φ(γ ∞) = Φ(γ 0) = φ(γ)` (`Φ`, well defined because `φ` kills the stabilisers), with
  `Φ(δ α) = φ(δ) + Φ(α)` (`Φ_smul`).
* Its **Manin symbols** `m(g) = Φ(g ∞) − Φ(g 0)` depend only on `Γ₀(11) g`, and satisfy the two-
  and three-term relations; with `m(1) = 0` these leave two free values, `y 3 = m(M 3)` and
  `y 6 = m(M 6)` (`y_values`, the relation system of `Level11Order.x_values` without the Hecke
  relation; its solution space has dimension 3 = rank `H₁(X₀(11), cusps)`).
* Manin's continued-fraction trick gives `φ(γ) = Φ(γ ∞) − Φ(∞)` as a sum of symbols
  (`Φ_sub_mem`), so `φ = 0` when `y 3 = y 6 = 0` (`eq_zero_of_y`).
* For `π` the two values are `w = x 3` and `5I₀ = x 6`; for `π̄` their conjugates. The determinant
  is a nonzero multiple of `κ Re w` (`Re w ≠ 0`, `Level11Lattice.lean`), so every pair of values is
  reached.

Part of S36(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate

namespace TauTrack.Manin.EichlerShimura

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## The two cusps -/

section Orbits

theorem dvd_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) : (11 : ℤ) ∣ γ 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp (Gamma0_mem.mp hγ)

/-- **`0` and `∞` are not `Γ₀(11)`-equivalent.** -/
theorem smul_zero_ne_infty {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) : mapGL ℚ γ • 𝟎 ≠ ∞ := by
  rw [mapGL_smul_zero']
  split_ifs with h
  · obtain ⟨k, hk⟩ := dvd_of_mem hγ
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.det_coe
      rwa [Matrix.det_fin_two] at this
    rw [h, hk] at hdet
    have h11 : (11 : ℤ) ∣ 1 := ⟨-(γ 0 1 * k), by linarith⟩
    norm_num at h11
  · exact OnePoint.coe_ne_infty _

theorem exists_dvd_sub (g : SL(2, ℤ)) (hc : ¬ (11 : ℤ) ∣ g 1 0) :
    ∃ j : ℕ, j < 11 ∧ (11 : ℤ) ∣ g 1 0 * j - g 1 1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hcz : ((g 1 0 : ℤ) : ZMod 11) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hc
  set j : ℕ := (((g 1 1 : ℤ) : ZMod 11) * ((g 1 0 : ℤ) : ZMod 11)⁻¹).val with hj
  have hjz : ((j : ℤ) : ZMod 11) = ((g 1 1 : ℤ) : ZMod 11) * ((g 1 0 : ℤ) : ZMod 11)⁻¹ := by
    rw [Int.cast_natCast, hj, ZMod.natCast_zmod_val]
  refine ⟨j, ZMod.val_lt _, ?_⟩
  have h0 : (((g 1 0 * j - g 1 1 : ℤ)) : ZMod 11) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, hjz, mul_comm ((g 1 1 : ℤ) : ZMod 11), ← mul_assoc,
      mul_inv_cancel₀ hcz, one_mul, sub_self]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp h0

/-- **Every cusp is `γ ∞` or `γ 0`** for some `γ ∈ Γ₀(11)`. -/
theorem exists_orbit (α : OnePoint ℚ) :
    ∃ γ ∈ Gamma0 11, mapGL ℚ γ • (∞ : OnePoint ℚ) = α ∨ mapGL ℚ γ • 𝟎 = α := by
  obtain ⟨g, rfl⟩ := OnePoint.exists_mem_SL2 ℤ α
  by_cases hc : (11 : ℤ) ∣ g 1 0
  · exact ⟨g, mem_Gamma0_of_dvd hc, Or.inl rfl⟩
  · obtain ⟨j, -, hdvd⟩ := exists_dvd_sub g hc
    refine ⟨g * Minv j, mul_Minv_mem g j hdvd, Or.inr ?_⟩
    rw [map_mul, mul_smul, mapGL_smul_zero' (Minv j)]
    simp [Minv]

/-- A chosen `γ_α ∈ Γ₀(11)` with `γ_α ∞ = α` or `γ_α 0 = α`. -/
noncomputable def orb (α : OnePoint ℚ) : SL(2, ℤ) := (exists_orbit α).choose

theorem orb_mem (α : OnePoint ℚ) : orb α ∈ Gamma0 11 := (exists_orbit α).choose_spec.1

theorem orb_spec (α : OnePoint ℚ) :
    mapGL ℚ (orb α) • (∞ : OnePoint ℚ) = α ∨ mapGL ℚ (orb α) • 𝟎 = α :=
  (exists_orbit α).choose_spec.2

end Orbits

/-! ## Parabolic homomorphisms and their functions on cusps -/

section Hom

/-- A homomorphism `Γ₀(11) → ℂ` vanishing on the stabilisers of `∞` and `0`. -/
structure IsParHom (φ : SL(2, ℤ) → ℂ) : Prop where
  map_mul : ∀ γ ∈ Gamma0 11, ∀ δ ∈ Gamma0 11, φ (γ * δ) = φ γ + φ δ
  map_infty : ∀ γ ∈ Gamma0 11, mapGL ℚ γ • (∞ : OnePoint ℚ) = ∞ → φ γ = 0
  map_zero : ∀ γ ∈ Gamma0 11, mapGL ℚ γ • 𝟎 = 𝟎 → φ γ = 0

variable {φ : SL(2, ℤ) → ℂ}

theorem IsParHom.map_one (hφ : IsParHom φ) : φ 1 = 0 :=
  hφ.map_infty 1 (Subgroup.one_mem _) (by simp)

theorem IsParHom.eq_of_smul_infty (hφ : IsParHom φ) {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11)
    (hδ : δ ∈ Gamma0 11) (h : mapGL ℚ γ • (∞ : OnePoint ℚ) = mapGL ℚ δ • ∞) : φ γ = φ δ := by
  have hm : δ⁻¹ * γ ∈ Gamma0 11 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) hγ
  have h0 : φ (δ⁻¹ * γ) = 0 := hφ.map_infty _ hm (by
    rw [_root_.map_mul, mul_smul, h, ← mul_smul, ← _root_.map_mul, inv_mul_cancel,
      _root_.map_one, one_smul])
  have := hφ.map_mul δ hδ _ hm
  rw [mul_inv_cancel_left, h0, add_zero] at this
  exact this

theorem IsParHom.eq_of_smul_zero (hφ : IsParHom φ) {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11)
    (hδ : δ ∈ Gamma0 11) (h : mapGL ℚ γ • 𝟎 = mapGL ℚ δ • 𝟎) : φ γ = φ δ := by
  have hm : δ⁻¹ * γ ∈ Gamma0 11 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) hγ
  have h0 : φ (δ⁻¹ * γ) = 0 := hφ.map_zero _ hm (by
    rw [_root_.map_mul, mul_smul, h, ← mul_smul, ← _root_.map_mul, inv_mul_cancel,
      _root_.map_one, one_smul])
  have := hφ.map_mul δ hδ _ hm
  rw [mul_inv_cancel_left, h0, add_zero] at this
  exact this

/-- The function on cusps: `Φ(γ_α ∞ or γ_α 0) = φ(γ_α)`. -/
noncomputable def Φ (φ : SL(2, ℤ) → ℂ) (α : OnePoint ℚ) : ℂ := φ (orb α)

theorem Φ_smul_infty (hφ : IsParHom φ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) :
    Φ φ (mapGL ℚ γ • ∞) = φ γ := by
  rcases orb_spec (mapGL ℚ γ • ∞) with h | h
  · exact hφ.eq_of_smul_infty (orb_mem _) hγ h
  · exfalso
    have hm : γ⁻¹ * orb (mapGL ℚ γ • ∞) ∈ Gamma0 11 :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ) (orb_mem _)
    apply smul_zero_ne_infty hm
    rw [map_mul, mul_smul, h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

theorem Φ_smul_zero (hφ : IsParHom φ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) :
    Φ φ (mapGL ℚ γ • 𝟎) = φ γ := by
  have hspec := orb_spec (mapGL ℚ γ • 𝟎)
  have hmem := orb_mem (mapGL ℚ γ • 𝟎)
  rw [Φ]
  generalize orb (mapGL ℚ γ • 𝟎) = o at hspec hmem ⊢
  rcases hspec with h | h
  · exfalso
    have hm : o⁻¹ * γ ∈ Gamma0 11 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hmem) hγ
    apply smul_zero_ne_infty hm
    rw [map_mul, mul_smul, ← h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  · exact hφ.eq_of_smul_zero hmem hγ h

theorem Φ_infty (hφ : IsParHom φ) : Φ φ ∞ = 0 := by
  have := Φ_smul_infty hφ (Subgroup.one_mem (Gamma0 11))
  rw [map_one, one_smul, hφ.map_one] at this
  exact this

theorem Φ_zero (hφ : IsParHom φ) : Φ φ 𝟎 = 0 := by
  have := Φ_smul_zero hφ (Subgroup.one_mem (Gamma0 11))
  rw [map_one, one_smul, hφ.map_one] at this
  exact this

/-- **Equivariance**: `Φ(δ α) = φ(δ) + Φ(α)` for `δ ∈ Γ₀(11)`. -/
theorem Φ_smul (hφ : IsParHom φ) {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 11) (α : OnePoint ℚ) :
    Φ φ (mapGL ℚ δ • α) = φ δ + Φ φ α := by
  have hm : δ * orb α ∈ Gamma0 11 := Subgroup.mul_mem _ hδ (orb_mem α)
  rcases orb_spec α with h | h
  · conv_lhs => rw [← h, ← mul_smul, ← map_mul]
    rw [Φ_smul_infty hφ hm, hφ.map_mul δ hδ _ (orb_mem α)]
    rfl
  · conv_lhs => rw [← h, ← mul_smul, ← map_mul]
    rw [Φ_smul_zero hφ hm, hφ.map_mul δ hδ _ (orb_mem α)]
    rfl

end Hom

/-! ## Manin symbols of a function on cusps -/

section Symbols

variable {φ : SL(2, ℤ) → ℂ}

/-- The Manin symbol `m(g) = Φ(g ∞) − Φ(g 0)`. -/
noncomputable def msym (φ : SL(2, ℤ) → ℂ) (g : SL(2, ℤ)) : ℂ :=
  Φ φ (mapGL ℚ g • ∞) - Φ φ (mapGL ℚ g • 𝟎)

/-- `y j = m(M j)`, `M j = (0 −1; 1 j)`. -/
noncomputable def y (φ : SL(2, ℤ) → ℂ) (j : ℤ) : ℂ := msym φ (M j)

theorem msym_mul_left (hφ : IsParHom φ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (g : SL(2, ℤ)) :
    msym φ (γ * g) = msym φ g := by
  rw [msym, msym, map_mul, mul_smul, mul_smul, Φ_smul hφ hγ, Φ_smul hφ hγ]
  ring

theorem msym_one (hφ : IsParHom φ) : msym φ 1 = 0 := by
  rw [msym, map_one, one_smul, one_smul, Φ_infty hφ, Φ_zero hφ, sub_zero]

theorem msym_of_mem (hφ : IsParHom φ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) : msym φ γ = 0 := by
  rw [← mul_one γ, msym_mul_left hφ hγ, msym_one hφ]

theorem msym_eq_of_dvd_sub (hφ : IsParHom φ) (g : SL(2, ℤ)) (j : ℤ)
    (h : (11 : ℤ) ∣ g 1 0 * j - g 1 1) : msym φ g = y φ j := by
  have hg : g = (g * Minv j) * M j := by rw [mul_assoc, Minv_mul_M, mul_one]
  rw [y, hg, msym_mul_left hφ (mul_Minv_mem g j h)]

theorem msym_eq_neg {g g' : SL(2, ℤ)} (h0 : mapGL ℚ g' • 𝟎 = mapGL ℚ g • ∞)
    (h1 : mapGL ℚ g' • ∞ = mapGL ℚ g • 𝟎) : msym φ g' = -msym φ g := by
  rw [msym, msym, h0, h1]
  ring

theorem msym_add_add {g₁ g₂ g₃ : SL(2, ℤ)} (h1 : mapGL ℚ g₃ • 𝟎 = mapGL ℚ g₁ • ∞)
    (h2 : mapGL ℚ g₂ • 𝟎 = mapGL ℚ g₃ • ∞) (h3 : mapGL ℚ g₁ • 𝟎 = mapGL ℚ g₂ • ∞) :
    msym φ g₁ + msym φ g₂ + msym φ g₃ = 0 := by
  rw [msym, msym, msym, h1, h2, h3]
  ring

theorem y_two_term (hφ : IsParHom φ) (j j' : ℤ) (h : (11 : ℤ) ∣ j * j' + 1) :
    y φ j' = -y φ j := by
  set g' : SL(2, ℤ) := mk2 (-1) 0 j (-1) (by ring)
  rw [← msym_eq_of_dvd_sub hφ g' j' (by simpa [g'] using h), y]
  refine msym_eq_neg ?_ ?_ <;> simp [mapGL_smul_infty', mapGL_smul_zero', g', M]

theorem msym_three_term (j : ℤ) :
    y φ j + msym φ (mk2 (-1) 1 j (-1 - j) (by ring)) + msym φ (mk2 1 0 (-1 - j) 1 (by ring)) =
      0 := by
  refine msym_add_add ?_ ?_ ?_ <;> simp [mapGL_smul_infty', mapGL_smul_zero', M]

theorem y_three_term (hφ : IsParHom φ) (j j₂ j₃ : ℤ) (h₂ : (11 : ℤ) ∣ j * j₂ + 1 + j)
    (h₃ : (11 : ℤ) ∣ (-1 - j) * j₃ - 1) : y φ j + y φ j₂ + y φ j₃ = 0 := by
  have h₂' : (11 : ℤ) ∣ (mk2 (-1) 1 j (-1 - j) (by ring)) 1 0 * j₂ -
      (mk2 (-1) 1 j (-1 - j) (by ring)) 1 1 := by
    rw [mk2_10, mk2_11]
    convert h₂ using 1
    ring
  rw [← msym_eq_of_dvd_sub hφ _ j₂ h₂', ← msym_eq_of_dvd_sub hφ (mk2 1 0 (-1 - j) 1 (by ring)) j₃
    (by simpa using h₃)]
  exact msym_three_term j

/-- **The symbols in terms of `y 3` and `y 6`** (the relations of `x_values` without Hecke). -/
theorem y_values (hφ : IsParHom φ) :
    y φ 0 = 0 ∧ y φ 1 = 0 ∧ y φ 10 = 0 ∧ y φ 9 = -y φ 6 ∧ y φ 5 = y φ 6 ∧
      y φ 2 = -y φ 6 ∧ y φ 7 = -y φ 3 ∧ y φ 4 = y φ 6 + y φ 3 ∧ y φ 8 = -y φ 6 - y φ 3 := by
  have e0 : y φ 0 = 0 := by
    have h := msym_eq_neg (φ := φ) (g := 1) (g' := M 0)
      (by simp [mapGL_smul_zero', M])
      (by simp [mapGL_smul_infty', M])
    rw [msym_one hφ, neg_zero] at h
    exact h
  have t0 := msym_three_term (φ := φ) 0
  rw [msym_of_mem hφ (by rw [Gamma0_mem]; simp),
    msym_eq_of_dvd_sub hφ _ 10 (by norm_num)] at t0
  have e10 : y φ 10 = 0 := by linear_combination t0 - e0
  have e1 : y φ 1 = 0 := by linear_combination y_two_term hφ 1 10 (by norm_num) - e10
  have e9 : y φ 9 = -y φ 6 := y_two_term hφ 6 9 (by norm_num)
  have e5 : y φ 5 = y φ 6 := by
    linear_combination y_three_term hφ 1 9 5 (by norm_num) (by norm_num) - e1 - e9
  have e2 : y φ 2 = -y φ 6 := by linear_combination y_two_term hφ 2 5 (by norm_num) - e5
  have e7 : y φ 7 = -y φ 3 := y_two_term hφ 3 7 (by norm_num)
  have e4 : y φ 4 = y φ 6 + y φ 3 := by
    linear_combination y_three_term hφ 2 4 7 (by norm_num) (by norm_num) - e2 - e7
  have e8 : y φ 8 = -y φ 6 - y φ 3 := by
    linear_combination y_two_term hφ 4 8 (by norm_num) - e4
  exact ⟨e0, e1, e10, e9, e5, e2, e7, e4, e8⟩

/-- If `y 3 = y 6 = 0`, every symbol vanishes. -/
theorem msym_eq_zero (hφ : IsParHom φ) (h3 : y φ 3 = 0) (h6 : y φ 6 = 0) (g : SL(2, ℤ)) :
    msym φ g = 0 := by
  by_cases hc : (11 : ℤ) ∣ g 1 0
  · exact msym_of_mem hφ (mem_Gamma0_of_dvd hc)
  obtain ⟨j, hj, hd⟩ := exists_dvd_sub g hc
  rw [msym_eq_of_dvd_sub hφ g j hd]
  obtain ⟨e0, e1, e10, e9, e5, e2, e7, e4, e8⟩ := y_values hφ
  interval_cases j <;> simp_all

/-- **Manin's trick** for a function on cusps: if every symbol lies in `H`, so does
`Φ(g ∞) − Φ(∞)`. -/
theorem Φ_sub_mem (H : AddSubgroup ℂ) (h : ∀ g, msym φ g ∈ H) (g : SL(2, ℤ)) :
    Φ φ (mapGL ℚ g • ∞) - Φ φ ∞ ∈ H := by
  suffices key : ∀ (n : ℕ) (g : SL(2, ℤ)), (g 1 0).natAbs = n →
      Φ φ (mapGL ℚ g • ∞) - Φ φ ∞ ∈ H from key _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn
  by_cases hc : g 1 0 = 0
  · rw [mapGL_smul_infty']
    simp only [hc, ite_true, sub_self]
    exact H.zero_mem
  have hT : ∀ k : ℤ, (g * mk2 1 k 0 1 (by ring)) 1 0 = g 1 0 ∧
      (g * mk2 1 k 0 1 (by ring)) 1 1 = g 1 0 * k + g 1 1 := fun k ↦ by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  set g' : SL(2, ℤ) := g * mk2 1 (-(g 1 1 / g 1 0)) 0 1 (by ring) with hg'
  have hg'11 : g' 1 1 = g 1 1 % g 1 0 := by
    rw [(hT _).2, Int.emod_def]
    ring
  set g'' : SL(2, ℤ) := g' * M 0 with hg''
  have hg''10 : g'' 1 0 = g' 1 1 := by
    simp [hg'', M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hg'inf : mapGL ℚ g' • (∞ : OnePoint ℚ) = mapGL ℚ g • ∞ := by
    rw [hg', map_mul, mul_smul, mapGL_smul_infty' (mk2 1 _ 0 1 _)]
    simp
  have hg''inf : mapGL ℚ g'' • (∞ : OnePoint ℚ) = mapGL ℚ g' • 𝟎 := by
    rw [hg'', map_mul, mul_smul, mapGL_smul_infty' (M 0)]
    simp [M]
  have hlt : (g 1 1 % g 1 0).natAbs < n := by
    have h1 := Int.emod_nonneg (g 1 1) hc
    have h2 := Int.emod_lt (g 1 1) hc
    rw [← hn]
    omega
  have ih' := ih _ hlt g'' (by rw [hg''10, hg'11])
  rw [hg''inf] at ih'
  have := add_mem ih' (h g')
  rw [msym, hg'inf] at this
  convert this using 1
  ring

/-- **A parabolic homomorphism with `y 3 = y 6 = 0` vanishes on `Γ₀(11)`.** -/
theorem eq_zero_of_y (hφ : IsParHom φ) (h3 : y φ 3 = 0) (h6 : y φ 6 = 0) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 11) : φ γ = 0 := by
  have h := Φ_sub_mem (φ := φ) ⊥ (fun g ↦ by rw [msym_eq_zero hφ h3 h6 g]; exact zero_mem _) γ
  rw [AddSubgroup.mem_bot, Φ_smul_infty hφ hγ, Φ_infty hφ, sub_zero] at h
  exact h

end Symbols

/-! ## The periods of `f` and their conjugates -/

section Periods

theorem isParHom_add {φ ψ : SL(2, ℤ) → ℂ} (hφ : IsParHom φ) (hψ : IsParHom ψ) (a b : ℂ) :
    IsParHom fun g ↦ a * φ g + b * ψ g where
  map_mul γ hγ δ hδ := by
    rw [hφ.map_mul γ hγ δ hδ, hψ.map_mul γ hγ δ hδ]
    ring
  map_infty γ hγ h := by rw [hφ.map_infty γ hγ h, hψ.map_infty γ hγ h]; ring
  map_zero γ hγ h := by rw [hφ.map_zero γ hγ h, hψ.map_zero γ hγ h]; ring

theorem y_add (φ ψ : SL(2, ℤ) → ℂ) (a b : ℂ) (j : ℤ) :
    y (fun g ↦ a * φ g + b * ψ g) j = a * y φ j + b * y ψ j := by
  simp only [y, msym, Φ]
  ring

theorem y_conj (φ : SL(2, ℤ) → ℂ) (j : ℤ) : y (fun g ↦ conj (φ g)) j = conj (y φ j) := by
  simp only [y, msym, Φ, map_sub]

/-- The period homomorphism `π`. -/
theorem isParHom_period : IsParHom period11 where
  map_mul γ hγ δ _ := period11_mul hγ
  map_infty γ _ h := by rw [period11, h, cuspIntegral_same]
  map_zero γ hγ h := by
    rw [← cuspIntegral_smul_self hγ 𝟎, h, cuspIntegral_same]

theorem isParHom_conj_period : IsParHom fun g ↦ conj (period11 g) where
  map_mul γ hγ δ hδ := by rw [isParHom_period.map_mul γ hγ δ hδ, map_add]
  map_infty γ hγ h := by rw [isParHom_period.map_infty γ hγ h, map_zero]
  map_zero γ hγ h := by rw [isParHom_period.map_zero γ hγ h, map_zero]

/-- `y_π j = x j` when `M j 0 = γ 0` for some `γ ∈ Γ₀(11)`. -/
theorem y_period (j : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11)
    (h0 : mapGL ℚ γ • 𝟎 = mapGL ℚ (M j) • 𝟎) : y period11 j = x j := by
  have hinf : mapGL ℚ (M j) • (∞ : OnePoint ℚ) = 𝟎 := by simp [mapGL_smul_infty', M]
  have hz : Φ period11 𝟎 = 0 := Φ_zero isParHom_period
  rw [y, msym, hinf, hz, zero_sub, ← h0, Φ_smul_zero isParHom_period hγ,
    ← cuspIntegral_smul_self hγ 𝟎, h0, x, sym, hinf, cuspIntegral_symm, neg_neg]

theorem y_period_three : y period11 3 = x 3 :=
  y_period 3 (γ := mk2 4 (-1) (-11) 3 (by norm_num)) (mem_Gamma0_of_dvd (by simp))
    (by simp [mapGL_smul_zero', M])

theorem y_period_six : y period11 6 = 5 * cuspIntegral eta11Form 𝟎 ∞ := by
  rw [y_period 6 (γ := mk2 2 (-1) (-11) 6 (by norm_num)) (mem_Gamma0_of_dvd (by simp))
    (by simp [mapGL_smul_zero', M]), x_six]

theorem period_gamma0Eleven : period11 gamma0Eleven = 5 * cuspIntegral eta11Form 𝟎 ∞ :=
  five_mul_cuspIntegral.symm

theorem period_three : period11 (mk2 4 (-1) (-11) 3 (by norm_num)) = -x 3 := by
  have hγ : mk2 4 (-1) (-11) 3 (by norm_num) ∈ Gamma0 11 := mem_Gamma0_of_dvd (by simp)
  have h := cuspIntegral_smul_self hγ 𝟎
  have h0 : mapGL ℚ (mk2 4 (-1) (-11) 3 (by norm_num)) • 𝟎 = mapGL ℚ (M 3) • 𝟎 := by
    simp [mapGL_smul_zero', M]
  have hinf : mapGL ℚ (M 3) • ∞ = 𝟎 := by simp [mapGL_smul_infty', M]
  rw [← h, h0, x, sym, hinf, cuspIntegral_symm]

end Periods

/-! ## Eichler–Shimura -/

section Main

theorem conj_five_I₀ : conj (5 * cuspIntegral eta11Form 𝟎 ∞) = -(5 * cuspIntegral eta11Form 𝟎 ∞) := by
  rw [cuspIntegral_zero_infty_eq]
  apply Complex.ext <;> simp

theorem five_I₀_ne_zero : (5 * cuspIntegral eta11Form 𝟎 ∞ : ℂ) ≠ 0 := by
  rw [cuspIntegral_zero_infty_eq]
  exact mul_ne_zero (by norm_num : (5 : ℂ) ≠ 0)
    (mul_ne_zero (ofReal_ne_zero.mpr κ_pos.ne') I_ne_zero)

theorem x_three_add_conj_ne_zero : x 3 + conj (x 3) ≠ 0 := by
  rw [Complex.add_conj, Ne, ofReal_eq_zero]
  exact mul_ne_zero two_ne_zero re_x_three_ne_zero

/-- **Eichler–Shimura at level 11, weight 2.** Every parabolic homomorphism `φ : Γ₀(11) → ℂ` is
`α π + β π̄` for exactly one `(α, β)`, with `π = period11` the periods of `f = η(z)² η(11z)²`:
`H¹_par(Γ₀(11), ℂ) = ℂ π ⊕ ℂ π̄`. -/
theorem eichlerShimura {φ : SL(2, ℤ) → ℂ} (hφ : IsParHom φ) :
    ∃! p : ℂ × ℂ, ∀ γ ∈ Gamma0 11, φ γ = p.1 * period11 γ + p.2 * conj (period11 γ) := by
  have hv := five_I₀_ne_zero
  have hD := x_three_add_conj_ne_zero
  have hcv := conj_five_I₀
  set t := y φ 6 / (5 * cuspIntegral eta11Form 𝟎 ∞)
  set a := (y φ 3 + t * conj (x 3)) / (x 3 + conj (x 3))
  set b := a - t
  have hγ3 : mk2 4 (-1) (-11) 3 (by norm_num) ∈ Gamma0 11 := mem_Gamma0_of_dvd (by simp)
  -- existence: `ψ = φ − (a π + b π̄)` has `y 3 = y 6 = 0`
  have hex : ∀ γ ∈ Gamma0 11, φ γ = a * period11 γ + b * conj (period11 γ) := by
    intro γ hγ
    have hψ := isParHom_add hφ (isParHom_add isParHom_period isParHom_conj_period a b) 1 (-1)
    have hy (j : ℤ) : y (fun g ↦ 1 * φ g + -1 * (a * period11 g + b * conj (period11 g))) j =
        y φ j - (a * y period11 j + b * conj (y period11 j)) := by
      rw [y_add, y_add, y_conj]
      ring
    have h3 : y (fun g ↦ 1 * φ g + -1 * (a * period11 g + b * conj (period11 g))) 3 = 0 := by
      rw [hy, y_period_three]
      simp only [b, a]
      field_simp
      ring
    have h6 : y (fun g ↦ 1 * φ g + -1 * (a * period11 g + b * conj (period11 g))) 6 = 0 := by
      rw [hy, y_period_six, hcv]
      have hI : cuspIntegral eta11Form 𝟎 ∞ ≠ 0 := right_ne_zero_of_mul hv
      simp only [b, t]
      field_simp
      ring
    have := eq_zero_of_y hψ h3 h6 hγ
    linear_combination this
  refine ⟨(a, b), hex, ?_⟩
  -- uniqueness: compare at `(6 1; 11 2)` (period `5I₀`) and `(4 −1; −11 3)` (period `−w`)
  rintro ⟨a', b'⟩ h
  have e1 := (h _ gamma0Eleven_mem).symm.trans (hex _ gamma0Eleven_mem)
  have e2 := (h _ hγ3).symm.trans (hex _ hγ3)
  simp only at e1 e2
  rw [period_gamma0Eleven, hcv] at e1
  rw [period_three, map_neg] at e2
  have d1 : a' - b' = a - b := by
    have hm : (a' - b' - (a - b)) * (5 * cuspIntegral eta11Form 𝟎 ∞) = 0 := by
      linear_combination e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hv)
  have d2 : a' = a := by
    have hm : (a' - a) * (x 3 + conj (x 3)) = 0 := by
      linear_combination -e2 + conj (x 3) * d1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hD)
  have d3 : b' = b := by linear_combination d2 - d1
  rw [d2, d3]

end Main

end TauTrack.Manin.EichlerShimura
