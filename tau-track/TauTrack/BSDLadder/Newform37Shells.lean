module

public import TauTrack.LevelThirtySeven.HeckeTwo
public import Mathlib.Tactic

/-!
# The coefficients of `cusp37a` up to `q⁴⁰`, and a bound for all of them

S52 counted the shells `Q = 2m`, `m ≤ 12`, of the lattices `C` and `D` of level 37
(`LevelThirtySeven/Shells.lean`). The same box count, in larger boxes, reaches `m ≤ 40`: the Hecke
eigen-equations at 3 and 5 need `a_{15}`, `a_{25}`, `a_{30}`, the Fricke sign needs `a_{37}`, and
the series for `L′(f, 1)` uses the first forty coefficients exactly.

* `shells_gramC_40`, `shells_gramD_40`: `r_C(2m)` and `r_D(2m)` for `m ≤ 40`, counted by the kernel
  in boxes `|xᵢ| ≤ (6, 3, 2, 2)` and `(4, 5, 4, 2)`, large enough by `Gram37.coord_sq_le`.
* `qExpansion_cusp37a_coeff_eq40`: **the coefficients `a₀, …, a₄₀` of `cusp37a = (θ_C − θ_D)/2`**
  are `coeffs37 = 0, 1, −2, −3, 2, −2, 6, −1, 0, 6, 4, −5, −6, −2, 2, 6, −4, 0, −12, 0, −4, 3, 10,
  2, 0, −1, 4, −9, −2, 6, −12, −4, 8, 15, 0, 2, 12, −1, 0, 6, 0`. They agree with the point counts
  of 37a1 (`scripts/numerics/l37_calibrate.py`), as modularity predicts; in particular
  `a₃₇ = −1`.
* `representationNumber_le`: **the box bound** `r_L(2n) ≤ (2n + 1)⁴` for every lattice of the
  genus, from the box `|xᵢ| ≤ n`.
* `norm_qExpansion_cusp37a_coeff_le`: hence `|aₙ| ≤ (2n + 1)⁴` for every `n`. This crude bound is
  what the tail of the series for `L′(f, 1)` needs.

Lane D of the 8 Dec 2026 push (`docs/S52-PROGRESS.md`, sheet CS-L37, item (B)).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.BSDLadder.Newform37

open TauTrack.LevelThirtySeven TauTrack.ManinSymbols TauCeti.IntegralLattice

/-- The shells `Q = 2m`, `m = 0, …, 40`, of the lattice `C`. -/
def shellsC40 : List ℕ := [1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12, 6, 18, 22, 18, 14, 14, 14,
  24, 24, 34, 20, 40, 18, 32, 16, 36, 24, 36, 16, 50, 48, 36, 34, 74, 0, 40, 42, 60]

/-- The shells `Q = 2m`, `m = 0, …, 40`, of the lattice `D`. -/
def shellsD40 : List ℕ := [1, 0, 4, 6, 2, 6, 2, 6, 10, 2, 8, 14, 24, 10, 14, 10, 26, 14, 38, 14,
  32, 18, 14, 16, 40, 20, 24, 34, 40, 12, 60, 24, 34, 18, 36, 30, 50, 2, 40, 30, 60]

theorem shellCount_gramC_40a : ∀ m : ℕ, m < 14 →
    shellCount gramC.G 6 3 2 2 (2 * (m : ℤ)) = shellsC40.getD m 0 := by decide +kernel

theorem shellCount_gramC_40b : ∀ m : ℕ, 14 ≤ m → m < 28 →
    shellCount gramC.G 6 3 2 2 (2 * (m : ℤ)) = shellsC40.getD m 0 := by decide +kernel

theorem shellCount_gramC_40c : ∀ m : ℕ, 28 ≤ m → m < 41 →
    shellCount gramC.G 6 3 2 2 (2 * (m : ℤ)) = shellsC40.getD m 0 := by decide +kernel

theorem shellCount_gramD_40a : ∀ m : ℕ, m < 14 →
    shellCount gramD.G 4 5 4 2 (2 * (m : ℤ)) = shellsD40.getD m 0 := by decide +kernel

theorem shellCount_gramD_40b : ∀ m : ℕ, 14 ≤ m → m < 28 →
    shellCount gramD.G 4 5 4 2 (2 * (m : ℤ)) = shellsD40.getD m 0 := by decide +kernel

theorem shellCount_gramD_40c : ∀ m : ℕ, 28 ≤ m → m < 41 →
    shellCount gramD.G 4 5 4 2 (2 * (m : ℤ)) = shellsD40.getD m 0 := by decide +kernel

/-- **The shells of `C`**: `r_C(2m)` for `m ≤ 40`. -/
theorem shells_gramC_40 (m : ℕ) (hm : m < 41) :
    gramC.lattice.representationNumber (2 * m) = shellsC40.getD m 0 := by
  have h := gramC.representationNumber_eq_shellCount (2 * m) 6 3 2 2
    (by simp [gramC]; omega) (by simp [gramC]; omega) (by simp [gramC]; omega)
    (by simp [gramC]; omega)
  push_cast at h
  rw [h]
  rcases lt_or_ge m 14 with h1 | h1
  · exact shellCount_gramC_40a m h1
  rcases lt_or_ge m 28 with h2 | h2
  · exact shellCount_gramC_40b m h1 h2
  · exact shellCount_gramC_40c m h2 hm

/-- **The shells of `D`**: `r_D(2m)` for `m ≤ 40`. -/
theorem shells_gramD_40 (m : ℕ) (hm : m < 41) :
    gramD.lattice.representationNumber (2 * m) = shellsD40.getD m 0 := by
  have h := gramD.representationNumber_eq_shellCount (2 * m) 4 5 4 2
    (by simp [gramD]; omega) (by simp [gramD]; omega) (by simp [gramD]; omega)
    (by simp [gramD]; omega)
  push_cast at h
  rw [h]
  rcases lt_or_ge m 14 with h1 | h1
  · exact shellCount_gramD_40a m h1
  rcases lt_or_ge m 28 with h2 | h2
  · exact shellCount_gramD_40b m h1 h2
  · exact shellCount_gramD_40c m h2 hm

/-- The coefficients `a₀, …, a₄₀` of the form of 37a1. -/
def coeffs37 : List ℤ := [0, 1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6, -2, 2, 6, -4, 0, -12, 0,
  -4, 3, 10, 2, 0, -1, 4, -9, -2, 6, -12, -4, 8, 15, 0, 2, 12, -1, 0, 6, 0]

theorem coeffs37_eq : ∀ m : ℕ, m < 41 →
    2 * coeffs37.getD m 0 = (shellsC40.getD m 0 : ℤ) - shellsD40.getD m 0 := by decide

/-- **The `q`-expansion of `cusp37a` up to `q⁴⁰`.** -/
theorem qExpansion_cusp37a_coeff_eq40 (m : ℕ) (hm : m < 41) :
    (qExpansion 1 cusp37a).coeff m = (coeffs37.getD m 0 : ℤ) := by
  rw [coe_cusp37a, qExpansion_form37a_coeff, shells_gramC_40 m hm, shells_gramD_40 m hm]
  have h := coeffs37_eq m hm
  have h' : ((2 * coeffs37.getD m 0 : ℤ) : ℂ) =
      (((shellsC40.getD m 0 : ℤ) - shellsD40.getD m 0 : ℤ) : ℂ) := by rw [h]
  push_cast at h'
  rw [← h']
  ring

theorem coeffs37_thirty_seven : coeffs37.getD 37 0 = -1 := rfl

/-! ### The box bound -/

theorem sumZ_le (b : ℕ) (p : ℤ → ℕ) (B : ℕ) (h : ∀ a, p a ≤ B) : sumZ b p ≤ (2 * b + 1) * B := by
  rw [sumZ]
  calc ∑ k ∈ Finset.range (2 * b + 1), p ((k : ℤ) - b)
      ≤ ∑ _k ∈ Finset.range (2 * b + 1), B := Finset.sum_le_sum fun k _ ↦ h _
    _ = (2 * b + 1) * B := by simp

theorem shellCount_le (G : Matrix (Fin 4) (Fin 4) ℤ) (b : ℕ) (n : ℤ) :
    shellCount G b b b b n ≤ (2 * b + 1) ^ 4 := by
  rw [shellCount]
  have h4 : ∀ a b' c, sumZ b (fun d ↦ if qf G a b' c d = n then 1 else 0) ≤ (2 * b + 1) * 1 :=
    fun a b' c ↦ sumZ_le b _ 1 fun d ↦ by split_ifs <;> simp
  have h3 : ∀ a b', sumZ b (fun c ↦ sumZ b fun d ↦ if qf G a b' c d = n then 1 else 0) ≤
      (2 * b + 1) * ((2 * b + 1) * 1) := fun a b' ↦ sumZ_le b _ _ fun c ↦ h4 a b' c
  have h2 : ∀ a, sumZ b (fun b' ↦ sumZ b fun c ↦ sumZ b fun d ↦
      if qf G a b' c d = n then 1 else 0) ≤ (2 * b + 1) * ((2 * b + 1) * ((2 * b + 1) * 1)) :=
    fun a ↦ sumZ_le b _ _ fun b' ↦ h3 a b'
  calc _ ≤ (2 * b + 1) * ((2 * b + 1) * ((2 * b + 1) * ((2 * b + 1) * 1))) :=
        sumZ_le b _ _ fun a ↦ h2 a
    _ = (2 * b + 1) ^ 4 := by ring

/-- **The box bound**: `r_L(2n) ≤ (2n + 1)⁴` for a lattice of the genus whose `A = 37·G⁻¹` has
diagonal entries at most 20. -/
theorem representationNumber_le (c : Gram37) (hA : ∀ i, c.A i i ≤ 20) (n : ℕ) :
    c.lattice.representationNumber (2 * n) ≤ (2 * n + 1) ^ 4 := by
  have hb : ∀ i, ((2 * n : ℕ) : ℤ) * c.A i i < 37 * ((n : ℤ) + 1) ^ 2 := fun i ↦ by
    have := hA i
    push_cast
    nlinarith
  have h := c.representationNumber_eq_shellCount (2 * n) n n n n (hb 0) (hb 1) (hb 2) (hb 3)
  push_cast at h
  rw [h]
  exact_mod_cast shellCount_le c.G n _

theorem representationNumber_gramC_le (n : ℕ) :
    gramC.lattice.representationNumber (2 * n) ≤ (2 * n + 1) ^ 4 :=
  representationNumber_le gramC (fun i ↦ by fin_cases i <;> decide) n

theorem representationNumber_gramD_le (n : ℕ) :
    gramD.lattice.representationNumber (2 * n) ≤ (2 * n + 1) ^ 4 :=
  representationNumber_le gramD (fun i ↦ by fin_cases i <;> decide) n

/-- **Every coefficient is real and at most `(2n + 1)⁴` in size.** -/
theorem qExpansion_cusp37a_coeff_eq_real (n : ℕ) :
    ∃ r : ℝ, (qExpansion 1 cusp37a).coeff n = r ∧ |r| ≤ (2 * n + 1) ^ 4 := by
  refine ⟨((gramC.lattice.representationNumber (2 * n) : ℝ) -
    gramD.lattice.representationNumber (2 * n)) / 2, ?_, ?_⟩
  · rw [coe_cusp37a, qExpansion_form37a_coeff]
    push_cast
    rfl
  · have hC : (gramC.lattice.representationNumber (2 * n) : ℝ) ≤ (2 * n + 1) ^ 4 := by
      exact_mod_cast representationNumber_gramC_le n
    have hD : (gramD.lattice.representationNumber (2 * n) : ℝ) ≤ (2 * n + 1) ^ 4 := by
      exact_mod_cast representationNumber_gramD_le n
    have hC0 : (0 : ℝ) ≤ gramC.lattice.representationNumber (2 * n) := by positivity
    have hD0 : (0 : ℝ) ≤ gramD.lattice.representationNumber (2 * n) := by positivity
    rw [abs_le]
    constructor <;> nlinarith

theorem norm_qExpansion_cusp37a_coeff_le (n : ℕ) :
    ‖(qExpansion 1 cusp37a).coeff n‖ ≤ (2 * n + 1) ^ 4 := by
  obtain ⟨r, hr, hb⟩ := qExpansion_cusp37a_coeff_eq_real n
  rw [hr, Complex.norm_real, Real.norm_eq_abs]
  exact hb

end TauTrack.BSDLadder.Newform37
