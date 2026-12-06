module

public import TauTrack.Manin.PeterssonSymbols
import Mathlib.Tactic

/-!
# The Riemann bilinear relation at level 11

For `f = η(z)² η(11z)²` the Petersson norm over `Γ₀(11)` is the area of the period torus:

  `⟨f, f⟩ = 5κ Re w = Im(conj(w) · 5I₀)`   (`peterssonInnerCosets_eta11Form`),

with `I₀ = ∫₀^{i∞} f = iκ`, `w = ∫_{−1/3}^0 f` and `Λ_f = ℤ·5I₀ + ℤ·w` (`Level11Order.lean`). The
right side is the area of a fundamental parallelogram of `Λ_f`. So `Re w > 0` (`re_x_three_pos`):
a second proof that `Λ_f` is a lattice (after `Level11Lattice.lean`), now with the orientation,
`(w, 5I₀)` positively oriented.

## The computation

`PeterssonSymbols.peterssonInnerCosets_eq` gives `⟨f, f⟩ = (1/6) Im ∑_q m(q) conj m(q ⋅ ST)` over the
12 cosets of `Γ₀(11)`. They are indexed by `ℙ¹(𝔽₁₁)` through the representatives `1` (row `(0 : 1)`)
and `M j = (0 −1; 1 j)` (row `(1 : j)`) (`e_bijective`). Right multiplication by `ST = (0 −1; 1 1)`
sends the row `(1 : j)` to `(j : j − 1)`, so `x j` is paired with `x j'`, `j' ≡ (j − 1)/j`; with the
values of `x_values` the sum has imaginary part `30κ Re w`.

Numerically `0.0469001478734952…` (`scripts/numerics/level11_bilinear.py`), equal to the
Petersson norm computed by Rankin–Selberg (`level11_petersson.py`).

Part of S36(c) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate

namespace TauTrack.Manin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## The cosets of `Γ₀(11)` -/

section Cosets

/-- `(M j)⁻¹ = (j 1; −1 0)`. -/
def Minv (j : ℤ) : SL(2, ℤ) := mk2 j 1 (-1) 0 (by ring)

theorem Minv_mul_M (j : ℤ) : Minv j * M j = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Minv, M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem M_inv (j : ℤ) : (M j)⁻¹ = Minv j := inv_eq_of_mul_eq_one_left (Minv_mul_M j)

theorem mul_Minv_mem (g : SL(2, ℤ)) (j : ℤ) (h : (11 : ℤ) ∣ g 1 0 * j - g 1 1) :
    g * Minv j ∈ Gamma0 11 := by
  rw [Gamma0_mem]
  have e : ((g * Minv j) 1 0 : ℤ) = g 1 0 * j - g 1 1 := by
    simp [Minv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [e]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by exact_mod_cast h)

theorem mem_Gamma0_of_mem_withCenter {γ : SL(2, ℤ)} (hγ : γ ∈ (Gamma0 11).withCenter) :
    γ ∈ Gamma0 11 := by
  obtain ⟨γ', hγ', h⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
  rcases h with rfl | rfl
  · exact hγ'
  · rw [Gamma0_mem] at hγ' ⊢
    simp [Matrix.SpecialLinearGroup.coe_neg, hγ']

/-- The coset space `SL(2, ℤ)/Γ₀(11)·{±1}`. -/
abbrev Q11 := SL(2, ℤ) ⧸ (Gamma0 11).withCenter

theorem mk_inv_eq {g g' : SL(2, ℤ)} (h : g * g'⁻¹ ∈ Gamma0 11) :
    (QuotientGroup.mk g⁻¹ : Q11) = QuotientGroup.mk g'⁻¹ := by
  rw [QuotientGroup.eq, inv_inv, Subgroup.withCenter_def]
  exact Subgroup.mem_sup_left h

/-- **The symbol of a coset**: `m(Γ g) = sym g`. -/
theorem m_mk_inv (g : SL(2, ℤ)) :
    PeterssonSymbols.m eta11Form (QuotientGroup.mk g⁻¹ : Q11) = sym g := by
  rw [PeterssonSymbols.m_eq]
  obtain ⟨hh, hout⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 11).withCenter g⁻¹
  have hrep : PeterssonSymbols.rep (QuotientGroup.mk g⁻¹ : Q11) = (hh : SL(2, ℤ))⁻¹ * g := by
    rw [PeterssonSymbols.rep, hout, mul_inv_rev, inv_inv]
  rw [hrep]
  exact sym_mul_left (mem_Gamma0_of_mem_withCenter (Subgroup.inv_mem _ hh.2)) g

/-- The representatives: `1` for the row `(0 : 1)`, `M j` for the row `(1 : j)`. -/
def r : Option (Fin 11) → SL(2, ℤ)
  | Option.none => 1
  | Option.some j => M j

/-- The cosets, indexed by `ℙ¹(𝔽₁₁)`. -/
noncomputable def e (o : Option (Fin 11)) : Q11 := QuotientGroup.mk (r o)⁻¹

theorem e_injective : Function.Injective e := by
  intro o₁ o₂ h
  rw [e, e, QuotientGroup.eq, inv_inv] at h
  have h' := mem_Gamma0_of_mem_withCenter h
  rw [Gamma0_mem] at h'
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some k =>
      exfalso
      simp only [r, one_mul, M_inv, Minv, mk2_10] at h'
      revert h'
      decide
  | some j =>
    cases o₂ with
    | none =>
      exfalso
      simp only [r, inv_one, mul_one, M, mk2_10] at h'
      revert h'
      decide
    | some k =>
      simp only [r, M_inv] at h'
      have e10 : ((M (j : ℤ) * Minv (k : ℤ)) 1 0 : ℤ) = (k : ℤ) - j := by
        simp [M, Minv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [e10] at h'
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp h'
      have hj := j.isLt
      have hk := k.isLt
      have : (j : ℕ) = k := by omega
      rw [Fin.ext this]

theorem e_surjective : Function.Surjective e := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H y =>
  set g := y⁻¹ with hg
  have hy : y = g⁻¹ := by rw [hg, inv_inv]
  rw [hy]
  by_cases hc : (11 : ℤ) ∣ g 1 0
  · refine ⟨Option.none, ?_⟩
    rw [e, r]
    refine mk_inv_eq ?_
    rw [one_mul]
    exact Subgroup.inv_mem _ (mem_Gamma0_of_dvd hc)
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have hcz : ((g 1 0 : ℤ) : ZMod 11) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hc
    set j : ℕ := (((g 1 1 : ℤ) : ZMod 11) * ((g 1 0 : ℤ) : ZMod 11)⁻¹).val with hj
    have hjz : ((j : ℤ) : ZMod 11) = ((g 1 1 : ℤ) : ZMod 11) * ((g 1 0 : ℤ) : ZMod 11)⁻¹ := by
      rw [Int.cast_natCast, hj, ZMod.natCast_zmod_val]
    have hdvd : (11 : ℤ) ∣ g 1 0 * j - g 1 1 := by
      have h0 : (((g 1 0 * j - g 1 1 : ℤ)) : ZMod 11) = 0 := by
        rw [Int.cast_sub, Int.cast_mul, hjz, mul_comm ((g 1 1 : ℤ) : ZMod 11), ← mul_assoc,
          mul_inv_cancel₀ hcz, one_mul, sub_self]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp h0
    refine ⟨Option.some ⟨j, ZMod.val_lt _⟩, ?_⟩
    rw [e, r]
    refine mk_inv_eq ?_
    have hm := mul_Minv_mem g j hdvd
    rw [← M_inv] at hm
    have := Subgroup.inv_mem _ hm
    rwa [mul_inv_rev, inv_inv] at this

theorem e_bijective : Function.Bijective e := ⟨e_injective, e_surjective⟩

end Cosets

/-! ## The pairing `x j ↦ x j'` and the sum -/

section Sum

theorem M_mul_ST_10 (j : ℤ) : (M j * (S * T)) 1 0 = j := by
  simp [M, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem M_mul_ST_11 (j : ℤ) : (M j * (S * T)) 1 1 = j - 1 := by
  simp [M, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem sym_M_mul_ST (j j' : ℤ) (h : (11 : ℤ) ∣ j * j' - (j - 1)) :
    sym (M j * (S * T)) = x j' :=
  sym_eq_of_dvd_sub _ j' (by rw [M_mul_ST_10, M_mul_ST_11]; exact h)

theorem sym_M_zero_mul_ST : sym (M 0 * (S * T)) = cuspIntegral eta11Form 𝟎 ∞ :=
  sym_of_mem (mem_Gamma0_of_dvd (by rw [M_mul_ST_10]; simp))

theorem sym_ST : sym (S * T) = 0 := by
  rw [sym_eq_of_dvd_sub _ 1 (by
    simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]), x_values.2.1]

/-- **The Haberland sum at level 11**, written out over `ℙ¹(𝔽₁₁)`. -/
theorem sum_m_mul_conj :
    ∑ q : Q11, PeterssonSymbols.m eta11Form q * conj (PeterssonSymbols.m eta11Form ((S * T)⁻¹ • q)) =
      cuspIntegral eta11Form 𝟎 ∞ * conj (sym (S * T)) +
        ∑ j ∈ Finset.range 11, x j * conj (sym (M j * (S * T))) := by
  rw [← Fintype.sum_bijective e e_bijective
    (fun o ↦ PeterssonSymbols.m eta11Form (e o) * conj (PeterssonSymbols.m eta11Form ((S * T)⁻¹ • e o))) _
    fun o ↦ rfl]
  rw [Fintype.sum_option, ← Fin.sum_univ_eq_sum_range (fun j ↦ x j * conj (sym (M j * (S * T))))]
  have hst (o : Option (Fin 11)) :
      (S * T)⁻¹ • e o = (QuotientGroup.mk (r o * (S * T))⁻¹ : Q11) := by
    rw [e, mul_inv_rev (r o) (S * T)]
    rfl
  simp only [hst]
  simp only [e, m_mk_inv, r, one_mul, sym_one]
  rfl

/-- `Im ∑ = 30 κ Re w`. -/
theorem im_sum_m_mul_conj :
    (∑ q : Q11, PeterssonSymbols.m eta11Form q * conj (PeterssonSymbols.m eta11Form ((S * T)⁻¹ • q))).im =
      30 * κ * (x 3).re := by
  obtain ⟨e0, e1, e10, e5, e6, e2, e9, e7, e4, e8, -⟩ := x_values
  rw [sum_m_mul_conj, sym_ST]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast
  rw [sym_M_zero_mul_ST, sym_M_mul_ST 1 0 (by norm_num), sym_M_mul_ST 2 6 (by norm_num),
    sym_M_mul_ST 3 8 (by norm_num), sym_M_mul_ST 4 9 (by norm_num),
    sym_M_mul_ST 5 3 (by norm_num), sym_M_mul_ST 6 10 (by norm_num),
    sym_M_mul_ST 7 4 (by norm_num), sym_M_mul_ST 8 5 (by norm_num),
    sym_M_mul_ST 9 7 (by norm_num), sym_M_mul_ST 10 2 (by norm_num)]
  rw [e0, e1, e10, e5, e6, e2, e9, e7, e4, e8, cuspIntegral_zero_infty_eq]
  have hw : x 3 = ((x 3).re : ℂ) + ((-(5 * κ / 2) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [im_x_three]
  rw [hw]
  simp only [map_add, map_sub, map_mul, map_neg, map_zero, conj_ofReal, conj_I, map_ofNat,
    mul_zero, add_zero, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    Complex.neg_im, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, Complex.zero_im]
  ring

end Sum

/-! ## The Riemann bilinear relation -/

section Bilinear

/-- **The Riemann bilinear relation at level 11**: `⟨f, f⟩ = 5κ Re w`, the area of `ℂ/Λ_f`. -/
theorem peterssonInnerCosets_eta11Form :
    CuspForm.peterssonInnerCosets eta11Form eta11Form = ((5 * κ * (x 3).re : ℝ) : ℂ) := by
  rw [PeterssonSymbols.peterssonInnerCosets_eq, im_sum_m_mul_conj]
  congr 1
  ring

/-- The same, as the imaginary part `Im(conj(w) · 5I₀)` of the period pair. -/
theorem peterssonInnerCosets_eta11Form_eq_im :
    CuspForm.peterssonInnerCosets eta11Form eta11Form =
      ((conj (x 3) * (5 * cuspIntegral eta11Form 𝟎 ∞)).im : ℂ) := by
  rw [peterssonInnerCosets_eta11Form, cuspIntegral_zero_infty_eq]
  congr 1
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **`Re w > 0`**: the Petersson norm is positive. -/
theorem re_x_three_pos : 0 < (x 3).re := by
  have hne : CuspForm.peterssonInnerCosets eta11Form eta11Form ≠ 0 := fun h ↦
    eta11Form_ne_zero ((CuspForm.peterssonInnerCosets_self_eq_zero eta11Form).mp h)
  have hnn := CuspForm.peterssonInnerCosets_self_re_nonneg eta11Form
  rw [peterssonInnerCosets_eta11Form, Complex.ofReal_re] at hnn
  rw [peterssonInnerCosets_eta11Form, Ne, Complex.ofReal_eq_zero] at hne
  have hpos : 0 < 5 * κ * (x 3).re := lt_of_le_of_ne hnn (Ne.symm hne)
  have hκ := κ_pos
  nlinarith

end Bilinear

end TauTrack.Manin
