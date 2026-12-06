module

public import TauTrack.RankinSelberg.Trace
public import TauTrack.RankinSelberg.Residue
public import TauTrack.LevelEleven.Basic
public import TauTrack.ElevenFunctionalEquation.Fricke
import Mathlib.Tactic

/-!
# Rankin–Selberg at level 11

For `f = η(z)²η(11z)² = ∑ aₙqⁿ` (the newform of `Γ₀(11)`, curve 11a), the trace weight of
`Trace.lean` is

`G(z) = y² (|f(z)|² + (1/121) ∑_{j < 11} |f((z + j)/11)|²)`   (`traceWeight_eta11Form`),

from the coset representatives `1`, `T^{−j}S` of `Γ₀(11)` (`bijective_rep11`) and the Fricke
relation `f(−1/z) = −(z²/11) f(z/11)` (`eta11_S_smul`). The eleven maps `z ↦ (z + j)/11` tile the
strip, so the second part contributes `11^σ` times the first (`lintegral_strip_traceWeight`), and

`∫_𝒟 G E(z, σ) dμ = 2(1 + 11^σ) ∑ aₙ² (4πn)^{−(σ+1)} Γ(σ + 1)`   (`rankinSelberg_eleven`).

`G` is a kernel (`isKernel_eta11`; moments from Hecke's bound), so `Kernel.lean` gives the
completed function `Λ₁₁` (`rsΛ11`): meromorphic, `Λ₁₁(1 − s) = Λ₁₁(s)`, residue `⟨f, f⟩_{Γ₀(11)}`
at `s = 1` (TauCeti's `peterssonInnerCosets`), and for `σ > 1`

`Λ₁₁(σ) = π^{−σ}Γ(σ)ζ(2σ) · 2(1 + 11^σ) Γ(σ + 1)(4π)^{−(σ+1)} ∑ aₙ² n^{−(σ+1)}`   (`rsΛ11_ofReal`).

Hence `∑ aₙ² n^{−s}` converges for `s > 2` and

`(s − 2) ∑ aₙ² n^{−s} → 4π ⟨f, f⟩_{Γ₀(11)}`  as `s → 2⁺`   (`tendsto_residue_eleven`).

(Numerically `4π²⟨f, f⟩_{Γ₀(11)}` is the area of the period lattice of 11a1, so the residue is that
area divided by `π`; see `scripts/numerics/level11_petersson.py`. Not proved here.)

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg at level 11).
-/
@[expose] public section

open Complex MeasureTheory Set ModularGroup Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti
open scoped ENNReal MatrixGroups ModularForm Real

namespace TauTrack.RankinSelberg

/-! ## Coset representatives of `Γ₀(11)` -/

theorem neg_one_mem_Gamma0 (N : ℕ) : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp

/-- `−I ∈ Γ₀(N)`, so adjoining `±I` changes nothing. -/
theorem withCenter_Gamma0 (N : ℕ) : (Gamma0 N).withCenter = Gamma0 N := by
  ext γ
  rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
  constructor
  · rintro ⟨γ', hγ', rfl | rfl⟩
    · exact hγ'
    · have h : -γ' = (-1) * γ' := by ext i j; simp
      rw [h]
      exact Subgroup.mul_mem _ (neg_one_mem_Gamma0 N) hγ'
  · intro h
    exact ⟨γ, h, Or.inl rfl⟩

/-- The representatives `1` and `T^{−j}S`, `j < 11`, of `SL(2, ℤ)/Γ₀(11)`. -/
noncomputable def rep11 : Option (Fin 11) → SL(2, ℤ)
  | none => 1
  | some j => T ^ (-(j : ℤ)) * S

theorem TS_inv_mul_TS_10 (i j : ℤ) : ((T ^ (-i) * S)⁻¹ * (T ^ (-j) * S)) 1 0 = j - i := by
  simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

theorem TS_10 (j : ℤ) : (T ^ (-j) * S) 1 0 = 1 := by
  simp [ModularGroup.coe_T_zpow, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]

theorem TS_inv_10 (j : ℤ) : ((T ^ (-j) * S)⁻¹) 1 0 = -1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]

theorem injective_rep11 :
    Function.Injective fun i ↦ (QuotientGroup.mk (rep11 i) : SL(2, ℤ) ⧸ (Gamma0 11).withCenter) := by
  intro a b hab
  simp only [QuotientGroup.eq, withCenter_Gamma0, Gamma0_mem] at hab
  rcases a with _ | i <;> rcases b with _ | j
  · rfl
  · simp only [rep11, inv_one, one_mul] at hab
    rw [TS_10] at hab
    exact absurd hab (by decide)
  · simp only [rep11, mul_one] at hab
    rw [TS_inv_10] at hab
    exact absurd hab (by decide)
  · simp only [rep11] at hab
    rw [TS_inv_mul_TS_10, ZMod.intCast_zmod_eq_zero_iff_dvd] at hab
    have hi := i.isLt
    have hj := j.isLt
    have : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hab (by omega)
    congr 1
    exact Fin.ext (by omega)

theorem card_quotient_Gamma0_eleven :
    Nat.card (SL(2, ℤ) ⧸ (Gamma0 11).withCenter) = 12 := by
  rw [withCenter_Gamma0, ← Subgroup.index_eq_card, Gamma0_prime_index 11 (by norm_num)]

/-- **The twelve representatives**: `1` and `T^{−j}S`, `j < 11`. -/
theorem bijective_rep11 :
    Function.Bijective fun i ↦ (QuotientGroup.mk (rep11 i) : SL(2, ℤ) ⧸ (Gamma0 11).withCenter) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective_rep11, ?_⟩
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, card_quotient_Gamma0_eleven]
  simp

/-! ## The Fricke relation -/

/-! The Fricke relation `eta11_S_smul` and the map `div11` are in
`TauTrack.ElevenFunctionalEquation.Fricke`. -/

theorem S_inv_smul (w : ℍ) : S⁻¹ • w = S • w := by
  have h : (S⁻¹ : SL(2, ℤ)) = -S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]
  rw [h, SL_neg_smul]

theorem denom_S_inv (w : ℍ) : denom (S⁻¹ : SL(2, ℤ)) w = -w := by
  rw [ModularGroup.denom_apply]
  simp [ModularGroup.coe_S]

/-- `f ∣[2] S⁻¹ = −(1/11) f(·/11)`: the expansion of `f` at the cusp `0`. -/
theorem eta11Form_slash_S_inv (w : ℍ) :
    (⇑eta11Form ∣[(2 : ℤ)] S⁻¹) w = -(1 / 11) * eta11Form (div11 w) := by
  rw [ModularForm.SL_slash_apply, S_inv_smul, denom_S_inv]
  change eta11 (S • w) * _ = -(1 / 11) * eta11 (div11 w)
  rw [eta11_S_smul]
  have := w.ne_zero
  rw [zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- The point `(z + j)/11`. -/
noncomputable def shrinkPt (j : Fin 11) (z : ℍ) : ℍ := div11 (((j : ℕ) : ℝ) +ᵥ z)

theorem im_shrinkPt (j : Fin 11) (z : ℍ) : (shrinkPt j z).im = z.im / 11 := by
  rw [shrinkPt, im_div11, vadd_im]

theorem re_shrinkPt (j : Fin 11) (z : ℍ) : (shrinkPt j z).re = (z.re + j) / 11 := by
  rw [shrinkPt, re_div11, vadd_re]
  ring

theorem eta11Form_slash_rep11_some (j : Fin 11) (z : ℍ) :
    (⇑eta11Form ∣[(2 : ℤ)] (rep11 (some j))⁻¹) z = -(1 / 11) * eta11Form (shrinkPt j z) := by
  have hd : denom (T ^ ((j : ℕ) : ℤ) : SL(2, ℤ)) z = 1 := by
    simp only [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
    simp
  rw [rep11, mul_inv_rev, ← zpow_neg, neg_neg, SlashAction.slash_mul, ModularForm.SL_slash_apply,
    eta11Form_slash_S_inv, modular_T_zpow_smul, hd, one_zpow, mul_one, shrinkPt,
    Int.cast_natCast]

/-- **The trace weight of `η(z)²η(11z)²`**:
`G(z) = |f(z)|²y² + ∑_{j<11} |f((z + j)/11)|² y²/121`. -/
theorem traceWeight_eta11Form (z : ℍ) :
    traceWeight (Γ := Gamma0 11) eta11Form z =
      ‖eta11Form z‖ ^ 2 * z.im ^ (2 : ℤ) +
        ∑ j : Fin 11, ‖eta11Form (shrinkPt j z)‖ ^ 2 / 121 * z.im ^ (2 : ℤ) := by
  rw [traceWeight_eq_sum _ rep11 bijective_rep11, Fintype.sum_option]
  congr 1
  · simp [rep11]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eta11Form_slash_rep11_some, norm_mul, norm_neg, mul_pow]
    have h : ‖(1 / 11 : ℂ)‖ ^ 2 = 1 / 121 := by norm_num
    rw [h]
    ring

/-! ## The strip: the eleven translates tile it -/

/-- The vertical strip `{j/11 ≤ Re w < (j + 1)/11}`. -/
def subStrip (j : Fin 11) : Set ℍ := {w | ((j : ℕ) : ℝ) / 11 ≤ w.re ∧ w.re < (((j : ℕ) : ℝ) + 1) / 11}

theorem measurableSet_subStrip (j : Fin 11) : MeasurableSet (subStrip j) :=
  (measurableSet_le measurable_const UpperHalfPlane.continuous_re.measurable).inter
    (measurableSet_lt UpperHalfPlane.continuous_re.measurable measurable_const)

theorem shrinkPt_preimage (j : Fin 11) : shrinkPt j ⁻¹' subStrip j = strip := by
  ext z
  simp only [mem_preimage, subStrip, strip, mem_ofPred_eq, re_shrinkPt]
  have h11 : (0 : ℝ) < 11 := by norm_num
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (div_le_div_iff_of_pos_right h11).mp h1
    have h2' := (div_lt_div_iff_of_pos_right h11).mp h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(div_le_div_iff_of_pos_right h11).mpr (by linarith),
      (div_lt_div_iff_of_pos_right h11).mpr (by linarith)⟩

theorem pairwise_disjoint_subStrip : Pairwise (Function.onFun Disjoint subStrip) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
  have h11 : (0 : ℝ) < 11 := by norm_num
  have a := (div_lt_div_iff_of_pos_right h11).mp (hi1.trans_lt hj2)
  have b := (div_lt_div_iff_of_pos_right h11).mp (hj1.trans_lt hi2)
  have a' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast a
  have b' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast b
  exact hij (Fin.ext (by omega))

theorem iUnion_subStrip : ⋃ j, subStrip j = strip := by
  ext w
  simp only [mem_iUnion, subStrip, strip, mem_ofPred_eq]
  constructor
  · rintro ⟨j, h1, h2⟩
    have hj := j.isLt
    have hj' : ((j : ℕ) : ℝ) + 1 ≤ 11 := by exact_mod_cast hj
    constructor
    · exact le_trans (by positivity) h1
    · calc w.re < (((j : ℕ) : ℝ) + 1) / 11 := h2
        _ ≤ 11 / 11 := by gcongr
        _ = 1 := by norm_num
  · rintro ⟨h1, h2⟩
    have h0 : 0 ≤ 11 * w.re := by linarith
    refine ⟨⟨⌊11 * w.re⌋₊, ?_⟩, ?_, ?_⟩
    · have := Nat.floor_lt h0 |>.mpr (show 11 * w.re < ((11 : ℕ) : ℝ) by push_cast; linarith)
      exact this
    · rw [div_le_iff₀ (by norm_num)]
      have := Nat.floor_le h0
      simp only
      linarith
    · rw [lt_div_iff₀ (by norm_num)]
      have := Nat.lt_floor_add_one (11 * w.re)
      simp only
      linarith

theorem shrinkPt_eq_smul (j : Fin 11) (z : ℍ) :
    shrinkPt j z = ((scaleGL 11)⁻¹ * ((T ^ ((j : ℕ) : ℤ) : SL(2, ℤ)) : GL (Fin 2) ℝ)) • z := by
  rw [mul_smul, ← sl_moeb, modular_T_zpow_smul, shrinkPt, div11, Int.cast_natCast]

theorem measurePreserving_shrinkPt (j : Fin 11) : MeasurePreserving (shrinkPt j) volume volume := by
  have h : shrinkPt j = fun z ↦
      ((scaleGL 11)⁻¹ * ((T ^ ((j : ℕ) : ℤ) : SL(2, ℤ)) : GL (Fin 2) ℝ)) • z :=
    funext (shrinkPt_eq_smul j)
  rw [h]
  exact measurePreserving_smul _ volume

theorem continuous_norm_sq_eta11 :
    Continuous fun z : ℍ ↦ ‖eta11Form z‖ ^ 2 * z.im ^ (2 : ℤ) :=
  ((ModularFormClass.continuous eta11Form).norm.pow 2).mul
    (UpperHalfPlane.continuous_im.zpow₀ 2 fun z ↦ Or.inl z.im_ne_zero)

/-- **The strip integral of the trace weight**: the eleven translates contribute `11^σ` times the
first term, `∫_{strip} G y^σ dμ = (1 + 11^σ) ∫_{strip} |f|²y² y^σ dμ`. -/
theorem lintegral_strip_traceWeight (σ : ℝ) :
    ∫⁻ z in strip, ENNReal.ofReal (traceWeight (Γ := Gamma0 11) eta11Form z) * imPow σ z =
      ENNReal.ofReal (1 + 11 ^ σ) *
        ∫⁻ z in strip, ENNReal.ofReal (‖eta11Form z‖ ^ 2 * z.im ^ (2 : ℤ)) * imPow σ z := by
  set A : ℍ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖eta11Form z‖ ^ 2 * z.im ^ (2 : ℤ)) * imPow σ z
    with hA
  set Ψ : ℍ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (11 ^ σ) * A w with hΨ
  have hAm : Measurable A := (ENNReal.measurable_ofReal.comp continuous_norm_sq_eta11.measurable).mul
    (ENNReal.measurable_ofReal.comp (UpperHalfPlane.continuous_im.measurable.pow_const σ))
  have hΨm : Measurable Ψ := hAm.const_mul _
  -- the integrand, split
  have hpt : ∀ z : ℍ, ENNReal.ofReal (traceWeight (Γ := Gamma0 11) eta11Form z) * imPow σ z =
      A z + ∑ j : Fin 11, Ψ (shrinkPt j z) := by
    intro z
    have hy := z.im_pos
    have hnn : ∀ j : Fin 11, 0 ≤ ‖eta11Form (shrinkPt j z)‖ ^ 2 / 121 * z.im ^ (2 : ℤ) :=
      fun j ↦ by positivity
    rw [traceWeight_eta11Form, ENNReal.ofReal_add (by positivity)
      (Finset.sum_nonneg fun j _ ↦ hnn j), ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j,
      add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : z.im = 11 * (shrinkPt j z).im := by rw [im_shrinkPt]; ring
    have hw0 := (shrinkPt j z).im_pos
    have hyσ : 0 ≤ (shrinkPt j z).im ^ σ := Real.rpow_nonneg hw0.le _
    simp only [hΨ, hA, imPow]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hw, Real.mul_rpow (by norm_num) hw0.le]
    simp only [zpow_two, pow_two]
    ring
  rw [setLIntegral_congr_fun measurableSet_strip (fun z _ ↦ hpt z),
    lintegral_add_left hAm, lintegral_finsetSum (f := fun j z ↦ Ψ (shrinkPt j z)) _
      fun j _ ↦ hΨm.comp (measurePreserving_shrinkPt j).measurable]
  -- each translate
  have hj : ∀ j : Fin 11, ∫⁻ z in strip, Ψ (shrinkPt j z) = ∫⁻ w in subStrip j, Ψ w := by
    intro j
    rw [← shrinkPt_preimage j]
    exact (measurePreserving_shrinkPt j).setLIntegral_comp_preimage (measurableSet_subStrip j) hΨm
  have hU : ∫⁻ w in strip, Ψ w = ∑ j, ∫⁻ w in subStrip j, Ψ w := by
    rw [← iUnion_subStrip, lintegral_iUnion measurableSet_subStrip pairwise_disjoint_subStrip,
      tsum_fintype]
  simp_rw [hj]
  rw [← hU, hΨ, lintegral_const_mul _ hAm, ENNReal.ofReal_add zero_le_one
      (Real.rpow_nonneg (by norm_num) _), ENNReal.ofReal_one, add_mul, one_mul]

/-! ## The level-11 identity and the kernel -/

open Filter Topology Asymptotics

/-- The coefficients `aₙ` of `f = η(z)²η(11z)²`. -/
noncomputable abbrev a11 (n : ℕ) : ℂ := (qExpansion 1 eta11Form).coeff n

/-- `∫_{strip} |f|²y² y^σ dμ = ∑ |aₙ|² (4πn)^{−(σ+1)} Γ(σ + 1)`. -/
theorem lintegral_strip_eta11 {σ : ℝ} (hσ : -1 < σ) :
    ∫⁻ z in strip, ENNReal.ofReal (‖eta11Form z‖ ^ 2 * z.im ^ (2 : ℤ)) * imPow σ z =
      ∑' n : ℕ, ENNReal.ofReal (‖a11 n‖ ^ 2 *
        ((1 / (4 * π * n)) ^ (σ + 1) * Real.Gamma (σ + 1))) := by
  have h := lintegral_strip_eq_tsum one_mem_strictPeriods_Γ₁₁ eta11Form (σ := σ)
    (by push_cast; linarith)
  rw [show σ + ((2 : ℤ) : ℝ) - 1 = σ + 1 by push_cast; ring] at h
  exact h

/-- **The level-11 Rankin–Selberg identity**: for `σ > 1`,
`∫_𝒟 G E(z, σ) dμ = 2(1 + 11^σ) ∑ |aₙ|² (4πn)^{−(σ+1)} Γ(σ + 1)`. -/
theorem rankinSelberg_eleven {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in fdo, ENNReal.ofReal (traceWeight (Γ := Gamma0 11) eta11Form z) *
        ENNReal.ofReal (coprimeEisenstein σ z) =
      2 * ENNReal.ofReal (1 + 11 ^ σ) * ∑' n : ℕ, ENNReal.ofReal (‖a11 n‖ ^ 2 *
        ((1 / (4 * π * n)) ^ (σ + 1) * Real.Gamma (σ + 1))) := by
  rw [lintegral_traceWeight_coprimeEisenstein _ hσ, lintegral_strip_traceWeight,
    lintegral_strip_eta11 (by linarith), mul_assoc]

/-- Hecke's bound at level 11: `∑ |aₙ|² (4πn)^{−s} Γ(s)` converges for `s > 3`. -/
theorem summable_a11 {s : ℝ} (hs : 3 < s) :
    Summable fun n : ℕ ↦ ‖a11 n‖ ^ 2 * ((1 / (4 * π * n)) ^ s * Real.Gamma s) := by
  have hH := CuspFormClass.qExpansion_isBigO eta11Form
  rw [show Γ₁₁.strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 11] at hH
  have hA : (fun n : ℕ ↦ ‖a11 n‖ ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) := by
    refine (hH.norm_left.pow 2).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun n ↦ ?_)
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hB : (fun n : ℕ ↦ (1 / (4 * π * n)) ^ s * Real.Gamma s) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-s) := by
    refine ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-s)) atTop).const_mul_left
      ((4 * π) ^ (-s) * Real.Gamma s)).congr' (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp only
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (Nat.cast_nonneg n),
      Real.rpow_neg (by positivity), Real.rpow_neg (Nat.cast_nonneg n), mul_inv]
    ring
  refine summable_of_isBigO_nat' (Real.summable_nat_rpow.mpr (show (2 : ℝ) - s < -1 by linarith))
    ((hA.mul hB).congr' (Eventually.of_forall fun _ ↦ rfl) ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.rpow_add (by exact_mod_cast hn)]
  ring_nf

/-- **Moments of the trace weight**: `∫_𝒟 G y^σ dμ < ∞` for `σ > 2`. -/
theorem integrableOn_traceWeight_mul_rpow {σ : ℝ} (hσ : 2 < σ) :
    IntegrableOn (fun z ↦ traceWeight (Γ := Gamma0 11) eta11Form z * z.im ^ σ) fdo := by
  have hfin : ∫⁻ z in fdo, ENNReal.ofReal (traceWeight (Γ := Gamma0 11) eta11Form z) *
      ENNReal.ofReal (z.im ^ σ) ≠ ∞ := by
    have hle : ∫⁻ z in fdo, ENNReal.ofReal (traceWeight (Γ := Gamma0 11) eta11Form z) *
        ENNReal.ofReal (z.im ^ σ) ≤ ∫⁻ z in fdo, ENNReal.ofReal
          (traceWeight (Γ := Gamma0 11) eta11Form z) * ENNReal.ofReal (coprimeEisenstein σ z) :=
      lintegral_mono fun z ↦ by
        gcongr
        exact im_rpow_le_coprimeEisenstein (by linarith) z
    refine ne_top_of_le_ne_top ?_ hle
    rw [rankinSelberg_eleven (by linarith), ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.Gamma_nonneg_of_nonneg (by linarith)))) (summable_a11 (by linarith))]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hm : Measurable fun z : ℍ ↦ ENNReal.ofReal (traceWeight (Γ := Gamma0 11) eta11Form z) *
      ENNReal.ofReal (z.im ^ σ) :=
    (ENNReal.measurable_ofReal.comp (continuous_traceWeight _).measurable).mul
      (ENNReal.measurable_ofReal.comp (UpperHalfPlane.continuous_im.measurable.pow_const σ))
  refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).congr
    (Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (traceWeight_nonneg _ z),
    ENNReal.toReal_ofReal (Real.rpow_nonneg z.im_pos.le _)]

/-- **The trace weight of `η(z)²η(11z)²` is a Rankin–Selberg kernel.** -/
theorem isKernel_eta11 : IsKernel (traceWeight (Γ := Gamma0 11) eta11Form) :=
  ⟨continuous_traceWeight _, traceWeight_nonneg _,
    fun _ hσ ↦ integrableOn_traceWeight_mul_rpow hσ⟩

/-! ## The completed Rankin–Selberg function at level 11 -/

/-- **The completed Rankin–Selberg function of `η(z)²η(11z)²`**, meromorphic on `ℂ`. -/
noncomputable def rsΛ11 (s : ℂ) : ℂ := kernelΛ isKernel_eta11 s

/-- **The functional equation** `Λ₁₁(1 − s) = Λ₁₁(s)`. -/
theorem rsΛ11_one_sub (s : ℂ) : rsΛ11 (1 - s) = rsΛ11 s := kernelΛ_one_sub _ s

theorem differentiableAt_rsΛ11 {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ rsΛ11 s :=
  differentiableAt_kernelΛ _ hs0 hs1

/-- `∫_𝒟 G dμ = ⟨f, f⟩_{Γ₀(11)}`. -/
theorem kernelNorm_eta11 : kernelNorm (traceWeight (Γ := Gamma0 11) eta11Form) =
    (CuspForm.peterssonInnerCosets eta11Form eta11Form).re :=
  integral_traceWeight _

/-- **The residue at `s = 1` is the Petersson norm** `⟨f, f⟩_{Γ₀(11)}`. -/
theorem tendsto_rsΛ11_residue_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * rsΛ11 s) (𝓝[≠] 1)
      (𝓝 ((CuspForm.peterssonInnerCosets eta11Form eta11Form).re : ℂ)) := by
  rw [← kernelNorm_eta11]
  exact tendsto_kernelΛ_residue_one _

theorem a11_term (n : ℕ) (s : ℝ) :
    ‖a11 n‖ ^ 2 * ((1 / (4 * π * n)) ^ s * Real.Gamma s) =
      gammaFactor s * (‖a11 n‖ ^ 2 * (n : ℝ) ^ (-s)) := by
  rw [gammaFactor, one_div, Real.inv_rpow (by positivity),
    Real.mul_rpow (by positivity) (Nat.cast_nonneg n), Real.rpow_neg (by positivity),
    Real.rpow_neg (Nat.cast_nonneg n), mul_inv]
  ring

/-- **`∑ aₙ² n^{−s}` converges for `s > 2`** (from the finiteness of the kernel integral; no Hecke
bound needed). -/
theorem summable_a11_rpow_neg {s : ℝ} (hs : 2 < s) :
    Summable fun n : ℕ ↦ ‖a11 n‖ ^ 2 * (n : ℝ) ^ (-s) := by
  have hσ : 1 < s - 1 := by linarith
  have h := isKernel_eta11.lintegral_coprimeEisenstein_ne_top hσ
  rw [rankinSelberg_eleven hσ, show s - 1 + 1 = s by ring] at h
  have h' : ∑' n : ℕ, ENNReal.ofReal (‖a11 n‖ ^ 2 *
      ((1 / (4 * π * n)) ^ s * Real.Gamma s)) ≠ ∞ := fun h0 ↦ h (by
    rw [h0, ENNReal.mul_top (by positivity)])
  have hsum : Summable fun n : ℕ ↦ gammaFactor s * (‖a11 n‖ ^ 2 * (n : ℝ) ^ (-s)) := by
    refine (ENNReal.summable_toReal h').congr fun n ↦ ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (mul_nonneg
      (Real.rpow_nonneg (by positivity) _) (Real.Gamma_nonneg_of_nonneg (by linarith)))),
      a11_term]
  exact (summable_mul_left_iff (gammaFactor_pos (by linarith)).ne').mp hsum

/-- **`Λ₁₁` at real `σ > 1`**:
`Λ₁₁(σ) = π^{−σ}Γ(σ)ζ(2σ) · 2(1 + 11^σ) Γ(σ + 1)(4π)^{−(σ+1)} ∑ aₙ² n^{−(σ+1)}`. -/
theorem rsΛ11_ofReal {σ : ℝ} (hσ : 1 < σ) :
    rsΛ11 σ = ((π ^ (-σ) * Real.Gamma σ * (∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) *
      (2 * (1 + 11 ^ σ) * gammaFactor (σ + 1) *
        ∑' n : ℕ, ‖a11 n‖ ^ 2 * (n : ℝ) ^ (-(σ + 1))) : ℝ) : ℂ) := by
  rw [rsΛ11, kernelΛ_ofReal _ hσ, rankinSelberg_eleven hσ]
  congr 2
  have hs : (0 : ℝ) < σ + 1 := by linarith
  simp_rw [a11_term]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (gammaFactor_pos hs).le
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))]
  rw [tsum_mul_left, ENNReal.toReal_ofNat]
  ring

/-! ## The residue of `∑ aₙ² n^{−s}` at `s = 2` -/

/-- The factor `c(σ) = π^{−σ}Γ(σ)ζ(2σ) · 2(1 + 11^σ)Γ(σ + 1)(4π)^{−(σ+1)}` with `Λ₁₁(σ) = c(σ)D(σ + 1)`. -/
noncomputable def c11 (σ : ℝ) : ℝ :=
  π ^ (-σ) * Real.Gamma σ * (∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) * (2 * (1 + 11 ^ σ) * gammaFactor (σ + 1))

theorem c11_pos {σ : ℝ} (hσ : 1 < σ) : 0 < c11 σ := by
  have h1 := pi_rpow_mul_Gamma_mul_tsum_pos hσ
  have h2 := gammaFactor_pos (show (0 : ℝ) < σ + 1 by linarith)
  have h3 : 0 < (11 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) _
  unfold c11
  positivity

/-- `c(σ) → 1/(4π)` as `σ → 1⁺`. -/
theorem tendsto_c11 : Tendsto c11 (𝓝[>] 1) (𝓝 (1 / (4 * π))) := by
  have hΓ : ∀ x : ℝ, 0 < x → ContinuousAt Real.Gamma x := fun x hx ↦
    (Real.differentiableAt_Gamma fun m h ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
  have hπ : Tendsto (fun σ : ℝ ↦ π ^ (-σ)) (𝓝[>] 1) (𝓝 (π ^ (-(1 : ℝ)))) :=
    (((Real.continuousAt_const_rpow Real.pi_pos.ne').comp
      (f := fun σ : ℝ ↦ -σ) (by fun_prop)).tendsto).mono_left nhdsWithin_le_nhds
  have hG : Tendsto Real.Gamma (𝓝[>] 1) (𝓝 (Real.Gamma 1)) :=
    (hΓ 1 one_pos).tendsto.mono_left nhdsWithin_le_nhds
  have h11 : Tendsto (fun σ : ℝ ↦ (11 : ℝ) ^ σ) (𝓝[>] 1) (𝓝 ((11 : ℝ) ^ (1 : ℝ))) :=
    ((Real.continuousAt_const_rpow (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun σ : ℝ ↦ gammaFactor (σ + 1)) (𝓝[>] 1) (𝓝 (gammaFactor (1 + 1))) := by
    have hc : ContinuousAt (fun σ : ℝ ↦ gammaFactor (σ + 1)) 1 := by
      unfold gammaFactor
      refine ContinuousAt.mul ?_ ?_
      · exact (hΓ (1 + 1) (by norm_num)).comp (f := fun σ : ℝ ↦ σ + 1) (by fun_prop)
      · exact (Real.continuousAt_const_rpow (by positivity)).comp
          (f := fun σ : ℝ ↦ -(σ + 1)) (by fun_prop)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h := ((hπ.mul hG).mul tendsto_tsum_rpow_two_mul).mul
    (((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add h11)).mul hg)
  unfold c11
  convert h using 2
  rw [Real.Gamma_one, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, gammaFactor, Real.Gamma_two,
    Real.rpow_neg_one, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  field_simp
  ring

/-- **The residue at `s = 2`**: `(s − 2) ∑ aₙ² n^{−s} → 4π ⟨f, f⟩_{Γ₀(11)}` as `s → 2⁺`, for
`f = η(z)²η(11z)² = ∑ aₙqⁿ`. -/
theorem tendsto_residue_eleven :
    Tendsto (fun s : ℝ ↦ (s - 2) * ∑' n : ℕ, ‖a11 n‖ ^ 2 * (n : ℝ) ^ (-s)) (𝓝[>] 2)
      (𝓝 (4 * π * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re)) := by
  set P := (CuspForm.peterssonInnerCosets eta11Form eta11Form).re with hP
  set D : ℝ → ℝ := fun s ↦ ∑' n : ℕ, ‖a11 n‖ ^ 2 * (n : ℝ) ^ (-s) with hD
  have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h
      have h1 : σ = 1 := by exact_mod_cast Set.mem_singleton_iff.mp h
      have h2 : (1 : ℝ) < σ := hσ
      linarith
  have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_rsΛ11_residue_one.comp hmap)
  rw [Complex.ofReal_re] at h1
  have h2 : Tendsto (fun σ : ℝ ↦ (σ - 1) * (c11 σ * D (σ + 1))) (𝓝[>] 1) (𝓝 P) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 : ℝ) < σ := hσ
    simp only [Function.comp_apply]
    rw [rsΛ11_ofReal hσ', ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_re, c11, hD]
    ring
  have h3 := h2.div tendsto_c11 (by positivity)
  have h4 : Tendsto (fun σ : ℝ ↦ (σ - 1) * D (σ + 1)) (𝓝[>] 1) (𝓝 (4 * π * P)) := by
    rw [show 4 * π * P = P / (1 / (4 * π)) by field_simp]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hc := (c11_pos (show (1 : ℝ) < σ from hσ)).ne'
    simp only [Pi.div_apply]
    field_simp
  have hmap2 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 2) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun s : ℝ ↦ s - 1 := by fun_prop
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        (hc.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Ioi (2 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      show 1 < s - 1
      have : (2 : ℝ) < s := hs
      linarith
  refine (h4.comp hmap2).congr fun s ↦ ?_
  simp only [Function.comp_apply, hD]
  rw [show s - 1 + 1 = s by ring, show s - 1 - 1 = s - 2 by ring]

end TauTrack.RankinSelberg
