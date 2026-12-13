module

public import TauTrack.GrossZagier.GrossTraceLocal
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Tactic

/-!
# Global trace identity for `Θ_K · V_N Θ_K` (Gross 1987, Prop. 8.3)

This file lifts the local `SL(2, ZMod |D|)` character-sum evaluation in `GrossTraceLocal.lean`
to the global modular form `tr_{N|D|→N}(Θ_K · V_N Θ_K)` for every level `N ≥ 1` and every
negative fundamental discriminant `D < 0` with `gcd(N, |D|) = 1` and `χ_D(N) = -1`.

## Main results

* `Gamma0_to_SL2ZMod_surjective`: strong approximation `Γ₀(N) →* SL(2, ZMod q)` is surjective
  when `gcd(N, q) = 1`.
* `thetaKProd`: the weight-`2` modular form `Θ_K(z) · Θ_K(N z)` on `Γ₀(N |D|)`.
* `qExpansion_traceMF_thetaKProd_coeff`: for `N ≥ 1`, `D < 0` fundamental with `gcd(N, |D|) = 1`
  and `χ_D(N) = -1`, the `q^m`-coefficient of `tr_{N|D|→N}(Θ_K · V_N Θ_K)` equals
  `GrossTraceLocal.grossTraceRHS N hD_fund m`.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.GrossZagier.QuadraticTwistChar (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (thetaK E1ND E1ND_apply thetaKE1Prod coe_thetaKE1Prod
  traceMF rK qExpansion_thetaK_coeff qExpansion_thetaK_coeff_zero)
open TauTrack.GrossZagier.GrossTraceLocal (borelSL2 card_borelSL2 conjN localF localTraceSum
  thetaKConstTerm rK_mul_natAbs grossTraceInterior grossTraceRHS)
open TauCeti.EisensteinSeries

open scoped BigOperators Matrix MatrixGroups Pointwise

namespace TauTrack.GrossZagier.GrossTraceAllD

/-! ## Section 1: Strong approximation for `Γ₀(N) →* SL(2, ZMod q)` -/

section StrongApprox

private lemma mapGL_real_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (γ i j : ℝ) := by
  rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    algebraMap_int_eq, eq_intCast]

private lemma mapGL_real_inj : Function.Injective (fun γ : SL(2, ℤ) ↦ mapGL ℝ γ) := by
  intro γ₁ γ₂ h
  ext i j
  have hij := congr_arg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) i j) h
  rw [mapGL_real_entry, mapGL_real_entry] at hij
  exact Int.cast_injective hij

/-- Reduction modulo `q` restricted to `Γ₀(N)`. -/
def gamma0ModHom (N q : ℕ) : Gamma0 N →* SL(2, ZMod q) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q))).comp (Gamma0 N).subtype

@[simp]
lemma gamma0ModHom_apply (N q : ℕ) (γ : Gamma0 N) :
    gamma0ModHom N q γ = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) γ.1 := rfl

/-- **Strong approximation**: when `gcd(N, q) = 1`, `Γ₀(N) →* SL(2, ZMod q)` is surjective. -/
theorem gamma0ModHom_surjective {N q : ℕ} [NeZero N] [NeZero q] (hNq : Nat.Coprime N q) :
    Function.Surjective (gamma0ModHom N q) := by
  intro A
  let e := ZMod.chineseRemainder hNq
  let Bmat : Matrix (Fin 2) (Fin 2) (ZMod (N * q)) :=
    Matrix.of fun i j ↦ e.symm (if i = j then 1 else 0, A i j)
  have hBdet : Bmat.det = 1 := by
    apply e.injective
    rw [map_one]
    ext
    · simp only [Bmat, Matrix.det_fin_two, map_sub, map_mul, Matrix.of_apply,
        RingEquiv.apply_symm_apply, Prod.fst_sub, Prod.fst_mul]
      norm_num
    · have hA := A.det_coe
      rw [Matrix.det_fin_two] at hA
      simpa [Bmat, Matrix.det_fin_two] using hA
  let B : SL(2, ZMod (N * q)) := ⟨Bmat, hBdet⟩
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N * q) B
  have hγ10 : (γ 1 0 : ZMod N) = 0 := by
    have hentry : ((γ 1 0 : ℤ) : ZMod (N * q)) = e.symm (0, A 1 0) := by
      have := congr_arg (fun M : SL(2, ZMod (N * q)) ↦ M 1 0) hγ
      simpa [B, Bmat] using this
    have hfst := congr_arg (fun x ↦ (e x).1) hentry
    simpa [ZMod.chineseRemainder] using hfst
  have hγ_mem : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    exact hγ10
  refine ⟨⟨γ, hγ_mem⟩, ?_⟩
  ext i j
  have hentry : ((γ i j : ℤ) : ZMod (N * q)) = e.symm (if i = j then 1 else 0, A i j) := by
    have := congr_arg (fun M : SL(2, ZMod (N * q)) ↦ M i j) hγ
    simpa [B, Bmat] using this
  have hsnd := congr_arg (fun x ↦ (e x).2) hentry
  simpa [ZMod.chineseRemainder] using hsnd

theorem gamma0ModHom_mem_borelSL2_iff {N q : ℕ} [NeZero N] [NeZero q] (hNq : Nat.Coprime N q)
    (γ : Gamma0 N) :
    gamma0ModHom N q γ ∈ borelSL2 q ↔ γ.1 ∈ Gamma0 (N * q) := by
  rw [GrossTraceLocal.mem_borelSL2_iff, gamma0ModHom_apply]
  change ((γ.1 1 0 : ℤ) : ZMod q) = 0 ↔ γ.1 ∈ Gamma0 (N * q)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : (N : ℤ) ∣ γ.1 1 0 := by
    have hmem := γ.2
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
    exact hmem
  have hcop : IsCoprime (N : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hNq
  rw [Nat.cast_mul]
  exact ⟨fun hq ↦ hcop.mul_dvd hN hq, fun hNq_dvd ↦ (dvd_mul_left (q : ℤ) (N : ℤ)).trans hNq_dvd⟩

/-- Averaging a right-`Γ₀(N q)`-invariant function over `Γ₀(N) ⧸ Γ₀(N q)` equals
averaging the induced left-`borelSL2 q`-invariant function over `SL(2, ZMod q)` divided by
`|borelSL2 q| = q * φ(q)`. -/
theorem sum_gamma0_quotient_eq_avg_SL2ZMod {N q : ℕ} [NeZero N] [NeZero q]
    [Fintype ((Gamma0 N).map (mapGL ℝ) ⧸
      ((Gamma0 (N * q)).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ)))]
    (hNq : Nat.Coprime N q)
    (F : SL(2, ZMod q) → ℂ)
    (hF_left : ∀ (B : borelSL2 q) (A : SL(2, ZMod q)), F (B.1 * A) = F A)
    (G : ((Gamma0 N).map (mapGL ℝ) ⧸
      ((Gamma0 (N * q)).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ))) → ℂ)
    (hG : ∀ (γ : Gamma0 N),
      G ⟦⟨mapGL ℝ γ.1, Subgroup.mem_map_of_mem _ γ.2⟩⟧ = F (gamma0ModHom N q γ)⁻¹) :
    (∑ coset, G coset) = ((q : ℂ) * (Nat.totient q : ℂ))⁻¹ * ∑ A : SL(2, ZMod q), F A := by
  classical
  -- Bijection between `Γ₀(N) ⧸ Γ₀(N q)` and `SL(2, ZMod q) ⧸ borelSL2 q` via `γ ↦ (γ⁻¹ mod q)`?
  -- Better: use `γ ↦ (gamma0ModHom N q γ)` on `Gamma0 N ⧸ (Gamma0 (N * q)).subgroupOf (Gamma0 N)`
  -- and `A ↦ A⁻¹` on `SL(2, ZMod q)`.
  let H₀ := ((Gamma0 (N * q)).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ))
  let H₁ := (Gamma0 (N * q)).subgroupOf (Gamma0 N)
  let eGL : ((Gamma0 N).map (mapGL ℝ)) ≃* Gamma0 N :=
    { toFun := fun g ↦ ⟨g.2.choose, g.2.choose_spec.1⟩
      invFun := fun γ ↦ ⟨mapGL ℝ γ.1, Subgroup.mem_map_of_mem _ γ.2⟩
      left_inv := fun g ↦ by
        ext1
        exact g.2.choose_spec.2
      right_inv := fun γ ↦ by
        ext1
        exact mapGL_real_inj (Classical.choose_spec (Subgroup.mem_map.mp
          (Subgroup.mem_map_of_mem (mapGL ℝ) γ.2))).2
      map_mul' := fun g₁ g₂ ↦ by
        ext1
        apply mapGL_real_inj
        change mapGL ℝ ((g₁ * g₂).2.choose) = mapGL ℝ (g₁.2.choose * g₂.2.choose)
        rw [map_mul, g₁.2.choose_spec.2, g₂.2.choose_spec.2, (g₁ * g₂).2.choose_spec.2]
        rfl }
  have heGL_mem : ∀ (g : (Gamma0 N).map (mapGL ℝ)), g ∈ H₀ ↔ eGL g ∈ H₁ := by
    intro g
    simp only [H₀, H₁, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨γ, hγ, hγg⟩
      have h : γ = (eGL g).1 := mapGL_real_inj (hγg.trans g.2.choose_spec.2.symm)
      simpa [← h] using hγ
    · intro h
      exact ⟨(eGL g).1, h, g.2.choose_spec.2⟩
  let qEquiv₁ : ((Gamma0 N).map (mapGL ℝ) ⧸ H₀) ≃ (Gamma0 N ⧸ H₁) :=
    Equiv.ofBijective
      (Quotient.map' eGL (fun g₁ g₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        rw [← map_inv, ← map_mul, ← heGL_mem]
        exact h))
      ⟨by
        intro x y hxy
        induction x using QuotientGroup.induction_on with
        | H g₁ =>
          induction y using QuotientGroup.induction_on with
          | H g₂ =>
            change ⟦eGL g₁⟧ = ⟦eGL g₂⟧ at hxy
            rw [QuotientGroup.eq] at hxy ⊢
            rw [← map_inv, ← map_mul, ← heGL_mem] at hxy
            exact hxy,
       by
        intro y
        induction y using QuotientGroup.induction_on with
        | H γ =>
          refine ⟨⟦⟨mapGL ℝ γ.1, Subgroup.mem_map_of_mem _ γ.2⟩⟧, ?_⟩
          change ⟦eGL (eGL.symm γ)⟧ = ⟦γ⟧
          rw [eGL.apply_symm_apply γ]⟩
  let _ : Fintype (Gamma0 N ⧸ H₁) := Fintype.ofEquiv _ qEquiv₁
  let eMod : (Gamma0 N ⧸ H₁) ≃ (SL(2, ZMod q) ⧸ borelSL2 q) :=
    Equiv.ofBijective
      (Quotient.map' (gamma0ModHom N q) (fun γ₁ γ₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        rw [← map_inv, ← map_mul, gamma0ModHom_mem_borelSL2_iff hNq]
        exact h))
      ⟨by
        intro x y hxy
        induction x using QuotientGroup.induction_on with
        | H γ₁ =>
          induction y using QuotientGroup.induction_on with
          | H γ₂ =>
            change ⟦gamma0ModHom N q γ₁⟧ = ⟦gamma0ModHom N q γ₂⟧ at hxy
            rw [QuotientGroup.eq] at hxy ⊢
            rw [← map_inv, ← map_mul, gamma0ModHom_mem_borelSL2_iff hNq] at hxy
            exact hxy,
       by
        intro y
        induction y using QuotientGroup.induction_on with
        | H A =>
          obtain ⟨γ, hγ⟩ := gamma0ModHom_surjective hNq A
          refine ⟨⟦γ⟧, ?_⟩
          change ⟦gamma0ModHom N q γ⟧ = ⟦A⟧
          rw [hγ]⟩
  let _ : Fintype (SL(2, ZMod q) ⧸ borelSL2 q) := Fintype.ofEquiv _ eMod
  have hsum_coset : (∑ coset, G coset) =
      ∑ c : SL(2, ZMod q) ⧸ borelSL2 q,
        Quotient.liftOn' c (fun A ↦ F A⁻¹) (fun A₁ A₂ hA ↦ by
          rw [QuotientGroup.leftRel_apply] at hA
          have hB : A₁⁻¹ = (⟨A₁⁻¹ * A₂, hA⟩ : borelSL2 q).1 * A₂⁻¹ := by group
          rw [hB, hF_left]) := by
    rw [← Equiv.sum_comp qEquiv₁.symm, ← Equiv.sum_comp eMod.symm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    induction c using QuotientGroup.induction_on with
    | H A =>
      obtain ⟨γ, hγ⟩ := gamma0ModHom_surjective hNq A
      have hpre : eMod.symm ⟦A⟧ = ⟦γ⟧ := by
        rw [Equiv.symm_apply_eq]
        change ⟦A⟧ = ⟦gamma0ModHom N q γ⟧
        rw [hγ]
      have hpre₁ : qEquiv₁.symm ⟦γ⟧ = ⟦⟨mapGL ℝ γ.1, Subgroup.mem_map_of_mem _ γ.2⟩⟧ := by
        rw [Equiv.symm_apply_eq]
        change ⟦γ⟧ = ⟦eGL (eGL.symm γ)⟧
        rw [eGL.apply_symm_apply γ]
      rw [hpre, hpre₁, hG γ, hγ]
      rfl
  rw [hsum_coset]
  -- Now relate the sum over `SL(2, ZMod q) ⧸ borelSL2 q` to the sum over `SL(2, ZMod q)`
  let g_lift : (SL(2, ZMod q) ⧸ borelSL2 q) → ℂ :=
    fun c ↦ Quotient.liftOn' c (fun A ↦ F A⁻¹) (fun A₁ A₂ hA ↦ by
      rw [QuotientGroup.leftRel_apply] at hA
      have hB : A₁⁻¹ = (⟨A₁⁻¹ * A₂, hA⟩ : borelSL2 q).1 * A₂⁻¹ := by group
      rw [hB, hF_left])
  have hfib : (∑ A : SL(2, ZMod q), F A) =
      (q : ℂ) * (Nat.totient q : ℂ) * ∑ c : SL(2, ZMod q) ⧸ borelSL2 q, g_lift c := by
    rw [← Equiv.sum_comp (Equiv.inv SL(2, ZMod q))]
    change (∑ A : SL(2, ZMod q), F A⁻¹) = _
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (SL(2, ZMod q)))
      (fun A ↦ (QuotientGroup.mk A : SL(2, ZMod q) ⧸ borelSL2 q))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    induction c using QuotientGroup.induction_on with
    | H A₀ =>
      have hconst : ∀ A ∈ Finset.univ.filter (fun A : SL(2, ZMod q) ↦
          (QuotientGroup.mk A : SL(2, ZMod q) ⧸ borelSL2 q) = ⟦A₀⟧),
          F A⁻¹ = g_lift ⟦A₀⟧ := by
        intro A hA
        rw [Finset.mem_filter] at hA
        have hrel : (QuotientGroup.mk A : SL(2, ZMod q) ⧸ borelSL2 q) = ⟦A₀⟧ := hA.2
        rw [QuotientGroup.eq] at hrel
        have hB : A⁻¹ = (⟨A⁻¹ * A₀, hrel⟩ : borelSL2 q).1 * A₀⁻¹ := by group
        dsimp only [g_lift]
        rw [hB, hF_left]
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun A : SL(2, ZMod q) ↦
          (QuotientGroup.mk A : SL(2, ZMod q) ⧸ borelSL2 q) = ⟦A₀⟧)).card =
          q * Nat.totient q := by
        rw [← card_borelSL2 q, Nat.card_eq_fintype_card]
        refine Finset.card_bij (fun A hA ↦ ⟨A₀⁻¹ * A, by
          rw [Finset.mem_filter] at hA
          have hrel := hA.2
          rw [QuotientGroup.eq] at hrel
          simpa using inv_mem hrel⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro A₁ _ A₂ _ h
          have := congr_arg Subtype.val h
          exact mul_left_cancel this
        · intro B _
          refine ⟨A₀ * B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext (by simp)⟩
          rw [QuotientGroup.eq]
          simp
      rw [hcard, Nat.cast_mul]
  have hne : (q : ℂ) * (Nat.totient q : ℂ) ≠ 0 := by
    have hq_pos : 0 < q := NeZero.pos q
    have htot_pos : 0 < Nat.totient q := Nat.totient_pos.mpr hq_pos
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq_pos.ne') (Nat.cast_ne_zero.mpr htot_pos.ne')
  rw [hfib, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end StrongApprox

/-! ## Section 2: `thetaKProd` and its slash action under `Γ₀(N)` -/

section ThetaKProd

lemma gamma_mul_le_gamma1 {N q : ℕ} :
    (CongruenceSubgroup.Gamma (N * q)).map (mapGL ℝ) ≤ (Gamma1 q).map (mapGL ℝ) := by
  refine Subgroup.map_mono fun γ hγ ↦ ?_
  rw [Gamma_mem] at hγ
  rw [Gamma1_mem]
  have h00' : ((γ 0 0 - 1 : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (dvd_mul_left (q : ℤ) (N : ℤ)).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (N * q)).mp (by
        rw [Int.cast_sub, Int.cast_one, hγ.1, sub_self]))
  have h11' : ((γ 1 1 - 1 : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (dvd_mul_left (q : ℤ) (N : ℤ)).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (N * q)).mp (by
        rw [Int.cast_sub, Int.cast_one, hγ.2.2.2, sub_self]))
  have h10' : ((γ 1 0 : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (dvd_mul_left (q : ℤ) (N : ℤ)).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (N * q)).mp hγ.2.2.1)
  exact ⟨by simpa [sub_eq_zero] using h00', by simpa [sub_eq_zero] using h11', h10'⟩

def conjScaleSL (N : ℕ) {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (N : ℤ) * γ 0 1; γ 1 0 / N, γ 1 1], by
    have hdet := γ.det_coe
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hmul : (N : ℤ) * γ 0 1 * (γ 1 0 / N) = γ 0 1 * γ 1 0 := by
      calc (N : ℤ) * γ 0 1 * (γ 1 0 / N) = γ 0 1 * ((N : ℤ) * (γ 1 0 / N)) := by ring
        _ = γ 0 1 * γ 1 0 := by rw [Int.mul_ediv_cancel' hN]
    rw [hmul]; exact hdet⟩

private lemma scaleGL_mul_mapGL_eq {N : ℕ} [NeZero N] {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) :
    TauCeti.scaleGL N * mapGL ℝ γ * (TauCeti.scaleGL N)⁻¹ = mapGL ℝ (conjScaleSL N hN) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : ((γ 1 0 / (N : ℤ) : ℤ) : ℝ) = (γ 1 0 : ℝ) / (N : ℝ) := by
    rw [Int.cast_div hN (by exact_mod_cast (NeZero.ne N)), Int.cast_natCast]
  apply Units.ext
  ext i j
  simp only [Units.val_mul, TauCeti.coe_scaleGL, TauCeti.coe_inv_scaleGL, Matrix.mul_apply,
    Fin.sum_univ_two, mapGL_real_entry]
  fin_cases i <;> fin_cases j <;>
    simp [conjScaleSL, hdiv] <;>
    field_simp [hN0]

lemma gamma_mul_le_conj_gamma1 {N q : ℕ} [NeZero N] :
    (CongruenceSubgroup.Gamma (N * q)).map (mapGL ℝ) ≤
      ConjAct.toConjAct (TauCeti.scaleGL N)⁻¹ • (Gamma1 q).map (mapGL ℝ) := by
  rintro g ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, inv_inv,
    Subgroup.mem_map]
  have hN : (N : ℤ) ∣ γ 1 0 := by
    rw [SetLike.mem_coe, Gamma_mem] at hγ
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (N * q)).mp hγ.2.2.1
    exact (dvd_mul_right (N : ℤ) (q : ℤ)).trans hd
  refine ⟨conjScaleSL N hN, ?_, (scaleGL_mul_mapGL_eq hN).symm⟩
  rw [SetLike.mem_coe, Gamma_mem] at hγ
  rw [Gamma1_mem]
  have h00' : ((γ 0 0 - 1 : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (dvd_mul_left (q : ℤ) (N : ℤ)).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (N * q)).mp (by
        rw [Int.cast_sub, Int.cast_one, hγ.1, sub_self]))
  have h11' : ((γ 1 1 - 1 : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (dvd_mul_left (q : ℤ) (N : ℤ)).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (N * q)).mp (by
        rw [Int.cast_sub, Int.cast_one, hγ.2.2.2, sub_self]))
  have h10' : ((γ 1 0 / N : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (N * q)).mp hγ.2.2.1
    rw [Nat.cast_mul] at hd
    exact Int.dvd_ediv_of_mul_dvd hd
  exact ⟨by simpa [conjScaleSL, sub_eq_zero] using h00',
    by simpa [conjScaleSL, sub_eq_zero] using h11', by simpa [conjScaleSL] using h10'⟩

private lemma coe_thetaK {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) :
    (⇑(thetaK hD_fund) : ℍ → ℂ) =
      ((2 * (-2 * ↑Real.pi * Complex.I) / ↑D.natAbs *
        gaussSum (chiD hD_fund)⁻¹ ZMod.stdAddChar)⁻¹) •
        weightedE1
          (charWeight D.natAbs (1 : DirichletCharacter ℂ 1) (chiD hD_fund)) := by
  rw [thetaK, normalizedCharE1MF_def, FunLike.coe_smul, coe_charE1MF]

lemma thetaK_slash_gamma0 {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 D.natAbs) :
    (⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] γ =
      chiD hD_fund (γ 1 1 : ℤ) • (⇑(thetaK hD_fund) : ℍ → ℂ) := by
  have hdet : 0 < ((mapGL ℝ γ : GL (Fin 2) ℝ).det : ℝ) := by simp
  change (⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ = _
  rw [coe_thetaK, ModularForm.smul_slash_of_det_pos 1 hdet]
  change _ • ((weightedE1 (charWeight D.natAbs (1 : DirichletCharacter ℂ 1) (chiD hD_fund))) ∣[(1 : ℤ)] γ) = _
  rw [weightedE1_charWeight_slash (1 : DirichletCharacter ℂ 1) (chiD hD_fund) (by simp) hγ]
  simp only [DirichletCharacter.modOne_eq_one', one_mul]
  rw [smul_comm]

private lemma slash_scaleGL_one {N : ℕ} [NeZero N] (f : ℍ → ℂ) :
    f ∣[(1 : ℤ)] TauCeti.scaleGL N = fun τ : ℍ ↦ f (TauCeti.scaleGL N • τ) := by
  ext τ
  simpa using TauCeti.slash_scaleGL_apply 1 f τ

lemma levelRaise_slash_eq {N : ℕ} [NeZero N] (f : ℍ → ℂ) {γ : SL(2, ℤ)}
    (hN : (N : ℤ) ∣ γ 1 0) (z : ℍ) :
    ((fun τ : ℍ ↦ f (TauCeti.scaleGL N • τ)) ∣[(1 : ℤ)] γ) z =
      (f ∣[(1 : ℤ)] conjScaleSL N hN) (TauCeti.scaleGL N • z) := by
  have hmat : TauCeti.scaleGL N * mapGL ℝ γ = mapGL ℝ (conjScaleSL N hN) * TauCeti.scaleGL N := by
    rw [← scaleGL_mul_mapGL_eq hN, mul_assoc, inv_mul_cancel, mul_one]
  calc ((fun τ : ℍ ↦ f (TauCeti.scaleGL N • τ)) ∣[(1 : ℤ)] γ) z
      = ((f ∣[(1 : ℤ)] TauCeti.scaleGL N) ∣[(1 : ℤ)] mapGL ℝ γ) z := by
          rw [slash_scaleGL_one]; rfl
    _ = (f ∣[(1 : ℤ)] (TauCeti.scaleGL N * mapGL ℝ γ)) z := by
          rw [SlashAction.slash_mul]
    _ = (f ∣[(1 : ℤ)] (mapGL ℝ (conjScaleSL N hN) * TauCeti.scaleGL N)) z := by
          rw [hmat]
    _ = ((f ∣[(1 : ℤ)] mapGL ℝ (conjScaleSL N hN)) ∣[(1 : ℤ)] TauCeti.scaleGL N) z := by
          rw [SlashAction.slash_mul]
    _ = (f ∣[(1 : ℤ)] conjScaleSL N hN) (TauCeti.scaleGL N • z) := by
          rw [slash_scaleGL_one]; rfl

/-- The weight-`2` modular form `Θ_K(z) · Θ_K(N z)` on `Γ₀(N |D|)`. -/
noncomputable def thetaKProd (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    ModularForm ((Gamma0 (N * D.natAbs)).map (mapGL ℝ)) 2 :=
  let f₀ : ModularForm ((CongruenceSubgroup.Gamma (N * D.natAbs)).map (mapGL ℝ)) 1 :=
    (thetaK hD_fund).restrict gamma_mul_le_gamma1
  let f₁ : ModularForm ((CongruenceSubgroup.Gamma (N * D.natAbs)).map (mapGL ℝ)) 1 :=
    TauCeti.ModularForm.levelRaise N gamma_mul_le_conj_gamma1 (thetaK hD_fund)
  ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp (f₀.mul f₁) fun g hg ↦ by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    have hγN : (N : ℤ) ∣ γ 1 0 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
      exact (dvd_mul_right (N : ℤ) (D.natAbs : ℤ)).trans (by simpa using hγ)
    have hγD : γ ∈ Gamma0 D.natAbs := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
      exact (dvd_mul_left (D.natAbs : ℤ) (N : ℤ)).trans (by simpa using hγ)
    have hγD' : conjScaleSL N hγN ∈ Gamma0 D.natAbs := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
      rw [Nat.cast_mul] at hγ
      exact Int.dvd_ediv_of_mul_dvd hγ
    ext z
    have h0 : (⇑f₀ ∣[(1 : ℤ)] γ) z = chiD hD_fund (γ 1 1 : ℤ) * thetaK hD_fund z := by
      have := congr_fun (thetaK_slash_gamma0 hD_fund hγD) z
      simpa [f₀] using this
    have h1 : (⇑f₁ ∣[(1 : ℤ)] γ) z =
        chiD hD_fund (γ 1 1 : ℤ) * thetaK hD_fund (TauCeti.scaleGL N • z) := by
      have hf1 : (⇑f₁ : ℍ → ℂ) = fun τ ↦ thetaK hD_fund (TauCeti.scaleGL N • τ) := by
        ext τ; exact TauCeti.ModularForm.levelRaise_apply _ _ τ
      rw [hf1, levelRaise_slash_eq (⇑(thetaK hD_fund)) hγN z,
        thetaK_slash_gamma0 hD_fund hγD']
      rfl
    have hchi2 : chiD hD_fund (γ 1 1 : ℤ) * chiD hD_fund (γ 1 1 : ℤ) = 1 := by
      have h1 : ((γ 0 0 : ℤ) : ZMod D.natAbs) * ((γ 1 1 : ℤ) : ZMod D.natAbs) = 1 := by
        have hdet := γ.det_coe
        rw [Matrix.det_fin_two] at hdet
        rw [Gamma0_mem] at hγD
        have := congr_arg (Int.castRingHom (ZMod D.natAbs)) hdet
        simpa [hγD] using this
      have hsq := TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hD_fund (γ 1 1 : ℤ)
      have hne0 : (chiD hD_fund (γ 1 1 : ℤ)) ≠ 0 := by
        intro h0'
        have h1' : (chiD hD_fund (γ 1 1 : ℤ)) * (chiD hD_fund (γ 0 0 : ℤ)) = 1 := by
          rw [← map_mul, ← Int.cast_mul]
          have hmul1 : (((γ 1 1 * γ 0 0 : ℤ) : ZMod D.natAbs)) = 1 := by
            push_cast; rw [mul_comm]; exact h1
          rw [hmul1, map_one]
        rw [h0', zero_mul] at h1'
        exact zero_ne_one h1'
      have hxu : chiD hD_fund (γ 1 1 : ℤ) =
          (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund (γ 1 1 : ℤ) : ℂ) :=
        TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply hD_fund _
      rw [hxu] at hne0 ⊢
      rcases hsq with h0' | h1' | hm1'
      · exact absurd (by simp [h0'] at hne0) id
      · rw [h1']; norm_num
      · rw [hm1']; norm_num
    have hmul := ModularForm.mul_slash (1 : ℤ) (1 : ℤ) (mapGL ℝ γ) (⇑f₀) (⇑f₁)
    have hmul_z := congr_fun hmul z
    simp only [Pi.mul_apply, Pi.smul_apply,
      Matrix.GeneralLinearGroup.val_det_apply, mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.det_coe, abs_one, one_smul] at hmul_z
    rw [show (1 : ℤ) + 1 = 2 by norm_num] at hmul_z
    change ((⇑(f₀.mul f₁) : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ γ) z = (f₀.mul f₁) z
    rw [show (⇑(f₀.mul f₁) : ℍ → ℂ) = ⇑f₀ * ⇑f₁ from rfl, hmul_z]
    change (⇑f₀ ∣[(1 : ℤ)] γ) z * (⇑f₁ ∣[(1 : ℤ)] γ) z = (f₀.mul f₁) z
    rw [h0, h1]
    calc (chiD hD_fund (γ 1 1 : ℤ) * thetaK hD_fund z) *
          (chiD hD_fund (γ 1 1 : ℤ) * thetaK hD_fund (TauCeti.scaleGL N • z))
        = (chiD hD_fund (γ 1 1 : ℤ) * chiD hD_fund (γ 1 1 : ℤ)) *
            (thetaK hD_fund z * thetaK hD_fund (TauCeti.scaleGL N • z)) := by ring
      _ = thetaK hD_fund z * thetaK hD_fund (TauCeti.scaleGL N • z) := by rw [hchi2, one_mul]
      _ = (f₀.mul f₁) z := by
        change thetaK hD_fund z * thetaK hD_fund (TauCeti.scaleGL N • z) =
          (f₀ z) * (f₁ z)
        simp only [f₀, f₁, ModularForm.coe_restrict]
        rw [TauCeti.ModularForm.levelRaise_apply]

theorem coe_thetaKProd (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (z : ℍ) :
    (thetaKProd N hD_fund) z = thetaK hD_fund z * thetaK hD_fund (TauCeti.scaleGL N • z) := by
  have h : ⇑(thetaKProd N hD_fund) =
      ⇑(((thetaK hD_fund).restrict gamma_mul_le_gamma1).mul
        (TauCeti.ModularForm.levelRaise N gamma_mul_le_conj_gamma1 (thetaK hD_fund))) :=
    ModularForm.coe_ofSlashInvariant _ _ _
  rw [congrFun h z]
  change ((thetaK hD_fund).restrict gamma_mul_le_gamma1) z *
    (TauCeti.ModularForm.levelRaise N gamma_mul_le_conj_gamma1 (thetaK hD_fund)) z = _
  rw [ModularForm.coe_restrict, TauCeti.ModularForm.levelRaise_apply]

theorem thetaKProd_slash_eq (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) (z : ℍ) :
    ((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] γ) z =
      ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] γ) z *
        ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] conjScaleSL N hN) (TauCeti.scaleGL N • z) := by
  have hcoe : (⇑(thetaKProd N hD_fund) : ℍ → ℂ) =
      ⇑(thetaK hD_fund) * fun τ ↦ thetaK hD_fund (TauCeti.scaleGL N • τ) := by
    ext τ; exact coe_thetaKProd N hD_fund τ
  have hmul := ModularForm.mul_slash (1 : ℤ) (1 : ℤ) (mapGL ℝ γ)
    (⇑(thetaK hD_fund)) (fun τ ↦ thetaK hD_fund (TauCeti.scaleGL N • τ))
  have hmul_z := congr_fun hmul z
  simp only [Pi.mul_apply, Pi.smul_apply,
    Matrix.GeneralLinearGroup.val_det_apply, mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.det_coe, abs_one, one_smul] at hmul_z
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at hmul_z
  change ((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ γ) z = _
  rw [hcoe, hmul_z]
  change (⇑(thetaK hD_fund) ∣[(1 : ℤ)] γ) z *
      ((fun τ ↦ thetaK hD_fund (TauCeti.scaleGL N • τ)) ∣[(1 : ℤ)] γ) z = _
  rw [levelRaise_slash_eq (⇑(thetaK hD_fund)) hN z]

end ThetaKProd

/-! ## Section 3: `q^{1/|D|}`-expansion of `Θ_K ∣[1] γ` -/

section ThetaKSlash

/-- Constant term of `Θ_K ∣[1] γ` in terms of `A = (γ⁻¹ mod |D|)`. -/
noncomputable def thetaKConstCoeff {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (A : SL(2, ZMod D.natAbs)) : ℂ :=
  ((if A 1 0 = 0 then chiD hD_fund (A 1 1) else 0) +
    chiD hD_fund (A 1 0) * (gaussSum (chiD hD_fund) ZMod.stdAddChar / D.natAbs)) *
    thetaKConstTerm hD_fund

/-- Full `q^{1/|D|}`-Fourier coefficient of `Θ_K ∣[1] γ` at `n : ℕ` in terms of `A = (γ⁻¹ mod |D|)`. -/
noncomputable def thetaKCoeff {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (A : SL(2, ZMod D.natAbs)) (n : ℕ) : ℂ :=
  if n = 0 then thetaKConstCoeff hD_fund A
  else (gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
    ∑ r ∈ n.divisors, localF D.natAbs (chiD hD_fund) A r (n / r)

private lemma chiD_inv_eq {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) :
    (chiD hD_fund)⁻¹ = chiD hD_fund := by
  ext x
  simp only [MulChar.inv_apply]
  have hsq := TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hD_fund x
  have hcoe : chiD hD_fund x =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund x : ℂ) :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply hD_fund x
  rw [hcoe]
  rcases hsq with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

private lemma charWeight_one_chiD {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    charWeight D.natAbs (1 : DirichletCharacter ℂ 1) (chiD hD_fund) =
      GrossTraceLocal.charWeightOne D.natAbs (chiD hD_fund) := by
  ext a
  rw [charWeight_def]
  simp only [GrossTraceLocal.charWeightOne, chiD_inv_eq hD_fund]
  have hdvd : D.natAbs ∣ (a 0).val ↔ a 0 = 0 := by
    constructor
    · intro h
      have hlt : (a 0).val < D.natAbs := ZMod.val_lt (a 0)
      have h0 : (a 0).val = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
      exact (ZMod.val_eq_zero (a 0)).mp h0
    · intro h
      simp [h]
  split_ifs with h1 h2 h2
  · simp [DirichletCharacter.modOne_eq_one']
  · exact absurd (hdvd.mp h1) h2
  · exact absurd (hdvd.mpr h2) h1
  · rfl

private lemma thetaK_slash_constTerm {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (γ : SL(2, ℤ)) :
    (2 * (-2 * ↑Real.pi * Complex.I) / ↑D.natAbs *
        gaussSum (chiD hD_fund)⁻¹ ZMod.stdAddChar)⁻¹ *
      UpperHalfPlane.valueAtInfty (weightedE1 fun a ↦
        GrossTraceLocal.charWeightOne D.natAbs (chiD hD_fund)
          (Matrix.vecMul a ↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) γ⁻¹))) =
      thetaKConstCoeff hD_fund
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) γ⁻¹) := by
  let c_norm : ℂ :=
    (2 * (-2 * ↑Real.pi * Complex.I) / ↑D.natAbs *
      gaussSum (chiD hD_fund)⁻¹ ZMod.stdAddChar)⁻¹
  let E := charE1MF (N := D.natAbs) (1 : DirichletCharacter ℂ 1) (chiD hD_fund) (by simp)
  have hE_trans : ∀ (g : SL(2, ℤ)),
      (weightedE1 fun a ↦ GrossTraceLocal.charWeightOne D.natAbs (chiD hD_fund)
        (Matrix.vecMul a ↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) g⁻¹))) =
      ⇑(ModularForm.translate E (mapGL ℝ g)) := by
    intro g
    have hw : (weightedE1 fun a ↦ GrossTraceLocal.charWeightOne D.natAbs (chiD hD_fund)
        (Matrix.vecMul a ↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) g⁻¹))) =
        weightedE1 (charWeight D.natAbs (1 : DirichletCharacter ℂ 1) (chiD hD_fund)) ∣[(1 : ℤ)] g := by
      rw [weightedE1_slash_apply]
      congr 1; ext a; rw [charWeight_one_chiD hD_fund]
    rw [hw, ← coe_charE1MF (1 : DirichletCharacter ℂ 1) (chiD hD_fund) (by simp)]
    rfl
  have hval : ∀ (g : SL(2, ℤ)),
      UpperHalfPlane.valueAtInfty (weightedE1 fun a ↦ GrossTraceLocal.charWeightOne D.natAbs (chiD hD_fund)
        (Matrix.vecMul a ↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) g⁻¹))) =
      ModularForm.constantTermAt g E := by
    intro g
    rw [hE_trans g, ModularForm.constantTermAt_eq_valueAtInfty]
  rw [hval γ]
  let C_cot : ℂ :=
    (1 * (D.natAbs : ℂ))⁻¹ * ∑ j : ZMod D.natAbs, chiD hD_fund (j.val : ℕ) *
      (↑Real.pi * Complex.cot (↑Real.pi * ((j.val : ℂ) / (1 * (D.natAbs : ℂ)))))
  have hct : ∀ (g : SL(2, ℤ)),
      ModularForm.constantTermAt g E =
        ((if (D.natAbs : ℤ) ∣ g 1 0 then chiD hD_fund (g 0 0 : ℤ) else 0) -
          chiD hD_fund (g 1 0 : ℤ) * (gaussSum (chiD hD_fund) ZMod.stdAddChar / D.natAbs)) * C_cot := by
    intro g
    have h1prim : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
      DirichletCharacter.isPrimitive_one_level_one
    have hχprim : (chiD hD_fund).IsPrimitive :=
      TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD_fund
    have hEE' : ModularForm.constantTermAt g E =
        ModularForm.constantTermAt g
          (charE1MF (1 : DirichletCharacter ℂ 1) (chiD hD_fund) dvd_rfl) := by
      simp only [ModularForm.constantTermAt_eq_valueAtInfty]
      congr 1
      ext τ
      change (⇑E ∣[(1 : ℤ)] g) τ =
        (⇑(charE1MF (1 : DirichletCharacter ℂ 1) (chiD hD_fund) dvd_rfl) ∣[(1 : ℤ)] g) τ
      dsimp only [E]
      rw [coe_charE1MF, coe_charE1MF]
      have h_eq : ∀ (M : ℕ) [NeZero M], M = D.natAbs →
          weightedE1 (charWeight D.natAbs (1 : DirichletCharacter ℂ 1) (chiD hD_fund)) =
            weightedE1 (charWeight M (1 : DirichletCharacter ℂ 1) (chiD hD_fund)) := by
        rintro M _ rfl; rfl
      rw [h_eq (1 * D.natAbs) (one_mul _)]
    rw [hEE', constantTermAt_charE1MF (1 : DirichletCharacter ℂ 1) (chiD hD_fund) h1prim hχprim g]
    have hgs1 : gaussSum (1 : DirichletCharacter ℂ 1) ZMod.stdAddChar = 1 := by
      simp only [gaussSum, Finset.univ_unique, Finset.sum_singleton,
        DirichletCharacter.modOne_eq_one', one_mul]
      exact AddChar.map_zero_eq_one ZMod.stdAddChar
    simp only [DirichletCharacter.modOne_eq_one', one_mul, mul_one, one_dvd, ↓reduceIte,
      chiD_inv_eq hD_fund, hgs1, Nat.cast_one, Int.ediv_one]
    dsimp only [C_cot]
    simp only [one_mul]
    have hsum1 : ∀ (M : ℕ) [NeZero M], M = D.natAbs →
        (∑ x : ZMod M, chiD hD_fund (x.val : ℕ) *
            (↑Real.pi * Complex.cot (↑Real.pi * ((x.val : ℂ) / D.natAbs)))) =
          ∑ x : ZMod D.natAbs, chiD hD_fund (x.val : ℕ) *
            (↑Real.pi * Complex.cot (↑Real.pi * ((x.val : ℂ) / D.natAbs))) := by
      rintro M _ rfl; rfl
    rw [hsum1 (1 * D.natAbs) (one_mul _), sub_mul]
  have hq_ne_one : D.natAbs ≠ 1 := by
    have hodd := RankinSelbergOne.chiD_odd_of_neg hD_neg hD_fund
    intro h1
    have h1' : (chiD hD_fund (-1) : ℂ) = 1 := by
      have : (-1 : ZMod D.natAbs) = 1 := by
        have : Subsingleton (ZMod D.natAbs) := by rw [h1]; infer_instance
        exact Subsingleton.elim _ _
      rw [this, map_one]
    rw [hodd] at h1'
    norm_num at h1'
  have hct1 : c_norm * ModularForm.constantTermAt (1 : SL(2, ℤ)) E = thetaKConstTerm hD_fund := by
    have hth : thetaK hD_fund = c_norm • E := by
      rw [thetaK, normalizedCharE1MF_def]
    have h0 : c_norm * ModularForm.constantTermAt (1 : SL(2, ℤ)) E =
        (qExpansion 1 (thetaK hD_fund)).coeff 0 := by
      rw [ModularForm.constantTermAt_eq_coeff_zero_qExpansionAt, ModularForm.qExpansionAt_one,
        CongruenceSubgroup.strictWidthInfty_Gamma1, hth, FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map D.natAbs) c_norm E,
        PowerSeries.coeff_smul, smul_eq_mul]
    rw [h0, qExpansion_thetaK_coeff_zero hD_neg hD_fund]
    rfl
  have hC : c_norm * C_cot = thetaKConstTerm hD_fund := by
    have h1 := hct (1 : SL(2, ℤ))
    have hχ0 : chiD hD_fund 0 = 0 := by
      have : Nontrivial (ZMod D.natAbs) :=
        ⟨⟨1, 0, fun h ↦ hq_ne_one (ZMod.one_eq_zero_iff.mp h)⟩⟩
      exact MulChar.map_nonunit _ not_isUnit_zero
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_eq, dvd_zero, ↓reduceIte, Int.cast_one, map_one, Int.cast_zero] at h1
    rw [hχ0, zero_mul, sub_zero, one_mul] at h1
    rw [← h1, hct1]
  have hmul_C : c_norm * ModularForm.constantTermAt γ E =
      ((if (D.natAbs : ℤ) ∣ γ 1 0 then chiD hD_fund (γ 0 0 : ℤ) else 0) -
        chiD hD_fund (γ 1 0 : ℤ) * (gaussSum (chiD hD_fund) ZMod.stdAddChar / D.natAbs)) *
        (c_norm * C_cot) := by
    rw [hct γ]; ring
  rw [hmul_C, hC]
  let A := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) γ⁻¹
  have hA10 : A 1 0 = -((γ 1 0 : ℤ) : ZMod D.natAbs) := by
    simp [A, Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hA11 : A 1 1 = ((γ 0 0 : ℤ) : ZMod D.natAbs) := by
    simp [A, Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hdvd : (D.natAbs : ℤ) ∣ γ 1 0 ↔ A 1 0 = 0 := by
    rw [hA10, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hχ10 : -chiD hD_fund (γ 1 0 : ℤ) = chiD hD_fund (A 1 0) := by
    have hodd := RankinSelbergOne.chiD_odd_of_neg hD_neg hD_fund
    have hneg : (-1 : ZMod D.natAbs) * A 1 0 = ((γ 1 0 : ℤ) : ZMod D.natAbs) := by
      rw [hA10]
      ring
    have hval' : chiD hD_fund (γ 1 0 : ℤ) = chiD hD_fund (-1) * chiD hD_fund (A 1 0) := by
      rw [← map_mul, ← hneg]
    rw [hval', hodd]; ring
  have hχ00 : chiD hD_fund (γ 0 0 : ℤ) = chiD hD_fund (A 1 1) := by
    rw [hA11]
  simp only [thetaKConstCoeff, hdvd, hχ00]
  linear_combination (thetaKConstTerm hD_fund * (gaussSum (chiD hD_fund) ZMod.stdAddChar / D.natAbs)) * hχ10

theorem thetaK_slash_hasSum {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (γ : SL(2, ℤ)) (z : ℍ) :
    HasSum
      (fun n : ℕ ↦
        thetaKCoeff hD_fund
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) γ⁻¹) n *
        Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ n)
      (((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] γ) z) := by
  let q := D.natAbs
  let χ := chiD hD_fund
  let A := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) γ⁻¹
  let W : (Fin 2 → ZMod q) → ℂ := fun a ↦ GrossTraceLocal.charWeightOne q χ (Matrix.vecMul a A)
  let c_norm : ℂ :=
    (2 * (-2 * ↑Real.pi * Complex.I) / ↑q * gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹
  let w : ℂ := Function.Periodic.qParam (q : ℝ) (z : ℂ)
  have hw_eq : w = Complex.exp (2 * ↑Real.pi * Complex.I * (z : ℂ) / ↑q) := by
    simp only [w, Function.Periodic.qParam]
    congr 1
  have hslash : ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] γ) z = c_norm * weightedE1 W z := by
    have hdet : 0 < ((mapGL ℝ γ : GL (Fin 2) ℝ).det : ℝ) := by simp
    change ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) z = _
    rw [coe_thetaK, ModularForm.smul_slash_of_det_pos 1 hdet]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    change (weightedE1 (charWeight q (1 : DirichletCharacter ℂ 1) χ) ∣[(1 : ℤ)] γ) z = _
    rw [weightedE1_slash_apply]
    congr 2
    ext a
    rw [charWeight_one_chiD hD_fund]
  have hW_odd : ∀ (r : ℕ) (j : ZMod q),
      W ![(r : ZMod q), j] - W ![-(r : ZMod q), -j] = 2 * W ![(r : ZMod q), j] := by
    intro r j
    have hvec : Matrix.vecMul ![-(r : ZMod q), -j] (A : Matrix (Fin 2) (Fin 2) (ZMod q)) =
        -Matrix.vecMul ![(r : ZMod q), j] (A : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
      ext k; fin_cases k <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
    have hchar_neg : GrossTraceLocal.charWeightOne q χ
          (-Matrix.vecMul ![(r : ZMod q), j] (A : Matrix (Fin 2) (Fin 2) (ZMod q))) =
        -GrossTraceLocal.charWeightOne q χ
          (Matrix.vecMul ![(r : ZMod q), j] (A : Matrix (Fin 2) (Fin 2) (ZMod q))) := by
      simp only [GrossTraceLocal.charWeightOne, Pi.neg_apply, neg_eq_zero]
      split_ifs with h0
      · have hodd := RankinSelbergOne.chiD_odd_of_neg hD_neg hD_fund
        rw [show -(Matrix.vecMul ![(r : ZMod q), j] (A : Matrix (Fin 2) (Fin 2) (ZMod q)) 1) =
          (-1) * Matrix.vecMul ![(r : ZMod q), j] (A : Matrix (Fin 2) (Fin 2) (ZMod q)) 1 by ring,
          map_mul, hodd]
        ring
      · ring
    rw [show W ![-(r : ZMod q), -j] = -W ![(r : ZMod q), j] from by
      simp only [W, hvec, hchar_neg]]
    ring
  have hgs_ne : gaussSum χ ZMod.stdAddChar ≠ 0 := by
    rw [TauTrack.GrossZagier.QuadraticTwistChar.gaussSum_chiD hD_fund hD_neg]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr (NeZero.pos q)))) Complex.I_ne_zero
  have hbase := (hasSum_weightedE1_sub_valueAtInfty W z).mul_left c_norm
  have hbase_simp : HasSum
      (fun p : ℕ+ × ℕ+ ↦
        ((gaussSum χ ZMod.stdAddChar)⁻¹ * localF q χ A p.1.1 p.2.1) * w ^ (p.1.1 * p.2.1))
      (c_norm * weightedE1 W z - thetaKConstCoeff hD_fund A) := by
    rw [mul_sub, thetaK_slash_constTerm hD_neg hD_fund γ] at hbase
    refine hbase.congr_fun fun p ↦ ?_
    rw [← hw_eq]
    have hW_p : ∑ j : ZMod q, (W ![(p.1 : ZMod q), j] - W ![-(p.1 : ZMod q), -j]) *
        ZMod.stdAddChar (((p.2 : ℕ) : ZMod q) * j) =
        2 * localF q χ A p.1 p.2 := by
      simp only [localF, W, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hW_odd p.1 j]
      ring
    rw [hW_p]
    have hc_eq : c_norm * (-2 * ↑Real.pi * Complex.I / ↑q * 2) =
        (gaussSum χ ZMod.stdAddChar)⁻¹ := by
      dsimp only [c_norm, χ]
      rw [chiD_inv_eq hD_fund]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hq0, hpi0, Complex.I_ne_zero, hgs_ne]
    symm
    calc c_norm * ((-2 * ↑Real.pi * Complex.I / ↑q * (2 * localF q χ A p.1 p.2)) *
            w ^ ((p.1 : ℕ) * p.2))
        = ((c_norm * (-2 * ↑Real.pi * Complex.I / ↑q * 2)) * localF q χ A p.1 p.2) *
            w ^ ((p.1 : ℕ) * p.2) := by ring
      _ = ((gaussSum χ ZMod.stdAddChar)⁻¹ * localF q χ A p.1 p.2) *
            w ^ ((p.1 : ℕ) * p.2) := by rw [hc_eq]
  have hsum_anti := HasSum.sum_divisorsAntidiagonal (f := fun r k ↦
    ((gaussSum χ ZMod.stdAddChar)⁻¹ * localF q χ A r k) * w ^ (r * k)) hbase_simp
  have hpos_sum : HasSum
      (fun n : ℕ ↦ thetaKCoeff hD_fund A (n + 1) * w ^ (n + 1))
      (c_norm * weightedE1 W z - thetaKConstCoeff hD_fund A) := by
    have hcomp := (Equiv.pnatEquivNat.symm.hasSum_iff).mpr hsum_anti
    refine hcomp.congr_fun fun n ↦ ?_
    simp only [Equiv.pnatEquivNat, Equiv.coe_fn_symm_mk, Nat.succPNat_coe, Function.comp_apply]
    have hdiv_sum : (∑ x ∈ (n + 1).divisorsAntidiagonal,
        ((gaussSum χ ZMod.stdAddChar)⁻¹ * localF q χ A x.1 x.2) * w ^ (x.1 * x.2)) =
        ((gaussSum χ ZMod.stdAddChar)⁻¹ *
          ∑ r ∈ (n + 1).divisors, localF q χ A r ((n + 1) / r)) * w ^ (n + 1) := by
      have h1 : ∀ x ∈ (n + 1).divisorsAntidiagonal,
          ((gaussSum χ ZMod.stdAddChar)⁻¹ * localF q χ A x.1 x.2) * w ^ (x.1 * x.2) =
          ((gaussSum χ ZMod.stdAddChar)⁻¹ * localF q χ A x.1 x.2) * w ^ (n + 1) := by
        intro x hx
        rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum,
        Nat.sum_divisorsAntidiagonal (f := fun r k ↦ localF q χ A r k)]
    change _ = ∑ x ∈ (n + 1).divisorsAntidiagonal,
        ((gaussSum χ ZMod.stdAddChar)⁻¹ * localF q χ A x.1 x.2) * w ^ (x.1 * x.2)
    rw [hdiv_sum]
    simp only [thetaKCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rfl
  rw [hslash]
  have hfull : HasSum (fun n : ℕ ↦ thetaKCoeff hD_fund A n * w ^ n)
      (c_norm * weightedE1 W z) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : (∑ i ∈ Finset.range 1, thetaKCoeff hD_fund A i * w ^ i) =
        thetaKConstCoeff hD_fund A := by
      simp [thetaKCoeff]
    rw [h0]
    exact hpos_sum
  exact hfull

end ThetaKSlash

/-! ## Section 4: Global trace `q^m`-coefficients and `E1ND` reduction -/

section GlobalTrace

private lemma isFiniteRelIndex_of_le {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    [H.FiniteIndex] : H.IsFiniteRelIndex K :=
  ⟨fun h ↦ Subgroup.FiniteIndex.index_ne_zero
    (by rw [← Subgroup.relIndex_mul_index hle, h, zero_mul])⟩

private lemma isFiniteRelIndex_Gamma0_map' {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    ((Gamma0 M).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 N).map (mapGL ℝ)) :=
  (isFiniteRelIndex_of_le (Gamma0_le_Gamma0_of_dvd hNM)).map (mapGL ℝ)

private lemma inv_mul_natCast_zmod' {N q : ℕ} (hNq : Nat.Coprime N q) :
    (N : ZMod q)⁻¹ * (N : ZMod q) = 1 := by
  have hu : IsUnit (N : ZMod q) := (ZMod.isUnit_iff_coprime N q).mpr hNq
  exact ZMod.inv_mul_of_unit _ hu

private lemma natCast_mul_inv_zmod' {N q : ℕ} (hNq : Nat.Coprime N q) :
    (N : ZMod q) * (N : ZMod q)⁻¹ = 1 := by
  have hu : IsUnit (N : ZMod q) := (ZMod.isUnit_iff_coprime N q).mpr hNq
  exact ZMod.mul_inv_of_unit _ hu

private lemma qParam_norm_lt_one {h : ℝ} (_hh : 0 < h) (z : ℍ) :
    ‖Function.Periodic.qParam h (z : ℂ)‖ < 1 := by
  simp only [Function.Periodic.qParam, Complex.norm_exp, Real.exp_lt_one_iff]
  have him : 0 < (z : ℂ).im := z.im_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hre : (2 * ↑Real.pi * Complex.I * (z : ℂ) / ↑h).re =
      -(2 * Real.pi * (z : ℂ).im / h) := by
    simp [Complex.mul_re, Complex.div_ofReal_re]
    ring
  rw [hre]
  have hpos : 0 < 2 * Real.pi * (z : ℂ).im / h := by positivity
  linarith

private lemma qParam_scaleGL {N : ℕ} [NeZero N] {h : ℝ} (z : ℍ) :
    Function.Periodic.qParam h ((TauCeti.scaleGL N • z : ℍ) : ℂ) =
      Function.Periodic.qParam h (z : ℂ) ^ N := by
  rw [TauCeti.coe_scaleGL_smul, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_natCast_mul]
  congr 1
  ring

private lemma localF_norm_le {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (A : SL(2, ZMod D.natAbs)) (r k : ℕ) :
    ‖localF D.natAbs (chiD hD_fund) A r k‖ ≤ (D.natAbs : ℝ) := by
  simp only [localF]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : ZMod D.natAbs,
        ‖GrossTraceLocal.charWeightOne D.natAbs (chiD hD_fund)
            (![(r : ZMod D.natAbs), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod D.natAbs))) *
          ZMod.stdAddChar ((k : ZMod D.natAbs) * j)‖
      ≤ ∑ _j : ZMod D.natAbs, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        have h1 : ‖GrossTraceLocal.charWeightOne D.natAbs (chiD hD_fund)
            (![(r : ZMod D.natAbs), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod D.natAbs)))‖ ≤ 1 := by
          simp only [GrossTraceLocal.charWeightOne]
          split_ifs
          · have hsq := TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hD_fund
              ((![(r : ZMod D.natAbs), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod D.natAbs))) 1)
            rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
            rcases hsq with h0 | h1' | hm1
            · simp [h0]
            · simp [h1']
            · simp [hm1]
          · simp
        have h2 : ‖ZMod.stdAddChar ((k : ZMod D.natAbs) * j)‖ = 1 := by
          rw [ZMod.stdAddChar_apply, Circle.norm_coe]
        rw [h2, mul_one]
        exact h1
    _ = (D.natAbs : ℝ) := by
        simp [Finset.card_univ, ZMod.card]

private lemma thetaKCoeff_summable_norm {D : ℤ} [NeZero D.natAbs]
    (_hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (A : SL(2, ZMod D.natAbs)) (z : ℍ) :
    Summable (fun n : ℕ ↦
      ‖thetaKCoeff hD_fund A n *
        Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ n‖) := by
  let r : ℝ := ‖Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ)‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hr_lt : r < 1 := qParam_norm_lt_one (Nat.cast_pos.mpr (NeZero.pos D.natAbs)) z
  let C : ℝ := ‖(gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹‖ * (D.natAbs : ℝ) +
    ‖thetaKConstCoeff hD_fund A‖
  have hC : 0 ≤ C := by positivity
  have hbase : Summable (fun n : ℕ ↦ C * ((n : ℝ) + 1) * r ^ n) := by
    have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [r] using hr_lt)
    have hs0 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr_nonneg hr_lt
    have hs := (hs1.add hs0).mul_left C
    refine hs.congr fun n ↦ ?_
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase
  rw [norm_mul, norm_pow]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [thetaKCoeff, ↓reduceIte, pow_zero, mul_one, Nat.cast_zero, zero_add]
    exact le_add_of_nonneg_left (by positivity)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hbd : ‖thetaKCoeff hD_fund A n‖ ≤ C * ((n : ℝ) + 1) := by
      simp only [thetaKCoeff, hn0, ↓reduceIte, norm_mul]
      have hsum : ‖∑ r' ∈ n.divisors, localF D.natAbs (chiD hD_fund) A r' (n / r')‖ ≤
          (n.divisors.card : ℝ) * (D.natAbs : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ r' ∈ n.divisors, ‖localF D.natAbs (chiD hD_fund) A r' (n / r')‖
            ≤ ∑ _r' ∈ n.divisors, (D.natAbs : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ localF_norm_le hD_fund _ _ _
          _ = (n.divisors.card : ℝ) * (D.natAbs : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hcard : (n.divisors.card : ℝ) ≤ (n : ℝ) + 1 := by
        have hle : n.divisors.card ≤ n := by
          calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card (fun d hd ↦ by
                rw [Nat.mem_divisors] at hd
                exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 hpos,
                  Nat.le_of_dvd hpos hd.1⟩)
            _ = n := by simp
        exact_mod_cast hle.trans (Nat.le_succ n)
      calc ‖(gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹‖ *
            ‖∑ r' ∈ n.divisors, localF D.natAbs (chiD hD_fund) A r' (n / r')‖
          ≤ ‖(gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹‖ *
              ((n.divisors.card : ℝ) * (D.natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
        _ ≤ ‖(gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹‖ *
              (((n : ℝ) + 1) * (D.natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)) (norm_nonneg _)
        _ ≤ C * ((n : ℝ) + 1) := by
            have hC0 : ‖(gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹‖ * (D.natAbs : ℝ) ≤ C :=
              le_add_of_nonneg_right (norm_nonneg _)
            calc ‖(gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹‖ * (((n : ℝ) + 1) * (D.natAbs : ℝ))
                = (‖(gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹‖ * (D.natAbs : ℝ)) * ((n : ℝ) + 1) := by ring
              _ ≤ C * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hC0 (by positivity)
    exact mul_le_mul_of_nonneg_right hbd (pow_nonneg hr_nonneg n)

private lemma conjScaleSL_inv_mod {N : ℕ} [NeZero N] {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q)
    {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) (conjScaleSL N hN)⁻¹ =
      conjN N hNq (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) γ⁻¹) := by
  ext i j
  have h10 : ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q) = (N : ZMod q)⁻¹ * (γ 1 0 : ZMod q) := by
    have hmul : (N : ZMod q) * ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q) = (γ 1 0 : ZMod q) := by
      have : ((N : ℤ) * (γ 1 0 / (N : ℤ)) : ℤ) = γ 1 0 := Int.mul_ediv_cancel' hN
      have := congr_arg (Int.castRingHom (ZMod q)) this
      simpa using this
    calc ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q)
        = 1 * ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q) := (one_mul _).symm
      _ = ((N : ZMod q)⁻¹ * (N : ZMod q)) * ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q) := by
          rw [inv_mul_natCast_zmod' hNq]
      _ = (N : ZMod q)⁻¹ * ((N : ZMod q) * ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q)) := by ring
      _ = (N : ZMod q)⁻¹ * (γ 1 0 : ZMod q) := by rw [hmul]
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast]
  simp only [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, eq_intCast, conjN, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [conjScaleSL, h10]

/-- Convolution coefficient of `Θ_K(z) · Θ_K(N z)` at `q^{k/|D|}`. -/
noncomputable def prodCoeff (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (A : SL(2, ZMod D.natAbs)) (k : ℕ) : ℂ :=
  ∑ n₂ ∈ Finset.range (k / N + 1),
    thetaKCoeff hD_fund A (k - N * n₂) * thetaKCoeff hD_fund (conjN N hND A) n₂

private lemma hasSum_mul_scale (N : ℕ) [NeZero N] (a b : ℕ → ℂ)
    (ha : Summable fun n ↦ ‖a n‖) (hb : Summable fun n ↦ ‖b n‖)
    {L₁ L₂ : ℂ} (h₁ : HasSum a L₁) (h₂ : HasSum b L₂) :
    HasSum (fun k : ℕ ↦ ∑ n₂ ∈ Finset.range (k / N + 1), a (k - N * n₂) * b n₂) (L₁ * L₂) := by
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2) :=
    summable_mul_of_summable_norm ha hb
  have hprod : HasSum (fun p : ℕ × ℕ ↦ a p.1 * b p.2) (L₁ * L₂) := by
    rw [← h₁.tsum_eq, ← h₂.tsum_eq, tsum_mul_tsum_of_summable_norm ha hb]
    exact hprod_sum.hasSum
  let e : ((k : ℕ) × ↥(Finset.range (k / N + 1))) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.1 - N * p.2.1, p.2.1)
      invFun := fun q ↦ ⟨q.1 + N * q.2, ⟨q.2, Finset.mem_range.mpr (by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (NeZero.pos N), mul_comm q.2 N]
        exact Nat.le_add_left _ _)⟩⟩
      left_inv := fun ⟨k, ⟨n₂, hn₂⟩⟩ ↦ by
        have hle : N * n₂ ≤ k := by
          have := (Nat.le_div_iff_mul_le (NeZero.pos N)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₂))
          linarith [mul_comm n₂ N]
        ext
        · exact Nat.sub_add_cancel hle
        · rfl
      right_inv := fun ⟨n₁, n₂⟩ ↦ by
        ext <;> simp }
  have hprod_sigma : HasSum
      (fun p : (k : ℕ) × ↥(Finset.range (k / N + 1)) ↦ a (p.1 - N * p.2.1) * b p.2.1)
      (L₁ * L₂) :=
    (e.hasSum_iff).mpr hprod
  have hinner : ∀ k : ℕ, HasSum
      (fun n₂ : ↥(Finset.range (k / N + 1)) ↦ a (k - N * n₂.1) * b n₂.1)
      (∑ n₂ ∈ Finset.range (k / N + 1), a (k - N * n₂) * b n₂) := by
    intro k
    rw [← Finset.sum_attach (Finset.range (k / N + 1)) (fun n₂ ↦ a (k - N * n₂) * b n₂),
      ← Finset.sum_coe_sort_eq_attach]
    exact hasSum_fintype _
  exact hprod_sigma.sigma hinner

private lemma thetaKProd_slash_hasSum (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) (z : ℍ) :
    HasSum
      (fun k : ℕ ↦
        prodCoeff N hD_fund hND
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) γ⁻¹) k *
        Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k)
      (((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] γ) z) := by
  let A := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) γ⁻¹
  let w := Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ)
  have h1 := thetaK_slash_hasSum hD_neg hD_fund γ z
  have h2 := thetaK_slash_hasSum hD_neg hD_fund (conjScaleSL N hN) (TauCeti.scaleGL N • z)
  have h2' : HasSum (fun n₂ : ℕ ↦ thetaKCoeff hD_fund (conjN N hND A) n₂ * w ^ (N * n₂))
      (((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] conjScaleSL N hN) (TauCeti.scaleGL N • z)) := by
    refine h2.congr_fun fun n₂ ↦ ?_
    rw [conjScaleSL_inv_mod hND hN, qParam_scaleGL, ← pow_mul]
  have hs1 : Summable (fun n₁ : ℕ ↦ ‖thetaKCoeff hD_fund A n₁ * w ^ n₁‖) :=
    thetaKCoeff_summable_norm hD_neg hD_fund A z
  have hs2 : Summable (fun n₂ : ℕ ↦ ‖thetaKCoeff hD_fund (conjN N hND A) n₂ * w ^ (N * n₂)‖) := by
    have hs := thetaKCoeff_summable_norm hD_neg hD_fund
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) (conjScaleSL N hN)⁻¹)
      (TauCeti.scaleGL N • z)
    refine hs.congr fun n₂ ↦ ?_
    rw [conjScaleSL_inv_mod hND hN, qParam_scaleGL, ← pow_mul]
  have hmul := hasSum_mul_scale N
    (fun n₁ ↦ thetaKCoeff hD_fund A n₁ * w ^ n₁)
    (fun n₂ ↦ thetaKCoeff hD_fund (conjN N hND A) n₂ * w ^ (N * n₂))
    hs1 hs2 h1 h2'
  rw [← thetaKProd_slash_eq N hD_fund hN z] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [prodCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
  rw [Finset.mem_range] at hn₂
  have hle : N * n₂ ≤ k := by
    have := (Nat.le_div_iff_mul_le (NeZero.pos N)).mp (Nat.lt_succ_iff.mp hn₂)
    linarith [mul_comm n₂ N]
  have hpow : w ^ (k - N * n₂) * w ^ (N * n₂) = w ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc thetaKCoeff hD_fund A (k - N * n₂) * thetaKCoeff hD_fund (conjN N hND A) n₂ * w ^ k
      = thetaKCoeff hD_fund A (k - N * n₂) * thetaKCoeff hD_fund (conjN N hND A) n₂ *
          (w ^ (k - N * n₂) * w ^ (N * n₂)) := by rw [hpow]
    _ = (thetaKCoeff hD_fund A (k - N * n₂) * w ^ (k - N * n₂)) *
          (thetaKCoeff hD_fund (conjN N hND A) n₂ * w ^ (N * n₂)) := by ring

private lemma thetaKProd_slash_borel_invariant (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (z : ℍ) :
    let F : SL(2, ZMod D.natAbs) → ℂ := fun A ↦
      let γ : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND A⁻¹)
      ((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] γ.1⁻¹) z
    ∀ (B : borelSL2 D.natAbs) (A : SL(2, ZMod D.natAbs)), F (B.1 * A) = F A := by
  intro F B A
  dsimp only [F]
  let γ₁ : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND (B.1 * A)⁻¹)
  let γ₂ : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND A⁻¹)
  have hγ₁ : gamma0ModHom N D.natAbs γ₁ = (B.1 * A)⁻¹ :=
    Classical.choose_spec (gamma0ModHom_surjective hND (B.1 * A)⁻¹)
  have hγ₂ : gamma0ModHom N D.natAbs γ₂ = A⁻¹ :=
    Classical.choose_spec (gamma0ModHom_surjective hND A⁻¹)
  have hβ_mem : γ₁.1⁻¹ * γ₂.1 ∈ Gamma0 (N * D.natAbs) := by
    have hmem : γ₁⁻¹ * γ₂ ∈ (Gamma0 (N * D.natAbs)).subgroupOf (Gamma0 N) := by
      rw [Subgroup.mem_subgroupOf, ← gamma0ModHom_mem_borelSL2_iff hND]
      simp only [map_mul, map_inv, hγ₁, hγ₂, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel,
        mul_one]
      exact B.2
    exact hmem
  have hinv_eq : γ₁.1⁻¹ = (γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹ := by group
  rw [hinv_eq]
  change ((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ ((γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹)) z = _
  rw [map_mul, SlashAction.slash_mul]
  have hslash_inv : (⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ (γ₁.1⁻¹ * γ₂.1) =
      ⇑(thetaKProd N hD_fund) :=
    SlashInvariantFormClass.slash_action_eq (thetaKProd N hD_fund) (mapGL ℝ (γ₁.1⁻¹ * γ₂.1))
      (Subgroup.mem_map_of_mem _ hβ_mem)
  rw [hslash_inv]
  rfl

private lemma traceMF_thetaKProd_eq_avg (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs) (z : ℍ) :
    (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKProd N hD_fund)) z =
      ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
        ∑ A : SL(2, ZMod D.natAbs),
          ((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)]
            (Classical.choose (gamma0ModHom_surjective hND A⁻¹)).1⁻¹) z := by
  classical
  have := isFiniteRelIndex_Gamma0_map' (dvd_mul_right N D.natAbs)
  let _ := Fintype.ofFinite (((Gamma0 N).map (mapGL ℝ)) ⧸
    ((Gamma0 (N * D.natAbs)).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ)))
  change (ModularForm.trace ((Gamma0 N).map (mapGL ℝ)) (thetaKProd N hD_fund)) z = _
  rw [ModularForm.coe_trace, Finset.sum_apply]
  refine sum_gamma0_quotient_eq_avg_SL2ZMod hND _
    (thetaKProd_slash_borel_invariant N hD_fund hND z) _ fun γ ↦ ?_
  rw [SlashInvariantForm.quotientFunc_mk]
  let γA : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND (gamma0ModHom N D.natAbs γ)⁻¹⁻¹)
  have hγA : gamma0ModHom N D.natAbs γA = gamma0ModHom N D.natAbs γ := by
    have hsp := Classical.choose_spec (gamma0ModHom_surjective hND (gamma0ModHom N D.natAbs γ)⁻¹⁻¹)
    simpa only [γA, inv_inv] using hsp
  have hβ_mem : γ.1⁻¹ * γA.1 ∈ Gamma0 (N * D.natAbs) := by
    have hmem : γ⁻¹ * γA ∈ (Gamma0 (N * D.natAbs)).subgroupOf (Gamma0 N) := by
      rw [Subgroup.mem_subgroupOf, ← gamma0ModHom_mem_borelSL2_iff hND]
      simp only [map_mul, map_inv, hγA, inv_mul_cancel]
      exact Subgroup.one_mem (borelSL2 D.natAbs)
    exact hmem
  have hinv_eq : γ.1⁻¹ = (γ.1⁻¹ * γA.1) * γA.1⁻¹ := by group
  change ((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] (mapGL ℝ γ.1)⁻¹) z = _
  rw [← map_inv, hinv_eq, map_mul, SlashAction.slash_mul]
  have hslash_inv : (⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ (γ.1⁻¹ * γA.1) =
      ⇑(thetaKProd N hD_fund) :=
    SlashInvariantFormClass.slash_action_eq (thetaKProd N hD_fund) (mapGL ℝ (γ.1⁻¹ * γA.1))
      (Subgroup.mem_map_of_mem _ hβ_mem)
  rw [hslash_inv]
  rfl

private lemma qExpansion_traceMF_thetaKProd_coeff_avg (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs) (m : ℕ) :
    (qExpansion 1
        (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKProd N hD_fund))).coeff m =
      ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
        ∑ A : SL(2, ZMod D.natAbs), prodCoeff N hD_fund hND A (m * D.natAbs) := by
  let f := thetaKProd N hD_fund
  let trf := traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) f
  have hqpos : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (NeZero.pos D.natAbs)
  have hper1 : (1 : ℝ) ∈ Subgroup.strictPeriods ((Gamma0 N).map (mapGL ℝ)) :=
    TauCeti.one_mem_strictPeriods_Gamma0_map N
  have hperq : (D.natAbs : ℝ) ∈ Subgroup.strictPeriods ((Gamma0 N).map (mapGL ℝ)) := by
    have hmem := nsmul_mem hper1 D.natAbs
    simp only [nsmul_eq_mul, mul_one] at hmem
    exact hmem
  have hanaq : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (D.natAbs : ℝ) ⇑trf) 0 :=
    _root_.ModularFormClass.analyticAt_cuspFunction_zero trf hqpos hperq
  have hhas_z : ∀ z : ℍ, HasSum
      (fun k : ℕ ↦
        (((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
          ∑ A : SL(2, ZMod D.natAbs), prodCoeff N hD_fund hND A k) *
        Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k)
      (trf z) := by
    intro z
    have htr_coe := traceMF_thetaKProd_eq_avg N hD_fund hND z
    have hhasA : ∀ A : SL(2, ZMod D.natAbs), HasSum
        (fun k : ℕ ↦ prodCoeff N hD_fund hND A⁻¹ k *
          Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k)
        (((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (Classical.choose (gamma0ModHom_surjective hND A⁻¹)).1⁻¹) z) := by
      intro A
      let γ : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND A⁻¹)
      have hγ : gamma0ModHom N D.natAbs γ = A⁻¹ :=
        Classical.choose_spec (gamma0ModHom_surjective hND A⁻¹)
      have hN_dvd : (N : ℤ) ∣ γ.1⁻¹ 1 0 := by
        have hmem := inv_mem γ.2
        rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
        exact hmem
      have hmod : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) (γ.1⁻¹)⁻¹ = A⁻¹ := by
        rw [inv_inv]
        exact hγ
      have hts := thetaKProd_slash_hasSum N hD_neg hD_fund hND hN_dvd z
      rw [hmod] at hts
      exact hts
    have hsumA : HasSum
        (fun k : ℕ ↦
          (((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
            ∑ A : SL(2, ZMod D.natAbs), prodCoeff N hD_fund hND A⁻¹ k) *
          Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k)
        (trf z) := by
      have h0 := (hasSum_sum (s := (Finset.univ : Finset (SL(2, ZMod D.natAbs)))) fun A _ ↦
        hhasA A).mul_left ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹
      rw [← htr_coe] at h0
      refine h0.congr_fun fun k ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
    refine hsumA.congr_fun fun k ↦ ?_
    have hinv_sum : ∑ A : SL(2, ZMod D.natAbs), prodCoeff N hD_fund hND A⁻¹ k =
        ∑ A : SL(2, ZMod D.natAbs), prodCoeff N hD_fund hND A k :=
      Fintype.sum_equiv (Equiv.inv SL(2, ZMod D.natAbs)) _ _ fun _ ↦ rfl
    rw [hinv_sum]
  -- Compare against `ModularForm.hasSum_qExpansion` at width 1
  let c : ℕ → ℂ := fun k ↦
    if D.natAbs ∣ k then (qExpansion 1 trf).coeff (k / D.natAbs) else 0
  have hhas_qexp : ∀ z : ℍ, HasSum
      (fun k : ℕ ↦ c k * Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k) (trf z) := by
    intro z
    have h1 := ModularForm.hasSum_qExpansion (f := trf) one_pos hper1 z
    have heq : (fun m' : ℕ ↦ (qExpansion 1 trf).coeff m' *
        Function.Periodic.qParam 1 (z : ℂ) ^ m') =
        (fun m' : ℕ ↦ c (D.natAbs * m') *
          Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ (D.natAbs * m')) := by
      ext m'
      have hqp : Function.Periodic.qParam 1 (z : ℂ) ^ m' =
          Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ (D.natAbs * m') := by
        rw [Function.Periodic.qParam, Function.Periodic.qParam,
          ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
        congr 1
        have hq0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
        push_cast
        field_simp [hq0]
      rw [hqp]
      simp only [c, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (NeZero.pos D.natAbs)]
    rw [heq] at h1
    have h0 : ∀ k : ℕ, k ∉ Set.range (fun m' : ℕ ↦ D.natAbs * m') →
        c k * Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k = 0 := by
      intro k hk
      have hnd : ¬ D.natAbs ∣ k := by
        rintro ⟨m', rfl⟩
        exact hk ⟨m', rfl⟩
      simp [c, hnd]
    exact (Function.Injective.hasSum_iff
      (f := fun k : ℕ ↦ c k * Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k)
      (fun a b h ↦ mul_left_cancel₀ (NeZero.ne D.natAbs) h) h0).mp h1
  have huniq := TauCeti.UpperHalfPlane.qExpansion_coeff_unique hqpos hanaq hhas_z (m * D.natAbs)
  have huniq' := TauCeti.UpperHalfPlane.qExpansion_coeff_unique hqpos hanaq hhas_qexp (m * D.natAbs)
  have hceq : c (m * D.natAbs) = (qExpansion 1 trf).coeff m := by
    simp [c, dvd_mul_left, Nat.mul_div_cancel _ (NeZero.pos D.natAbs)]
  rw [← hceq, huniq', ← huniq]

private lemma card_unit_10_SL2 (q : ℕ) [NeZero q] :
    (Finset.univ.filter fun A : SL(2, ZMod q) ↦ IsUnit (A 1 0)).card =
      q ^ 2 * Nat.totient q := by
  have hbij : (Finset.univ.filter fun A : SL(2, ZMod q) ↦ IsUnit (A 1 0)).card =
      Fintype.card ((ZMod q)ˣ × ZMod q × ZMod q) := by
    refine Finset.card_bij
      (fun A hA ↦ ((Finset.mem_filter.mp hA).2.unit, A 0 0, A 1 1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun A₁ hA₁ A₂ hA₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        obtain ⟨hc, ha, hd⟩ := h
        have hc' : A₁ 1 0 = A₂ 1 0 := by
          have := congr_arg Units.val hc
          simpa using this
        have hdet₁ := A₁.det_coe
        have hdet₂ := A₂.det_coe
        rw [Matrix.det_fin_two] at hdet₁ hdet₂
        have hb : A₁ 0 1 = A₂ 0 1 := by
          have h1 : A₁ 0 1 * A₁ 1 0 = A₂ 0 1 * A₂ 1 0 := by linear_combination -hdet₁ + hdet₂ + ha * 0 + hd * 0 + (by rw [ha, hd]; ring : A₁ 0 0 * A₁ 1 1 - A₂ 0 0 * A₂ 1 1 = 0)
          rw [hc'] at h1
          exact (Finset.mem_filter.mp hA₂).2.mul_right_cancel h1
        ext i j
        fin_cases i <;> fin_cases j <;> assumption)
      (fun ⟨c, a, d⟩ _ ↦ by
        let B : SL(2, ZMod q) :=
          ⟨!![a, (a * d - 1) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q); (c : ZMod q), d], by
            rw [Matrix.det_fin_two_of]
            calc a * d - (a * d - 1) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)
                = a * d - (a * d - 1) * (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)) := by ring
              _ = 1 := by rw [Units.inv_mul, mul_one]; ring⟩
        refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [B]⟩, ?_⟩
        ext <;> simp [B])
  rw [hbij, Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  ring

private lemma gaussSum_chiD_sq {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) :
    gaussSum (chiD hD_fund) ZMod.stdAddChar ^ 2 = -(D.natAbs : ℂ) := by
  rw [TauTrack.GrossZagier.QuadraticTwistChar.gaussSum_chiD hD_fund hD_neg, mul_pow, Complex.I_sq]
  have hsq : (Real.sqrt (D.natAbs : ℝ) : ℂ) ^ 2 = (D.natAbs : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hsq]
  ring

private lemma chiD_N_inv {N : ℕ} {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) :
    chiD hD_fund (N : ZMod D.natAbs)⁻¹ = -1 := by
  have hmul : chiD hD_fund (N : ZMod D.natAbs) * chiD hD_fund (N : ZMod D.natAbs)⁻¹ = 1 := by
    have hcop : Nat.Coprime N D.natAbs := by
      rw [← ZMod.isUnit_iff_coprime]
      by_contra hnu
      have h0 := MulChar.map_nonunit (chiD hD_fund) hnu
      rw [hχN] at h0
      norm_num at h0
    rw [← map_mul, natCast_mul_inv_zmod' hcop, map_one]
  rw [hχN] at hmul
  linear_combination -hmul

private lemma thetaKConstCoeff_conjN {N : ℕ} {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) (A : SL(2, ZMod D.natAbs)) :
    thetaKConstCoeff hD_fund (conjN N hND A) =
      ((if A 1 0 = 0 then chiD hD_fund (A 1 1) else 0) -
        chiD hD_fund (A 1 0) * (gaussSum (chiD hD_fund) ZMod.stdAddChar / D.natAbs)) *
        thetaKConstTerm hD_fund := by
  simp only [thetaKConstCoeff, GrossTraceLocal.conjN_apply_10, GrossTraceLocal.conjN_apply_11]
  have hzero : (N : ZMod D.natAbs)⁻¹ * A 1 0 = 0 ↔ A 1 0 = 0 := by
    constructor
    · intro h
      have h1 := congrArg (fun x ↦ (N : ZMod D.natAbs) * x) h
      rw [mul_zero, ← mul_assoc, natCast_mul_inv_zmod' hND, one_mul] at h1
      exact h1
    · intro h; simp [h]
  simp only [hzero, map_mul, chiD_N_inv hD_fund hχN]
  ring

private lemma localF_borel {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ)
    {A : SL(2, ZMod q)} (hA : A 1 0 = 0) (r k : ℕ) :
    localF q χ A r k =
      if q ∣ r then χ (A 1 1) * χ k * gaussSum χ ZMod.stdAddChar else 0 := by
  have hA00 : IsUnit (A 0 0) := by
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨A 1 1, hdet⟩
  have hr_iff : (r : ZMod q) * A 0 0 = 0 ↔ q ∣ r := by
    rw [hA00.mul_left_eq_zero, ZMod.natCast_eq_zero_iff]
  simp only [localF]
  by_cases hqr : q ∣ r
  · simp only [hqr, ↓reduceIte]
    have hr0 : (r : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff r q).mpr hqr
    have hvec : ∀ j : ZMod q,
        GrossTraceLocal.charWeightOne q χ
          (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) =
        χ (A 1 1) * χ j := by
      intro j
      have h0 : (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 = 0 := by
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hr0, hA]
      have h1 : (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 1 =
          j * A 1 1 := by
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hr0]
      simp [GrossTraceLocal.charWeightOne, h0, h1, map_mul, mul_comm]
    simp_rw [hvec, mul_assoc, ← Finset.mul_sum]
    have hshift : (∑ j : ZMod q, χ j * ZMod.stdAddChar ((k : ZMod q) * j)) =
        χ k * gaussSum χ ZMod.stdAddChar := by
      have hs := _root_.gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (k : ZMod q)
      rw [hinv] at hs
      simpa [gaussSum, AddChar.mulShift_apply, mul_comm] using hs
    rw [hshift]
  · simp only [hqr, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 ≠ 0 := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hA, mul_zero, add_zero]
      exact mt hr_iff.mp hqr
    simp [GrossTraceLocal.charWeightOne, h0]

private lemma sl2_split_three_layers {q : ℕ} [NeZero q] [Nontrivial (ZMod q)]
    (f : SL(2, ZMod q) → ℂ)
    (hnonunit : ∀ A : SL(2, ZMod q), A 1 0 ≠ 0 → ¬ IsUnit (A 1 0) → f A = 0) :
    ∑ A : SL(2, ZMod q), f A =
      (∑ A ∈ Finset.univ.filter (fun A : SL(2, ZMod q) ↦ A 1 0 = 0), f A) +
      (∑ A ∈ Finset.univ.filter (fun A : SL(2, ZMod q) ↦ IsUnit (A 1 0)), f A) := by
  have hdisj : Disjoint
      (Finset.univ.filter fun A : SL(2, ZMod q) ↦ A 1 0 = 0)
      (Finset.univ.filter fun A : SL(2, ZMod q) ↦ IsUnit (A 1 0)) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact not_isUnit_zero h2.2
  rw [← Finset.sum_union hdisj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA ↦ ?_
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, not_or] at hA
  exact hnonunit A (fun h0 ↦ hA.1 ⟨Finset.mem_univ _, h0⟩)
    (fun hu ↦ hA.2 ⟨Finset.mem_univ _, hu⟩)

private noncomputable def sl2Unit10Equiv' (q : ℕ) [NeZero q] :
    {A : SL(2, ZMod q) // IsUnit (A 1 0)} ≃ (ZMod q)ˣ × ZMod q × ZMod q where
  toFun A := (A.2.unit, A.1 0 0, A.1 1 1)
  invFun p :=
    ⟨⟨!![p.2.1, (p.2.1 * p.2.2 - 1) * ((p.1⁻¹ : (ZMod q)ˣ) : ZMod q); (p.1 : ZMod q), p.2.2], by
      rw [Matrix.det_fin_two_of]
      calc p.2.1 * p.2.2 - (p.2.1 * p.2.2 - 1) * ((p.1⁻¹ : (ZMod q)ˣ) : ZMod q) * (p.1 : ZMod q)
          = p.2.1 * p.2.2 - (p.2.1 * p.2.2 - 1) * (((p.1⁻¹ : (ZMod q)ˣ) : ZMod q) * (p.1 : ZMod q)) := by ring
        _ = 1 := by rw [Units.inv_mul, mul_one]; ring⟩,
      p.1.isUnit⟩
  left_inv A := by
    ext i j
    have hc : ((A.2.unit : (ZMod q)ˣ) : ZMod q) = A.1 1 0 := rfl
    have hdet := A.1.det_coe
    rw [Matrix.det_fin_two] at hdet
    fin_cases i <;> fin_cases j <;> simp
    calc (A.1 0 0 * A.1 1 1 - 1) * ((A.2.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
        = (A.1 0 1 * A.1 1 0) * ((A.2.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by
            congr 1; linear_combination hdet
      _ = A.1 0 1 * (((A.2.unit : (ZMod q)ˣ) : ZMod q) * ((A.2.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
            rw [hc]; ring
      _ = A.1 0 1 := by rw [Units.mul_inv, mul_one]
  right_inv p := by ext <;> simp

private lemma localF_sl2Unit10' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {A : SL(2, ZMod q)} (hA : IsUnit (A 1 0)) (r k : ℕ) :
    localF q χ A r k =
      χ (-(r : ZMod q) * ((hA.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) *
        ZMod.stdAddChar (-((r * k : ℕ) : ZMod q) * A 0 0 * ((hA.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  let c : (ZMod q)ˣ := hA.unit
  have hc : (c : ZMod q) = A 1 0 := rfl
  let j₀ : ZMod q := -(r : ZMod q) * A 0 0 * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)
  simp only [localF]
  rw [Finset.sum_eq_single j₀]
  · have h0 : (![(r : ZMod q), j₀] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 = 0 := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, j₀, ← hc]
      calc (r : ZMod q) * A 0 0 + -(r : ZMod q) * A 0 0 * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)
          = (r : ZMod q) * A 0 0 - (r : ZMod q) * A 0 0 *
              (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)) := by ring
        _ = 0 := by rw [Units.inv_mul, mul_one, sub_self]
    have h1 : (![(r : ZMod q), j₀] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 1 =
        -(r : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      have hdet := A.det_coe
      rw [Matrix.det_fin_two] at hdet
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, j₀]
      calc (r : ZMod q) * A 0 1 +
            (-(r : ZMod q) * A 0 0 * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) * A 1 1
          = (r : ZMod q) * ((A 0 1 * A 1 0 - A 0 0 * A 1 1) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
              rw [← hc]
              calc (r : ZMod q) * A 0 1 + (-(r : ZMod q) * A 0 0 * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) * A 1 1
                  = (r : ZMod q) * A 0 1 * ((c : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) -
                      (r : ZMod q) * A 0 0 * A 1 1 * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := by
                      rw [Units.mul_inv, mul_one]; ring
                _ = _ := by ring
        _ = -(r : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := by
              rw [show A 0 1 * A 1 0 - A 0 0 * A 1 1 = -1 by linear_combination -hdet]; ring
    simp only [GrossTraceLocal.charWeightOne, h0, ↓reduceIte, h1]
    congr 2
    push_cast
    simp only [j₀]
    ring
  · intro j _ hj
    have hne : (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 ≠ 0 := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro hz
      apply hj
      have hmul := congrArg (fun x ↦ x * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) hz
      simp only [zero_mul, add_mul, mul_assoc, ← hc, Units.mul_inv, mul_one] at hmul
      linear_combination hmul
    simp [GrossTraceLocal.charWeightOne, hne]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

private lemma nontrivial_ZMod_of_neg_fund {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) : Nontrivial (ZMod D.natAbs) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 : D.natAbs = 1 := ZMod.one_eq_zero_iff.mp h
  have hodd := RankinSelbergOne.chiD_odd_of_neg hD_neg hD_fund
  have h1' : (chiD hD_fund (-1) : ℂ) = 1 := by
    have : Subsingleton (ZMod D.natAbs) := by rw [h1]; infer_instance
    rw [Subsingleton.elim (-1 : ZMod D.natAbs) 1, map_one]
  rw [hodd] at h1'
  norm_num at h1'

private lemma card_borelSL2_filter (q : ℕ) [NeZero q] :
    (Finset.univ.filter (fun A : SL(2, ZMod q) ↦ A 1 0 = 0)).card = q * Nat.totient q := by
  classical
  let _ := Fintype.ofFinite (borelSL2 q)
  rw [← GrossTraceLocal.card_borelSL2 q, Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun A hA ↦ ⟨A, (GrossTraceLocal.mem_borelSL2_iff A).mpr
    (Finset.mem_filter.mp hA).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun B _ ↦ ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (GrossTraceLocal.mem_borelSL2_iff B.1).mp B.2⟩, rfl⟩)

private lemma chiD_unit_sq {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    {u : ZMod D.natAbs} (hu : IsUnit u) : chiD hD_fund u ^ 2 = 1 := by
  have hsq := TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hD_fund u
  have hne : chiD hD_fund u ≠ 0 := by
    obtain ⟨v, rfl⟩ := hu
    intro h0
    have h1 := congrArg (· * chiD hD_fund (v⁻¹ : (ZMod D.natAbs)ˣ)) h0
    rw [zero_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at h1
    exact absurd h1 one_ne_zero
  have hcoe : chiD hD_fund u =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund u : ℂ) :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply hD_fund u
  rw [hcoe] at hne ⊢
  rcases hsq with h0 | h1 | hm1
  · exact absurd (by simp [h0]) hne
  · simp [h1]
  · simp [hm1]

private lemma avg_thetaKConstCoeff_mul_conjN (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) :
    ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
      ∑ A : SL(2, ZMod D.natAbs),
        thetaKConstCoeff hD_fund A * thetaKConstCoeff hD_fund (conjN N hND A) =
      2 * thetaKConstTerm hD_fund ^ 2 := by
  have : Nontrivial (ZMod D.natAbs) := nontrivial_ZMod_of_neg_fund hD_neg hD_fund
  have hsplit := sl2_split_three_layers (fun A : SL(2, ZMod D.natAbs) ↦
    thetaKConstCoeff hD_fund A * thetaKConstCoeff hD_fund (conjN N hND A)) (fun A h0 hnu ↦ by
    have hχ0 : chiD hD_fund (A 1 0) = 0 := MulChar.map_nonunit _ hnu
    simp [thetaKConstCoeff, h0, hχ0])
  have hL1 : ∑ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ A 1 0 = 0),
      thetaKConstCoeff hD_fund A * thetaKConstCoeff hD_fund (conjN N hND A) =
      (D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ) * thetaKConstTerm hD_fund ^ 2 := by
    have hterm : ∀ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ A 1 0 = 0),
        thetaKConstCoeff hD_fund A * thetaKConstCoeff hD_fund (conjN N hND A) =
          thetaKConstTerm hD_fund ^ 2 := by
      intro A hA
      have h0 : A 1 0 = 0 := (Finset.mem_filter.mp hA).2
      have hA11 : IsUnit (A 1 1) := by
        have hdet := A.det_coe
        rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
        exact isUnit_iff_exists_inv.mpr ⟨A 0 0, by rw [mul_comm]; exact hdet⟩
      have hχ0 : chiD hD_fund 0 = 0 := MulChar.map_nonunit _ not_isUnit_zero
      rw [thetaKConstCoeff_conjN hD_fund hND hχN A]
      simp only [thetaKConstCoeff, h0, ↓reduceIte, hχ0, zero_mul, add_zero, sub_zero]
      have hsq : chiD hD_fund (A 1 1) * chiD hD_fund (A 1 1) = 1 := by
        rw [← sq]; exact chiD_unit_sq hD_fund hA11
      calc (chiD hD_fund (A 1 1) * thetaKConstTerm hD_fund) *
            (chiD hD_fund (A 1 1) * thetaKConstTerm hD_fund)
          = (chiD hD_fund (A 1 1) * chiD hD_fund (A 1 1)) * thetaKConstTerm hD_fund ^ 2 := by ring
        _ = thetaKConstTerm hD_fund ^ 2 := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_borelSL2_filter, nsmul_eq_mul,
      Nat.cast_mul]
  have hL2 : ∑ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ IsUnit (A 1 0)),
      thetaKConstCoeff hD_fund A * thetaKConstCoeff hD_fund (conjN N hND A) =
      (D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ) * thetaKConstTerm hD_fund ^ 2 := by
    have hterm : ∀ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ IsUnit (A 1 0)),
        thetaKConstCoeff hD_fund A * thetaKConstCoeff hD_fund (conjN N hND A) =
          (D.natAbs : ℂ)⁻¹ * thetaKConstTerm hD_fund ^ 2 := by
      intro A hA
      have hu : IsUnit (A 1 0) := (Finset.mem_filter.mp hA).2
      have hne : A 1 0 ≠ 0 := hu.ne_zero
      rw [thetaKConstCoeff_conjN hD_fund hND hχN A]
      simp only [thetaKConstCoeff, hne, ↓reduceIte, zero_add, zero_sub]
      have hsq := chiD_unit_sq hD_fund hu
      have hgs := gaussSum_chiD_sq hD_neg hD_fund
      have hq0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
      calc (chiD hD_fund (A 1 0) * (gaussSum (chiD hD_fund) ZMod.stdAddChar / ↑D.natAbs) *
              thetaKConstTerm hD_fund) *
            (-(chiD hD_fund (A 1 0) * (gaussSum (chiD hD_fund) ZMod.stdAddChar / ↑D.natAbs)) *
              thetaKConstTerm hD_fund)
          = -(chiD hD_fund (A 1 0) ^ 2) * (gaussSum (chiD hD_fund) ZMod.stdAddChar ^ 2) /
              (D.natAbs : ℂ) ^ 2 * thetaKConstTerm hD_fund ^ 2 := by ring
        _ = -1 * (-(D.natAbs : ℂ)) / (D.natAbs : ℂ) ^ 2 * thetaKConstTerm hD_fund ^ 2 := by
            rw [hsq, hgs]
        _ = (D.natAbs : ℂ)⁻¹ * thetaKConstTerm hD_fund ^ 2 := by field_simp [hq0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_unit_10_SL2, nsmul_eq_mul]
    push_cast
    have hq0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
    field_simp [hq0]
  have hne : (D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ) ≠ 0 := by
    have hq_pos : 0 < D.natAbs := NeZero.pos D.natAbs
    have htot_pos : 0 < Nat.totient D.natAbs := Nat.totient_pos.mpr hq_pos
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq_pos.ne') (Nat.cast_ne_zero.mpr htot_pos.ne')
  calc ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
        ∑ A : SL(2, ZMod D.natAbs),
          thetaKConstCoeff hD_fund A * thetaKConstCoeff hD_fund (conjN N hND A)
      = ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
          ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ)) * (2 * thetaKConstTerm hD_fund ^ 2) := by
          rw [hsplit, hL1, hL2]; ring
    _ = 2 * thetaKConstTerm hD_fund ^ 2 := by rw [inv_mul_cancel₀ hne, one_mul]

private lemma avg_thetaKCoeff_mul_constCoeff (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) {M : ℕ} (hM : 0 < M) :
    ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
      ∑ A : SL(2, ZMod D.natAbs),
        thetaKCoeff hD_fund A (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND A) =
      2 * thetaKConstTerm hD_fund * rK hD_fund M := by
  have : Nontrivial (ZMod D.natAbs) := nontrivial_ZMod_of_neg_fund hD_neg hD_fund
  have hprim : (chiD hD_fund).IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD_fund
  have hgs_ne : gaussSum (chiD hD_fund) ZMod.stdAddChar ≠ 0 := by
    rw [TauTrack.GrossZagier.QuadraticTwistChar.gaussSum_chiD hD_fund hD_neg]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr (NeZero.pos D.natAbs)))) Complex.I_ne_zero
  have hMq0 : M * D.natAbs ≠ 0 := Nat.mul_ne_zero hM.ne' (NeZero.ne D.natAbs)
  have hsplit := sl2_split_three_layers (fun A : SL(2, ZMod D.natAbs) ↦
    thetaKCoeff hD_fund A (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND A)) (fun A h0 hnu ↦ by
    rw [thetaKConstCoeff_conjN hD_fund hND hχN A]
    have hχ0 : chiD hD_fund (A 1 0) = 0 := MulChar.map_nonunit _ hnu
    simp [h0, hχ0])
  have hL1 : ∑ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ A 1 0 = 0),
      thetaKCoeff hD_fund A (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND A) =
      (D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ) *
        (thetaKConstTerm hD_fund * rK hD_fund M) := by
    have hterm : ∀ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ A 1 0 = 0),
        thetaKCoeff hD_fund A (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND A) =
          thetaKConstTerm hD_fund * rK hD_fund M := by
      intro A hA
      have h0 : A 1 0 = 0 := (Finset.mem_filter.mp hA).2
      have hA11 : IsUnit (A 1 1) := by
        have hdet := A.det_coe
        rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
        exact isUnit_iff_exists_inv.mpr ⟨A 0 0, by rw [mul_comm]; exact hdet⟩
      have hth : thetaKCoeff hD_fund A (M * D.natAbs) =
          chiD hD_fund (A 1 1) * rK hD_fund M := by
        simp only [thetaKCoeff, hMq0, ↓reduceIte]
        have hsum_r : ∑ r ∈ (M * D.natAbs).divisors,
            localF D.natAbs (chiD hD_fund) A r ((M * D.natAbs) / r) =
            chiD hD_fund (A 1 1) * gaussSum (chiD hD_fund) ZMod.stdAddChar *
              rK hD_fund M := by
          have hloc : ∀ r ∈ (M * D.natAbs).divisors,
              localF D.natAbs (chiD hD_fund) A r ((M * D.natAbs) / r) =
                if D.natAbs ∣ r then
                  chiD hD_fund (A 1 1) * chiD hD_fund ((M * D.natAbs) / r) *
                    gaussSum (chiD hD_fund) ZMod.stdAddChar
                else 0 := fun r _ ↦
            localF_borel hprim (chiD_inv_eq hD_fund) h0 r ((M * D.natAbs) / r)
          rw [Finset.sum_congr rfl hloc, ← Finset.sum_filter]
          have hbij : ∑ r ∈ (M * D.natAbs).divisors.filter (fun r ↦ D.natAbs ∣ r),
                chiD hD_fund (A 1 1) * chiD hD_fund ((M * D.natAbs) / r) *
                  gaussSum (chiD hD_fund) ZMod.stdAddChar =
              ∑ d ∈ M.divisors,
                chiD hD_fund (A 1 1) * chiD hD_fund (M / d) *
                  gaussSum (chiD hD_fund) ZMod.stdAddChar := by
            refine Finset.sum_bij (fun r hr ↦ r / D.natAbs) ?_ ?_ ?_ ?_
            · intro r hr
              rw [Finset.mem_filter, Nat.mem_divisors] at hr
              obtain ⟨⟨hr_dvd, _⟩, hqr⟩ := hr
              rw [Nat.mem_divisors]
              refine ⟨?_, hM.ne'⟩
              obtain ⟨d, rfl⟩ := hqr
              rw [Nat.mul_div_cancel_left _ (NeZero.pos D.natAbs)]
              exact Nat.dvd_of_mul_dvd_mul_right (NeZero.pos D.natAbs) (by simpa [mul_comm] using hr_dvd)
            · intro r₁ hr₁ r₂ hr₂ h
              rw [Finset.mem_filter] at hr₁ hr₂
              obtain ⟨k₁, rfl⟩ := hr₁.2
              obtain ⟨k₂, rfl⟩ := hr₂.2
              simp only [Nat.mul_div_cancel_left _ (NeZero.pos D.natAbs)] at h
              rw [h]
            · intro d hd
              rw [Nat.mem_divisors] at hd
              refine ⟨D.natAbs * d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hMq0⟩,
                dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ (NeZero.pos D.natAbs)⟩
              simpa [mul_comm] using Nat.mul_dvd_mul_left D.natAbs hd.1
            · intro r hr
              rw [Finset.mem_filter] at hr
              obtain ⟨d, rfl⟩ := hr.2
              rw [Nat.mul_div_cancel_left _ (NeZero.pos D.natAbs), mul_comm D.natAbs d,
                Nat.mul_div_mul_right _ _ (NeZero.pos D.natAbs)]
          rw [hbij]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          have hrk : (∑ d ∈ M.divisors, chiD hD_fund (M / d)) = rK hD_fund M := by
            simp only [RankinSelbergOne.rK]
            exact Finset.sum_bij (fun d _ ↦ M / d)
              (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hM.ne'⟩)
              (fun d₁ hd₁ d₂ hd₂ h ↦ by
                have h1 := Nat.mem_divisors.mp hd₁
                have h2 := Nat.mem_divisors.mp hd₂
                have := congrArg (fun x ↦ M / x) h
                simpa [Nat.div_div_self h1.1 hM.ne', Nat.div_div_self h2.1 hM.ne'] using this)
              (fun d hd ↦ ⟨M / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hM.ne'⟩,
                Nat.div_div_self (Nat.mem_divisors.mp hd).1 hM.ne'⟩)
              (fun _ _ ↦ rfl)
          rw [hrk]
          ring
        rw [hsum_r]
        field_simp [hgs_ne]
      have hχ0 : chiD hD_fund 0 = 0 := MulChar.map_nonunit _ not_isUnit_zero
      rw [hth, thetaKConstCoeff_conjN hD_fund hND hχN A]
      simp only [h0, ↓reduceIte, hχ0, zero_mul, sub_zero]
      have hsq : chiD hD_fund (A 1 1) * chiD hD_fund (A 1 1) = 1 := by
        rw [← sq]; exact chiD_unit_sq hD_fund hA11
      calc (chiD hD_fund (A 1 1) * rK hD_fund M) *
            (chiD hD_fund (A 1 1) * thetaKConstTerm hD_fund)
          = (chiD hD_fund (A 1 1) * chiD hD_fund (A 1 1)) *
              (thetaKConstTerm hD_fund * rK hD_fund M) := by ring
        _ = thetaKConstTerm hD_fund * rK hD_fund M := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_borelSL2_filter, nsmul_eq_mul,
      Nat.cast_mul]
  have hL2 : ∑ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ IsUnit (A 1 0)),
      thetaKCoeff hD_fund A (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND A) =
      (D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ) *
        (thetaKConstTerm hD_fund * rK hD_fund M) := by
    have hterm : ∀ A ∈ Finset.univ.filter (fun A : SL(2, ZMod D.natAbs) ↦ IsUnit (A 1 0)),
        thetaKCoeff hD_fund A (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND A) =
          (D.natAbs : ℂ)⁻¹ * (thetaKConstTerm hD_fund * rK hD_fund M) := by
      intro A hA
      have hu : IsUnit (A 1 0) := (Finset.mem_filter.mp hA).2
      have hne : A 1 0 ≠ 0 := hu.ne_zero
      have hodd := RankinSelbergOne.chiD_odd_of_neg hD_neg hD_fund
      have hχcinv : chiD hD_fund ((hu.unit⁻¹ : (ZMod D.natAbs)ˣ) : ZMod D.natAbs) =
          chiD hD_fund (A 1 0) := by
        have hmul : chiD hD_fund (A 1 0) *
            chiD hD_fund ((hu.unit⁻¹ : (ZMod D.natAbs)ˣ) : ZMod D.natAbs) = 1 := by
          rw [← map_mul]
          change chiD hD_fund ((hu.unit : ZMod D.natAbs) * (hu.unit⁻¹ : (ZMod D.natAbs)ˣ)) = 1
          rw [Units.mul_inv, map_one]
        have hsq := chiD_unit_sq hD_fund hu
        linear_combination hmul * chiD hD_fund (A 1 0) - hsq * chiD hD_fund ((hu.unit⁻¹ : (ZMod D.natAbs)ˣ) : ZMod D.natAbs)
      have hth : thetaKCoeff hD_fund A (M * D.natAbs) =
          (gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
            (-(chiD hD_fund (A 1 0))) * rK hD_fund M := by
        simp only [thetaKCoeff, hMq0, ↓reduceIte]
        have hloc : ∀ r ∈ (M * D.natAbs).divisors,
            localF D.natAbs (chiD hD_fund) A r ((M * D.natAbs) / r) =
              -(chiD hD_fund r) * chiD hD_fund (A 1 0) := by
          intro r hr
          rw [localF_sl2Unit10' (chiD hD_fund) hu r ((M * D.natAbs) / r)]
          have hrk : r * ((M * D.natAbs) / r) = M * D.natAbs :=
            Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1
          have hstd0 : ZMod.stdAddChar
              (-((r * ((M * D.natAbs) / r) : ℕ) : ZMod D.natAbs) * A 0 0 *
                ((hu.unit⁻¹ : (ZMod D.natAbs)ˣ) : ZMod D.natAbs)) = 1 := by
            rw [hrk, Nat.cast_mul, ZMod.natCast_self, mul_zero, neg_zero, zero_mul, zero_mul,
              AddChar.map_zero_eq_one]
          rw [hstd0, mul_one, show -(r : ZMod D.natAbs) * ((hu.unit⁻¹ : (ZMod D.natAbs)ˣ) : ZMod D.natAbs) =
              (-1) * (r : ZMod D.natAbs) * ((hu.unit⁻¹ : (ZMod D.natAbs)ˣ) : ZMod D.natAbs) by ring,
            map_mul, map_mul, hodd, hχcinv]
          ring
        rw [Finset.sum_congr rfl hloc, ← Finset.sum_mul]
        have hrk : (∑ r ∈ (M * D.natAbs).divisors, -(chiD hD_fund r)) = -rK hD_fund M := by
          rw [Finset.sum_neg_distrib]
          congr 1
          exact rK_mul_natAbs hD_fund hM
        rw [hrk]
        ring
      rw [hth, thetaKConstCoeff_conjN hD_fund hND hχN A]
      simp only [hne, ↓reduceIte, zero_sub]
      have hsq := chiD_unit_sq hD_fund hu
      have hq0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
      calc ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ * -chiD hD_fund (A 1 0) * rK hD_fund M) *
            (-(chiD hD_fund (A 1 0) * (gaussSum (chiD hD_fund) ZMod.stdAddChar / ↑D.natAbs)) *
              thetaKConstTerm hD_fund)
          = ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ * gaussSum (chiD hD_fund) ZMod.stdAddChar) *
              (chiD hD_fund (A 1 0) ^ 2) * (D.natAbs : ℂ)⁻¹ *
              (thetaKConstTerm hD_fund * rK hD_fund M) := by ring
        _ = 1 * 1 * (D.natAbs : ℂ)⁻¹ * (thetaKConstTerm hD_fund * rK hD_fund M) := by
            rw [inv_mul_cancel₀ hgs_ne, hsq]
        _ = (D.natAbs : ℂ)⁻¹ * (thetaKConstTerm hD_fund * rK hD_fund M) := by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_unit_10_SL2, nsmul_eq_mul]
    push_cast
    have hq0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
    calc (D.natAbs : ℂ) ^ 2 * (Nat.totient D.natAbs : ℂ) *
          ((D.natAbs : ℂ)⁻¹ * (thetaKConstTerm hD_fund * rK hD_fund M))
        = (D.natAbs : ℂ) * ((D.natAbs : ℂ) * (D.natAbs : ℂ)⁻¹) * (Nat.totient D.natAbs : ℂ) *
            (thetaKConstTerm hD_fund * rK hD_fund M) := by ring
      _ = (D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ) *
            (thetaKConstTerm hD_fund * rK hD_fund M) := by
          rw [mul_inv_cancel₀ hq0, mul_one]
  have hne : (D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ) ≠ 0 := by
    have hq_pos : 0 < D.natAbs := NeZero.pos D.natAbs
    have htot_pos : 0 < Nat.totient D.natAbs := Nat.totient_pos.mpr hq_pos
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq_pos.ne') (Nat.cast_ne_zero.mpr htot_pos.ne')
  calc ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
        ∑ A : SL(2, ZMod D.natAbs),
          thetaKCoeff hD_fund A (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND A)
      = ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
          ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ)) *
          (2 * thetaKConstTerm hD_fund * rK hD_fund M) := by
          rw [hsplit, hL1, hL2]; ring
    _ = 2 * thetaKConstTerm hD_fund * rK hD_fund M := by rw [inv_mul_cancel₀ hne, one_mul]

private lemma avg_thetaKConstCoeff_mul_thetaKCoeff_conjN (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) {M : ℕ} (hM : 0 < M) :
    ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
      ∑ A : SL(2, ZMod D.natAbs),
        thetaKConstCoeff hD_fund A * thetaKCoeff hD_fund (conjN N hND A) (M * D.natAbs) =
      2 * thetaKConstTerm hD_fund * rK hD_fund M := by
  let e := GrossTraceLocal.conjNMulEquiv N hND
  have hre : ∑ A : SL(2, ZMod D.natAbs),
        thetaKConstCoeff hD_fund A * thetaKCoeff hD_fund (conjN N hND A) (M * D.natAbs) =
      ∑ B : SL(2, ZMod D.natAbs),
        thetaKCoeff hD_fund B (M * D.natAbs) * thetaKConstCoeff hD_fund (conjN N hND B) := by
    rw [← Equiv.sum_comp e.symm.toEquiv]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    change thetaKConstCoeff hD_fund (e.symm B) *
        thetaKCoeff hD_fund (conjN N hND (e.symm B)) (M * D.natAbs) = _
    have hBe : conjN N hND (e.symm B) = B := e.apply_symm_apply B
    have hsymm : thetaKConstCoeff hD_fund (e.symm B) = thetaKConstCoeff hD_fund (conjN N hND B) := by
      have h10 : (e.symm B) 1 0 = (N : ZMod D.natAbs) * B 1 0 := rfl
      have h11 : (e.symm B) 1 1 = B 1 1 := rfl
      have hzero : (N : ZMod D.natAbs) * B 1 0 = 0 ↔ B 1 0 = 0 := by
        constructor
        · intro h
          have h1 := congrArg (fun x ↦ (N : ZMod D.natAbs)⁻¹ * x) h
          rw [mul_zero, ← mul_assoc, inv_mul_natCast_zmod' hND, one_mul] at h1
          exact h1
        · intro h; simp [h]
      rw [thetaKConstCoeff_conjN hD_fund hND hχN B]
      simp only [thetaKConstCoeff, h10, h11, hzero, map_mul, hχN]
      ring
    rw [hBe, hsymm, mul_comm]
  rw [hre]
  exact avg_thetaKCoeff_mul_constCoeff N hD_neg hD_fund hND hχN hM

/-- **Main global trace theorem (Gross 1987, Prop. 8.3)**:
for `N ≥ 1` and `D < 0` fundamental with `gcd(N, |D|) = 1` and `χ_D(N) = -1`,
the `q^m`-coefficient of `tr_{N|D|→N}(Θ_K · V_N Θ_K)` equals `GrossTraceLocal.grossTraceRHS N hD_fund m`. -/
theorem qExpansion_traceMF_thetaKProd_coeff (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) (m : ℕ) :
    (qExpansion 1
        (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKProd N hD_fund))).coeff m =
      grossTraceRHS N hD_fund m := by
  rw [qExpansion_traceMF_thetaKProd_coeff_avg N hD_neg hD_fund hND m]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [zero_mul, prodCoeff, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.mul_zero, Nat.sub_zero, thetaKCoeff, ↓reduceIte, grossTraceRHS]
    exact avg_thetaKConstCoeff_mul_conjN N hD_neg hD_fund hND hχN
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hq_pos : 0 < D.natAbs := NeZero.pos D.natAbs
    simp only [grossTraceRHS, hm0, ↓reduceIte]
    -- Expand `prodCoeff` and pull `∑ A` inside `∑ n₂`, keeping the prefactor outside `Finset.sum`
    simp_rw [prodCoeff]
    rw [Finset.sum_comm, Finset.mul_sum]
    have h0mem : 0 ∈ Finset.range (m * D.natAbs / N + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    rw [← Finset.add_sum_erase _ _ h0mem]
    have ht0 : ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
        ∑ A : SL(2, ZMod D.natAbs),
          thetaKCoeff hD_fund A (m * D.natAbs - N * 0) *
            thetaKCoeff hD_fund (conjN N hND A) 0 =
        2 * thetaKConstTerm hD_fund * rK hD_fund m := by
      simp only [Nat.mul_zero, Nat.sub_zero, thetaKCoeff, ↓reduceIte]
      exact avg_thetaKCoeff_mul_constCoeff N hD_neg hD_fund hND hχN hm_pos
    rw [ht0]
    -- Helper for any interior term `1 ≤ n₂`, `N * n₂ < m * D.natAbs`
    have hinter : ∀ n₂ : ℕ, 0 < n₂ → N * n₂ < m * D.natAbs →
        ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
          ∑ A : SL(2, ZMod D.natAbs),
            thetaKCoeff hD_fund A (m * D.natAbs - N * n₂) *
              thetaKCoeff hD_fund (conjN N hND A) n₂ =
          ∑ S ∈ (GrossGenus.primeDiscrsOf hD_fund).powerset.filter
              (fun S ↦ ∀ P ∈ S, GrossTraceLocal.primeOfPrimeDiscr P ∣ m * D.natAbs - N * n₂),
            if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
              let D₁ := ∏ P ∈ S, P
              let D₂ := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ S, Q
              letI : NeZero D₁.natAbs :=
                GrossGenus.neZero_natAbs_of_isFundamentalDiscr
                  (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
              letI : NeZero D₂.natAbs :=
                GrossGenus.neZero_natAbs_of_isFundamentalDiscr
                  (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
              chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS) (-N : ℤ) *
                GrossGenus.rGenus D₁ D₂
                  (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
                  (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
                  (m * D.natAbs - N * n₂) *
                GrossGenus.rGenus D₁ D₂
                  (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
                  (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₂
            else 0 := by
      intro n₂ hn₂ hlt
      have hn₁_pos : 0 < m * D.natAbs - N * n₂ := Nat.sub_pos_of_lt hlt
      have hn₁0 : m * D.natAbs - N * n₂ ≠ 0 := hn₁_pos.ne'
      have hn₂0 : n₂ ≠ 0 := hn₂.ne'
      simp only [thetaKCoeff, hn₁0, hn₂0, ↓reduceIte]
      have hgs2 : (gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
          (gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ =
          (gaussSum (chiD hD_fund) ZMod.stdAddChar ^ 2)⁻¹ := by
        rw [sq, mul_inv]
      have hsum_swap : ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
            ∑ A : SL(2, ZMod D.natAbs),
              ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
                ∑ r₁ ∈ (m * D.natAbs - N * n₂).divisors,
                  localF D.natAbs (chiD hD_fund) A r₁ ((m * D.natAbs - N * n₂) / r₁)) *
              ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
                ∑ r₂ ∈ n₂.divisors, localF D.natAbs (chiD hD_fund) (conjN N hND A) r₂ (n₂ / r₂)) =
          ∑ r₁ ∈ (m * D.natAbs - N * n₂).divisors, ∑ r₂ ∈ n₂.divisors,
            GrossTraceLocal.localTraceSum D.natAbs (chiD hD_fund) N hND r₁
              ((m * D.natAbs - N * n₂) / r₁) r₂ (n₂ / r₂) := by
        have hA_eq : ∀ A : SL(2, ZMod D.natAbs),
            ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
              ∑ r₁ ∈ (m * D.natAbs - N * n₂).divisors,
                localF D.natAbs (chiD hD_fund) A r₁ ((m * D.natAbs - N * n₂) / r₁)) *
            ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
              ∑ r₂ ∈ n₂.divisors, localF D.natAbs (chiD hD_fund) (conjN N hND A) r₂ (n₂ / r₂)) =
            ∑ r₁ ∈ (m * D.natAbs - N * n₂).divisors, ∑ r₂ ∈ n₂.divisors,
              ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
                localF D.natAbs (chiD hD_fund) A r₁ ((m * D.natAbs - N * n₂) / r₁)) *
              ((gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
                localF D.natAbs (chiD hD_fund) (conjN N hND A) r₂ (n₂ / r₂)) := by
          intro A
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          rw [Finset.mul_sum]
        simp_rw [hA_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        simp only [GrossTraceLocal.localTraceSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        have hgs_eq : (gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ *
            (gaussSum (chiD hD_fund) ZMod.stdAddChar)⁻¹ =
            (gaussSum (chiD hD_fund) ZMod.stdAddChar ^ 2)⁻¹ := by rw [sq, mul_inv]
        rw [mul_inv]
        linear_combination (localF D.natAbs (chiD hD_fund) A r₁ ((m * D.natAbs - N * n₂) / r₁) *
          localF D.natAbs (chiD hD_fund) (conjN N hND A) r₂ (n₂ / r₂) *
          ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹) * hgs_eq
      rw [hsum_swap]
      exact GrossTraceLocal.sum_divisors_localTraceSum_eq_grossTraceInterior N hD_fund hND
        hn₁_pos hn₂ (Nat.sub_add_cancel hlt.le)
    by_cases hNm : N ∣ m
    · simp only [hNm, ↓reduceIte]
      have hmul_eq : N * (m * D.natAbs / N) = m * D.natAbs := by
        obtain ⟨k, rfl⟩ := hNm
        rw [mul_assoc, Nat.mul_div_cancel_left _ (NeZero.pos N), ← mul_assoc]
      have hNm_mem : m * D.natAbs / N ∈ (Finset.range (m * D.natAbs / N + 1)).erase 0 := by
        rw [Finset.mem_erase, Finset.mem_range]
        refine ⟨?_, Nat.lt_succ_self _⟩
        have h1 : 1 ≤ m / N := Nat.div_pos (Nat.le_of_dvd hm_pos hNm) (NeZero.pos N)
        have h2 : m * D.natAbs / N = (m / N) * D.natAbs := by
          obtain ⟨k, rfl⟩ := hNm
          rw [mul_assoc, Nat.mul_div_cancel_left _ (NeZero.pos N),
            Nat.mul_div_cancel_left _ (NeZero.pos N)]
        rw [h2]
        exact (Nat.mul_pos h1 hq_pos).ne'
      rw [← Finset.add_sum_erase _ _ hNm_mem]
      have htop : ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
          ∑ A : SL(2, ZMod D.natAbs),
            thetaKCoeff hD_fund A (m * D.natAbs - N * (m * D.natAbs / N)) *
              thetaKCoeff hD_fund (conjN N hND A) (m * D.natAbs / N) =
          2 * thetaKConstTerm hD_fund * rK hD_fund (m / N) := by
        have hdiv : m * D.natAbs / N = (m / N) * D.natAbs := by
          obtain ⟨k, rfl⟩ := hNm
          rw [mul_assoc, Nat.mul_div_cancel_left _ (NeZero.pos N),
            Nat.mul_div_cancel_left _ (NeZero.pos N)]
        have hmul_eq : N * (m * D.natAbs / N) = m * D.natAbs := by
          rw [hdiv, ← mul_assoc, Nat.mul_div_cancel' hNm]
        rw [hmul_eq, Nat.sub_self, hdiv]
        simp only [thetaKCoeff, ↓reduceIte]
        exact avg_thetaKConstCoeff_mul_thetaKCoeff_conjN N hD_neg hD_fund hND hχN
          (Nat.div_pos (Nat.le_of_dvd hm_pos hNm) (NeZero.pos N))
      rw [htop]
      have hmid : ∑ n₂ ∈ ((Finset.range (m * D.natAbs / N + 1)).erase 0).erase (m * D.natAbs / N),
            ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
              ∑ A : SL(2, ZMod D.natAbs),
                thetaKCoeff hD_fund A (m * D.natAbs - N * n₂) *
                  thetaKCoeff hD_fund (conjN N hND A) n₂ =
          grossTraceInterior N hD_fund m := by
        rw [grossTraceInterior]
        refine Finset.sum_bij (fun n₂ _ ↦ m * D.natAbs - N * n₂) ?_ ?_ ?_ ?_
        · intro n₂ hn₂
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hn₂
          obtain ⟨hne_top, hne0, hlt⟩ := hn₂
          have hle : n₂ ≤ m * D.natAbs / N := Nat.lt_succ_iff.mp hlt
          have hlt' : n₂ < m * D.natAbs / N := lt_of_le_of_ne hle hne_top
          have hN_lt : N * n₂ < m * D.natAbs := by
            calc N * n₂ < N * (m * D.natAbs / N) := Nat.mul_lt_mul_of_pos_left hlt' (NeZero.pos N)
              _ = m * D.natAbs := hmul_eq
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, Nat.sub_le_sub_left (Nat.mul_pos (NeZero.pos N) (Nat.pos_of_ne_zero hne0)) _⟩, ?_⟩
          rw [Nat.sub_sub_self hN_lt.le]
          exact dvd_mul_right N n₂
        · intro a₁ ha₁ a₂ ha₂ h
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at ha₁ ha₂
          have h1 : N * a₁ ≤ m * D.natAbs := by
            calc N * a₁ ≤ N * (m * D.natAbs / N) := Nat.mul_le_mul_left N (Nat.lt_succ_iff.mp ha₁.2.2)
              _ = m * D.natAbs := hmul_eq
          have h2 : N * a₂ ≤ m * D.natAbs := by
            calc N * a₂ ≤ N * (m * D.natAbs / N) := Nat.mul_le_mul_left N (Nat.lt_succ_iff.mp ha₂.2.2)
              _ = m * D.natAbs := hmul_eq
          exact Nat.mul_left_cancel (NeZero.pos N) (by omega)
        · intro n₁ hn₁
          rw [Finset.mem_filter, Finset.mem_Icc] at hn₁
          obtain ⟨⟨hn₁_ge, hn₁_le⟩, hdvd⟩ := hn₁
          let n₂ := (m * D.natAbs - n₁) / N
          have hN_n₂ : N * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hdvd
          have hpos_mq : 0 < m * D.natAbs := Nat.mul_pos hm_pos hq_pos
          have hn₂_pos : 0 < n₂ := by
            by_contra h0
            have h0' : n₂ = 0 := Nat.eq_zero_of_not_pos h0
            rw [h0', mul_zero] at hN_n₂
            have hlt_n₁ : n₁ < m * D.natAbs := Nat.lt_of_le_of_lt hn₁_le (Nat.sub_lt hpos_mq one_pos)
            exact (Nat.sub_pos_of_lt hlt_n₁).ne' hN_n₂.symm
          have hn₂_lt : n₂ < m * D.natAbs / N := by
            have hlt_mul : N * n₂ < m * D.natAbs := by
              rw [hN_n₂]
              exact Nat.sub_lt (Nat.mul_pos hm_pos hq_pos) hn₁_ge
            rw [← hmul_eq] at hlt_mul
            exact Nat.lt_of_mul_lt_mul_left hlt_mul
          have hn₂_lt' : n₂ < m * D.natAbs / N + 1 := Nat.lt_succ_of_lt hn₂_lt
          refine ⟨n₂, Finset.mem_erase.mpr ⟨hn₂_lt.ne, Finset.mem_erase.mpr ⟨hn₂_pos.ne',
            Finset.mem_range.mpr hn₂_lt'⟩⟩, ?_⟩
          rw [hN_n₂]
          omega
        · intro n₂ hn₂
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hn₂
          obtain ⟨hne_top, hne0, hlt⟩ := hn₂
          have hlt' : n₂ < m * D.natAbs / N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne_top
          have hN_lt : N * n₂ < m * D.natAbs := by
            calc N * n₂ < N * (m * D.natAbs / N) := Nat.mul_lt_mul_of_pos_left hlt' (NeZero.pos N)
              _ = m * D.natAbs := hmul_eq
          have hn₂_eq : (m * D.natAbs - (m * D.natAbs - N * n₂)) / N = n₂ := by
            rw [Nat.sub_sub_self hN_lt.le, Nat.mul_div_cancel_left _ (NeZero.pos N)]
          rw [hinter n₂ (Nat.pos_of_ne_zero hne0) hN_lt, hn₂_eq]
      rw [hmid]
      ring
    · simp only [hNm, ↓reduceIte, add_zero]
      have hnot_dvd : ¬ N ∣ m * D.natAbs := fun hd ↦
        hNm (hND.dvd_of_dvd_mul_right hd)
      have hmid : ∑ n₂ ∈ (Finset.range (m * D.natAbs / N + 1)).erase 0,
            ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ *
              ∑ A : SL(2, ZMod D.natAbs),
                thetaKCoeff hD_fund A (m * D.natAbs - N * n₂) *
                  thetaKCoeff hD_fund (conjN N hND A) n₂ =
          grossTraceInterior N hD_fund m := by
        rw [grossTraceInterior]
        refine Finset.sum_bij (fun n₂ _ ↦ m * D.natAbs - N * n₂) ?_ ?_ ?_ ?_
        · intro n₂ hn₂
          rw [Finset.mem_erase, Finset.mem_range] at hn₂
          obtain ⟨hne0, hlt⟩ := hn₂
          have hle : N * n₂ ≤ m * D.natAbs := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le (NeZero.pos N)).mp (Nat.lt_succ_iff.mp hlt)
          have hne_eq : N * n₂ ≠ m * D.natAbs := fun heq ↦
            hnot_dvd ⟨n₂, heq.symm⟩
          have hN_lt : N * n₂ < m * D.natAbs := lt_of_le_of_ne hle hne_eq
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, Nat.sub_le_sub_left (Nat.mul_pos (NeZero.pos N) (Nat.pos_of_ne_zero hne0)) _⟩, ?_⟩
          rw [Nat.sub_sub_self hN_lt.le]
          exact dvd_mul_right N n₂
        · intro a₁ ha₁ a₂ ha₂ h
          rw [Finset.mem_erase, Finset.mem_range] at ha₁ ha₂
          have h1 : N * a₁ ≤ m * D.natAbs := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le (NeZero.pos N)).mp (Nat.lt_succ_iff.mp ha₁.2)
          have h2 : N * a₂ ≤ m * D.natAbs := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le (NeZero.pos N)).mp (Nat.lt_succ_iff.mp ha₂.2)
          exact Nat.mul_left_cancel (NeZero.pos N) (by omega)
        · intro n₁ hn₁
          rw [Finset.mem_filter, Finset.mem_Icc] at hn₁
          obtain ⟨⟨hn₁_ge, hn₁_le⟩, hdvd⟩ := hn₁
          let n₂ := (m * D.natAbs - n₁) / N
          have hN_n₂ : N * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hdvd
          have hn₂_pos : 0 < n₂ := by
            by_contra h0
            have h0' : n₂ = 0 := Nat.eq_zero_of_not_pos h0
            rw [h0', mul_zero] at hN_n₂
            have hpos_mq : 0 < m * D.natAbs := Nat.mul_pos hm_pos hq_pos
            have hlt_n₁ : n₁ < m * D.natAbs := Nat.lt_of_le_of_lt hn₁_le (Nat.sub_lt hpos_mq one_pos)
            exact (Nat.sub_pos_of_lt hlt_n₁).ne' hN_n₂.symm
          have hn₂_le : n₂ ≤ m * D.natAbs / N := by
            rw [Nat.le_div_iff_mul_le (NeZero.pos N), mul_comm]
            rw [hN_n₂]
            exact Nat.sub_le _ _
          refine ⟨n₂, Finset.mem_erase.mpr ⟨hn₂_pos.ne', Finset.mem_range.mpr (Nat.lt_succ_of_le hn₂_le)⟩, ?_⟩
          rw [hN_n₂]
          omega
        · intro n₂ hn₂
          rw [Finset.mem_erase, Finset.mem_range] at hn₂
          obtain ⟨hne0, hlt⟩ := hn₂
          have hle : N * n₂ ≤ m * D.natAbs := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le (NeZero.pos N)).mp (Nat.lt_succ_iff.mp hlt)
          have hne_eq : N * n₂ ≠ m * D.natAbs := fun heq ↦
            hnot_dvd ⟨n₂, heq.symm⟩
          have hN_lt : N * n₂ < m * D.natAbs := lt_of_le_of_ne hle hne_eq
          have hn₂_eq : (m * D.natAbs - (m * D.natAbs - N * n₂)) / N = n₂ := by
            rw [Nat.sub_sub_self hN_lt.le, Nat.mul_div_cancel_left _ (NeZero.pos N)]
          rw [hinter n₂ (Nat.pos_of_ne_zero hne0) hN_lt, hn₂_eq]
      rw [hmid]

/-! ### `thetaKE1Prod` reduction for prime `p` and `N = 32` -/

private lemma traceMF_restrict_Gamma0_eq {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N)
    {D : ℤ} [NeZero D.natAbs] (hND : Nat.Coprime N D.natAbs)
    (f : ModularForm ((Gamma0 (d * D.natAbs)).map (mapGL ℝ)) 2) :
    traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs)
        (f.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (Nat.mul_dvd_mul_right hd D.natAbs)))) =
      (traceMF d (d * D.natAbs) (dvd_mul_right d D.natAbs) f).restrict
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hd)) := by
  have hd_cop : Nat.Coprime d D.natAbs := hND.coprime_dvd_left hd
  have := isFiniteRelIndex_Gamma0_map' (dvd_mul_right N D.natAbs)
  have := isFiniteRelIndex_Gamma0_map' (dvd_mul_right d D.natAbs)
  let _ := Fintype.ofFinite (((Gamma0 N).map (mapGL ℝ)) ⧸
    ((Gamma0 (N * D.natAbs)).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ)))
  let _ := Fintype.ofFinite (((Gamma0 d).map (mapGL ℝ)) ⧸
    ((Gamma0 (d * D.natAbs)).map (mapGL ℝ)).subgroupOf ((Gamma0 d).map (mapGL ℝ)))
  ext z
  rw [ModularForm.coe_restrict]
  change (ModularForm.trace ((Gamma0 N).map (mapGL ℝ)) _) z =
    (ModularForm.trace ((Gamma0 d).map (mapGL ℝ)) f) z
  rw [ModularForm.coe_trace, ModularForm.coe_trace, Finset.sum_apply, Finset.sum_apply]
  let F : SL(2, ZMod D.natAbs) → ℂ := fun A ↦
    let γ : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND A⁻¹)
    ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ.1⁻¹) z
  have hF_left : ∀ (B : borelSL2 D.natAbs) (A : SL(2, ZMod D.natAbs)), F (B.1 * A) = F A := by
    intro B A
    dsimp only [F]
    let γ₁ : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND (B.1 * A)⁻¹)
    let γ₂ : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND A⁻¹)
    have hγ₁ : gamma0ModHom N D.natAbs γ₁ = (B.1 * A)⁻¹ :=
      Classical.choose_spec (gamma0ModHom_surjective hND (B.1 * A)⁻¹)
    have hγ₂ : gamma0ModHom N D.natAbs γ₂ = A⁻¹ :=
      Classical.choose_spec (gamma0ModHom_surjective hND A⁻¹)
    have hβ_mem : γ₁.1⁻¹ * γ₂.1 ∈ Gamma0 (d * D.natAbs) := by
      have h1 : γ₁.1⁻¹ * γ₂.1 ∈ Gamma0 N := Subgroup.mul_mem (Gamma0 N) (inv_mem γ₁.2) γ₂.2
      have hmem : (⟨γ₁.1⁻¹ * γ₂.1, h1⟩ : Gamma0 N) ∈ (Gamma0 (N * D.natAbs)).subgroupOf (Gamma0 N) := by
        rw [Subgroup.mem_subgroupOf, ← gamma0ModHom_mem_borelSL2_iff hND]
        simp only [gamma0ModHom_apply, map_mul, map_inv]
        change (gamma0ModHom N D.natAbs γ₁)⁻¹ * gamma0ModHom N D.natAbs γ₂ ∈ borelSL2 D.natAbs
        rw [hγ₁, hγ₂, inv_inv]
        simp [mul_assoc]
      exact Gamma0_le_Gamma0_of_dvd (Nat.mul_dvd_mul_right hd D.natAbs) hmem
    have hinv_eq : γ₁.1⁻¹ = (γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹ := by group
    rw [hinv_eq]
    change ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ ((γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹)) z = _
    rw [map_mul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f (mapGL ℝ (γ₁.1⁻¹ * γ₂.1))
        (Subgroup.mem_map_of_mem _ hβ_mem)]
    rfl
  have h1 : (∑ coset : ((Gamma0 N).map (mapGL ℝ)) ⧸
      ((Gamma0 (N * D.natAbs)).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ)),
      (SlashInvariantForm.quotientFunc
        (f.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd
          (Nat.mul_dvd_mul_right hd D.natAbs)))).toSlashInvariantForm coset) z) =
      ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ * ∑ A : SL(2, ZMod D.natAbs), F A := by
    refine sum_gamma0_quotient_eq_avg_SL2ZMod hND F hF_left _ fun γ ↦ ?_
    rw [SlashInvariantForm.quotientFunc_mk]
    dsimp only [F]
    let γA : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND (gamma0ModHom N D.natAbs γ)⁻¹⁻¹)
    have hγA : gamma0ModHom N D.natAbs γA = gamma0ModHom N D.natAbs γ := by
      simpa only [γA, inv_inv] using Classical.choose_spec
        (gamma0ModHom_surjective hND (gamma0ModHom N D.natAbs γ)⁻¹⁻¹)
    have hβ_mem : γ.1⁻¹ * γA.1 ∈ Gamma0 (d * D.natAbs) := by
      have hmem : γ⁻¹ * γA ∈ (Gamma0 (N * D.natAbs)).subgroupOf (Gamma0 N) := by
        rw [Subgroup.mem_subgroupOf, ← gamma0ModHom_mem_borelSL2_iff hND]
        simp only [map_mul, map_inv, hγA, inv_mul_cancel]
        exact one_mem _
      exact Gamma0_le_Gamma0_of_dvd (Nat.mul_dvd_mul_right hd D.natAbs) hmem
    have hinv_eq : γ.1⁻¹ = (γ.1⁻¹ * γA.1) * γA.1⁻¹ := by group
    change ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (mapGL ℝ γ.1)⁻¹) z = _
    rw [← map_inv, hinv_eq, map_mul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f (mapGL ℝ (γ.1⁻¹ * γA.1))
        (Subgroup.mem_map_of_mem _ hβ_mem)]
    rfl
  have h2 : (∑ coset : ((Gamma0 d).map (mapGL ℝ)) ⧸
      ((Gamma0 (d * D.natAbs)).map (mapGL ℝ)).subgroupOf ((Gamma0 d).map (mapGL ℝ)),
      (SlashInvariantForm.quotientFunc f.toSlashInvariantForm coset) z) =
      ((D.natAbs : ℂ) * (Nat.totient D.natAbs : ℂ))⁻¹ * ∑ A : SL(2, ZMod D.natAbs), F A := by
    refine sum_gamma0_quotient_eq_avg_SL2ZMod hd_cop F hF_left _ fun γ ↦ ?_
    rw [SlashInvariantForm.quotientFunc_mk]
    dsimp only [F]
    let γA : Gamma0 N := Classical.choose (gamma0ModHom_surjective hND (gamma0ModHom d D.natAbs γ)⁻¹⁻¹)
    have hγA : gamma0ModHom N D.natAbs γA = gamma0ModHom d D.natAbs γ := by
      simpa only [γA, inv_inv] using Classical.choose_spec
        (gamma0ModHom_surjective hND (gamma0ModHom d D.natAbs γ)⁻¹⁻¹)
    have hβ_mem : γ.1⁻¹ * γA.1 ∈ Gamma0 (d * D.natAbs) := by
      have h1' : γ.1⁻¹ * γA.1 ∈ Gamma0 d :=
        Subgroup.mul_mem (Gamma0 d) (inv_mem γ.2) (Gamma0_le_Gamma0_of_dvd hd γA.2)
      have hmem : (⟨γ.1⁻¹ * γA.1, h1'⟩ : Gamma0 d) ∈ (Gamma0 (d * D.natAbs)).subgroupOf (Gamma0 d) := by
        rw [Subgroup.mem_subgroupOf, ← gamma0ModHom_mem_borelSL2_iff hd_cop]
        simp only [gamma0ModHom_apply, map_mul, map_inv]
        change (gamma0ModHom d D.natAbs γ)⁻¹ * gamma0ModHom N D.natAbs γA ∈ borelSL2 D.natAbs
        rw [hγA, inv_mul_cancel]
        exact one_mem _
      exact hmem
    have hinv_eq : γ.1⁻¹ = (γ.1⁻¹ * γA.1) * γA.1⁻¹ := by group
    change ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (mapGL ℝ γ.1)⁻¹) z = _
    rw [← map_inv, hinv_eq, map_mul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f (mapGL ℝ (γ.1⁻¹ * γA.1))
        (Subgroup.mem_map_of_mem _ hβ_mem)]
    rfl
  exact h1.trans h2.symm

private lemma thetaKE1Prod_eq_prime {p : ℕ} (hp : p.Prime) [NeZero p]
    {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) :
    thetaKE1Prod p hD_fund =
      (p : ℂ) • thetaKProd p hD_fund +
        (-(chiD hD_fund p)) •
          (thetaKProd 1 hD_fund).restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by simp : 1 * D.natAbs ∣ p * D.natAbs))) := by
  ext z
  rw [coe_thetaKE1Prod, E1ND_apply]
  let g : ℕ → ℂ := fun t ↦
    if ht : t ∣ p then
      letI : NeZero (p / t) := ⟨Nat.div_pos (Nat.le_of_dvd hp.pos ht)
        (Nat.pos_of_dvd_of_pos ht hp.pos) |>.ne'⟩
      ↑(ArithmeticFunction.moebius t) * chiD hD_fund t * ↑(p / t) *
        thetaK hD_fund (TauCeti.scaleGL (p / t) • z)
    else 0
  have hsum : (∑ t ∈ p.divisors.attach,
        ↑(ArithmeticFunction.moebius t.1) * chiD hD_fund t.1 * ↑(p / t.1) *
          thetaK hD_fund (TauCeti.scaleGL (p / t.1) • z)) =
      g 1 + g p := by
    have h1 : (∑ t ∈ p.divisors.attach,
        ↑(ArithmeticFunction.moebius t.1) * chiD hD_fund t.1 * ↑(p / t.1) *
          thetaK hD_fund (TauCeti.scaleGL (p / t.1) • z)) =
        ∑ t ∈ p.divisors, g t := by
      rw [← Finset.sum_attach p.divisors g]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht : t.1 ∣ p := (Nat.mem_divisors.mp t.2).1
      simp only [g, dite_eq_left_of_eq_true (eq_true ht)]
    rw [h1, Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
  rw [hsum]
  simp only [g, dite_eq_left_of_eq_true (eq_true (one_dvd p)),
    dite_eq_left_of_eq_true (eq_true (dvd_refl p)),
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_one, Int.cast_neg, Nat.cast_one, map_one, Nat.div_one, Nat.div_self hp.pos]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ModularForm.coe_restrict, coe_thetaKProd]
  have hsc1 : (TauCeti.scaleGL 1 • z : ℍ) = z := by
    have h1 : TauCeti.scaleGL 1 = 1 := Units.ext (by simp)
    rw [h1, one_smul]
  rw [hsc1]
  ring

/-- For prime `p` with `gcd(p, |D|) = 1`, the `t = p` term in `E1ND` traces to `M₂(Γ(1)) = 0`,
leaving `tr(Θ_K · E_{1,p,D}) = p · tr(Θ_K · V_p Θ_K)`. -/
theorem traceMF_thetaKE1Prod_eq_prime {p : ℕ} (hp : p.Prime) [NeZero p]
    {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (hND : Nat.Coprime p D.natAbs) :
    traceMF p (p * D.natAbs) (dvd_mul_right p D.natAbs) (thetaKE1Prod p hD_fund) =
      (p : ℂ) • traceMF p (p * D.natAbs) (dvd_mul_right p D.natAbs) (thetaKProd p hD_fund) := by
  have := isFiniteRelIndex_Gamma0_map' (dvd_mul_right p D.natAbs)
  have := isFiniteRelIndex_Gamma0_map' (dvd_mul_right 1 D.natAbs)
  rw [thetaKE1Prod_eq_prime hp hD_fund]
  dsimp only [traceMF]
  rw [← ModularForm.traceₗ_apply, map_add, map_smul, map_smul,
    ModularForm.traceₗ_apply, ModularForm.traceₗ_apply]
  have h0 : traceMF p (p * D.natAbs) (dvd_mul_right p D.natAbs)
      ((thetaKProd 1 hD_fund).restrict
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by simp : 1 * D.natAbs ∣ p * D.natAbs)))) = 0 := by
    rw [traceMF_restrict_Gamma0_eq (one_dvd p) hND (thetaKProd 1 hD_fund)]
    have htr1 : traceMF 1 (1 * D.natAbs) (dvd_mul_right 1 D.natAbs) (thetaKProd 1 hD_fund) = 0 := by
      have hle : (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range ≤ (Gamma0 1).map (mapGL ℝ) := by
        rintro _ ⟨γ, rfl⟩
        exact Subgroup.mem_map_of_mem _ (by simp)
      have hres : ((traceMF 1 (1 * D.natAbs) (dvd_mul_right 1 D.natAbs)
          (thetaKProd 1 hD_fund)).restrict hle) = 0 :=
        rank_zero_iff_forall_zero.mp _root_.ModularForm.levelOne_weight_two_rank_zero
          ((traceMF 1 (1 * D.natAbs) (dvd_mul_right 1 D.natAbs)
            (thetaKProd 1 hD_fund)).restrict hle)
      ext z
      have hz := congrArg
        (fun f : ModularForm (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range 2 ↦ f z) hres
      simpa using hz
    rw [htr1]
    ext z
    simp
  dsimp only [traceMF] at h0
  rw [h0, smul_zero, add_zero]

/-- For `N = 32` with `Odd |D|`, `tr(Θ_K · E_{1,32,D}) = 32 · tr(Θ_K · V_32 Θ_K) + g|_{Γ₀(32)}`
with `g : M₂(Γ₀(16))`. -/
theorem traceMF_thetaKE1Prod_eq_32 {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hD_odd : Nat.Coprime 32 D.natAbs) :
    ∃ g : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2,
      traceMF 32 (32 * D.natAbs) (dvd_mul_right 32 D.natAbs) (thetaKE1Prod 32 hD_fund) =
        (32 : ℂ) • traceMF 32 (32 * D.natAbs) (dvd_mul_right 32 D.natAbs) (thetaKProd 32 hD_fund) +
          g.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by norm_num : 16 ∣ 32))) := by
  have := isFiniteRelIndex_Gamma0_map' (dvd_mul_right 32 D.natAbs)
  have := isFiniteRelIndex_Gamma0_map' (dvd_mul_right 16 D.natAbs)
  have hprod : thetaKE1Prod 32 hD_fund =
      (32 : ℂ) • thetaKProd 32 hD_fund +
        (-16 * chiD hD_fund 2) •
          (thetaKProd 16 hD_fund).restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd
              (Nat.mul_dvd_mul_right (by norm_num : 16 ∣ 32) D.natAbs))) := by
    ext z
    rw [coe_thetaKE1Prod, E1ND_apply]
    let g32 : ℕ → ℂ := fun t ↦
      if ht : t ∣ 32 then
        letI : NeZero (32 / t) := ⟨Nat.div_pos (Nat.le_of_dvd (by norm_num) ht)
          (Nat.pos_of_dvd_of_pos ht (by norm_num)) |>.ne'⟩
        ↑(ArithmeticFunction.moebius t) * chiD hD_fund t * ↑(32 / t) *
          thetaK hD_fund (TauCeti.scaleGL (32 / t) • z)
      else 0
    have hsum : (∑ t ∈ (32 : ℕ).divisors.attach,
          ↑(ArithmeticFunction.moebius t.1) * chiD hD_fund t.1 * ↑(32 / t.1) *
            thetaK hD_fund (TauCeti.scaleGL (32 / t.1) • z)) =
        32 * thetaK hD_fund (TauCeti.scaleGL 32 • z) +
          (-16 * chiD hD_fund 2) * thetaK hD_fund (TauCeti.scaleGL 16 • z) := by
      have h1 : (∑ t ∈ (32 : ℕ).divisors.attach,
          ↑(ArithmeticFunction.moebius t.1) * chiD hD_fund t.1 * ↑(32 / t.1) *
            thetaK hD_fund (TauCeti.scaleGL (32 / t.1) • z)) =
          ∑ t ∈ (32 : ℕ).divisors, g32 t := by
        rw [← Finset.sum_attach (32 : ℕ).divisors g32]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have ht : t.1 ∣ 32 := (Nat.mem_divisors.mp t.2).1
        simp only [g32, dite_eq_left_of_eq_true (eq_true ht)]
      rw [h1, show (32 : ℕ).divisors = {1, 2, 4, 8, 16, 32} by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have hm4 : ArithmeticFunction.moebius 4 = 0 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
          ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
        simp
      have hm8 : ArithmeticFunction.moebius 8 = 0 := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
          ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
        simp
      have hm16 : ArithmeticFunction.moebius 16 = 0 := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num,
          ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
        simp
      have hm32 : ArithmeticFunction.moebius 32 = 0 := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num,
          ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
        simp
      have hm2 : ArithmeticFunction.moebius 2 = -1 :=
        ArithmeticFunction.moebius_apply_prime Nat.prime_two
      have hg1 : g32 1 = 32 * thetaK hD_fund (TauCeti.scaleGL 32 • z) := by
        simp only [g32, dite_eq_left_of_eq_true (eq_true (by decide : 1 ∣ 32)),
          ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, map_one, one_mul]
        norm_num
      have hg2 : g32 2 = (-16 * chiD hD_fund 2) * thetaK hD_fund (TauCeti.scaleGL 16 • z) := by
        dsimp only [g32]
        rw [dite_eq_left_of_eq_true (eq_true (by decide : 2 ∣ 32)), hm2]
        let : NeZero (32 / 2) := ⟨by decide⟩
        have h16 : TauCeti.scaleGL (32 / 2) = TauCeti.scaleGL 16 :=
          Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.coe_scaleGL])
        have h32_2 : ((32 / 2 : ℕ) : ℂ) = 16 := by norm_num
        rw [h16, h32_2]
        push_cast
        ring
      have hg4 : g32 4 = 0 := by simp [g32, hm4]
      have hg8 : g32 8 = 0 := by simp [g32, hm8]
      have hg16 : g32 16 = 0 := by simp [g32, hm16]
      have hg32 : g32 32 = 0 := by simp [g32, hm32]
      rw [hg1, hg2, hg4, hg8, hg16, hg32]
      ring
    rw [hsum]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ModularForm.coe_restrict, coe_thetaKProd]
    ring
  refine ⟨(-16 * chiD hD_fund 2) •
    traceMF 16 (16 * D.natAbs) (dvd_mul_right 16 D.natAbs) (thetaKProd 16 hD_fund), ?_⟩
  rw [hprod]
  dsimp only [traceMF]
  rw [← ModularForm.traceₗ_apply, map_add, map_smul, map_smul,
    ModularForm.traceₗ_apply, ModularForm.traceₗ_apply]
  congr 1
  change (-16 * chiD hD_fund 2) • traceMF 32 (32 * D.natAbs) (dvd_mul_right 32 D.natAbs)
      ((thetaKProd 16 hD_fund).restrict _) = _
  rw [traceMF_restrict_Gamma0_eq (by norm_num : 16 ∣ 32) hD_odd (thetaKProd 16 hD_fund)]
  ext z
  simp [traceMF]

end GlobalTrace

end TauTrack.GrossZagier.GrossTraceAllD
