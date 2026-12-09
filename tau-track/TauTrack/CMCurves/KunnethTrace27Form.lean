module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.A2
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauTrack.CMCurves.Eta27Form
public import TauTrack.CMCurves.KunnethTrace27

/-!
# The weight-3 cusp form `η(3z)²η(9z)²·Θ_{A₂}(3z)` on `Γ₁(27)`

`CMCurves/KunnethTrace27.lean` proves `2p + a_p² = 3p + (p/3)·p + c_p(F)` for the integer series
`F = eta27HexSeries`. Here `F` is the `q`-expansion of a cusp form:

* `repNumber_A2`: TauCeti's representation number of the root lattice `A₂` at norm `2m` is the
  number of pairs `X² + 3Y² = 4m`: the change of basis `(u, v) ↦ (2u − v, v)` from the simple roots.
  So the `q`-expansion of TauCeti's theta form `Θ_{A₂}` (Hecke–Schoeneberg, `ThetaSeries/A2.lean`)
  is our `thetaHex` (`qExpansion_thetaA2_coeff`).
* `coeff_thetaHex_eq_divisor_sum`: so the `m`-th coefficient of `thetaHex` is `6·Σ_{d ∣ m} (−3/d)`
  (TauCeti's count for `A₂`).
* `thetaA2Three`: `Θ_{A₂}(3z)` on `Γ₁(27)`, by TauCeti's level-raising operator.
* `eta27HexForm`: **the cusp form `η(3z)²η(9z)²·Θ_{A₂}(3z)` of weight 3 on `Γ₁(27)`**, and
  `qExpansion_eta27HexForm_coeff`: its `q`-expansion is `eta27HexSeries`.
* `kunnethTrace_curve27_form`: **for every prime `p ≠ 3`,
  `2p + a_p(E_ρ)² = 3p + (p/3)·p + c_p(η(3z)²η(9z)²·Θ_{A₂}(3z))`**, the coefficient being that of
  the cusp form.

S54 strand C, stage 6 at level 27 (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open TauCeti TauCeti.IntegralLattice TauTrack.CMCurves.Lattice

namespace TauTrack.CMCurves


theorem norm_A2 (w : Fin 2 → ℤ) :
    (typeARootLattice 2).norm (fun j ↦ (w j : ℚ)) =
      ((2 * (w 0 ^ 2 - w 0 * w 1 + w 1 ^ 2) : ℤ) : ℚ) := by
  rw [IntegralLattice.norm_apply, typeARootLattice_form_apply]
  simp [Fin.sum_univ_two, CartanMatrix.A]
  push_cast
  ring

noncomputable abbrev eA2 : (Fin 2 → ℤ) ≃ₗ[ℤ] (typeARootLattice 2) :=
  (typeASimpleRootBasis 2).equivFun.symm

theorem norm_eA2 (w : Fin 2 → ℤ) :
    (typeARootLattice 2).norm ((eA2 w : typeARootLattice 2) : Fin 2 → ℚ) =
      ((2 * (w 0 ^ 2 - w 0 * w 1 + w 1 ^ 2) : ℤ) : ℚ) := by
  rw [← norm_A2]
  congr 1
  ext j
  simp [eA2, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, typeASimpleRoot_apply]
  fin_cases j <;> simp

theorem repNumber_A2 (m : ℕ) :
    ((typeARootLattice 2).representationNumber (2 * m) : ℤ) =
      ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * m}, (1 : ℤ) := by
  set K := {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * (m : ℤ)} with hK
  have hKf : K.Finite := by
    refine ((Set.finite_Icc (-(4 * (m : ℤ))) (4 * m)).prod
      (Set.finite_Icc (-(4 * (m : ℤ))) (4 * m))).subset ?_
    rintro ⟨A, B⟩ hv
    simp only [hK, Set.mem_ofPred_eq] at hv
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg (B - 1), sq_nonneg (B + 1),
        sq_nonneg A, sq_nonneg B]
  have hcard : ∑ᶠ v ∈ K, (1 : ℤ) = (K.ncard : ℤ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hKf, Set.ncard_eq_toFinset_card K hKf]
    simp
  rw [hcard, representationNumber_def]
  congr 1
  have key : ∀ w : Fin 2 → ℤ, (eA2 w ∈ (typeARootLattice 2).vectorsOfNorm (2 * m)) ↔
      ((2 * w 0 - w 1, w 1) : ℤ × ℤ) ∈ K := by
    intro w
    rw [mem_vectorsOfNorm, norm_eA2]
    simp only [hK, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h' : (2 * (w 0 ^ 2 - w 0 * w 1 + w 1 ^ 2) : ℤ) = 2 * m := by exact_mod_cast h
      linarith
    · intro h
      have h' : (2 * (w 0 ^ 2 - w 0 * w 1 + w 1 ^ 2) : ℤ) = 2 * m := by linarith
      exact_mod_cast h'
  refine Set.ncard_congr (fun x _ ↦ (2 * eA2.symm x 0 - eA2.symm x 1, eA2.symm x 1)) ?_ ?_ ?_
  · intro x hx
    have := (key (eA2.symm x)).mp (by simpa using hx)
    exact this
  · intro x y _ _ h
    rw [Prod.mk.injEq] at h
    apply eA2.symm.injective
    funext i
    fin_cases i
    · show eA2.symm x 0 = eA2.symm y 0
      omega
    · show eA2.symm x 1 = eA2.symm y 1
      omega
  · rintro ⟨X, Y⟩ hv
    have hp := parity_of_norm_three (N := m) (by simpa [hK] using hv)
    refine ⟨eA2 ![(X + Y) / 2, Y], ?_, ?_⟩
    · rw [key]
      have : (2 * ((X + Y) / 2) - Y, Y) = (X, Y) := by
        rw [Prod.mk.injEq]; omega
      simpa [this] using hv
    · have e1 : eA2.symm (eA2 ![(X + Y) / 2, Y]) = ![(X + Y) / 2, Y] :=
        eA2.symm_apply_apply _
      show (2 * eA2.symm (eA2 ![(X + Y) / 2, Y]) 0 - eA2.symm (eA2 ![(X + Y) / 2, Y]) 1,
        eA2.symm (eA2 ![(X + Y) / 2, Y]) 1) = (X, Y)
      rw [e1, Prod.mk.injEq]
      constructor
      · show 2 * ((X + Y) / 2) - Y = X
        omega
      · rfl

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm PowerSeries

/-- **The `q`-expansion of TauCeti's `Θ_{A₂}` is `thetaHex`.** -/
theorem qExpansion_thetaA2_coeff (m : ℕ) :
    (qExpansion 1 thetaFormRealModelTypeARootLatticeTwo).coeff m =
      ((thetaHex.coeff m : ℤ) : ℂ) := by
  rw [coe_thetaFormRealModelTypeARootLatticeTwo,
    (isEven_typeARootLattice 2).qExpansion_thetaSeries_realModel_coeff
      (isPosDef_typeARootLattice 2) m, coeff_thetaHex, ← repNumber_A2]
  norm_cast

/-- **The hexagonal lattice counts divisors with `χ₋₃`**: for `m ≥ 1`, the `m`-th coefficient of
`thetaHex` is `6·Σ_{d ∣ m} (−3/d)`, the coefficient of `ζ(s)·L(s, χ₋₃)` times six. From TauCeti's
`representationNumber_typeARootLattice_two_mul` (a Sturm-bound comparison with an Eisenstein
series) and `repNumber_A2`. -/
theorem coeff_thetaHex_eq_divisor_sum {m : ℕ} (hm : m ≠ 0) :
    thetaHex.coeff m = 6 * ∑ d ∈ m.divisors, kroneckerSym (-3) d := by
  rw [coeff_thetaHex, ← repNumber_A2, representationNumber_typeARootLattice_two_mul hm]

/-- `Θ_{A₂}(3z)` as a modular form of weight 1 on `Γ₁(27)`. -/
noncomputable def thetaA2Three : ModularForm ((Gamma1 27).map (mapGL ℝ)) 1 :=
  ModularForm.levelRaise 3 (Gamma1_map_le_conjAct_scaleGL_of_dvd (M := 3) (N := 27) (by decide))
    thetaFormRealModelTypeARootLatticeTwo

theorem qExpansion_thetaA2Three_coeff (n : ℕ) :
    (qExpansion 1 thetaA2Three).coeff n =
      (((expand 3 (by norm_num) thetaHex).coeff n : ℤ) : ℂ) := by
  rw [thetaA2Three, ModularForm.qExpansion_levelRaise_coeff
    (TauCeti.one_mem_strictPeriods_Gamma1_map 3), coeff_expand]
  split_ifs with h
  · exact qExpansion_thetaA2_coeff _
  · simp

/-- **The cusp form `η(3z)²η(9z)²·Θ_{A₂}(3z)` of weight 3 on `Γ₁(27)`.** -/
noncomputable def eta27HexForm : CuspForm ((Gamma1 27).map (mapGL ℝ)) (3 : ℤ) :=
  (eta27Form.mulModularForm thetaA2Three).mcast (by norm_num)

/-- **The `q`-expansion of the cusp form is `eta27HexSeries`.** -/
theorem qExpansion_eta27HexForm_coeff (n : ℕ) :
    (qExpansion 1 eta27HexForm).coeff n = ((eta27HexSeries.coeff n : ℤ) : ℂ) := by
  have h1 : qExpansion 1 eta27Form = PowerSeries.map (Int.castRingHom ℂ) eta27Series := by
    ext m; rw [qExpansion_eta27Form_coeff, coeff_map]; rfl
  have h2 : qExpansion 1 thetaA2Three =
      PowerSeries.map (Int.castRingHom ℂ) (expand 3 (by norm_num) thetaHex) := by
    ext m; rw [qExpansion_thetaA2Three_coeff, coeff_map]; rfl
  have h3 : (⇑eta27HexForm : ℍ → ℂ) = ⇑eta27Form * ⇑thetaA2Three := rfl
  rw [h3, ModularForm.qExpansion_mul_coe one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 27) eta27Form thetaA2Three, h1, h2, ← map_mul,
    coeff_map, eta27HexSeries]
  rfl

/-- **Frobenius on `H²(E_ρ × E_ρ)` and a cusp form of weight 3.** For every prime `p ≠ 3`,
`2p + a_p² = 3p + (p/3)·p + c_p(η(3z)²η(9z)²·Θ_{A₂}(3z))`. -/
theorem kunnethTrace_curve27_form (p : ℕ) [Fact p.Prime] (hp3 : p ≠ 3) :
    (2 * (p : ℂ) + ((curve27 (ZMod p)).frobeniusTrace : ℂ) ^ 2) =
      3 * (p : ℂ) + (legendreSym 3 p : ℂ) * p + (qExpansion 1 eta27HexForm).coeff p := by
  rw [qExpansion_eta27HexForm_coeff]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (kunnethTrace_curve27 p hp3)

end TauTrack.CMCurves
