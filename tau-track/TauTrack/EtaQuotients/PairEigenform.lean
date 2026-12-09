module

public import TauTrack.EtaQuotients.PairForm
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic

/-!
# The cusp forms of weight `a` on `Γ₁(p)` form a line when `a(p + 1) = 24`

So `η(z)ᵃη(pz)ᵃ` is a Hecke eigenform, and its coefficients satisfy the Hecke relations.

The argument divides. Write `f = η(z)ᵃη(pz)ᵃ` (`etaPairCuspForm`, `EtaQuotients/PairForm.lean`) and let `g`
be any cusp form of weight `a` on `Γ₁(p)`. The form `f` has no zero in the upper half-plane, and
its order at a cusp `σ∞` is `1` when `p ∣ σ₁₀` and `1/p` otherwise (TauCeti's
`orderAtInfty_etaQuotient_slash`): in each case one step of the local parameter `e^{2πiτ/w}`,
where `w = 1` or `p` is the width of the cusp. A cusp form vanishes at every cusp, so it decays
at least one step there too (Mathlib's `CuspFormClass.exp_decay_atImInfty`). Hence `g/f` is
holomorphic and bounded at every cusp: a modular form of weight 0, and such a form is constant
(Mathlib's `ModularForm.eq_const_of_weight_zero`). The equation `a(p + 1) = 24` enters a fourth
time: the weight `a` allows `a(p + 1)/12 = 2` zeros on `X₀(p)`, and the two cusps use both.

* `etaPairOrder_of_dvd`, `etaPairOrder_of_not_dvd`: the orders `1` and `1/p` at the two kinds of
  cusp.
* `one_mem_strictPeriods_conj`: the cusps `σ∞` with `p ∣ σ₁₀` have width 1 for `Γ₁(p)`.
* `isBoundedAtImInfty_div_slash_all`: `g/f` is bounded at every cusp.
* `etaPairRatio`: `g/f` as a modular form of weight 0.
* `cuspForm_eq_smul_etaPairCuspForm`: **every cusp form of weight `a` on `Γ₁(p)` is a multiple
  of `f`.** `finrank_cuspForm_etaPair`: **the space has dimension 1.**
* `exists_eq_smul_etaPairCuspForm_of_end`, `exists_heckeT_etaPairCuspForm`: **`f` is an
  eigenvector of every endomorphism of the space, so of every Hecke operator `T_n`.**
* `etaPairChar`, `etaPairCuspForm_mem_cuspFormCharSpace`, `etaPairChar_apply`: the character of
  `f` on `Γ₀(p)`, a product of Kronecker symbols.
* `heckeT_prime_etaPairCuspForm`: **`T_ℓ f = c(ℓ)·f` for every prime `ℓ`**, with `c(ℓ)` the
  integer coefficient of `qˡ` in `q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ`.
* `etaPairSeries_coeff_level_mul`: **`c(pm) = c(p)·c(m)`.**
* `etaPairSeries_coeff_prime_mul`: **`c(ℓm) + χ(ℓ)·ℓ^{a−1}·c(m/ℓ) = c(ℓ)·c(m)` for a prime
  `ℓ ≠ p`.**

The six pairs are `(p, a) = (2, 8), (3, 6), (5, 4), (7, 3), (11, 2), (23, 1)`. That these six
products have multiplicative coefficients is in Dummit, Kisilevsky and McKay, *Multiplicative
products of η-functions* (1985); the statements here are proved from the library, not taken
from that paper.

S52 step 7(d), continued 27 Nov 2026 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function Filter Asymptotics ConjAct HeckeRing.GL2
open scoped Real MatrixGroups ModularForm Topology Manifold Pointwise

namespace TauTrack.EtaQuotients

open TauTrack

/-- The order of `η(z)ᵃη(pz)ᵃ` at the cusps above `∞`: `a(p + 1)/24 = 1`. -/
theorem etaPairOrder_of_dvd (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) {c : ℤ}
    (hc : (p : ℤ) ∣ c) : etaQuotientOrder p (fun _ ↦ (a : ℤ)) c = 1 := by
  have h1p : (1 : ℕ) ≠ p := hp.out.one_lt.ne
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : (a : ℚ) * ((p : ℚ) + 1) = 24 := by exact_mod_cast h
  have hg : Nat.gcd p c.natAbs = p := Nat.gcd_eq_left (Int.natCast_dvd.mp hc)
  rw [etaQuotientOrder_def, hp.out.divisors, Finset.sum_pair h1p, Nat.gcd_one_left, hg]
  push_cast
  field_simp
  linear_combination hq

/-- The order of `η(z)ᵃη(pz)ᵃ` at the cusps above `0`: `a(p + 1)/(24p) = 1/p`. -/
theorem etaPairOrder_of_not_dvd (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) {c : ℤ}
    (hc : ¬(p : ℤ) ∣ c) : etaQuotientOrder p (fun _ ↦ (a : ℤ)) c = 1 / (p : ℚ) := by
  have h1p : (1 : ℕ) ≠ p := hp.out.one_lt.ne
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : (a : ℚ) * ((p : ℚ) + 1) = 24 := by exact_mod_cast h
  have hg : Nat.gcd p c.natAbs = 1 :=
    (hp.out.coprime_iff_not_dvd).mpr fun hd ↦ hc (Int.natCast_dvd.mpr hd)
  rw [etaQuotientOrder_def, hp.out.divisors, Finset.sum_pair h1p, Nat.gcd_one_left, hg]
  push_cast
  field_simp
  linear_combination hq

/-- The slash of a quotient in weight 0 is the quotient of the slashes in weight `k`. -/
theorem div_slash_zero (g f : ℍ → ℂ) (k : ℤ) (σ : SL(2, ℤ)) :
    (fun τ ↦ g τ / f τ) ∣[(0 : ℤ)] σ = fun τ ↦ (g ∣[k] σ) τ / (f ∣[k] σ) τ := by
  ext τ
  simp only [ModularForm.SL_slash_apply]
  rw [neg_zero, zpow_zero, mul_one,
    mul_div_mul_right _ _ (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero σ τ))]

/-- `1` is a strict period of the conjugate of `Γ₁(p)` by `σ` when `p ∣ σ₁₀`. -/
theorem one_mem_strictPeriods_conj (p : ℕ) (σ : SL(2, ℤ)) (hc : (p : ℤ) ∣ σ 1 0) :
    (1 : ℝ) ∈ (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 p).map (mapGL ℝ)).strictPeriods := by
  have hdet := σ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hC : ((σ 1 0 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  have e00 : (σ * ModularGroup.T * σ⁻¹) 0 0 = 1 - σ 0 0 * σ 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    linear_combination hdet
  have e11 : (σ * ModularGroup.T * σ⁻¹) 1 1 = 1 + σ 0 0 * σ 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    linear_combination hdet
  have e10 : (σ * ModularGroup.T * σ⁻¹) 1 0 = -(σ 1 0 * σ 1 0) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  have hT : σ * ModularGroup.T * σ⁻¹ ∈ Gamma1 p := by
    rw [Gamma1_mem, e00, e11, e10]
    push_cast
    simp [hC]
  have e : Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) = mapGL ℝ ModularGroup.T := by
    have := ModularGroup.mapGL_T_zpow_eq_upperRightHom (S := ℝ) 1
    simpa using this.symm
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv,
    inv_inv, ConjAct.toConjAct_smul, e, ← map_inv, ← map_mul, ← map_mul]
  exact Subgroup.mem_map_of_mem _ hT

/-- **The quotient is bounded at a cusp.** If `w > 0` is a strict period of the conjugate of
`Γ₁(p)` by `σ` and the order of `η(z)ᵃη(pz)ᵃ` at the cusp `σ∞` is `1/w`, then `g/f` slashed by
`σ` is bounded at `i∞`, for every cusp form `g`: `g` decays at least as fast as `f` does. -/
theorem isBoundedAtImInfty_div_slash (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (g : CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ)) (σ : SL(2, ℤ)) {w : ℝ} (hw : 0 < w)
    (hper : w ∈ (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 p).map (mapGL ℝ)).strictPeriods)
    (hL : ((etaQuotientOrder p (fun _ ↦ (a : ℤ)) (σ 1 0) : ℚ) : ℝ) = 1 / w) :
    IsBoundedAtImInfty ((fun τ ↦ g τ / etaPairCuspForm p a h τ) ∣[(0 : ℤ)] σ) := by
  have h1p : (1 : ℕ) ≠ p := hp.out.one_lt.ne
  have hk : ∑ δ ∈ p.divisors, (fun _ ↦ (a : ℤ)) δ = 2 * (a : ℤ) := by
    rw [hp.out.divisors, Finset.sum_pair h1p]; ring
  set G := CuspForm.translate g (mapGL ℝ σ) with hGdef
  set Φ := CuspForm.translate (etaPairCuspForm p a h) (mapGL ℝ σ) with hΦdef
  have hcusp : Fact (IsCusp OnePoint.infty
      (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 p).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hw hper⟩
  have hGcoe : (G : ℍ → ℂ) = (g : ℍ → ℂ) ∣[(a : ℤ)] σ := rfl
  have hΦcoe : (Φ : ℍ → ℂ) = (etaPairCuspForm p a h : ℍ → ℂ) ∣[(a : ℤ)] σ := rfl
  have hG : (G : ℍ → ℂ) =O[atImInfty] fun τ ↦ Real.exp (-2 * π * τ.im / w) :=
    CuspFormClass.exp_decay_atImInfty G hw hper
  have hΦτ : ∀ τ : ℍ, Φ τ ≠ 0 := by
    intro τ
    have e : Φ τ = ((etaPairCuspForm p a h : ℍ → ℂ) ∣[(a : ℤ)] σ) τ := rfl
    rw [e, ModularForm.SL_slash_apply]
    exact mul_ne_zero (etaPairCuspForm_ne_zero p a h _)
      (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero σ τ))
  have hΦne : (Φ : ℍ → ℂ) ≠ 0 := fun h0 ↦ hΦτ UpperHalfPlane.I (congrFun h0 _)
  have hord : orderAtInfty (Φ : ℍ → ℂ) =
      (((etaQuotientOrder p (fun _ ↦ (a : ℤ)) (σ 1 0) : ℚ) : ℝ) : EReal) := by
    rw [hΦcoe, etaPairCuspForm, coe_etaQuotientCuspForm]
    exact orderAtInfty_etaQuotient_slash p (fun _ ↦ (a : ℤ)) hk σ
  have hΦ := UpperHalfPlane.isTheta_orderAtInfty hw
    (SlashInvariantFormClass.periodic_comp_ofComplex Φ hper) (ModularFormClass.holo Φ)
    (ModularFormClass.bdd_at_infty Φ) hΦne
  rw [hord, EReal.toReal_coe, hL] at hΦ
  have hexp : (fun τ : ℍ ↦ Real.exp (-2 * π * τ.im / w)) =
      fun τ : ℍ ↦ Real.exp (-(2 * π * τ.im * (1 / w))) := by
    funext τ
    congr 1
    ring
  rw [hexp] at hG
  have hGΦ : (G : ℍ → ℂ) =O[atImInfty] (Φ : ℍ → ℂ) := hG.trans hΦ.isBigO_symm
  rw [div_slash_zero _ _ (a : ℤ), ← hGcoe, ← hΦcoe]
  obtain ⟨C, hC⟩ := hGΦ.bound
  refine IsBigO.of_bound C (hC.mono fun τ hτ ↦ ?_)
  rw [norm_div, Pi.one_apply, norm_one, mul_one]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hΦτ τ))).mpr hτ

/-- The quotient `g/f` slashed by any `σ ∈ SL(2, ℤ)` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_div_slash_all (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (g : CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ)) (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun τ ↦ g τ / etaPairCuspForm p a h τ) ∣[(0 : ℤ)] σ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  by_cases hc : (p : ℤ) ∣ σ 1 0
  · refine isBoundedAtImInfty_div_slash p a h g σ one_pos (one_mem_strictPeriods_conj p σ hc) ?_
    rw [etaPairOrder_of_dvd p a h hc]
    norm_num
  · refine isBoundedAtImInfty_div_slash p a h g σ hp0
      (natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (Subgroup.map_mono (Gamma_le_Gamma1 p)) σ) ?_
    rw [etaPairOrder_of_not_dvd p a h hc]
    push_cast
    rfl

/-- `g/f` as a modular form of weight 0 on `Γ₁(p)`, for a cusp form `g` of weight `a`. -/
noncomputable def etaPairRatio (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (g : CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ)) :
    ModularForm ((Gamma1 p).map (mapGL ℝ)) 0 where
  toFun τ := g τ / etaPairCuspForm p a h τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    have hg : (g : ℍ → ℂ) ∣[(a : ℤ)] A = g :=
      SlashInvariantForm.slash_action_eqn g _ (Subgroup.mem_map_of_mem _ hA)
    have hf : (etaPairCuspForm p a h : ℍ → ℂ) ∣[(a : ℤ)] A = etaPairCuspForm p a h :=
      SlashInvariantForm.slash_action_eqn (etaPairCuspForm p a h) _
        (Subgroup.mem_map_of_mem _ hA)
    change (fun τ ↦ g τ / etaPairCuspForm p a h τ) ∣[(0 : ℤ)] A = _
    rw [div_slash_zero _ _ (a : ℤ), hg, hf]
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hg := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo g)
    have hf := UpperHalfPlane.mdifferentiable_iff.mp
      (ModularFormClass.holo (etaPairCuspForm p a h))
    exact hg.div hf fun z _ ↦ etaPairCuspForm_ne_zero p a h _
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ isBoundedAtImInfty_div_slash_all p a h g γ

/-- **Every cusp form of weight `a` on `Γ₁(p)` is a multiple of `η(z)ᵃη(pz)ᵃ`**, for
`a(p + 1) = 24`. The quotient `g/f` is a modular form of weight 0, hence constant. -/
theorem cuspForm_eq_smul_etaPairCuspForm (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (g : CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ)) :
    ∃ c : ℂ, g = c • etaPairCuspForm p a h := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (etaPairRatio p a h g)
  refine ⟨c, ?_⟩
  ext τ
  have hτ : g τ / etaPairCuspForm p a h τ = c := congrFun hc τ
  change g τ = c * etaPairCuspForm p a h τ
  rw [← hτ, div_mul_cancel₀ _ (etaPairCuspForm_ne_zero p a h τ)]

/-- The cusp form is not the zero form. -/
theorem etaPairCuspForm_ne_zero' (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) :
    etaPairCuspForm p a h ≠ 0 := fun h0 ↦
  etaPairCuspForm_ne_zero p a h UpperHalfPlane.I (by rw [h0]; rfl)

/-- **The space of cusp forms of weight `a` on `Γ₁(p)` is a line**, for the six pairs with
`a(p + 1) = 24`. -/
theorem finrank_cuspForm_etaPair (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) :
    Module.finrank ℂ (CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ)) = 1 :=
  (finrank_eq_one_iff_of_ne_zero' (etaPairCuspForm p a h) (etaPairCuspForm_ne_zero' p a h)).mpr
    fun g ↦ (cuspForm_eq_smul_etaPairCuspForm p a h g).imp fun _ hc ↦ hc.symm

/-- **`η(z)ᵃη(pz)ᵃ` is an eigenvector of every linear endomorphism of the space**: in
particular of every Hecke operator and every diamond operator. -/
theorem exists_eq_smul_etaPairCuspForm_of_end (p a : ℕ) [hp : Fact p.Prime]
    (h : a * (p + 1) = 24)
    (T : Module.End ℂ (CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ))) :
    ∃ c : ℂ, T (etaPairCuspForm p a h) = c • etaPairCuspForm p a h :=
  cuspForm_eq_smul_etaPairCuspForm p a h _

/-- **`η(z)ᵃη(pz)ᵃ` is a Hecke eigenform**: an eigenvector of `T_n` for every `n ≥ 1`. -/
theorem exists_heckeT_etaPairCuspForm (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (n : ℕ) [NeZero n] :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    ∃ c : ℂ, heckeTCuspNat (N := p) (a : ℤ) n (etaPairCuspForm p a h) =
      c • etaPairCuspForm p a h :=
  exists_eq_smul_etaPairCuspForm_of_end p a h _

/-! ### The character, the eigenvalues, and the Hecke relations -/

theorem etaPair_sum (p a : ℕ) [hp : Fact p.Prime] :
    ∑ δ ∈ p.divisors, (fun _ ↦ (a : ℤ)) δ = 2 * (a : ℤ) := by
  rw [hp.out.divisors, Finset.sum_pair hp.out.one_lt.ne]; ring

theorem etaPair_dvd (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) :
    (24 : ℤ) ∣ ∑ δ ∈ p.divisors, (δ : ℤ) * (fun _ ↦ (a : ℤ)) δ := by
  have hz : ((a : ℤ)) * ((p : ℤ) + 1) = 24 := by exact_mod_cast h
  rw [hp.out.divisors, Finset.sum_pair hp.out.one_lt.ne]
  exact ⟨1, by push_cast; linarith⟩

theorem etaPair_dvd' (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) :
    (24 : ℤ) ∣ ∑ δ ∈ p.divisors, ((p / δ : ℕ) : ℤ) * (fun _ ↦ (a : ℤ)) δ := by
  have hz : ((a : ℤ)) * ((p : ℤ) + 1) = 24 := by exact_mod_cast h
  rw [hp.out.divisors, Finset.sum_pair hp.out.one_lt.ne, Nat.div_one, Nat.div_self hp.out.pos]
  exact ⟨1, by push_cast; linarith⟩

/-- The character of `η(z)ᵃη(pz)ᵃ` on `Γ₀(p)` (TauCeti's `etaQuotientChar`). -/
noncomputable def etaPairChar (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) :
    (ZMod p)ˣ →* ℂˣ :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  etaQuotientChar p (fun _ ↦ (a : ℤ)) (a : ℤ) (etaPair_sum p a) (etaPair_dvd p a h)
    (etaPair_dvd' p a h)

/-- The form lies in `S_a(p, χ)` for its character `χ = etaPairChar p a`. -/
theorem etaPairCuspForm_mem_cuspFormCharSpace (p a : ℕ) [hp : Fact p.Prime]
    (h : a * (p + 1) = 24) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    etaPairCuspForm p a h ∈ cuspFormCharSpace (a : ℤ) (etaPairChar p a h) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, etaPairCuspForm,
    coe_etaQuotientCuspForm]
  exact etaQuotient_mem_functionCharSpace (etaPair_sum p a) (etaPair_dvd p a h)
    (etaPair_dvd' p a h)

/-- The value of the character: `χ(d) = (−1/d)ᵃ(1/d)ᵃ(p/d)ᵃ`, Kronecker symbols. -/
theorem etaPairChar_apply (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (u : (ZMod p)ˣ) {d : ℤ} (hd : (d : ZMod p) = u) :
    (etaPairChar p a h u : ℂ) = (kroneckerSym (-1) d : ℂ) ^ a *
      ((kroneckerSym ((1 : ℕ) : ℤ) d : ℂ) ^ a * (kroneckerSym (p : ℤ) d : ℂ) ^ a) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1p : (1 : ℕ) ≠ p := hp.out.one_lt.ne
  rw [etaPairChar, etaQuotientChar_apply _ _ _ u hd, hp.out.divisors, Finset.prod_pair h1p]
  simp only [zpow_natCast]

open PowerSeries in
/-- The coefficient of `q` in `q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ` is 1. -/
theorem etaPairSeries_coeff_one (p a : ℕ) (hp : p ≠ 0) : (etaPairSeries p a hp).coeff 1 = 1 := by
  have hP : PowerSeries.constantCoeff (pentagonalSeries ℤ) = 1 := by
    have h0 := coeff_pentagonalSeries_pentagonal (R := ℤ) 0
    have hz : pentagonal 0 = 0 := by simp [pentagonal_def]
    rw [hz, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simpa using h0
  rw [etaPairSeries, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow,
    PowerSeries.constantCoeff_expand, hP]
  simp

/-- The `q`-expansion of a multiple of the form. -/
theorem qExpansion_coeff_of_eq_smul (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    {g : CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ)} {c : ℂ}
    (hg : g = c • etaPairCuspForm p a h) (m : ℕ) :
    (qExpansion 1 g).coeff m = c * ((etaPairSeries p a hp.out.ne_zero).coeff m : ℂ) := by
  subst hg
  have e : (⇑(c • etaPairCuspForm p a h) : ℍ → ℂ) = c • ⇑(etaPairCuspForm p a h) := rfl
  rw [e, UpperHalfPlane.qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero
    (etaPairCuspForm p a h) one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map p)),
    PowerSeries.coeff_smul, qExpansion_etaPairCuspForm_coeff, smul_eq_mul]

/-- **The eigenvalue of `T_ℓ` is the `ℓ`-th coefficient**, for every prime `ℓ` (at `ℓ = p` the
operator is `U_p`). -/
theorem heckeT_prime_etaPairCuspForm (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    heckeTCuspNat (N := p) (a : ℤ) ℓ (_hn := ⟨hℓ.ne_zero⟩) (etaPairCuspForm p a h) =
      (((etaPairSeries p a hp.out.ne_zero).coeff ℓ : ℤ) : ℂ) • etaPairCuspForm p a h := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨c, hc⟩ := exists_heckeT_etaPairCuspForm p a h ℓ
  have hL : (qExpansion 1 (heckeTCuspNat (N := p) (a : ℤ) ℓ (etaPairCuspForm p a h))).coeff 1 =
      ((etaPairSeries p a hp.out.ne_zero).coeff ℓ : ℂ) := by
    by_cases hℓp : ℓ = p
    · rw [qExpansion_coeff_heckeTCuspNat_of_primeFactors_subset (a : ℤ) ℓ (by rw [hℓp]),
        mul_one, qExpansion_etaPairCuspForm_coeff]
    · have hcop : Nat.Coprime ℓ p := (Nat.coprime_primes hℓ hp.out).mpr hℓp
      have h1 : ¬ℓ ∣ 1 := fun hd ↦ hℓ.one_lt.ne' (Nat.dvd_one.mp hd)
      rw [heckeTCuspNat_def,
        qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
          (a : ℤ) hℓ hcop _ (etaPairCuspForm_mem_cuspFormCharSpace p a h) 1]
      simp only [h1, ite_false, add_zero, mul_one]
      exact qExpansion_etaPairCuspForm_coeff p a h ℓ
  rw [qExpansion_coeff_of_eq_smul p a h hc, etaPairSeries_coeff_one, Int.cast_one, mul_one]
    at hL
  rw [hc, hL]

/-- **The coefficients are multiplicative at `p`**: `c(pm) = c(p)·c(m)`. -/
theorem etaPairSeries_coeff_level_mul (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (m : ℕ) :
    (etaPairSeries p a hp.out.ne_zero).coeff (p * m) =
      (etaPairSeries p a hp.out.ne_zero).coeff p * (etaPairSeries p a hp.out.ne_zero).coeff m := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hT := qExpansion_coeff_of_eq_smul p a h (heckeT_prime_etaPairCuspForm p a h hp.out) m
  rw [qExpansion_coeff_heckeTCuspNat_of_primeFactors_subset (a : ℤ) p (subset_refl _),
    qExpansion_etaPairCuspForm_coeff] at hT
  exact_mod_cast hT

/-- **The Hecke relation at a prime `ℓ ≠ p`**:
`c(ℓm) + χ(ℓ)·ℓ^{a−1}·c(m/ℓ) = c(ℓ)·c(m)`, the second term present when `ℓ ∣ m`. -/
theorem etaPairSeries_coeff_prime_mul (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ p) (m : ℕ) :
    (((etaPairSeries p a hp.out.ne_zero).coeff (ℓ * m) : ℤ) : ℂ) +
      (if ℓ ∣ m then (etaPairChar p a h (ZMod.unitOfCoprime ℓ hcop) : ℂ) *
        (ℓ : ℂ) ^ ((a : ℤ) - 1) * ((etaPairSeries p a hp.out.ne_zero).coeff (m / ℓ) : ℂ)
      else 0) =
    ((etaPairSeries p a hp.out.ne_zero).coeff ℓ : ℂ) *
      ((etaPairSeries p a hp.out.ne_zero).coeff m : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hT := qExpansion_coeff_of_eq_smul p a h (heckeT_prime_etaPairCuspForm p a h hℓ) m
  rw [heckeTCuspNat_def,
    qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
      (a : ℤ) hℓ hcop _ (etaPairCuspForm_mem_cuspFormCharSpace p a h) m] at hT
  simpa only [qExpansion_etaPairCuspForm_coeff] using hT

end TauTrack.EtaQuotients
