module

public import TauTrack.SiegelEisenstein.HeatPositivity
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty

/-!
# Garrett's pullback formula at level one

The degree-two Siegel Eisenstein series of weight `k`, restricted to the diagonal `diag(z, w)`
(Garrett 1984; Böcherer 1985). With `E^{(2)}_k = ½ Pl_k` (the corpus's Plücker series `holPl` sums over
Plücker vectors of both signs) and Mathlib's normalised `E_k` (`ModularForm.E`), for every `k > 6`
(`garrett_pullback`):

**`ζ(k)ζ(2k − 2) · (E^{(2)}_k(diag(z, w)) − E_k(z)E_k(w)) = Σ_F C_k L(Sym² F, 2k − 2)/⟨F, F⟩ · F(z)F(w)`**,

`F` over the level-one newform basis and `C_k = 2(−2πi)^kΓ(k − 1)/((k − 1)!(4π)^{k−1})`. The proof follows the
diagram of `docs/GARRETT-PULLBACK-NOTE.tex`:

* `hasSum_tau0`, `hasSum_tau0Fibre`: the Plücker sum at `τ = 0`, fibred over the invariant `x`
  (`Pl_k = split + Σ_{x ≠ 0} K_{k,x²}`), by `mem_splitSet_iff` and `fiberEquiv`;
* `splitHol_eq`: the split Lagrangians `L₁ ⊕ L₂` give `2E_k(z)E_k(w)`, through `splitEquiv` and
  `det(CZ + D) = (c₁z + d₁)(c₂w + d₂)` (`Lfun_splitPl`);
* `heckeKernel_spectral` for each `x`, and S6's `LSeries_primAF` at `s = 0`, where
  `ζ(k)ζ(2k − 2) Σ_x primAF F x = L(Sym² F, 2k − 2)`.

**Positivity** (`garrettCusp_posSemidef`): for even `k > 6`, every weight
`c_k L(Sym² F, 2k − 2)/⟨F, F⟩` is positive (`LSeries_symSq_garrett_pos`), so
`(−1)^{k/2}(E^{(2)}_k − E_k ⊗ E_k)(z, −w̄)` is a positive semidefinite kernel on `ℍ`.

## Status (29 Nov 2026)

Done, no inputs. The range `k > 6` comes from the corpus's convergence bound for the Plücker series
(`summable_bound`); the classical formula holds for `k ≥ 4`. The Siegel-modular reading is in
`SiegelEisenstein/SiegelEisenstein.lean`: `E⁽²⁾_k ∈ M_k(Sp₄(ℤ))`, this formula for its restriction to `ℍ × ℍ`
(`garrett_restriction`), and `Φ E⁽²⁾_k = E_k`. Open: the level-32 / CM versions.
-/

@[expose] public section

open Matrix
open UpperHalfPlane hiding I
open scoped MatrixGroups Nat ModularForm ComplexOrder

namespace TauTrack.Siegel

open TauCeti HeckeRing.GL2 ArithmeticFunction EisensteinSeries

/-! ## The `τ⁰` Plücker sum -/

/-- The terms of the Plücker series at `diag(z, w)` are summable, with sum `holPl k z 0 w`. -/
theorem hasSum_tau0 {k : ℕ} (hk : 6 < k) (z w : ℍ) :
    HasSum (fun p : pluckerSet 2 ↦ Lfun p.1 z 0 w ^ (-(k : ℤ))) (holPl k z 0 w) := by
  obtain ⟨r, hr, -, C, hC, hlow⟩ := exists_polydisc_bound z w
  have hpos : ∀ p : pluckerSet 2, 0 < C * ‖castv p.1‖ := fun p ↦
    mul_pos hC (castv_ne_zero p.2 (diagZ z w))
  refine (Summable.of_norm_bounded (summable_bound hk C) fun p ↦ ?_).hasSum
  have hl := hlow p.1 p.2 z 0 w (by simpa using hr) (by simpa using hr) (by simpa using hr)
  have hN := castv_ne_zero p.2 (diagZ z w)
  rw [norm_zpow, _root_.zpow_neg, zpow_natCast, Real.rpow_neg hN.le, Real.rpow_natCast, ← mul_inv,
    ← mul_pow]
  exact inv_anti₀ (pow_pos (hpos p) k) (pow_le_pow_left₀ (hpos p).le hl k)

/-- The split part of the `τ⁰` sum: `Σ_{L₁ ⊕ L₂} ⟨p, π(diag(z, w))⟩^{−k}`. -/
noncomputable def splitHol (k : ℕ) (z w : ℍ) : ℂ :=
  ∑' p : splitSet, Lfun p.1.1 z 0 w ^ (-(k : ℤ))

/-- The `τ⁰` fibre function: the split part at `x = 0`, the Hecke kernel `K_{k,x²}` otherwise. -/
noncomputable def tau0Fibre (k : ℕ) (z w : ℍ) (x : ℤ) : ℂ :=
  if x = 0 then splitHol k z w else heckeKernel k (x ^ 2) z w

/-- **The `τ⁰` coefficient, fibred over `x`**: `Pl_k(diag(z, w)) = split + Σ_{x ≠ 0} K_{k,x²}(z, w)`. -/
theorem hasSum_tau0Fibre {k : ℕ} (hk : 6 < k) (z w : ℍ) :
    HasSum (tau0Fibre k z w) (holPl k z 0 w) := by
  have h := hasSum_tau0 hk z w
  set f : pluckerSet 2 → ℂ := fun p ↦ Lfun p.1 z 0 w ^ (-(k : ℤ))
  have hs := ((Equiv.sigmaFiberEquiv fun p : pluckerSet 2 ↦ qx p.1).hasSum_iff.mpr h)
  refine (hs.sigma fun x ↦ (h.summable.subtype _).hasSum).congr_fun ?_
  intro x
  show _ = ∑' p : {p : pluckerSet 2 // qx p.1 = x}, f p
  by_cases hx : x = 0
  · subst hx
    simp only [tau0Fibre, ↓reduceIte, splitHol]
    exact ((Equiv.subtypeEquivRight fun p ↦ (mem_splitSet_iff p).symm).tsum_eq
      (fun p : splitSet ↦ f p.1)).symm
  · simp only [tau0Fibre, hx, ↓reduceIte]
    rw [← (fiberEquiv hx).symm.tsum_eq, heckeKernel]
    refine tsum_congr fun M ↦ ?_
    set p := (fiberEquiv hx).symm M
    have hM : heckeMp p.1.1 = M.1 := by
      have := (fiberEquiv hx).apply_symm_apply M
      exact congrArg Subtype.val this
    simp only [f, Lfun_heckeMp, hM]

/-! ## The split part is `E_k ⊗ E_k` -/

theorem Lfun_splitPl (v₁ v₂ : gammaSet 1 1 0) (z w : ℍ) :
    Lfun (splitPl v₁ v₂).1 z 0 w = (v₁.1 0 * (z : ℂ) + v₁.1 1) * (v₂.1 0 * (w : ℂ) + v₂.1 1) := by
  have h := Lfun_plucker (splitSp (mkSL v₁) (mkSL v₂)) z 0 w
  have hd : !![(z : ℂ), 0; 0, (w : ℂ)] = (diagZ z w).1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagZ]
  rw [hd, j_splitSp] at h
  show Lfun (plucker (splitSp (mkSL v₁) (mkSL v₂)).1) z 0 w = _
  rw [h, ModularGroup.denom_apply, ModularGroup.denom_apply, mkSL_row, mkSL_row, mkSL_row, mkSL_row]

theorem summable_norm_eisSummand_gammaSet {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    Summable fun v : gammaSet 1 1 0 ↦ ‖eisSummand k v z‖ :=
  (summable_norm_eisSummand (by exact_mod_cast hk) z).subtype _

/-- **The split part of the `τ⁰` sum is `2 E_k(z) E_k(w)`** (Mathlib's normalised `E_k`), for `k ≥ 3`. -/
theorem splitHol_eq {k : ℕ} (hk : 3 ≤ k) (z w : ℍ) :
    splitHol k z w = 2 * (ModularForm.E hk z * ModularForm.E hk w) := by
  set F : splitSet × Bool → ℂ := fun y ↦ Lfun y.1.1.1 z 0 w ^ (-(k : ℤ))
  have hterm : ∀ x, F (splitEquiv x) = eisSummand k x.1 z * eisSummand k x.2 w := fun x ↦ by
    show Lfun (splitPl x.1 x.2).1 z 0 w ^ (-(k : ℤ)) = _
    rw [Lfun_splitPl, mul_zpow]
    rfl
  have hprod := tsum_mul_tsum_of_summable_norm (summable_norm_eisSummand_gammaSet hk z)
    (summable_norm_eisSummand_gammaSet hk w)
  have hsum : Summable fun x : gammaSet 1 1 0 × gammaSet 1 1 0 ↦
      eisSummand k x.1 z * eisSummand k x.2 w :=
    summable_mul_of_summable_norm (f := fun v : gammaSet 1 1 0 ↦ eisSummand k v z)
      (g := fun v : gammaSet 1 1 0 ↦ eisSummand k v w)
      (summable_norm_eisSummand_gammaSet hk z) (summable_norm_eisSummand_gammaSet hk w)
  have hF : Summable F := by
    rw [← splitEquiv.summable_iff]; exact hsum.congr fun x ↦ (hterm x).symm
  have hE : ∀ u : ℍ, ModularForm.E hk u = (1 / 2 : ℂ) * ∑' v : gammaSet 1 1 0, eisSummand k v u :=
    fun u ↦ rfl
  rw [hE, hE]
  have key : (∑' v : gammaSet 1 1 0, eisSummand k v z) * (∑' v : gammaSet 1 1 0, eisSummand k v w) =
      2 * splitHol k z w := by
    rw [hprod, show (fun x : gammaSet 1 1 0 × gammaSet 1 1 0 ↦
        eisSummand k x.1 z * eisSummand k x.2 w) = F ∘ splitEquiv from
      funext fun x ↦ (hterm x).symm]
    rw [show (∑' x, (F ∘ splitEquiv) x) = ∑' y, F y from splitEquiv.tsum_eq F,
      hF.tsum_prod' fun q ↦ (Summable.of_finite)]
    simp only [F, tsum_fintype, Fintype.sum_bool, splitHol]
    rw [← tsum_mul_left]
    exact tsum_congr fun q ↦ by ring
  linear_combination (-1 / 2 : ℂ) * key

/-! ## Garrett's pullback formula -/

/-- `Σ_{n ≥ 1} a(n) = L(a, 0)`. -/
theorem tsum_pnat_eq_LSeries_zero (a : ℕ → ℂ) :
    ∑' n : ℕ+, a n = LSeries a 0 := by
  rw [LSeries, ← (Function.Injective.tsum_eq PNat.coe_injective (f := LSeries.term a 0)
    fun n hn ↦ ⟨⟨n, Nat.pos_of_ne_zero fun h ↦ hn (by simp [h])⟩, rfl⟩)]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero n.ne_zero, Complex.cpow_zero, div_one]

theorem summable_pnat_of_LSeriesSummable_zero {a : ℕ → ℂ} (h : LSeriesSummable a 0) :
    Summable fun n : ℕ+ ↦ a n := by
  refine (h.comp_injective PNat.coe_injective).congr fun n ↦ ?_
  simp only [Function.comp, LSeries.term_of_ne_zero n.ne_zero, Complex.cpow_zero, div_one]

/-- **Garrett's pullback formula at level one** (Garrett 1984), for every `k > 6`: with
`E^{(2)}_k = ½ Pl_k` the degree-two Siegel Eisenstein series and `E_k` Mathlib's normalised one,
`ζ(k)ζ(2k − 2) · (E^{(2)}_k(diag(z, w)) − E_k(z)E_k(w)) = Σ_F C_k L(Sym² F, 2k − 2)/⟨F, F⟩ · F(z)F(w)`. -/
theorem garrett_pullback {k : ℕ} (hk : 6 < k) [Fintype (Newform 1 (k : ℤ))] (z w : ℍ) :
    riemannZeta k * riemannZeta (2 * k - 2) *
      (holPl k z 0 w / 2 - ModularForm.E (by omega : 3 ≤ k) z * ModularForm.E (by omega : 3 ≤ k) w) =
      ∑ F : Newform 1 (k : ℤ),
        2 * ((-2 * Real.pi * Complex.I) ^ k / (k - 1)!) *
          (((1 / (4 * Real.pi)) ^ ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) : ℝ) : ℂ) *
        LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k - 2) /
          CuspForm.peterssonInnerFd (levelOneNewformBasis _ F) (levelOneNewformBasis _ F) *
        levelOneNewformBasis _ F z * levelOneNewformBasis _ F w := by
  have h := hasSum_tau0Fibre hk z w
  have heven : Function.Even (tau0Fibre k z w) := fun x ↦ by
    by_cases hx : x = 0
    · simp [tau0Fibre, hx]
    · simp [tau0Fibre, hx]
  have htot := h.tsum_eq
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven h.summable] at htot
  rw [← htot]
  set C : ℂ := 2 * ((-2 * Real.pi * Complex.I) ^ k / (k - 1)!) *
    (((1 / (4 * Real.pi)) ^ ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) : ℝ) : ℂ)
  set b := levelOneNewformBasis ((k : ℤ))
  set c : Newform 1 (k : ℤ) → ℂ := fun F ↦ C / CuspForm.peterssonInnerFd (b F) (b F) * b F z * b F w
  have hterm : ∀ n : ℕ+, tau0Fibre k z w ((n : ℕ) : ℤ) = ∑ F, c F * primAF F n := by
    intro n
    have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    simp only [tau0Fibre, hn, ↓reduceIte]
    rw [heckeKernel_spectral (κ := k) hk hn, Int.natAbs_natCast]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [c]
    ring
  have h0 : tau0Fibre k z w 0 = 2 * (ModularForm.E (by omega : 3 ≤ k) z *
      ModularForm.E (by omega : 3 ≤ k) w) := by
    simp only [tau0Fibre, ↓reduceIte]
    rw [splitHol_eq]
  have hk0 : (0 : ℤ) < (k : ℤ) := by omega
  have hsF : ∀ F : Newform 1 (k : ℤ), Summable fun n : ℕ+ ↦ c F * primAF F n := fun F ↦
    (summable_pnat_of_LSeriesSummable_zero
      (LSeriesSummable_primAF hk0 F (by push_cast; norm_num; exact_mod_cast (by omega : 2 < k)))).mul_left _
  rw [h0, tsum_congr hterm, Summable.tsum_finsetSum fun F _ ↦ hsF F, nsmul_eq_mul]
  have e : (2 * (ModularForm.E (by omega : 3 ≤ k) z * ModularForm.E (by omega : 3 ≤ k) w) +
      (2 : ℕ) * ∑ F, ∑' n : ℕ+, c F * primAF F n) / 2 -
      ModularForm.E (by omega : 3 ≤ k) z * ModularForm.E (by omega : 3 ≤ k) w =
      ∑ F, ∑' n : ℕ+, c F * primAF F n := by push_cast; ring
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [tsum_mul_left, tsum_pnat_eq_LSeries_zero (fun n ↦ primAF F n)]
  have hL := LSeries_primAF hk0 F (s := 0) (by push_cast; norm_num; exact_mod_cast (by omega : 2 < k))
  have e1 : (0 : ℂ) + ((k : ℤ) : ℂ) = k := by push_cast; ring
  have e2 : 2 * (0 : ℂ) + 2 * ((k : ℤ) : ℂ) - 2 = 2 * k - 2 := by push_cast; ring
  rw [e1, e2, show (0 : ℂ) + 2 * ((k : ℤ) : ℂ) - 2 = 2 * k - 2 by push_cast; ring] at hL
  rw [← hL]
  simp only [c]
  ring

/-! ## Positivity of the cusp part of the pullback -/

/-- The cusp part of the pullback: `E^{(2)}_k(diag(z, w)) − E_k(z)E_k(w)`. -/
noncomputable def garrettCusp (k : ℕ) (hk : 3 ≤ k) (z w : ℍ) : ℂ :=
  holPl k z 0 w / 2 - ModularForm.E hk z * ModularForm.E hk w

/-- The positive spectral weight of `F` in Garrett's formula. -/
noncomputable def garrettWeight (k : ℕ) (F : Newform 1 (k : ℤ)) : ℂ :=
  (spectralConst k : ℂ) * LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k - 2) /
    CuspForm.peterssonInnerFd (levelOneNewformBasis _ F) (levelOneNewformBasis _ F)

theorem garrettWeight_pos {k : ℕ} (hk : 6 < k) (F : Newform 1 (k : ℤ)) : 0 < garrettWeight k F :=
  div_pos (mul_pos (Complex.zero_lt_real.mpr (spectralConst_pos (by omega)))
    (LSeries_symSq_garrett_pos (by omega) F)) (peterssonInnerFd_newform_pos F)

/-- **Garrett's formula, reflected**: `(−1)^{k/2} ζ(k)ζ(2k − 2) · (cusp part)(z, −w̄) = Σ_F w_F F(z) conj F(w)`,
every `w_F > 0`. -/
theorem garrettCusp_J {k : ℕ} (hk : 6 < k) (he : Even k) [Fintype (Newform 1 (k : ℤ))] (z w : ℍ) :
    (-1 : ℂ) ^ (k / 2) * (riemannZeta k * riemannZeta (2 * k - 2)) *
        garrettCusp k (by omega) z (UpperHalfPlane.J • w : ℍ) =
      ∑ F : Newform 1 (k : ℤ), garrettWeight k F *
        (levelOneNewformBasis _ F z * (starRingEnd ℂ) (levelOneNewformBasis _ F w)) := by
  rw [mul_assoc, garrettCusp, garrett_pullback hk z (UpperHalfPlane.J • w : ℍ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [newform_J_smul, garrettWeight, ← sign_mul_const he]
  ring

/-- **The cusp part of Garrett's pullback is a positive semidefinite kernel**: for even `k > 6`,
`(−1)^{k/2} Σ cᵢ conj(cⱼ) (E^{(2)}_k − E_k ⊗ E_k)(zᵢ, −z̄ⱼ) ≥ 0`. -/
theorem garrettCusp_posSemidef {k : ℕ} (hk : 6 < k) (he : Even k) [Fintype (Newform 1 (k : ℤ))]
    {ι : Type*} (s : Finset ι) (z : ι → ℍ) (c : ι → ℂ) :
    0 ≤ (-1 : ℂ) ^ (k / 2) * ∑ i ∈ s, ∑ j ∈ s,
        c i * (starRingEnd ℂ) (c j) * garrettCusp k (by omega) (z i) (UpperHalfPlane.J • z j : ℍ) := by
  have hq := quadratic_of_kernel s c
    (fun i j ↦ (-1 : ℂ) ^ (k / 2) * (riemannZeta k * riemannZeta (2 * k - 2)) *
      garrettCusp k (by omega) (z i) (UpperHalfPlane.J • z j : ℍ))
    (garrettWeight k) (fun F i ↦ levelOneNewformBasis _ F (z i)) (fun i j ↦ garrettCusp_J hk he _ _)
  have h0 : 0 ≤ ∑ F : Newform 1 (k : ℤ), garrettWeight k F *
      (Complex.normSq (∑ i ∈ s, c i * levelOneNewformBasis _ F (z i)) : ℂ) :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (garrettWeight_pos hk F).le
      (by exact_mod_cast Complex.normSq_nonneg _)
  have hz1 : 0 < riemannZeta k := by
    have := riemannZeta_pos_of_one_lt (x := k) (by exact_mod_cast (by omega : 1 < k)); simpa
  have hz2 : 0 < riemannZeta (2 * k - 2) := by
    have := riemannZeta_pos_of_one_lt (x := 2 * k - 2)
      (by have h6 : (6 : ℝ) < k := (by exact_mod_cast hk); linarith)
    simpa using this
  obtain ⟨r, hr, hr'⟩ := exists_ofReal_of_pos (mul_pos hz1 hz2)
  set X := (-1 : ℂ) ^ (k / 2) * ∑ i ∈ s, ∑ j ∈ s,
    c i * (starRingEnd ℂ) (c j) * garrettCusp k (by omega) (z i) (UpperHalfPlane.J • z j : ℍ)
  have hX : (r : ℂ) * X = ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) *
      ((-1 : ℂ) ^ (k / 2) * (riemannZeta k * riemannZeta (2 * k - 2)) *
        garrettCusp k (by omega) (z i) (UpperHalfPlane.J • z j : ℍ)) := by
    rw [hr']
    simp only [X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hX' : X = ((r⁻¹ : ℝ) : ℂ) * ((r : ℂ) * X) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast; field_simp
  rw [hX', hX, hq]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le)) h0

end TauTrack.Siegel
