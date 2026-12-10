module

public import TauTrack.SiegelEisenstein.LagrangianHeckeSum
public import TauTrack.SingularSeries.PluckerSingularSeries

/-!
# The Plücker points with `a ≠ 0` (S65, stage F1)

Write a Plücker point of `Sp₄(ℤ)` as `(a, b, c, d, x)` with `ad − bc = −x²`, so that the pairing with
`Z = (z τ; τ w)` is `⟨p, π(Z)⟩ = a(zw − τ²) + bz + cw + d − 2xτ` (`Lfun`). The coordinate
`a = det C` sorts the points by the rank of the bottom-left block. For the Fourier coefficients of
the Siegel Eisenstein series the points with `a ≠ 0` carry the positive definite coefficients.

* `Lfun_eq_det`: **if `a ≠ 0` then `⟨p, π(Z)⟩ = a · det(Z + S)`** with
  `S = (1/a)(c x; x b)`. The Plücker relation fixes `d = (bc − x²)/a`.
* `exists_heckeM_eq`: every primitive integral matrix `M` with `det M = x²` is the Hecke matrix of
  some Lagrangian with that `x`. For `x ≠ 0` this is `heckeM_surj`; for `x = 0` the matrix is an
  outer product of primitive vectors, and the Lagrangian is split.
* `rankTwoEquiv`: **for `a ≠ 0`, the Plücker points with that `a` are in bijection with the triples
  `(b, c, x) ∈ ℤ³` with `a ∣ bc − x²` and `(b, a; (bc − x²)/a, c)` primitive** (`RankTwoData a`).
* `rankTwoData_shift`: the set is stable under `(b, c, x) ↦ (b + a n₂₂, c + a n₁₁, x + a n₁₂)`,
  which is `S ↦ S + N` for `N` symmetric integral. So the points with a given `a` are the integral
  translates of finitely many residues modulo `a`.
* `mem_rankTwoData_iff`: **membership is the condition `plCond a` of the exponential sum `S_T(a)`**
  (`SingularSeries/PluckerSingularSeries.lean`), checked prime by prime.

## Status

Done (30 Nov 2026): everything above.
-/

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace TauTrack.Siegel

open DegreeOne

/-- **Every primitive matrix of determinant `x²` is a Hecke matrix**, for every `x` including `0`. -/
theorem exists_heckeM_eq {x : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = x ^ 2)
    (hprim : IsPrimMat M) : ∃ γ : symplecticGroup (Fin 2) ℤ, plX γ = x ∧ heckeM γ = M := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hdet : M.det = 0 := by rw [hM]; ring
    obtain ⟨u, v, hu, hv, huv⟩ := exists_outer_of_det_zero hdet hprim
    let v₁ : EisensteinSeries.gammaSet 1 1 0 :=
      ⟨![u 0, u 1], (EisensteinSeries.mem_gammaSet_one _).mpr (by simpa using hu)⟩
    let v₂ : EisensteinSeries.gammaSet 1 1 0 :=
      ⟨![v 1, v 0], (EisensteinSeries.mem_gammaSet_one _).mpr (by simpa using hv.symm)⟩
    refine ⟨splitSp (mkSL v₁) (mkSL v₂), (pl2_splitSp _ _).2.1, ?_⟩
    obtain ⟨h01, -, h03, h12, -, h23⟩ := pl2_splitSp (mkSL v₁) (mkSL v₂)
    have r1 := mkSL_row v₁; have r2 := mkSL_row v₂
    ext i j; fin_cases i <;> fin_cases j
    · rw [huv]; simp [heckeM, plB, h03, r1, r2, v₁, v₂]
    · rw [huv]; simp [heckeM, plA, h01, r1, r2, v₁, v₂]
    · rw [huv]; simp [heckeM, plD, h23, r1, r2, v₁, v₂]
    · rw [huv]; simp [heckeM, plC, h12, r1, r2, v₁, v₂]
  · exact heckeM_surj hx hM hprim

/-- **`⟨p, π(Z)⟩ = a · det(Z + S)` with `S = (1/a)(c x; x b)`** when `a ≠ 0`. -/
theorem Lfun_eq_det {p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ} (hp : p ∈ pluckerSet 2)
    (ha : qa p ≠ 0) (z τ w : ℂ) :
    Lfun p z τ w = (qa p : ℂ) * ((z + qc p / qa p) * (w + qb p / qa p) - (τ + qx p / qa p) ^ 2) := by
  have hr := rel_of_mem hp
  have ha' : (qa p : ℂ) ≠ 0 := by exact_mod_cast ha
  have hr' : (qa p : ℂ) * qd p = qb p * qc p - qx p ^ 2 := by
    have : ((qa p * qd p - qb p * qc p : ℤ) : ℂ) = ((-qx p ^ 2 : ℤ) : ℂ) := by rw [hr]
    push_cast at this; linear_combination this
  have hd : (qd p : ℂ) = (qb p * qc p - qx p ^ 2) / qa p := by
    rw [eq_div_iff ha']; linear_combination hr'
  unfold Lfun
  rw [hd]
  field_simp
  ring

/-- The residue data of the Plücker points with a given `a`: triples `(b, c, x)` with
`a ∣ bc − x²` and `(b, a; (bc − x²)/a, c)` primitive. -/
def RankTwoData (a : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {t | a ∣ t.1 * t.2.1 - t.2.2 ^ 2 ∧ IsPrimMat !![t.1, a; (t.1 * t.2.1 - t.2.2 ^ 2) / a, t.2.1]}

theorem qa_eq_heckeMp (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) : qa p = heckeMp p 0 1 := by
  simp [heckeMp]

theorem qd_eq_div {p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ} (hp : p ∈ pluckerSet 2)
    (ha : qa p ≠ 0) : qd p = (qb p * qc p - qx p ^ 2) / qa p := by
  have hr := rel_of_mem hp
  rw [show qb p * qc p - qx p ^ 2 = qa p * qd p by linarith, Int.mul_ediv_cancel_left _ ha]

/-- The map from the Plücker points with `a` to their residue data. -/
def toRankTwo {a : ℤ} (ha : a ≠ 0) (p : {p : pluckerSet 2 // qa p.1 = a}) : RankTwoData a :=
  ⟨(qb p.1.1, qc p.1.1, qx p.1.1), by
    obtain ⟨⟨p, hp⟩, hpa⟩ := p
    have hr := rel_of_mem hp
    have hd := qd_eq_div hp (by rw [hpa]; exact ha)
    refine ⟨⟨qd p, by simp only; rw [← hpa]; linarith⟩, ?_⟩
    have hprim := (heckeMp_mem ⟨p, hp⟩).2
    simp only at hpa ⊢
    rw [← hpa, ← hd]
    convert hprim using 1
    ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

/-- **The Plücker points with a given `a ≠ 0` are the triples `(b, c, x)` of `RankTwoData a`.** -/
noncomputable def rankTwoEquiv {a : ℤ} (ha : a ≠ 0) :
    {p : pluckerSet 2 // qa p.1 = a} ≃ RankTwoData a :=
  Equiv.ofBijective (toRankTwo ha) <| by
    constructor
    · rintro ⟨⟨p, hp⟩, hpa⟩ ⟨⟨p', hp'⟩, hpa'⟩ h
      simp only [toRankTwo, Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨hb, hc, hx⟩ := h
      obtain ⟨γ, rfl⟩ := hp
      obtain ⟨γ', rfl⟩ := hp'
      have hd := qd_eq_div ⟨γ, rfl⟩ (by rw [hpa]; exact ha)
      have hd' := qd_eq_div ⟨γ', rfl⟩ (by rw [hpa']; exact ha)
      have hM : heckeM γ = heckeM γ' := by
        rw [← heckeMp_plucker, ← heckeMp_plucker]
        have hqd : qd (plucker γ.1) = qd (plucker γ'.1) := by
          rw [hd, hd', hb, hc, hx]; exact congrArg _ (hpa.trans hpa'.symm)
        ext i j; fin_cases i <;> fin_cases j <;> simp [heckeMp]
        · exact hb
        · exact hpa.trans hpa'.symm
        · exact hqd
        · exact hc
      exact Subtype.ext (Subtype.ext (plucker_eq_of_heckeM_eq hx hM))
    · rintro ⟨⟨b, c, x⟩, ⟨e, he⟩, hprim⟩
      simp only at he hprim
      have hdet : (!![b, a; (b * c - x ^ 2) / a, c]).det = x ^ 2 := by
        rw [det_fin_two_of, he, Int.mul_ediv_cancel_left _ ha]; linarith
      obtain ⟨γ, hγx, hγM⟩ := exists_heckeM_eq hdet hprim
      have hM := hγM
      rw [← heckeMp_plucker] at hM
      have e01 := congrFun (congrFun hM 0) 1
      have e00 := congrFun (congrFun hM 0) 0
      have e11 := congrFun (congrFun hM 1) 1
      simp [heckeMp] at e01 e00 e11
      exact ⟨⟨⟨plucker γ.1, γ, rfl⟩, e01⟩, Subtype.ext (Prod.ext e00 (Prod.ext e11 hγx))⟩

/-- **Shifting by a symmetric integral matrix keeps the residue data**:
`(b, c, x) ↦ (b + a n₂₂, c + a n₁₁, x + a n₁₂)`. -/
theorem rankTwoData_shift {a : ℤ} (ha : a ≠ 0) {b c x : ℤ} (h : (b, c, x) ∈ RankTwoData a)
    (n₁₁ n₁₂ n₂₂ : ℤ) : (b + a * n₂₂, c + a * n₁₁, x + a * n₁₂) ∈ RankTwoData a := by
  obtain ⟨⟨e, he⟩, hprim⟩ := h
  simp only at he hprim
  have he' : (b + a * n₂₂) * (c + a * n₁₁) - (x + a * n₁₂) ^ 2 =
      a * (e + b * n₁₁ + c * n₂₂ + a * n₂₂ * n₁₁ - 2 * x * n₁₂ - a * n₁₂ ^ 2) := by
    linear_combination he
  refine ⟨⟨_, he'⟩, ?_⟩
  simp only
  rw [he', Int.mul_ediv_cancel_left _ ha]
  rw [he, Int.mul_ediv_cancel_left _ ha] at hprim
  intro q hq hall
  obtain ⟨h1, h2, h3, h4⟩ := hall
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Fin.isValue] at h1 h2 h3 h4
  apply hprim q hq
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Fin.isValue]
  have hb : (q : ℤ) ∣ b := by
    have := dvd_sub h1 (dvd_mul_of_dvd_left h2 n₂₂); simpa using this
  have hc : (q : ℤ) ∣ c := by
    have := dvd_sub h4 (dvd_mul_of_dvd_left h2 n₁₁); simpa using this
  have hx2 : (q : ℤ) ∣ x ^ 2 := by
    have : x ^ 2 = b * c - a * e := by linarith
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hb c) (dvd_mul_of_dvd_left h2 e)
  have hx : (q : ℤ) ∣ x := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hx2
  refine ⟨hb, h2, ?_, hc⟩
  have key : e = (e + b * n₁₁ + c * n₂₂ + a * n₂₂ * n₁₁ - 2 * x * n₁₂ - a * n₁₂ ^ 2) - b * n₁₁ -
      c * n₂₂ - a * n₂₂ * n₁₁ + 2 * x * n₁₂ + a * n₁₂ ^ 2 := by ring
  rw [key]
  refine dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub h3 (dvd_mul_of_dvd_left hb _))
    (dvd_mul_of_dvd_left hc _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _)) (dvd_mul_of_dvd_left h2 _)

/-- **The residue data are the triples of `plCond`**, the condition summed over in `S_T(a)`. -/
theorem mem_rankTwoData_iff {a : ℕ} (ha : a ≠ 0) (b c x : ℤ) :
    (b, c, x) ∈ RankTwoData a ↔ plCond a b c x := by
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  simp only [RankTwoData, Set.mem_setOf_eq, plCond, IsPrimMat]
  refine and_congr_right fun ⟨d, hd⟩ ↦ ?_
  rw [hd, Int.mul_ediv_cancel_left _ ha']
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Fin.isValue]
  have hdℓ : ∀ ℓ : ℕ, (ℓ : ℤ) ∣ d ↔ (a : ℤ) * ℓ ∣ a * d := fun ℓ ↦ (mul_dvd_mul_iff_left ha').symm
  constructor
  · intro h ℓ hℓ hla ⟨hb, hc, _, hq⟩
    exact h ℓ hℓ ⟨hb, by exact_mod_cast hla, (hdℓ ℓ).mpr hq, hc⟩
  · intro h ℓ hℓ ⟨hb, hla, hdl, hc⟩
    have hla' : ℓ ∣ a := by exact_mod_cast hla
    have hx2 : (ℓ : ℤ) ∣ x ^ 2 := by
      have : x ^ 2 = b * c - a * d := by linarith
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hb c) (dvd_mul_of_dvd_left hla d)
    have hx : (ℓ : ℤ) ∣ x := (Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow hx2
    exact h ℓ hℓ hla' ⟨hb, hc, hx, (hdℓ ℓ).mp hdl⟩

end TauTrack.Siegel
