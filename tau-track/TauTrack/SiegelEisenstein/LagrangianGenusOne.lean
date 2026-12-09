module

public import TauTrack.SiegelEisenstein.LagrangianEpstein
public import TauTrack.Siegel.DegreeOne
public import TauTrack.Zeros.CoprimeEisenstein
public import TauTrack.Zeros.IdealCount
public import TauTrack.GaussianSurface.IdealSum


/-!
# Genus one: the Lagrangian orbit sum is the coprime Eisenstein series

* `pluckerSetOneEquiv`: the Plücker points of `Sp(2, ℤ)` are the coprime pairs `(c, d)`
  (Mathlib's `gammaSet 1 1 0`), via `SL(2, ℤ) → Sp(2, ℤ)` (`DegreeOne.spOf`).
* `siegelEpstein_one`: **`E_1(z, s) = Σ_{gcd(c,d)=1} y^s/|cz + d|^{2s}`** (`coprimeEisenstein`).
* `riemannZeta_mul_siegelEpstein_one`: `ζ(2s) E_1(z, s) = E*(z, s)`.
* `siegelEpstein_one_I`: at the CM point, `ζ(2s) E_1(i, s) = 4 ζ_{ℚ(i)}(s)`.
* `dedekindZeta_eq_siegelEpstein`: `ζ_{ℚ(i)}(s − 1) = ¼ ζ(2s − 2) E_1(i, s − 1)`. With
  `TauTrack.GaussianSurface.idealLSeries_absNorm`, the Tate-class factor of the central object
  `L(H²/ℚ(i), s) = ζ_{ℚ(i)}(s − 1)⁴ L(ψ, s) L(ψ̄, s)` (`GaussianSurface/IdealSum.lean`) is the fourth power of
  the genus-one Lagrangian orbit sum at `i` (`idealLSeries_absNorm_eq_siegelEpstein`).

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only.
* `Siegel/FundamentalDomain.lean`'s `smul_gU_val` was renamed `smul_gU_val'` on 29 Nov 2026 (it
  clashed with `Siegel/Fourier.lean`'s), so this file and `GaussianSurface/IdealSum.lean` can now be imported
  together.
-/

@[expose] public section

open Matrix UpperHalfPlane EisensteinSeries
open scoped MatrixGroups

namespace TauTrack.Siegel

open DegreeOne

theorem univCard_one : univCard 1 = Set.powersetCard.ofSingleton 0 := by
  apply Subtype.ext
  simp [univCard, Set.powersetCard.ofSingleton]

theorem plucker_spOf (γ : SL(2, ℤ)) (k : Fin 2) :
    plucker (spOf γ).1 (Set.powersetCard.ofSingleton k) = γ 1 k := by
  rw [plucker, univCard_one, compound_ofSingleton]
  fin_cases k <;> rfl

theorem height_toSiegel (z : ℍ) : height (toSiegel z) = z.im := by
  simp [height, toSiegel_val, m1_map]

/-- The bottom row `(c, d)` of a Plücker point in genus one. -/
noncomputable def rowOfPl (p : Set.powersetCard (Fin (1 + 1)) 1 → ℤ) : Fin 2 → ℤ :=
  ![p (Set.powersetCard.ofSingleton 0), p (Set.powersetCard.ofSingleton 1)]

theorem rowOfPl_spOf (γ : SL(2, ℤ)) : rowOfPl (plucker (spOf γ).1) = γ.1 1 := by
  funext k; fin_cases k <;> simp [rowOfPl, plucker_spOf]

theorem rowOfPl_mem (p : pluckerSet 1) : rowOfPl p.1 ∈ gammaSet 1 1 0 := by
  obtain ⟨M, hM⟩ := p.2
  obtain ⟨γ, rfl⟩ := exists_spOf M
  have e : p.1 = plucker (spOf γ).1 := hM.symm
  rw [e, rowOfPl_spOf, mem_gammaSet_one]
  have h := γ.det_coe
  rw [det_fin_two] at h
  exact ⟨-γ 0 1, γ 0 0, by linear_combination h⟩

theorem exists_SL2_row (v : gammaSet 1 1 0) : ∃ γ : SL(2, ℤ), γ.1 1 = v.1 := by
  obtain ⟨u, w, h⟩ := (mem_gammaSet_one v.1).mp v.2
  refine ⟨⟨!![w, -u; v.1 0, v.1 1], by rw [det_fin_two_of]; linear_combination h⟩, ?_⟩
  funext k; fin_cases k <;> rfl

/-- **Genus one: the Plücker points are the coprime pairs.** -/
noncomputable def pluckerSetOneEquiv : pluckerSet 1 ≃ gammaSet 1 1 0 :=
  Equiv.ofBijective (fun p ↦ ⟨rowOfPl p.1, rowOfPl_mem p⟩) <| by
    constructor
    · intro p q h
      have h' : rowOfPl p.1 = rowOfPl q.1 := congrArg Subtype.val h
      apply Subtype.ext
      funext J
      obtain ⟨k, rfl⟩ := Set.powersetCard.ofSingleton.surjective J
      have := congrFun h' k
      fin_cases k <;> simpa [rowOfPl] using this
    · intro v
      obtain ⟨γ, hγ⟩ := exists_SL2_row v
      exact ⟨⟨_, spOf γ, rfl⟩, Subtype.ext (by rw [← hγ]; exact rowOfPl_spOf γ)⟩

/-- **Genus one: `E_1(z, s)` is the coprime Eisenstein series** `Σ_{gcd(c,d)=1} y^s/|cz + d|^{2s}`. -/
theorem siegelEpstein_one (s : ℝ) (z : ℍ) :
    siegelEpstein 1 s (toSiegel z) = TauTrack.coprimeEisenstein s z := by
  rw [siegelEpstein, TauTrack.coprimeEisenstein, ← pluckerSetOneEquiv.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  obtain ⟨M, hM⟩ := p.2
  obtain ⟨γ, rfl⟩ := exists_spOf M
  have e : p.1 = plucker (spOf γ).1 := hM.symm
  have e2 : (pluckerSetOneEquiv p : Fin 2 → ℤ) = γ.1 1 := by
    show rowOfPl p.1 = _; rw [e, rowOfPl_spOf]
  rw [e2, TauTrack.epsteinTerm_bottomRow, e, siegelEpstein_term, toSiegel_smul, height_toSiegel]

/-- **Genus one: `ζ(2s) E_1(z, s) = E*(z, s)`**, the full Epstein zeta of the lattice `ℤ + ℤz`. -/
theorem riemannZeta_mul_siegelEpstein_one {s : ℝ} (hs : 1 < s) (z : ℍ) :
    riemannZeta (2 * s) * siegelEpstein 1 s (toSiegel z) = (TauTrack.realEisenstein s z : ℂ) := by
  rw [siegelEpstein_one, TauTrack.realEisenstein_eq_riemannZeta_mul hs]

open NumberField in
/-- **At the CM point `i`**: `ζ(2s) E_1(i, s) = 4 ζ_{ℚ(i)}(s)`. -/
theorem siegelEpstein_one_I {s : ℝ} (hs : 1 < s) :
    riemannZeta (2 * s) * siegelEpstein 1 s (toSiegel UpperHalfPlane.I) =
      4 * dedekindZeta (CyclotomicField 4 ℚ) s := by
  rw [riemannZeta_mul_siegelEpstein_one hs, TauTrack.realEisenstein_I_eq_dedekindZeta hs]

open NumberField in
/-- **The central object's Tate classes as a genus-one orbit sum**: for real `s > 2`,
`ζ_{ℚ(i)}(s − 1) = ¼ ζ(2s − 2) E_1(i, s − 1)`. With `TauTrack.GaussianSurface.idealLSeries_absNorm` this is the
algebraic factor `Σ_𝔞 N𝔞^{1−s}` of `L(H²/ℚ(i), s)` (`GaussianSurface/IdealSum.lean`), so that factor is
`(¼ ζ(2s − 2) E_1(i, s − 1))⁴`. -/
theorem dedekindZeta_eq_siegelEpstein {s : ℝ} (hs : 2 < s) :
    dedekindZeta (CyclotomicField 4 ℚ) (s - 1 : ℝ) =
      riemannZeta (2 * (s - 1 : ℝ)) * siegelEpstein 1 (s - 1) (toSiegel UpperHalfPlane.I) / 4 := by
  rw [siegelEpstein_one_I (by linarith)]
  ring

open NumberField Ideal in
/-- **The central object's Tate classes are the genus-one Lagrangian orbit sum at `i`**: for real
`s > 2`, `Σ_𝔞 N𝔞^{1−s} = ¼ ζ(2s − 2) E_1(i, s − 1)`, so in
`L(H²/ℚ(i), s) = (Σ_𝔞 N𝔞^{1−s})⁴ L(ψ, s) L(ψ̄, s)` the algebraic part is
`(¼ ζ(2s − 2) E_1(i, s − 1))⁴`. -/
theorem idealLSeries_absNorm_eq_siegelEpstein {s : ℝ} (hs : 2 < s) :
    TauTrack.GaussianSurface.idealLSeries (CyclotomicField 4 ℚ) (fun I ↦ (absNorm I : ℂ)) s =
      riemannZeta (2 * (s - 1 : ℝ)) * siegelEpstein 1 (s - 1) (toSiegel UpperHalfPlane.I) / 4 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [TauTrack.GaussianSurface.idealLSeries_absNorm, ← dedekindZeta_eq_siegelEpstein hs]
  push_cast
  rfl

end TauTrack.Siegel
