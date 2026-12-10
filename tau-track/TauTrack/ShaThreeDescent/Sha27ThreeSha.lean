module

public import TauTrack.ShaThreeDescent.Sha27ThreeShaPhi
public import TauTrack.BirchSwinnertonDyerCM.ShaTransfer
public import TauTrack.BirchSwinnertonDyerCM.Curve27OneInput

/-!
# `Ш(27a3)[3] = 0`

S56, Ш[3] batch (stage H). Let `φ = phi27 : E → E'` (27a3 → 27a1, Vélu) and
`φ̂` its dual, so that `φ̂ ∘ φ = [3]` on `E` (TauCeti `ofIsogeny_dual_comp_ofIsogeny`). On
Shafarevich–Tate groups (TauCeti `shafarevichTateMap`, functorial by `shafarevichTateMap_comp`):

* if `3c = 0` in `Ш(E)`, then `φ̂_*(φ_* c) = 3c = 0`, so `φ_* c ∈ Ш(E')[φ̂] = 0` (stage D);
* so `c ∈ Ш(E)[φ] = 0` (stage G).

Since `E27Q` is the curve on which `phi27` is built, no change of variables is needed: TauCeti's
`sha_eq_shafarevichTateGroup` identifies `E27Q.sha` with `Ш(E)` for our family of embeddings `τ`.

With `Ш[2] = 0` (S56 `sha_torsionBy_two_E27Q`), a finite `Ш(E)` with no `p`-torsion for `p ≥ 5` is
trivial (Cauchy's theorem), so BSD for 27a3 (`birchSwinnertonDyer_27a3_of_sha`) needs only that.

Worked example: `Ш(E)[3]` sits in `Sel_3(E)`, which the two descents bound by `#Sel_φ · #Sel_φ̂ = 3 · 1`;
the three classes of `Sel_φ` are the images of `E'(ℚ) = {O, (3, 4), (3, −5)}`, so none is left over for
`Ш`.

## Main results

* `torsionBy_shafarevichTateGroup_three_E27Q`: `Ш(E)[3] = 0` for any family `τ`.
* `sha_torsionBy_three_E27Q`: **`AddSubgroup.torsionBy E27Q.sha 3 = ⊥`**.
* `natCard_sha_E27Q_eq_one`: `#Ш = 1` from finiteness and `Ш[p] = 0` for primes `p ≥ 5`.
* `birchSwinnertonDyer_27a3_of_sha_primes`: BSD for 27a3 from those two inputs.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.EtaQuotients TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Ш(E)[3] = 0`** for `E : y² + y = x³`, for any family of embeddings `τ`. -/
theorem torsionBy_shafarevichTateGroup_three_E27Q :
    AddSubgroup.torsionBy (E27Q.shafarevichTateGroup τ) 3 = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro c hc
  have hc : (3 : ℤ) • c = 0 := hc
  have hd : (Hom.ofIsogeny phi27).shafarevichTateMap τ c ∈ phi27.dual.shafarevichTateGroupKer τ := by
    rw [shafarevichTateGroupKer_eq_ker_shafarevichTateMap, AddMonoidHom.mem_ker,
      ← AddMonoidHom.comp_apply, ← Hom.shafarevichTateMap_comp, ofIsogeny_dual_comp_ofIsogeny,
      Hom.shafarevichTateMap_nsmul, Hom.shafarevichTateMap_id, degree_phi27,
      AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, ← natCast_zsmul]
    exact_mod_cast hc
  rw [shafarevichTateGroupKer_dual_phi27_eq_bot, AddSubgroup.mem_bot] at hd
  have hc' : c ∈ phi27.shafarevichTateGroupKer τ := by
    rw [shafarevichTateGroupKer_eq_ker_shafarevichTateMap, AddMonoidHom.mem_ker]
    exact hd
  rw [shafarevichTateGroupKer_phi27_eq_bot, AddSubgroup.mem_bot] at hc'
  exact hc'

/-- `torsionBy` of two equal subgroups. -/
theorem torsionBy_eq_bot_congr {G : Type*} [AddCommGroup G] {A B : AddSubgroup G} (h : A = B)
    (n : ℕ) (hB : AddSubgroup.torsionBy B n = ⊥) : AddSubgroup.torsionBy A n = ⊥ := by
  subst h
  exact hB

/-- **`Ш(27a3)[3] = 0`**, for `Ш` as TauCeti's Birch–Swinnerton-Dyer statement reads it. -/
theorem sha_torsionBy_three_E27Q : AddSubgroup.torsionBy E27Q.sha 3 = ⊥ := by
  let τ₀ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion := fun _ ↦ IsSepClosed.lift
  exact torsionBy_eq_bot_congr (E27Q.sha_eq_shafarevichTateGroup τ₀) 3
    (torsionBy_shafarevichTateGroup_three_E27Q τ₀)

/-- **`#Ш(27a3) = 1`** once `Ш` is finite and has no `p`-torsion for primes `p ≥ 5`; the primes 2
and 3 are done (`sha_torsionBy_two_E27Q`, `sha_torsionBy_three_E27Q`). -/
theorem natCard_sha_E27Q_eq_one (hfin : Finite E27Q.sha)
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → AddSubgroup.torsionBy E27Q.sha p = ⊥) :
    Nat.card E27Q.sha = 1 := by
  have := hfin
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    exact hp.one_lt.ne hx
  have hmem : x ∈ AddSubgroup.torsionBy E27Q.sha p := by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← hx]
    exact addOrderOf_nsmul_eq_zero x
  have hbot : AddSubgroup.torsionBy E27Q.sha p = ⊥ := by
    rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
      have := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
      omega) with rfl | rfl | h5
    · exact ShaTransfer.sha_torsionBy_two_E27Q
    · exact sha_torsionBy_three_E27Q
    · exact h p hp h5
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact hx0 hmem

/-- **BSD for 27a3** from finiteness of `Ш` and `Ш[p] = 0` for primes `p ≥ 5`. -/
theorem birchSwinnertonDyer_27a3_of_sha_primes (hfin : Finite E27Q.sha)
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → AddSubgroup.torsionBy E27Q.sha p = ⊥) :
    E27Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_27a3_of_sha (natCard_sha_E27Q_eq_one hfin h)

end TauTrack.ShaThreeDescent.Sha27Three
