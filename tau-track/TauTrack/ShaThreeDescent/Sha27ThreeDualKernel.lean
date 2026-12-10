module

public import TauTrack.ShaThreeDescent.Sha27ThreeKernel
public import TauTrack.ShaThreeDescent.Sha27ThreeMu
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

/-!
# `E'(ℚ₃)[φ̂] = 0`

S56, Ш[3] batch (stage C3c). Let `K ⊇ ℚ` and `ψ = φ_K`. All three points of
`E(Kˢ)[ψ]` are `K`-rational (`natCard_ker_phi27_map`), so `G_K` acts trivially on them. A point
`Q ∈ E'(K)` killed by `ψ̂` is a Galois-invariant element of `E'(Kˢ)[ψ̂]`; by the equivariance of
TauCeti's isogeny Weil pairing `e_ψ : E(Kˢ)[ψ] × E'(Kˢ)[ψ̂] → μ₃` (`kerCoeffWeilPairing_smul`), each
value `e_ψ(P, Q)` is then a Galois-invariant cube root of unity. If `K` has none but 1 (for `K = ℚ₃`:
`eq_zero_of_mem_H0_kummerCoeff_three`), all values vanish and `Q = 0` by nondegeneracy
(`kerCoeffWeilPairing_nondegenerate_right`). In other words `E'[φ̂] ≅ μ₃` as Galois modules over any
`K ⊇ ℚ`, read off through the pairing without naming the isomorphism.

## Main results

* `ker_dual_phi27_map_eq_bot`: `E'(K)[φ̂] = 0` when `μ₃(Kˢ)` has no nonzero invariants.
* `ker_dual_phi27_primeThree_eq_bot`: **`E'(ℚ₃)[φ̂] = 0`**.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.ContCohomology IsDedekindDomain

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

variable (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K]

/-- **`G_K` acts trivially on `E(Kˢ)[φ]`**: the three points of the geometric kernel are already the
three points of `E(K)[φ]`. -/
theorem smul_kerCoeff_phi27_map (σ : AbsoluteGaloisGroup K)
    (P : (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff) : σ • P = P := by
  have hdeg : (phi27.map (algebraMap ℚ K)).degree = 3 := by rw [Isogeny.degree_map, degree_phi27]
  have hsep : Algebra.IsSeparable (phi27.map (algebraMap ℚ K)).fieldPullback.fieldRange
      (E27Q.map (algebraMap ℚ K)).toAffine.FunctionField :=
    ((phi27.map (algebraMap ℚ K)).isSeparable_dual_and_self_iff.2 (by rw [hdeg]; norm_num)).2
  have hc := Isogeny.natCard_kerCoeff_eq_degree (phi27.map (algebraMap ℚ K))
  have : Finite (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hc, hdeg]; norm_num)
  have hH : Nat.card (H0 (AbsoluteGaloisGroup K) (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff) = 3 := by
    rw [← Nat.card_congr (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).kerPointMapEquivInvariants.toEquiv]
    exact natCard_ker_phi27_map K
  have htop : H0 (AbsoluteGaloisGroup K) (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (by rw [hH, hc, hdeg])
  have hP : P ∈ H0 (AbsoluteGaloisGroup K) (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff := htop ▸ AddSubgroup.mem_top P
  exact (FixedPoints.mem_addSubgroup _ _ _).1 hP σ

/-- **`E'(K)[φ̂] = 0` when `K` has no cube roots of unity but 1**, read on the Galois side. -/
theorem ker_dual_phi27_map_eq_bot
    (hμ : ∀ x ∈ H0 (AbsoluteGaloisGroup K) (KummerCoeff K 3), x = 0) :
    (Hom.ofIsogeny (phi27.map (algebraMap ℚ K)).dual).pointMapHom.ker = ⊥ := by
  set ψ := phi27.map (algebraMap ℚ K)
  have hdeg : ψ.degree = 3 := by rw [Isogeny.degree_map, degree_phi27]
  have hn : IsUnit (ψ.degree : K) := by rw [hdeg]; exact IsUnit.mk0 _ (by norm_num)
  have hμ' : ∀ n, n = 3 → ∀ x ∈ H0 (AbsoluteGaloisGroup K) (KummerCoeff K n), x = 0 := by
    rintro n rfl; exact hμ
  rw [AddSubgroup.eq_bot_iff_forall]
  intro Q hQ
  set e := (Hom.ofIsogeny ψ.dual).kerPointMapEquivInvariants
  have hq0 : ((e ⟨Q, hQ⟩ : H0 _ _) : (Hom.ofIsogeny ψ.dual).KerCoeff) = 0 := by
    refine ψ.kerCoeffWeilPairing_nondegenerate_right hn fun P ↦ hμ' _ hdeg _ ?_
    rw [FixedPoints.mem_addSubgroup]
    intro σ
    have hq := (FixedPoints.mem_addSubgroup _ _ _).1 (e ⟨Q, hQ⟩).property σ
    rw [← kerCoeffWeilPairing_smul, smul_kerCoeff_phi27_map K σ P, hq]
  have : e ⟨Q, hQ⟩ = 0 := Subtype.ext hq0
  rw [← map_zero e, e.injective.eq_iff] at this
  exact congrArg Subtype.val this

/-- **`E'(ℚ₃)[φ̂] = 0`**: no point of `y² + y = x³ − 7` over `ℚ₃` but `O` is killed by the dual
isogeny. (The geometric kernel of `φ̂` is `{O, (0, (−1 ± 3√−3)/2)}`, and `√−3 ∉ ℚ₃`.) -/
theorem ker_dual_phi27_primeThree_eq_bot [DecidableEq (primeThree.adicCompletion ℚ)]
    [Algebra ℚ (primeThree.adicCompletion ℚ)] :
    (Hom.ofIsogeny (phi27.map (algebraMap ℚ (primeThree.adicCompletion ℚ))).dual).pointMapHom.ker = ⊥ :=
  ker_dual_phi27_map_eq_bot _ fun _ hx ↦ eq_zero_of_mem_H0_kummerCoeff_three hx

theorem natCard_ker_dual_phi27_primeThree [DecidableEq (primeThree.adicCompletion ℚ)]
    [Algebra ℚ (primeThree.adicCompletion ℚ)] :
    Nat.card (Hom.ofIsogeny
      (phi27.map (algebraMap ℚ (primeThree.adicCompletion ℚ))).dual).pointMapHom.ker = 1 := by
  rw [ker_dual_phi27_primeThree_eq_bot, AddSubgroup.card_bot]

end TauTrack.ShaThreeDescent.Sha27Three
