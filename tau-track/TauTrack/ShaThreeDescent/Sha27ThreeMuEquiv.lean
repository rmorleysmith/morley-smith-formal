module

public import TauTrack.ShaThreeDescent.Sha27ThreeDualKernel

/-!
# `E'[φ̂] ≅ μ₃` as Galois modules, and on `H¹`

S56, Ш[3] batch (stage B1a). Let `φ : E₁ → E₂` be an isogeny over a field `K`
with `deg φ` invertible in `K`, and let `P ∈ E₁(Kˢ)[φ]` be a Galois-fixed point generating the
kernel. TauCeti's isogeny Weil pairing `e_φ : E₁(Kˢ)[φ] × E₂(Kˢ)[φ̂] → μ_n`
(`kerCoeffWeilPairing`, Silverman III.8) gives the map

`ε_P : E₂(Kˢ)[φ̂] → μ_n,  Q ↦ e_φ(P, Q)`,

which is `G_K`-equivariant because `P` is fixed (`kerCoeffWeilPairing_smul`), injective because `P`
generates and `e_φ` is nondegenerate in its second argument, and bijective by counting
(`#E₂(Kˢ)[φ̂] = #E₁(Kˢ)[φ] = n = #μ_n`). So `E₂[φ̂] ≅ μ_n` as Galois modules, and
`H¹(K, E₂[φ̂]) ≅ H¹(K, μ_n)` (TauCeti `explicitCoeff1Equiv`), the bridge from the `φ̂`-Selmer group to
Kummer theory.

For `φ = phi27 : 27a3 → 27a1` over any `K ⊇ ℚ`, every point of `E(Kˢ)[φ]` is fixed
(`smul_kerCoeff_phi27_map`, stage C3c) and the kernel has prime order 3, so any nonzero point
generates (`exists_zmultiples_eq_top_kerCoeff_phi27_map`).

## Main results

* `weilDualAt`: the equivariant map `ε_P`; `weilDualAt_injective`, `weilDualAt_bijective`.
* `h1WeilDualAt`: the isomorphism `H¹(K, E₂[φ̂]) ≃+ H¹(K, μ_n)`.
* `exists_zmultiples_eq_top_kerCoeff_phi27_map`: a generator of `E(Kˢ)[φ]` for `φ = phi27`.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

section Generic

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (hn : IsUnit (φ.degree : K))
  (P : (Hom.ofIsogeny φ).KerCoeff) (hP : ∀ σ : AbsoluteGaloisGroup K, σ • P = P)

/-- **Pairing with a Galois-fixed kernel point**: `Q ↦ e_φ(P, Q)`, a `G_K`-equivariant map
`E₂(Kˢ)[φ̂] → μ_n`. -/
noncomputable def weilDualAt :
    (Hom.ofIsogeny φ.dual).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K φ.degree where
  toFun Q := φ.kerCoeffWeilPairing hn P Q
  map_zero' := map_zero _
  map_add' Q Q' := map_add _ Q Q'
  map_smul' σ Q := by
    simp only [MonoidHom.id_apply]
    conv_lhs => rw [← hP σ]
    exact φ.kerCoeffWeilPairing_smul hn σ P Q

theorem weilDualAt_apply (Q : (Hom.ofIsogeny φ.dual).KerCoeff) :
    weilDualAt φ hn P hP Q = φ.kerCoeffWeilPairing hn P Q := rfl

/-- `ε_P` is injective when `P` generates `E₁(Kˢ)[φ]`. -/
theorem weilDualAt_injective (hgen : AddSubgroup.zmultiples P = ⊤) :
    Function.Injective (weilDualAt φ hn P hP) := by
  refine (injective_iff_map_eq_zero _).2 fun Q hQ ↦
    φ.kerCoeffWeilPairing_nondegenerate_right hn fun P' ↦ ?_
  have hP' : P' ∈ AddSubgroup.zmultiples P := hgen ▸ AddSubgroup.mem_top P'
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hP'
  rw [weilDualAt_apply] at hQ
  rw [map_zsmul, AddMonoidHom.zsmul_apply, hQ, smul_zero]

/-- **`E₂[φ̂] ≅ μ_n`**: `ε_P` is bijective when `P` generates `E₁(Kˢ)[φ]`. -/
theorem weilDualAt_bijective (hgen : AddSubgroup.zmultiples P = ⊤) :
    Function.Bijective (weilDualAt φ hn P hP) := by
  have := hn.neZero_natCast
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have : Finite (KummerCoeff K φ.degree) :=
    Finite.of_equiv _ (kummerCoeffAddEquivZMod hn).symm.toEquiv
  refine (weilDualAt_injective φ hn P hP hgen).bijective_of_nat_card_le ?_
  rw [natCard_kummerCoeff hn, φ.natCard_kerCoeff_dual hn, natCard_kerCoeff_eq_degree]

/-- **`H¹(K, E₂[φ̂]) ≅ H¹(K, μ_n)`**, induced by `ε_P`. -/
noncomputable def h1WeilDualAt (hgen : AddSubgroup.zmultiples P = ⊤) :
    H1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny φ.dual).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup K) (KummerCoeff K φ.degree) :=
  explicitCoeff1Equiv _ _ (AddEquiv.ofBijective (weilDualAt φ hn P hP)
      (weilDualAt_bijective φ hn P hP hgen))
    continuous_of_discreteTopology continuous_of_discreteTopology
    (AddEquiv.ofBijective_smul (weilDualAt_bijective φ hn P hP hgen))

/-- The isomorphism on `H¹` is the coefficient map of `ε_P`. -/
theorem h1WeilDualAt_apply (hgen : AddSubgroup.zmultiples P = ⊤)
    (c : H1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny φ.dual).KerCoeff) :
    h1WeilDualAt φ hn P hP hgen c =
      explicitCoeff1 _ _ (weilDualAt φ hn P hP) continuous_of_discreteTopology c :=
  explicitCoeff1Equiv_ofBijective_apply _ _ (f := weilDualAt φ hn P hP)
    (weilDualAt_bijective φ hn P hP hgen) c

end Generic

/-! ### For `φ = phi27` -/

variable (K : Type*) [Field K] [CharZero K] [Algebra ℚ K]

/-- **A generator of `E(Kˢ)[φ]`**: the kernel has prime order 3, so any nonzero point generates it. -/
theorem exists_zmultiples_eq_top_kerCoeff_phi27_map :
    ∃ P : (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff, AddSubgroup.zmultiples P = ⊤ := by
  have hdeg : (phi27.map (algebraMap ℚ K)).degree = 3 := by rw [Isogeny.degree_map, degree_phi27]
  have := ((phi27.map (algebraMap ℚ K)).isSeparable_dual_and_self_iff.2
    (by rw [hdeg]; norm_num)).2
  have hc : Nat.card (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff = 3 := by
    rw [Isogeny.natCard_kerCoeff_eq_degree, hdeg]
  have : Fact (Nat.card (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff).Prime :=
    ⟨hc ▸ Nat.prime_three⟩
  have : Finite (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have : Nontrivial (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [hc]; norm_num)
  obtain ⟨P, hP⟩ := exists_ne (0 : (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).KerCoeff)
  refine ⟨P, (AddSubgroup.zmultiples P).eq_bot_or_eq_top_of_prime_card.resolve_left fun h ↦ hP ?_⟩
  exact AddSubgroup.zmultiples_eq_bot.1 h

end TauTrack.ShaThreeDescent.Sha27Three
