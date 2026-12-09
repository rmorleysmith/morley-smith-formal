module

public import TauTrack.GaloisSelmer.ZetaLoop
public import TauTrack.RamanujanTau.Basic
public import TauCeti.NumberTheory.Bernoulli.Basic

/-!
# `Δ` modulo 691: Ribet's construction (S74 §3m)

The ζ(−3) loop (§3l) had a trivial primitive part: `ℓ ∤ B₄`, and the `ℓ` came from the Euler
factor at the level. For `Δ` the level is `1`, and the `ℓ` sits in the value itself:
`ζ(−11) = −B₁₂/12 = 691/32760`, with `v₆₉₁ = 1`. Herbrand's step (§3g) cannot kill the
`ω⁻¹¹`-part of `Cl(ℚ(μ₆₉₁))` here, and Ribet (1976) showed it is nonzero by building the class from
`τ(n) ≡ σ₁₁(n) (mod 691)`. This file runs that construction through S74's machinery.

* Ramanujan's congruence `τ(q) ≡ 1 + q¹¹ (mod 691)` (`ramanujanTau_congr`, corpus) is the
  `NewformRep` hypothesis on `ā_q`; `τ(691) ≡ 1` witnesses that `Δ` is ordinary at 691.
* From `R : NewformRep ϖ 691 τ 12 {691} S` (`S` the places over 691), the Ribet class of `ρ_Δ` is a
  nonzero class of `H¹(G_{ℚ,S}, k(ω⁻¹¹))` that is zero at every place of `S`
  (`NewformRep.ribet_class_delta`). So the Selmer group zero on `S` has at least
  `691 = 691 ^ v₆₉₁(ζ(−11))` elements (`NewformRep.le_natCard_selmerH1_delta`).
* Read backwards, Herbrand's step turns a nonzero class that is zero on `S` into a nonzero
  `ω^j`-equivariant map on the class group (`exists_classGroup_hom_ne_zero_of_locallyTrivial`).
  For `Δ` this is Ribet's theorem at 691: `Hom(Cl(ℚ(μ₆₉₁)), 𝔽₆₉₁)` has a nonzero `ω⁻¹¹`-part
  (`NewformRep.ribet_delta_classGroup`).

The only inputs on `ρ_Δ` are the fields of `NewformRep` (Deligne; Ribet 1977; ordinary at 691). The
upper bound `#Sel ≤ 691` is Mazur–Wiles and is not proved here.

## Main results

* `eq_of_cast_eq_riemannZeta_neg_eleven`, `padicValRat_six_nine_one_zeta`: `ζ(−11) = 691/32760`.
* `ramanujanTau_prime_residue`, `ramanujanTau_six_nine_one_modEq`: the congruence at primes, and
  ordinarity at 691.
* `exists_classGroup_hom_ne_zero_of_locallyTrivial`: from a nonzero class zero on `S` to the class
  group.
* `NewformRep.ribet_class_delta`, `NewformRep.le_natCard_selmerH1_delta`,
  `NewformRep.ribet_delta_classGroup`.
-/

@[expose] public section

open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.RestrictedRamification
  TauCeti.ContCohomology IsDedekindDomain IsCyclotomicExtension.Rat

open scoped Pointwise nonZeroDivisors IntermediateField

namespace TauTrack.GaloisSelmer

section ZetaEleven

/-- **`ζ(−11) = 691/32760`** as a statement about rationals (`−B₁₂/12`, TauCeti's
`bernoulli_twelve`). -/
theorem eq_of_cast_eq_riemannZeta_neg_eleven {r : ℚ} (hr : (r : ℂ) = riemannZeta (-11)) :
    r = 691 / 32760 := by
  refine Rat.cast_injective (α := ℂ) ?_
  rw [hr, riemannZeta_neg_ofNat_eq_bernoulli 11, TauCeti.bernoulli_twelve]
  push_cast
  norm_num

/-- `v₆₉₁(ζ(−11)) = v₆₉₁(691/32760) = 1`. -/
theorem padicValRat_six_nine_one_zeta : padicValRat 691 (691 / 32760 : ℚ) = 1 := by
  have : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  rw [show (691 / 32760 : ℚ) = ((691 : ℕ) : ℚ) / ((32760 : ℕ) : ℚ) by norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.self (by norm_num),
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (a := 691) (b := 32760) (by norm_num)]
  simp

end ZetaEleven

section Tau

/-- **Ramanujan's congruence at primes**, in any ring of characteristic 691:
`τ(q) = 1 + q¹¹`. -/
theorem ramanujanTau_prime_residue {k : Type*} [CommRing k] [CharP k 691] {q : ℕ}
    (hq : q.Prime) : ((ramanujanTau q : ℤ) : k) = 1 + (q : k) ^ 11 := by
  have h := ramanujanTau_congr q
  rw [show ArithmeticFunction.sigma 11 q = 1 + q ^ 11 by
    rw [← pow_one q, ArithmeticFunction.sigma_apply_prime_pow hq]
    simp [Finset.sum_range_succ]] at h
  rw [(CharP.intCast_eq_intCast k 691).2 h]
  push_cast
  rfl

/-- **`Δ` is ordinary at 691**: `τ(691) ≡ σ₁₁(691) ≡ 1 (mod 691)`. -/
theorem ramanujanTau_six_nine_one_modEq : ramanujanTau 691 ≡ 1 [ZMOD 691] := by
  have hp : Nat.Prime 691 := by norm_num
  refine (ramanujanTau_congr 691).trans ?_
  rw [show ArithmeticFunction.sigma 11 691 = 1 + 691 ^ 11 by
    rw [← pow_one 691, ArithmeticFunction.sigma_apply_prime_pow hp]
    simp [Finset.sum_range_succ]]
  decide

end Tau

section ClassGroup

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **From a class to the class group (Herbrand's step read backwards).** Let `ψ = ω^j` with `j`
odd, `ℓ > 2`, and `S` containing the places over `ℓ`. A nonzero class of `H¹(G_{ℚ,S}, κ(ψ))` that
is zero at every place of `S` gives a nonzero map `Cl(ℚ(μ_ℓ)) → κ` on which `Gal(ℚ(μ_ℓ)/ℚ)` acts by
`ω^j`: the class cuts out an unramified abelian extension of `ℚ(μ_ℓ)`, and the Artin map turns it
into this map (`H1_eq_zero_of_locallyTrivial`). -/
theorem exists_classGroup_hom_ne_zero_of_locallyTrivial {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : 2 < ℓ)
    {j : ℕ} (hj : Odd j) {κ : Type} [Field κ] [CharP κ ℓ]
    (hℓS : ∀ v, v ∉ S → natGen v ≠ ℓ) {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ κ j g) (τ : ∀ v, SepClosureEmb ℚ v)
    {c : H1 G_S (CharMod ψ)} (hc0 : c ≠ 0)
    (hc : ∀ v ∈ S, charLocalRes ψ (localToGaloisGroupS ℚ S v (τ v)) c = 0)
    (F₀ : IntermediateField ℚ Ω) [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] :
    ∃ f : Additive (ClassGroup (𝓞 F₀)) →+ κ, f ≠ 0 ∧
      ∀ (σ : F₀ ≃ₐ[ℚ] F₀) (I : (Ideal (𝓞 F₀))⁰),
        f (Additive.ofMul
          (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ringOfIntegers σ I.2⟩)) =
          ((Units.map (ZMod.castHom (dvd_refl ℓ) κ).toMonoidHom).comp (cycloGalPow ℓ F₀ j) σ :
            κ) * f (Additive.ofMul (ClassGroup.mk0 I)) := by
  classical
  have : NeZero ℓ := ⟨hℓp.out.ne_zero⟩
  have : IsTotallyComplex F₀ := IsCyclotomicExtension.Rat.isTotallyComplex F₀ hℓ
  have : IsMulCommutative (F₀ ≃ₐ[ℚ] F₀) := IsCyclotomicExtension.isMulCommutative {ℓ} ℚ F₀
  let φ : ZMod ℓ →+* κ := ZMod.castHom (dvd_refl ℓ) κ
  let χ : (F₀ ≃ₐ[ℚ] F₀) →* κˣ := (Units.map φ.toMonoidHom).comp (cycloGalPow ℓ F₀ j)
  have hinfl (g : AbsoluteGaloisGroup ℚ) : inflChar F₀ χ g = cycloPow ℚ ℓ κ j g := by
    simp only [inflChar_apply, cycloPow_apply, cycloCharIn, MonoidHom.comp_apply,
      cycloCharMod_eq_galEquivZMod F₀]
    simp [χ, φ, cycloGalPow]
  have hψ' (g : AbsoluteGaloisGroup ℚ) : ψ (restrictionS ℚ Ω S g) = inflChar F₀ χ g :=
    (hψ g).trans (hinfl g).symm
  obtain ⟨σ, hσ⟩ := (galEquivZMod ℓ F₀).surjective (-1)
  have hδ : inflChar F₀ χ (σ.liftNormal Ω) ≠ 1 := by
    rw [inflChar_apply, σ.restrict_liftNormal Ω]
    have h2 : ringChar κ ≠ 2 := by rw [ringChar.eq κ ℓ]; omega
    simpa [χ, φ, cycloGalPow, hσ, hj.neg_one_pow] using Ring.neg_one_ne_one_of_char_ne_two h2
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ ℓ
        (natCast_notMem_asIdeal_rat hℓp.out (hℓS v hv)) Q
  by_contra hne
  push Not at hne
  exact hc0 (H1_eq_zero_of_locallyTrivial S (χ := χ) (fun f hf ↦ by
    by_contra hf0
    obtain ⟨σ', I, h⟩ := hne f hf0
    exact h (hf σ' I)) hF₀S hψ' hδ τ hc)

end ClassGroup

section Delta

open Matrix IsLocalRing TauTrack.LatticeWalks.RibetWalk

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeSixNineOneDelta : Fact (Nat.Prime 691) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

-- The `ribet_class_mem_selmerH1` step needs about 300000 heartbeats at whnf (§3e).
set_option maxHeartbeats 400000 in
/-- **`Δ` modulo 691: the Ribet class.** Let `R` be the `ϖ`-adic representation of `Δ` (weight 12,
level 1, `a_q = τ(q)`), with residue characteristic 691, `S` the places over 691, and `ψ` a
character of `G_{ℚ,S}` with `ψ = ω⁶⁷⁹ = ω⁻¹¹` on `G_ℚ`. Ramanujan's congruence puts `ρ̄_Δ^{ss}` at
`1 ⊕ ω¹¹`; some lattice `P O²` of `ρ_Δ` gives a cocycle `z` of `k(ψ)` whose class is nonzero and
lies in the Selmer group strict at 691 (zero at every place of `S` when `S` is the places over 691).
The only hypotheses on `ρ_Δ` are the fields of `NewformRep`. -/
theorem NewformRep.ribet_class_delta [CharP k 691] (hϖ : Irreducible ϖ)
    (R : NewformRep ϖ 691 (ramanujanTau : ℕ → ℤ) 12 {691} S)
    {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 691 k 679 g) (τ : ∀ v, SepClosureEmb ℚ v) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, R.ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod ψ), z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S (CharMod ψ)) ≠ 0 ∧
        (z : H1 G_S (CharMod ψ)) ∈
          selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 691 τ) := by
  obtain ⟨P, ρ', hP, h, hSρ, hU, hdiag, ⟨b, hb, hspan⟩, hord⟩ :=
    R.exists_eisensteinLattice hϖ (by simp) fun q hq _ ↦ ramanujanTau_prime_residue hq
  have hc : ∀ g, ϖ ∣ ρ' g 1 0 := fun g ↦ (hdiag g).1
  obtain rfl := eq_extChar_of_cycloPow S hϖ hSρ hc (j := 11) (by norm_num)
    (fun g ↦ (hdiag g).2.1) (fun g ↦ (hdiag g).2.2) hψ
  have hsel := ribet_class_mem_selmerH1 ℚ S hϖ ρ' hSρ hU (dvd_galRepS_one_zero ℚ S hSρ hc) hb
    (hspan _) τ (strictAtCond S 691 τ) fun v ↦ by
      by_cases hv : natGen v = 691
      · exact Or.inr (Or.inr (Or.inl (hasOrdinaryLine_galRepS S hSρ (τ v) (hord v hv (τ v)))))
      · left
        exact ite_eq_right hv
  obtain ⟨Q, σ, hQ, hσ, z, hz, hz0, hzS⟩ := hsel
  refine ⟨P * Q, σ, by rw [Matrix.det_mul]; exact mul_ne_zero hP hQ, fun g ↦ ?_, z, hz, hz0, hzS⟩
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hσ, Matrix.mul_assoc]

/-- **`Δ` modulo 691: the Selmer group zero on `S` has at least `691 ^ v₆₉₁(ζ(−11))` elements.**
With `r = ζ(−11) = 691/32760`, `v₆₉₁(r) = 1`, and the Ribet class spans a line of `691` elements
inside it. Equality is Mazur–Wiles, not proved here. -/
theorem NewformRep.le_natCard_selmerH1_delta [CharP k 691]
    (hS : ∀ v, v ∈ S ↔ natGen v = 691) (hϖ : Irreducible ϖ)
    (R : NewformRep ϖ 691 (ramanujanTau : ℕ → ℤ) 12 {691} S)
    {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 691 k 679 g) (τ : ∀ v, SepClosureEmb ℚ v)
    [Finite k] {r : ℚ} (hr : (r : ℂ) = riemannZeta (-11)) :
    691 ^ (padicValRat 691 r).toNat ≤
      Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 691 τ)) := by
  obtain ⟨-, -, -, -, z, -, hz0, hzS⟩ := R.ribet_class_delta S hϖ hψ τ
  have hSfin : S.Finite :=
    ((Set.finite_singleton 691).preimage
      Rat.HeightOneSpectrum.natGenerator_injective.injOn).subset fun v hv ↦ by
        simpa using (hS v).1 hv
  have := finite_H1_charMod_rat S hSfin ψ
  rw [eq_of_cast_eq_riemannZeta_neg_eleven hr, padicValRat_six_nine_one_zeta, Int.toNat_one,
    pow_one]
  have hord : addOrderOf (z : H1 G_S (CharMod ψ)) = 691 :=
    addOrderOf_eq_prime (nsmul_H1_charMod_eq_zero (κ := k) 691 _) hz0
  calc 691 = Nat.card (AddSubgroup.zmultiples (z : H1 G_S (CharMod ψ))) := by
        rw [Nat.card_zmultiples, hord]
    _ ≤ _ := AddSubgroup.card_le_of_le (AddSubgroup.zmultiples_le.2 hzS)

/-- **Ribet's theorem at 691, from `NewformRep`.** For `F₀ = ℚ(μ₆₉₁)` there is a nonzero map
`Cl(F₀) → k` on which `Gal(F₀/ℚ)` acts by `ω⁶⁷⁹ = ω⁻¹¹`: the `ω⁻¹¹`-part of the class group is
nonzero, matching `691 ∣ B₁₂`. The class of `ρ_Δ` is zero at 691, so it cuts out an unramified
abelian extension of `F₀`. -/
theorem NewformRep.ribet_delta_classGroup [CharP k 691]
    (hS : ∀ v, v ∈ S ↔ natGen v = 691) (hϖ : Irreducible ϖ)
    (R : NewformRep ϖ 691 (ramanujanTau : ℕ → ℤ) 12 {691} S)
    {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 691 k 679 g) (τ : ∀ v, SepClosureEmb ℚ v)
    (F₀ : IntermediateField ℚ Ω) [IsCyclotomicExtension {691} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] :
    ∃ f : Additive (ClassGroup (𝓞 F₀)) →+ k, f ≠ 0 ∧
      ∀ (σ : F₀ ≃ₐ[ℚ] F₀) (I : (Ideal (𝓞 F₀))⁰),
        f (Additive.ofMul
          (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ringOfIntegers σ I.2⟩)) =
          ((Units.map (ZMod.castHom (dvd_refl 691) k).toMonoidHom).comp (cycloGalPow 691 F₀ 679) σ :
            k) * f (Additive.ofMul (ClassGroup.mk0 I)) := by
  obtain ⟨-, -, -, -, z, -, hz0, hzS⟩ := R.ribet_class_delta S hϖ hψ τ
  refine exists_classGroup_hom_ne_zero_of_locallyTrivial S (by norm_num) (by decide)
    (fun v hv h ↦ hv ((hS v).2 h)) hψ τ hz0 (fun v hv ↦ ?_) F₀
  simpa [strictAtCond, (hS v).1 hv] using mem_selmerH1_iff.1 hzS v

end Delta

end TauTrack.GaloisSelmer
