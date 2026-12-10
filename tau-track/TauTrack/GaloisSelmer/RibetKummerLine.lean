module

public import TauTrack.GaloisSelmer.KummerLineData
public import TauTrack.GaloisSelmer.RibetSelmerOrder

/-!
# The Ribet class on the Kummer line (S74 §3j, corollary)

§3h puts the Ribet class of the walk into the Selmer group strict at `ℓ`, given `ρ` and an ordinary
line at `ℓ` (`ribet_class_mem_selmerH1`). §3j shows that Selmer group is the line `⟨[x c₁ + c₂]⟩`
spanned by an explicit Kummer class (`KummerLineData.lean`). A line of prime order is spanned by any
of its nonzero elements, so the two descriptions meet:

* the class of the lattice cocycle `extFun σ` is `n • [x c₁ + c₂]` for some `0 < n < ℓ`;
* it spans the Selmer group strict at `ℓ`.

So the class built from the walk's lattice is, up to a unit of `𝔽_ℓ`, the Kummer class of
`W₂ W₁ˣ`: the `ω⁴`-projection of `π (1 + ζ)ˣ`, with `π` a unit above `q`.

## Main results

* `zmultiples_eq_and_exists_nsmul_of_mem`: a nonzero element of a cyclic group of prime order `ℓ`
  generates it and is `n • g` with `0 < n < ℓ`.
* `ribet_class_mem_selmerLine`: the general form, for any line `⟨γ⟩` of order `ℓ`.
* `ribet_class_kummerLine_five_four_nine`: `5.4.a.a` mod 13, `[z] = n • [3 c₁ + c₂]`.
* `ribet_class_kummerLine_eleven_four_fiftySeven`: `11.4.a.a` mod 61, `[z] = n • [31 c₁ + c₂]`.

The inputs on `ρ` are those of `RibetSelmerOrder.lean`: `ρ` and its Eisenstein congruence, the span
condition `hspan` (Ribet 1977), and the ordinary line at `ℓ` (Wiles 1988). The Kummer side has no
hypotheses beyond the defining properties of `c₁`, `c₂`.
-/

@[expose] public section

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain
  IsLocalRing Matrix

open scoped Pointwise nonZeroDivisors IntermediateField

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

/-! ## A nonzero element spans a line of prime order -/

/-- **A nonzero element of a line of prime order spans it.** If `H = ⟨g⟩` has `ℓ` elements and
`z ∈ H` is nonzero, then `⟨z⟩ = H` and `z = n • g` for some `0 < n < ℓ`. -/
theorem zmultiples_eq_and_exists_nsmul_of_mem {A : Type*} [AddCommGroup A] {ℓ : ℕ}
    [hℓ : Fact ℓ.Prime] {H : AddSubgroup A} {g z : A} (hH : H = AddSubgroup.zmultiples g)
    (hcard : Nat.card H = ℓ) (hz : z ∈ H) (hz0 : z ≠ 0) :
    AddSubgroup.zmultiples z = H ∧ ∃ n : ℕ, 0 < n ∧ n < ℓ ∧ z = n • g := by
  have hg : addOrderOf g = ℓ := by rw [← hcard, hH, Nat.card_zmultiples]
  have hfin : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ hℓ.out.ne_zero)
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hH ▸ hz)
  refine ⟨AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hz) ?_, ?_⟩
  · have hℓz : ℓ • (m • g) = 0 := by
      rw [smul_comm, ← hg, addOrderOf_nsmul_eq_zero, smul_zero]
    rw [hcard, Nat.card_zmultiples, addOrderOf_eq_prime hℓz hz0]
  have hm0 : 0 ≤ m % (ℓ : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hℓ.out.ne_zero)
  have hmℓ : m % (ℓ : ℤ) < ℓ := Int.emod_lt_of_pos _ (by exact_mod_cast hℓ.out.pos)
  have heq : m • g = (m % (ℓ : ℤ)).toNat • g := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg hm0, ← hg, mod_addOrderOf_zsmul]
  refine ⟨(m % (ℓ : ℤ)).toNat, Nat.pos_of_ne_zero fun h ↦ hz0 ?_, by omega, heq⟩
  rw [heq, h, zero_smul]

/-! ## The Ribet class on the line -/

section Ribet

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenRibetLine : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneRibetLine : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

-- The `obtain` on `ribet_class_mem_selmerH1` needs about 300000 heartbeats at whnf.
set_option maxHeartbeats 400000 in
/-- **The Ribet class spans the strict Selmer line.** Given `ρ` with an ordinary line at `ℓ`, if
the Selmer group of `k(ā/d̄)` strict at `ℓ` is a line `⟨γ⟩` with `ℓ` elements, then the class of
the lattice cocycle `extFun σ` of Ribet's lemma spans it and equals `n • γ` with `0 < n < ℓ`. -/
theorem ribet_class_mem_selmerLine {ℓ : ℕ} [Fact ℓ.Prime] (hϖ : Irreducible ϖ)
    (ρ : AbsoluteGaloisGroup ℚ →* M₂) (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = ℓ → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S))
    [ContinuousSMul G_S
      (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))]
    {γ : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))}
    (hline : selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
      (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ) = AddSubgroup.zmultiples γ)
    (hcard : Nat.card (selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
      (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ)) = ℓ) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) ≠ 0 ∧
        selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ) =
            AddSubgroup.zmultiples (z : H1 G_S
              (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) ∧
        ∃ n : ℕ, 0 < n ∧ n < ℓ ∧ (z : H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) =
            n • γ := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0, hzS⟩ := ribet_class_mem_selmerH1 ℚ S hϖ ρ hSρ hU
    (dvd_galRepS_one_zero ℚ S hSρ hc) hb hspan τ (strictAtCond S ℓ τ) fun v ↦ by
      by_cases hv : natGen v = ℓ
      · exact Or.inr (Or.inr (Or.inl (hord v hv)))
      · left
        exact ite_eq_right hv
  obtain ⟨h1, h2⟩ := zmultiples_eq_and_exists_nsmul_of_mem hline hcard hzS hz0
  exact ⟨P, σ, hP, hρσ, z, hz, hz0, h1.symm, h2⟩

/-- **`5.4.a.a` mod 13: the Ribet class is a multiple of `[3 c₁ + c₂]`.** With `S = {5, 13}`,
`ā = 1`, `d̄ = ω³` and an ordinary line at 13, the class of the lattice cocycle `extFun σ` of
Ribet's lemma spans the Selmer group of `k(ω⁹)` strict at 13 and equals `n • [3 c₁ + c₂]` with
`0 < n < 13`, for Kummer cocycles `c₁`, `c₂` of `W₁`, `W₂` (`1 + ζ` and
`π = 2 + ζ² + ζ³ + ζ¹⁰ + ζ¹¹`). -/
theorem ribet_class_kummerLine_five_four_nine [CharP k 13] [Finite k] (hk : Nat.card k = 13)
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = 1) (hd : ∀ g, residue O (ρ g 1 1) = cycloPow ℚ 13 k 3 g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = 13 → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S))
    [ContinuousSMul G_S
      (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))]
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {13} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 13) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S
      (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup,
      (c₁ : G_S → CharMod
        (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))
          (restrictionS ℚ Ω S n) =
        ZMod.castHom (dvd_refl 13) k (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup,
      (c₂ : G_S → CharMod
        (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))
          (restrictionS ℚ Ω S n) =
        ZMod.castHom (dvd_refl 13) k (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) ≠ 0 ∧
        selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ) =
            AddSubgroup.zmultiples (z : H1 G_S
              (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) ∧
        ∃ n : ℕ, 0 < n ∧ n < 13 ∧ (z : H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) =
            n • ((3 • c₁ + c₂ : Z1 G_S
              (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) :
              H1 G_S
              (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) := by
  have hψ (g : AbsoluteGaloisGroup ℚ) :
      extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc) (restrictionS ℚ Ω S g) =
        cycloPow ℚ 13 k 9 g := by
    rw [extChar_galRepS_restrictionS S hϖ ρ hSρ hc, ha, hd, one_mul]
    exact inv_eq_of_mul_eq_one_right (cycloPow_mul_cycloPow_eq_one (by norm_num) g)
  obtain ⟨hline, hcard⟩ := selmerH1_strict_five_four_nine S hk hS hψ τ hζ hX₁0 hX₂0
    hX₁ hX₂ c₁ c₂ hc₁ hc₂
  exact ribet_class_mem_selmerLine S hϖ ρ hSρ hU hc hb hspan τ hord hline hcard

/-- **`11.4.a.a` mod 61: the Ribet class is a multiple of `[31 c₁ + c₂]`.** With `S = {11, 61}`,
`ā = 1`, `d̄ = ω³` and an ordinary line at 61, the class of the lattice cocycle `extFun σ` of
Ribet's lemma spans the Selmer group of `k(ω⁵⁷)` strict at 61 and equals `n • [31 c₁ + c₂]` with
`0 < n < 61`, for Kummer cocycles `c₁`, `c₂` of `W₁`, `W₂` (`1 + ζ` and
`η₀ − 1 = ζ + ζ¹¹ + ζ⁵⁰ + ζ⁶⁰ − 1`). -/
theorem ribet_class_kummerLine_eleven_four_fiftySeven [CharP k 61] [Finite k] (hk : Nat.card k = 61)
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = 1) (hd : ∀ g, residue O (ρ g 1 1) = cycloPow ℚ 61 k 3 g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = 61 → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S))
    [ContinuousSMul G_S
      (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))]
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {61} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 61) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S
      (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup,
      (c₁ : G_S → CharMod
        (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))
          (restrictionS ℚ Ω S n) =
        ZMod.castHom (dvd_refl 61) k (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup,
      (c₂ : G_S → CharMod
        (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))
          (restrictionS ℚ Ω S n) =
        ZMod.castHom (dvd_refl 61) k (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) ≠ 0 ∧
        selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ) =
            AddSubgroup.zmultiples (z : H1 G_S
              (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) ∧
        ∃ n : ℕ, 0 < n ∧ n < 61 ∧ (z : H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) =
            n • ((31 • c₁ + c₂ : Z1 G_S
              (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) :
              H1 G_S
              (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) := by
  have hψ (g : AbsoluteGaloisGroup ℚ) :
      extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc) (restrictionS ℚ Ω S g) =
        cycloPow ℚ 61 k 57 g := by
    rw [extChar_galRepS_restrictionS S hϖ ρ hSρ hc, ha, hd, one_mul]
    exact inv_eq_of_mul_eq_one_right (cycloPow_mul_cycloPow_eq_one (by norm_num) g)
  obtain ⟨hline, hcard⟩ := selmerH1_strict_eleven_four_fiftySeven S hk hS hψ τ hζ hX₁0 hX₂0
    hX₁ hX₂ c₁ c₂ hc₁ hc₂
  exact ribet_class_mem_selmerLine S hϖ ρ hSρ hU hc hb hspan τ hord hline hcard

end Ribet

end TauTrack.GaloisSelmer
