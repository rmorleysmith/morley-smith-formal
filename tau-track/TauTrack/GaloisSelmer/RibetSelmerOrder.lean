module

public import TauTrack.GaloisSelmer.HerbrandSelmer

/-!
# The Ribet class pins the Selmer orders (S74 §3h)

This file joins the walk's Ribet class (§3a–§3e) to the Selmer orders of `HerbrandSelmer.lean`
(§3g), for `5.4.a.a` mod 13 and `11.4.a.a` mod `(61, √3 − 8)`, with `S = {q, ℓ}`.

**Which twist.** Let `ρ : G_ℚ → GL₂(O)` be upper triangular modulo `ϖ`, with diagonal residues `ā`, `d̄`.
The Eisenstein congruence says `ā + d̄ = 1 + ω³` and `ā d̄ = ω³`. Then `(ā − 1)(d̄ − 1) = 0` pointwise.
A group is not a union of two proper subgroups, so `ā = 1` or `d̄ = 1`. Hence
`(ā, d̄) = (ω³, 1)` or `(1, ω³)` (`diag_eq_or_eq_of_trace_det`), and the walk's character
`ψ = ā/d̄` is `ω³` or `ω⁻³` (`ω⁻³ = ω^{ℓ−1−3}`, `cycloPow_mul_cycloPow_eq_one`).

**The `ω³` twist: the whole `H¹` is a line.** At `q` the local `H¹(ℚ_q, ω³)` vanishes, so the Selmer
group relaxed everywhere is all of `H¹(G_{ℚ,S}, k(ω³))`. The Herbrand bound gives
`#H¹(G_{ℚ,S}, k(ω³)) ≤ ℓ` (`natCard_H1_five_four_three_le`, `natCard_H1_eleven_four_three_le`).
The Ribet class is nonzero, so `#H¹ = ℓ` (`ribet_natCard_H1_five_four_three`,
`ribet_natCard_H1_eleven_four_three`).

**The `ω⁻³` twist: the Selmer group strict at `ℓ` is a line.** With an ordinary line at `ℓ` (a cited
input, Wiles's shape), the Ribet class lies in the Selmer group strict at `ℓ` and relaxed at `q`,
which has at most `ℓ` elements, so exactly `ℓ` (`ribet_natCard_selmerH1_five_four_nine`,
`ribet_natCard_selmerH1_eleven_four_fiftySeven`). Relaxing at `ℓ` costs at most `#H¹(ℚ_ℓ, ω⁻³) = ℓ`, so
the whole `H¹(G_{ℚ,S}, k(ω⁻³))` has at most `ℓ²` elements (`natCard_H1_five_four_nine_le`,
`natCard_H1_eleven_four_fiftySeven_le`). Poitou–Tate predicts exactly `ℓ²`: the second class is
Kummer, from the `ω⁴` part of the `q`-units of `ℚ(μ_ℓ)`; it is not constructed here.

**Together** (`ribet_five_four`, `ribet_eleven_four`): from the trace and determinant of `ρ` modulo `ϖ`
alone, one of the two conclusions holds, according to the order of the diagonal.

The general forms, for any `ℓ`, `j` and any bound on the target group, are `ribet_natCard_H1_eq` and
`ribet_natCard_selmerH1_eq`. Everything is over the residue field `k` of `O` with `#k = ℓ`.

The inputs that are not proved here are hypotheses on `ρ`:
* `ρ` itself (Deligne's `ρ_f` with values in `O_{f,λ}`) and its Eisenstein congruence;
* `K[ρ(G)] = M₂(K)` (Ribet 1977), in the form `hspan`;
* the ordinary line at `ℓ` (Wiles 1988), for the `ω⁻³` twist.
-/

@[expose] public section

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain
  IsLocalRing Matrix
open scoped Pointwise nonZeroDivisors

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

/-! ## Trace and determinant fix the diagonal characters -/

section Diagonal

variable {G k : Type*} [Group G] [CommRing k] [IsDomain k] {a d χ : G → k}

/-- **Trace and determinant fix the diagonal characters up to order.** If `a`, `d` are multiplicative
with `a + d = 1 + χ` and `a d = χ`, then `a = 1` everywhere or `d = 1` everywhere: the two sets
`{a = 1}`, `{d = 1}` cover `G`, and a group is not a union of two proper subgroups. -/
theorem eq_one_or_eq_one_of_trace_det (ha : ∀ x y, a (x * y) = a x * a y)
    (hd : ∀ x y, d (x * y) = d x * d y) (htr : ∀ g, a g + d g = 1 + χ g)
    (hdet : ∀ g, a g * d g = χ g) : (∀ g, a g = 1) ∨ (∀ g, d g = 1) := by
  have h0 (g : G) : (a g - 1) * (d g - 1) = 0 := by
    linear_combination hdet g - htr g
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  have hdx : d x = 1 := sub_eq_zero.1 ((mul_eq_zero.1 (h0 x)).resolve_left (sub_ne_zero.2 hx))
  have hay : a y = 1 := sub_eq_zero.1 ((mul_eq_zero.1 (h0 y)).resolve_right (sub_ne_zero.2 hy))
  rcases mul_eq_zero.1 (h0 (x * y)) with h | h
  · have h1 : a (x * y) = 1 := sub_eq_zero.1 h
    rw [ha, hay, mul_one] at h1
    exact hx h1
  · have h1 : d (x * y) = 1 := sub_eq_zero.1 h
    rw [hd, hdx, one_mul] at h1
    exact hy h1

/-- The two orders of the diagonal: `(a, d) = (1, χ)` or `(χ, 1)`. -/
theorem diag_eq_or_eq_of_trace_det (ha : ∀ x y, a (x * y) = a x * a y)
    (hd : ∀ x y, d (x * y) = d x * d y) (htr : ∀ g, a g + d g = 1 + χ g)
    (hdet : ∀ g, a g * d g = χ g) :
    (∀ g, a g = χ g ∧ d g = 1) ∨ (∀ g, a g = 1 ∧ d g = χ g) := by
  rcases eq_one_or_eq_one_of_trace_det ha hd htr hdet with h | h
  · exact Or.inr fun g ↦ ⟨h g, add_left_cancel (by rw [← htr g, h g])⟩
  · exact Or.inl fun g ↦ ⟨add_right_cancel (by rw [htr g, h g, add_comm]), h g⟩

end Diagonal

/-- `ω^j · ω^{j'} = 1` when `j + j' = ℓ − 1`. -/
theorem cycloPow_mul_cycloPow_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] [CharP κ ℓ]
    {j j' : ℕ} (h : j + j' = ℓ - 1) (g : AbsoluteGaloisGroup ℚ) :
    cycloPow ℚ ℓ κ j g * cycloPow ℚ ℓ κ j' g = 1 := by
  rw [cycloPow_apply, cycloPow_apply, ← pow_add, h]
  exact (cycloCharIn_pow_eq_one_iff κ).2 (ZMod.units_pow_card_sub_one_eq_one ℓ _)

/-- A decomposition embedding `ℚˢ → ℚ_vˢ` exists. -/
noncomputable def sepClosureEmbDefault (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : SepClosureEmb K v :=
  IsSepClosed.lift

/-! ## The whole `H¹` for the `ω³` twist -/

section WholeH1

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenJoin : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneJoin : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **`H¹(G_{ℚ,{5,13}}, 𝔽₁₃(ω³))` has at most `13` elements.** The Selmer group relaxed everywhere is
all of `H¹`, and the condition at `5` is empty because `H¹(ℚ₅, ω³) = 0`. -/
theorem natCard_H1_five_four_three_le {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 3 g) :
    Nat.card (H1 G_S (CharMod ψ)) ≤ 13 := by
  have h := (natCard_selmerH1_five_four_three S hκ hS hψ (fun v ↦ sepClosureEmbDefault ℚ v)
    (fun _ ↦ ⊤)).1
  rwa [selmerH1_top, AddSubgroup.card_top] at h

/-- **`H¹(G_{ℚ,{11,61}}, 𝔽₆₁(ω³))` has at most `61` elements.** -/
theorem natCard_H1_eleven_four_three_le {κ : Type} [Field κ] [CharP κ 61] [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 3 g) :
    Nat.card (H1 G_S (CharMod ψ)) ≤ 61 := by
  have h := (natCard_selmerH1_eleven_four_three S hκ hS hψ (fun v ↦ sepClosureEmbDefault ℚ v)
    (fun _ ↦ ⊤)).1
  rwa [selmerH1_top, AddSubgroup.card_top] at h

end WholeH1

/-! ## The Ribet class -/

section Ribet

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenRibet : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneRibet : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- The local conditions strict at `ℓ` and relaxed elsewhere. -/
noncomputable def strictAtCond (ℓ : ℕ) {κ : Type} [Field κ] {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)] (τ : ∀ v, SepClosureEmb ℚ v) (v : HeightOneSpectrum (𝓞 ℚ)) :
    AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))) :=
  if natGen v = ℓ then ⊥ else ⊤

/-- **`H¹(G_{ℚ,{5,13}}, k(ω⁻³))` has at most `13²` elements.** The Selmer group strict at 13 has at
most 13 (`natCard_selmerH1_five_four_nine`); relaxing it at 13 costs at most `#H¹(ℚ₁₃, ω⁹) = 13`. -/
theorem natCard_H1_five_four_nine_le {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) :
    Nat.card (H1 G_S (CharMod ψ)) ≤ 13 ^ 2 := by
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 13) (by norm_num)
  let τ : ∀ v, SepClosureEmb ℚ v := fun v ↦ sepClosureEmbDefault ℚ v
  have hloc := (natCard_H1_charMod_congr (comp_localToGaloisGroupS_eq_cycloPow S hψ v₀ (τ v₀))).trans
    (((natCard_H1_ell13_cycloPow v₀ κ hv₀).2).trans hκ)
  have : Finite (H1 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v₀ (τ v₀) :
        AbsoluteGaloisGroup (v₀.adicCompletion ℚ) →* G_S)))) :=
    Nat.finite_of_card_ne_zero (by rw [hloc]; norm_num)
  have h1 := (natCard_selmerH1_five_four_nine S hκ hS hψ τ (strictAtCond S 13 τ)
    fun _ hv ↦ ite_eq_left hv).1
  have h2 := natCard_selmerH1_le (ψ := ψ) (ι := fun v ↦ localToGaloisGroupS ℚ S v (τ v))
    (L := strictAtCond S 13 (ψ := ψ) τ) (L' := fun _ ↦ ⊤) v₀ fun _ hne ↦
      (ite_eq_right fun h ↦ hne (Rat.HeightOneSpectrum.natGenerator_injective (h.trans hv₀.symm))).ge
  rw [selmerH1_top, AddSubgroup.card_top, hloc] at h2
  exact h2.trans (Nat.mul_le_mul_right _ h1)

/-- **`H¹(G_{ℚ,{11,61}}, k(ω⁻³))` has at most `61²` elements.** As for 13. -/
theorem natCard_H1_eleven_four_fiftySeven_le {κ : Type} [Field κ] [CharP κ 61] [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) :
    Nat.card (H1 G_S (CharMod ψ)) ≤ 61 ^ 2 := by
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 61) (by norm_num)
  let τ : ∀ v, SepClosureEmb ℚ v := fun v ↦ sepClosureEmbDefault ℚ v
  have hloc := (natCard_H1_charMod_congr (comp_localToGaloisGroupS_eq_cycloPow S hψ v₀ (τ v₀))).trans
    (((natCard_H1_ell61_cycloPow v₀ κ hv₀).2).trans hκ)
  have : Finite (H1 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v₀ (τ v₀) :
        AbsoluteGaloisGroup (v₀.adicCompletion ℚ) →* G_S)))) :=
    Nat.finite_of_card_ne_zero (by rw [hloc]; norm_num)
  have h1 := (natCard_selmerH1_eleven_four_fiftySeven S hκ hS hψ τ (strictAtCond S 61 τ)
    fun _ hv ↦ ite_eq_left hv).1
  have h2 := natCard_selmerH1_le (ψ := ψ) (ι := fun v ↦ localToGaloisGroupS ℚ S v (τ v))
    (L := strictAtCond S 61 (ψ := ψ) τ) (L' := fun _ ↦ ⊤) v₀ fun _ hne ↦
      (ite_eq_right fun h ↦ hne (Rat.HeightOneSpectrum.natGenerator_injective (h.trans hv₀.symm))).ge
  rw [selmerH1_top, AddSubgroup.card_top, hloc] at h2
  exact h2.trans (Nat.mul_le_mul_right _ h1)

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

/-- The walk's character on `G_ℚ`: `ψ(res g) = ā(g) / d̄(g)`. -/
theorem extChar_galRepS_restrictionS (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (g : AbsoluteGaloisGroup ℚ) :
    extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc) (restrictionS ℚ Ω S g) =
      residue O (ρ g 0 0) * (residue O (ρ g 1 1))⁻¹ := by
  rw [extChar_apply, resA, resD]
  show residue O (galRepS ℚ S ρ hSρ (resS ℚ S g) 0 0) *
    (residue O (galRepS ℚ S ρ hSρ (resS ℚ S g) 1 1))⁻¹ = _
  rw [galRepS_resS]

/-- **The `ω^j` twist, whole `H¹`.** If `ā = ω^j`, `d̄ = 1` and `H¹(G_{ℚ,S}, k(ω^j))` has at most `ℓ`
elements, then the Ribet class is a nonzero class and `#H¹ = ℓ`. -/
theorem ribet_natCard_H1_eq {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] [Finite k] {j : ℕ}
    (hSfin : S.Finite)
    (hbound : ∀ {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)],
      (∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ k j g) → Nat.card (H1 G_S (CharMod ψ)) ≤ ℓ)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = cycloPow ℚ ℓ k j g) (hd : ∀ g, residue O (ρ g 1 1) = 1) :
    ∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ Nat.card (H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) = ℓ := by
  have hcS := dvd_galRepS_one_zero ℚ S hSρ hc
  have inst := continuousSMul_charMod_galRepS ℚ S hϖ hSρ hU hcS
  obtain ⟨-, -, -, -, -, z, -, hz0, -⟩ := ribet_class_selmer ℚ S hϖ ρ hSρ hU hcS hb hspan
  have hψ (g : AbsoluteGaloisGroup ℚ) :
      extChar hϖ (galRepS ℚ S ρ hSρ) hcS (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ k j g := by
    rw [extChar_galRepS_restrictionS S hϖ ρ hSρ hc, ha, hd, inv_one, mul_one]
  have := finite_H1_charMod_rat S hSfin (extChar hϖ (galRepS ℚ S ρ hSρ) hcS)
  exact ⟨inst, _, hz0, natCard_eq_of_le_of_ne_zero Fact.out
    (nsmul_H1_charMod_eq_zero (κ := k) ℓ) (hbound hψ) hz0⟩

-- The `obtain` on `ribet_class_mem_selmerH1` needs about 300000 heartbeats at whnf.
set_option maxHeartbeats 400000 in
/-- **The `ω^{−j}` twist, Selmer group strict at `ℓ`.** If `ā = 1`, `d̄ = ω^j`, `ρ` has an ordinary
line at `ℓ`, and the Selmer group of `k(ω^{j'})` (`j + j' = ℓ − 1`) strict at `ℓ` has at most `ℓ`
elements, then the Ribet class is a nonzero class in it and it has exactly `ℓ` elements. -/
theorem ribet_natCard_selmerH1_eq {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] [Finite k] {j j' : ℕ}
    (hjj' : j + j' = ℓ - 1) (hSfin : S.Finite)
    (hbound : ∀ {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)],
      (∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ k j' g) → ∀ (τ : ∀ v, SepClosureEmb ℚ v),
        Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ)) ≤ ℓ)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = 1) (hd : ∀ g, residue O (ρ g 1 1) = cycloPow ℚ ℓ k j g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = ℓ → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)) :
    ∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ c ∈ selmerH1 _ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ) ∧
        Nat.card (selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ)) = ℓ := by
  have hcS := dvd_galRepS_one_zero ℚ S hSρ hc
  have inst := continuousSMul_charMod_galRepS ℚ S hϖ hSρ hU hcS
  obtain ⟨-, -, -, -, z, -, hz0, hzS⟩ := ribet_class_mem_selmerH1 ℚ S hϖ ρ hSρ hU hcS hb hspan τ
    (strictAtCond S ℓ τ) fun v ↦ by
      by_cases hv : natGen v = ℓ
      · exact Or.inr (Or.inr (Or.inl (hord v hv)))
      · left
        exact ite_eq_right hv
  have hψ (g : AbsoluteGaloisGroup ℚ) :
      extChar hϖ (galRepS ℚ S ρ hSρ) hcS (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ k j' g := by
    rw [extChar_galRepS_restrictionS S hϖ ρ hSρ hc, ha, hd, one_mul]
    exact inv_eq_of_mul_eq_one_right (cycloPow_mul_cycloPow_eq_one hjj' g)
  have := finite_H1_charMod_rat S hSfin (extChar hϖ (galRepS ℚ S ρ hSρ) hcS)
  exact ⟨inst, _, hz0, hzS, natCard_selmerH1_eq_of_mem (hbound hψ τ) hzS hz0⟩

/-! ### The two examples -/

/-- **5.4.a.a mod 13, `ā = ω³`, `d̄ = 1`.** The Ribet class is a nonzero class and
`#H¹(G_{ℚ,{5,13}}, k(ω³)) = 13`. -/
theorem ribet_natCard_H1_five_four_three [CharP k 13] [Finite k] (hk : Nat.card k = 13)
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = cycloPow ℚ 13 k 3 g) (hd : ∀ g, residue O (ρ g 1 1) = 1) :
    ∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ Nat.card (H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) = 13 :=
  ribet_natCard_H1_eq S (finite_of_forall_natGenerator hS)
    (fun hψ ↦ natCard_H1_five_four_three_le S hk hS hψ) hϖ ρ hSρ hU hc hb hspan ha hd

/-- **5.4.a.a mod 13, `ā = 1`, `d̄ = ω³`.** With an ordinary line at 13, the Ribet class is a
nonzero class of `H¹(G_{ℚ,{5,13}}, k(ω⁹))` (`ω⁹ = ω⁻³`) in the Selmer group strict at 13, and that
Selmer group has exactly 13 elements. -/
theorem ribet_natCard_selmerH1_five_four_nine [CharP k 13] [Finite k] (hk : Nat.card k = 13)
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = 1) (hd : ∀ g, residue O (ρ g 1 1) = cycloPow ℚ 13 k 3 g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = 13 → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)) :
    ∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ c ∈ selmerH1 _ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ) ∧
        Nat.card (selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) = 13 :=
  ribet_natCard_selmerH1_eq S (j := 3) (j' := 9) (by norm_num) (finite_of_forall_natGenerator hS)
    (fun hψ τ ↦ (natCard_selmerH1_five_four_nine S hk hS hψ τ (strictAtCond S 13 τ)
      fun _ hv ↦ ite_eq_left hv).1) hϖ ρ hSρ hU hc hb hspan ha hd τ hord

/-- **5.4.a.a mod 13, from trace and determinant.** If `ā + d̄ = 1 + ω³` and `ā d̄ = ω³`, then
either `#H¹(G_{ℚ,{5,13}}, k(ω³)) = 13` with the Ribet class in it, or (given an ordinary line at 13)
the Selmer group of `k(ω⁻³)` strict at 13 has 13 elements with the Ribet class in it. -/
theorem ribet_five_four [CharP k 13] [Finite k] (hk : Nat.card k = 13)
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (htr : ∀ g, residue O (ρ g 0 0) + residue O (ρ g 1 1) = 1 + cycloPow ℚ 13 k 3 g)
    (hdet : ∀ g, residue O (ρ g 0 0) * residue O (ρ g 1 1) = cycloPow ℚ 13 k 3 g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = 13 → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)) :
    (∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ Nat.card (H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) = 13) ∨
    (∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ c ∈ selmerH1 _ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ) ∧
        Nat.card (selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) = 13) := by
  rcases diag_eq_or_eq_of_trace_det (a := fun g ↦ residue O (ρ g 0 0))
    (d := fun g ↦ residue O (ρ g 1 1)) (resA_mul hϖ ρ hc) (resD_mul hϖ ρ hc) htr hdet with h | h
  · exact Or.inl (ribet_natCard_H1_five_four_three S hk hS hϖ ρ hSρ hU hc hb hspan
      (fun g ↦ (h g).1) fun g ↦ (h g).2)
  · exact Or.inr (ribet_natCard_selmerH1_five_four_nine S hk hS hϖ ρ hSρ hU hc hb hspan
      (fun g ↦ (h g).1) (fun g ↦ (h g).2) τ hord)

/-- **11.4.a.a mod 61, `ā = ω³`, `d̄ = 1`.** The Ribet class is a nonzero class and
`#H¹(G_{ℚ,{11,61}}, k(ω³)) = 61`. -/
theorem ribet_natCard_H1_eleven_four_three [CharP k 61] [Finite k] (hk : Nat.card k = 61)
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = cycloPow ℚ 61 k 3 g) (hd : ∀ g, residue O (ρ g 1 1) = 1) :
    ∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ Nat.card (H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) = 61 :=
  ribet_natCard_H1_eq S (finite_of_forall_natGenerator hS)
    (fun hψ ↦ natCard_H1_eleven_four_three_le S hk hS hψ) hϖ ρ hSρ hU hc hb hspan ha hd

/-- **11.4.a.a mod 61, `ā = 1`, `d̄ = ω³`.** With an ordinary line at 61, the Ribet class is a
nonzero class of `H¹(G_{ℚ,{11,61}}, k(ω⁵⁷))` (`ω⁵⁷ = ω⁻³`) in the Selmer group strict at 61, and that
Selmer group has exactly 61 elements. -/
theorem ribet_natCard_selmerH1_eleven_four_fiftySeven [CharP k 61] [Finite k] (hk : Nat.card k = 61)
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ha : ∀ g, residue O (ρ g 0 0) = 1) (hd : ∀ g, residue O (ρ g 1 1) = cycloPow ℚ 61 k 3 g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = 61 → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)) :
    ∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ c ∈ selmerH1 _ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ) ∧
        Nat.card (selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) = 61 :=
  ribet_natCard_selmerH1_eq S (j := 3) (j' := 57) (by norm_num) (finite_of_forall_natGenerator hS)
    (fun hψ τ ↦ (natCard_selmerH1_eleven_four_fiftySeven S hk hS hψ τ (strictAtCond S 61 τ)
      fun _ hv ↦ ite_eq_left hv).1) hϖ ρ hSρ hU hc hb hspan ha hd τ hord

/-- **11.4.a.a mod 61, from trace and determinant.** If `ā + d̄ = 1 + ω³` and `ā d̄ = ω³`, then
either `#H¹(G_{ℚ,{11,61}}, k(ω³)) = 61` with the Ribet class in it, or (given an ordinary line at 61)
the Selmer group of `k(ω⁻³)` strict at 61 has 61 elements with the Ribet class in it. -/
theorem ribet_eleven_four [CharP k 61] [Finite k] (hk : Nat.card k = 61)
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61)
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup ℚ →* M₂)
    (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ)))
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (htr : ∀ g, residue O (ρ g 0 0) + residue O (ρ g 1 1) = 1 + cycloPow ℚ 61 k 3 g)
    (hdet : ∀ g, residue O (ρ g 0 0) * residue O (ρ g 1 1) = cycloPow ℚ 61 k 3 g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hord : ∀ v, natGen v = 61 → HasOrdinaryLine (galRepS ℚ S ρ hSρ)
      (localToGaloisGroupS ℚ S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)) :
    (∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ Nat.card (H1 G_S
          (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc)))) = 61) ∨
    (∃ _ : ContinuousSMul G_S
        (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
      ∃ c : H1 G_S (CharMod (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))),
        c ≠ 0 ∧ c ∈ selmerH1 _ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ) ∧
        Nat.card (selmerH1 (extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc))
          (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) = 61) := by
  rcases diag_eq_or_eq_of_trace_det (a := fun g ↦ residue O (ρ g 0 0))
    (d := fun g ↦ residue O (ρ g 1 1)) (resA_mul hϖ ρ hc) (resD_mul hϖ ρ hc) htr hdet with h | h
  · exact Or.inl (ribet_natCard_H1_eleven_four_three S hk hS hϖ ρ hSρ hU hc hb hspan
      (fun g ↦ (h g).1) fun g ↦ (h g).2)
  · exact Or.inr (ribet_natCard_selmerH1_eleven_four_fiftySeven S hk hS hϖ ρ hSρ hU hc hb hspan
      (fun g ↦ (h g).1) (fun g ↦ (h g).2) τ hord)

end Ribet

end TauTrack.GaloisSelmer
