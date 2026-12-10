module

public import TauTrack.EisensteinCongruences.FiveFourCongruence
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Semisimple
import Mathlib.Tactic.NormNum.Prime

/-!
# The Galois side of the Eisenstein congruences: `ρ̄^{ss} ≅ 1 ⊕ χ̄³`

The Galois side (`docs/LATTICE-WALKS.md` §3, `docs/PROOF-OUTLINES.md`). The
congruences `a_q(f) ≡ 1 + q³` of `EisensteinCongruences/FiveFourCongruence.lean` (5.4.a.a modulo `13`) and
`EisensteinCongruences/ElevenFourCongruence.lean` (11.4.a.a modulo `(61, √3 − 8)`) say, on the Galois side, that the
residual representation of `f` has the semisimplification of `1 ⊕ χ̄³`, `χ̄` the mod-`ℓ`
cyclotomic character. This is the classical deduction (Swinnerton-Dyer, LNM 350 (1973), for `τ`;
Ribet, Invent. Math. 34 (1976), at the heart of his proof of Herbrand's converse): Chebotarev puts
every Galois element at a Frobenius, the congruence fixes the characteristic polynomial there, and
Brauer–Nesbitt turns characteristic polynomials into a semisimplification.

The residual representation `ρ̄_f` itself (Deligne, Sém. Bourbaki 355 (1969)) is not in Mathlib or
TauCeti. It factors through `Gal(L/ℚ)` for the finite Galois extension `L` it cuts out, and we may
enlarge `L` to contain `ζ_ℓ`. So the statements here take any finite Galois `L/ℚ` containing a
primitive `ℓ`-th root of unity `ζ`, any finite-dimensional `ρ` of `Gal(L/ℚ)` over `𝔽_ℓ`, and the
Eichler–Shimura property of `ρ̄_f` as a hypothesis on `ρ`:

* `FrobCondition ρ a S`: at every prime `q ∉ S` unramified in `L`, every arithmetic Frobenius
  `σ` at a prime of `𝓞 L` above `q` acts with characteristic polynomial `X² − ā_q X + q³`.

Results:

* `eisRep hζ`: **`1 ⊕ χ̄³`**, the product of TauCeti's lines `ofLinearCharacter 1` and
  `ofLinearCharacter (χ̄³)`, with `χ̄ = hζ.autToPow ℚ`; it is semisimple.
* `charpoly_eq_of_frobCondition`: if `ā_q = 1 + q³` for every prime `q ∉ S`, `ℓ ∈ S`, and `ρ`
  satisfies the Frobenius condition, then **every** `g ∈ Gal(L/ℚ)` acts on `ρ` with the
  characteristic polynomial `(X − 1)(X − χ̄(g)³)` of `1 ⊕ χ̄³` (TauCeti's Chebotarev
  `infinite_frobeniusPrimeSet`, and `autToPow_eq_absNorm`: `χ̄(Frob_q) = q`).
* `frobCondition_eisRep`: the witness. `1 ⊕ χ̄³` itself satisfies the Frobenius condition.
* `frobCondition_iff`: under the congruence, **the Frobenius condition holds exactly when
  `ρ^{ss} ≅ 1 ⊕ χ̄³`** (TauCeti's Brauer–Nesbitt
  `nonempty_equiv_semisimplification_iff_charpoly_eq`).
* `heckePoly_five`, `heckePoly_eleven`: the Hecke polynomials `X² − ā_q X + q³` factor as
  `(X − 1)(X − q³)` at the good primes.
* `five_four_galois`: at `ℓ = 13`, `a = 5.4.a.a`, `S ∋ 5, 13`.
* `eleven_four_galois`: at `ℓ = 61`, `ā_n = h(n) + 8·G₂(n)` (the reduction of
  `a_n(11.4.a.a) = h(n) + √3·G₂(n)` modulo `(61, √3 − 8)`), `S ∋ 11, 61`.
-/

@[expose] public section

open NumberField IsDedekindDomain Polynomial Representation

namespace TauTrack.EisensteinCongruences.EisensteinGalois

/-- **The Hecke polynomial factors**: `X² − ā X + c = (X − 1)(X − c)` when `ā = 1 + c`. -/
theorem heckePoly_eq {R : Type*} [CommRing R] {a c : R} (h : a = 1 + c) :
    X ^ 2 - C a * X + C c = (X - 1) * (X - C c) := by
  rw [h, map_add, map_one]
  ring

section General

variable {ℓ : ℕ} [Fact ℓ.Prime] {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
  {ζ : L} (hζ : IsPrimitiveRoot ζ ℓ)

instance : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩

/-- `χ̄³`, the cube of the mod-`ℓ` cyclotomic character `χ̄ = hζ.autToPow ℚ` of `Gal(L/ℚ)`. -/
noncomputable def cubeChar : (L ≃ₐ[ℚ] L) →* (ZMod ℓ)ˣ :=
  (powMonoidHom 3).comp (hζ.autToPow ℚ)

/-- **`1 ⊕ χ̄³`** on `𝔽_ℓ × 𝔽_ℓ`. -/
noncomputable def eisRep : Representation (ZMod ℓ) (L ≃ₐ[ℚ] L) (ZMod ℓ × ZMod ℓ) :=
  (ofLinearCharacter 1).prod (ofLinearCharacter (cubeChar hζ))

instance : (eisRep hζ).IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_prod _ _

omit [IsGalois ℚ L] in
/-- `g` acts on `1 ⊕ χ̄³` with characteristic polynomial `(X − 1)(X − χ̄(g)³)`. -/
theorem charpoly_eisRep (g : L ≃ₐ[ℚ] L) :
    (eisRep hζ g).charpoly = (X - 1) * (X - C ((hζ.autToPow ℚ g : ZMod ℓ) ^ 3)) := by
  simp [eisRep, cubeChar, charpoly_prod_apply, charpoly_ofLinearCharacter_apply]

variable {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V] [FiniteDimensional (ZMod ℓ) V]

variable (L) in
/-- **The Eichler–Shimura condition at the good primes.** At every rational prime `q ∉ S`
unramified in `L`, every arithmetic Frobenius `σ` at a prime of `𝓞 L` above `q` acts on `V` with
characteristic polynomial `X² − ā_q X + q³`. -/
def FrobCondition (ρ : Representation (ZMod ℓ) (L ≃ₐ[ℚ] L) V) (a : ℕ → ℤ) (S : Finset ℕ) :
    Prop :=
  ∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm 𝔭.asIdeal ∉ S →
    (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q) →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] (σ : L ≃ₐ[ℚ] L),
      IsArithFrobAt (𝓞 ℚ) σ Q →
        (ρ σ).charpoly = X ^ 2 - C ((a (Ideal.absNorm 𝔭.asIdeal) : ZMod ℓ)) * X +
          C ((Ideal.absNorm 𝔭.asIdeal : ZMod ℓ) ^ 3)

omit [Fact ℓ.Prime] in
/-- `ℓ` is a unit at every prime of `ℤ` whose norm lies outside a set `S ∋ ℓ`. -/
theorem natCast_notMem (hℓp : ℓ.Prime) {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (h : Ideal.absNorm 𝔭.asIdeal ∉ S) :
    (ℓ : 𝓞 ℚ) ∉ 𝔭.asIdeal := by
  rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
  intro hd
  rw [(Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭) hℓp).mp hd]
    at h
  exact h hℓ

omit [IsGalois ℚ L] in
/-- **The witness**: `1 ⊕ χ̄³` satisfies the Frobenius condition for `a` whenever
`ā_q = 1 + q³` at the primes `q ∉ S` and `ℓ ∈ S` (`χ̄(Frob_q) = q`). -/
theorem frobCondition_eisRep {a : ℕ → ℤ} {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (ha : ∀ q, q.Prime → q ∉ S → (a q : ZMod ℓ) = 1 + (q : ZMod ℓ) ^ 3) :
    FrobCondition L (eisRep hζ) a S := by
  intro 𝔭 h𝔭S _ Q _ _ σ hσ
  rw [charpoly_eisRep, AlgHom.IsArithFrobAt.autToPow_eq_absNorm hζ 𝔭
      (natCast_notMem Fact.out hℓ 𝔭 h𝔭S) Q hσ,
    ha _ (Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭) h𝔭S]
  simp only [map_add, map_one]
  ring

/-- **Chebotarev**: under the congruence `ā_q = 1 + q³` (`q ∉ S`, `ℓ ∈ S`), a representation with
the Frobenius condition has, at **every** `g ∈ Gal(L/ℚ)`, the characteristic polynomial of
`1 ⊕ χ̄³`. -/
theorem charpoly_eq_of_frobCondition (ρ : Representation (ZMod ℓ) (L ≃ₐ[ℚ] L) V) {a : ℕ → ℤ}
    {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (ha : ∀ q, q.Prime → q ∉ S → (a q : ZMod ℓ) = 1 + (q : ZMod ℓ) ^ 3)
    (hρ : FrobCondition L ρ a S) (g : L ≃ₐ[ℚ] L) :
    (ρ g).charpoly = (eisRep hζ g).charpoly := by
  have hT : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ S}.Finite :=
    S.finite_toSet.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn
  obtain ⟨𝔭, h𝔭, h𝔭S⟩ :=
    ((NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk g)).sdiff hT).nonempty
  obtain ⟨⟨Q, hQ⟩, hσ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
  have := hQ.1
  have := hQ.2
  have hS : Ideal.absNorm 𝔭.asIdeal ∉ S := h𝔭S
  rw [hρ 𝔭 hS
      (fun Q' _ _ => NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q') Q g hσ,
    frobCondition_eisRep hζ hℓ ha 𝔭 hS
      (fun Q' _ _ => NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q') Q g hσ]

/-- **`ρ^{ss} ≅ 1 ⊕ χ̄³`.** Under the congruence `ā_q = 1 + q³` (`q ∉ S`, `ℓ ∈ S`), a
finite-dimensional `ρ` of `Gal(L/ℚ)` over `𝔽_ℓ` satisfies the Frobenius condition exactly when its
semisimplification is `1 ⊕ χ̄³` (Chebotarev, then Brauer–Nesbitt). -/
theorem frobCondition_iff (ρ : Representation (ZMod ℓ) (L ≃ₐ[ℚ] L) V) {a : ℕ → ℤ}
    {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (ha : ∀ q, q.Prime → q ∉ S → (a q : ZMod ℓ) = 1 + (q : ZMod ℓ) ^ 3) :
    FrobCondition L ρ a S ↔ Nonempty (ρ.semisimplification.Equiv (eisRep hζ)) := by
  constructor
  · intro hρ
    obtain ⟨e⟩ := (nonempty_equiv_semisimplification_iff_charpoly_eq ρ (eisRep hζ)).mpr
      (charpoly_eq_of_frobCondition hζ ρ hℓ ha hρ)
    obtain ⟨f⟩ := (eisRep hζ).nonempty_equiv_semisimplification_iff.mpr inferInstance
    exact ⟨e.trans f⟩
  · rintro ⟨e⟩ 𝔭 h𝔭S hur Q _ _ σ hσ
    have hc : (ρ σ).charpoly = (eisRep hζ σ).charpoly := by
      rw [← charpoly_semisimplification_apply, e.charpoly_apply_eq]
    rw [hc]
    exact frobCondition_eisRep hζ hℓ ha 𝔭 h𝔭S hur Q σ hσ

end General

/-! ## Level 5: 5.4.a.a modulo 13 -/

instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- `a_q(5.4.a.a) ≡ 1 + q³ (mod 13)` at every prime `q ≠ 5` (`congruence13`). -/
theorem newform5_prime {q : ℕ} (hq : q.Prime) (h5 : q ≠ 5) :
    (FiveFour.newform5 q : ZMod 13) = 1 + (q : ZMod 13) ^ 3 := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ 13).mpr (FiveFour.congruence13 hq.ne_zero)
  rw [h]
  have hd : ¬ 5 ∣ q := fun hd => h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd).symm
  have hs : FiveFour.s3b q = 0 := by simp [FiveFour.s3b, hd]
  have hσ : (ArithmeticFunction.sigma 3 q : ℤ) = 1 + (q : ℤ) ^ 3 := by
    rw [ArithmeticFunction.sigma_apply, hq.sum_divisors]
    push_cast
    ring
  rw [hs, hσ]
  push_cast
  ring

/-- **The Hecke polynomial of 5.4.a.a at `q ≠ 5` factors modulo 13**:
`X² − a_q X + q³ ≡ (X − 1)(X − q³)`. -/
theorem heckePoly_five {q : ℕ} (hq : q.Prime) (h5 : q ≠ 5) :
    X ^ 2 - C (FiveFour.newform5 q : ZMod 13) * X + C ((q : ZMod 13) ^ 3) =
      (X - 1) * (X - C ((q : ZMod 13) ^ 3)) :=
  heckePoly_eq (newform5_prime hq h5)

/-- **5.4.a.a, Galois side.** For a finite Galois `L/ℚ` containing a primitive `13`-th root of
unity and `S ∋ 5, 13`: a representation `ρ` of `Gal(L/ℚ)` over `𝔽₁₃` has Frobenius characteristic
polynomials `X² − a_q(5.4.a.a)X + q³` at the good primes exactly when `ρ^{ss} ≅ 1 ⊕ χ̄₁₃³`. -/
theorem five_four_galois {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 13) {V : Type*} [AddCommGroup V] [Module (ZMod 13) V]
    [FiniteDimensional (ZMod 13) V] (ρ : Representation (ZMod 13) (L ≃ₐ[ℚ] L) V)
    {S : Finset ℕ} (h5 : 5 ∈ S) (h13 : 13 ∈ S) :
    FrobCondition L ρ FiveFour.newform5 S ↔ Nonempty (ρ.semisimplification.Equiv (eisRep hζ)) :=
  frobCondition_iff hζ ρ h13 fun _ hq hqS => newform5_prime hq fun h => hqS (h ▸ h5)

/-! ## Level 11: 11.4.a.a modulo `(61, √3 − 8)` -/

instance fact_prime_sixtyOne : Fact (Nat.Prime 61) := ⟨by norm_num⟩

/-- `ā_n = h(n) + 8·G₂(n)`: the reduction of `a_n(11.4.a.a) = h(n) + √3·G₂(n)` modulo the prime
`(61, √3 − 8)` of `ℤ[√3]`, whose residue field is `𝔽₆₁`. -/
noncomputable def a11 (n : ℕ) : ℤ := ElevenFour.hI n + 8 * ElevenFour.G2 n

/-- `ā_q ≡ 1 + q³ (mod 61)` at every prime `q ≠ 11` (`congruence61`). -/
theorem a11_prime {q : ℕ} (hq : q.Prime) (h11 : q ≠ 11) :
    (a11 q : ZMod 61) = 1 + (q : ZMod 61) ^ 3 := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ 61).mpr (ElevenFour.congruence61 hq.ne_zero)
  rw [a11, h]
  have hd : ¬ 11 ∣ q := fun hd => h11 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd).symm
  have hs : ElevenFour.s3b q = 0 := by simp [ElevenFour.s3b, hd]
  have hσ : (ArithmeticFunction.sigma 3 q : ℤ) = 1 + (q : ℤ) ^ 3 := by
    rw [ArithmeticFunction.sigma_apply, hq.sum_divisors]
    push_cast
    ring
  rw [hs, hσ]
  push_cast
  ring

/-- **The Hecke polynomial of 11.4.a.a at `q ≠ 11` factors modulo `(61, √3 − 8)`**:
`X² − ā_q X + q³ ≡ (X − 1)(X − q³)` over `𝔽₆₁`. -/
theorem heckePoly_eleven {q : ℕ} (hq : q.Prime) (h11 : q ≠ 11) :
    X ^ 2 - C (a11 q : ZMod 61) * X + C ((q : ZMod 61) ^ 3) =
      (X - 1) * (X - C ((q : ZMod 61) ^ 3)) :=
  heckePoly_eq (a11_prime hq h11)

/-- **11.4.a.a, Galois side.** For a finite Galois `L/ℚ` containing a primitive `61`-st root of
unity and `S ∋ 11, 61`: a representation `ρ` of `Gal(L/ℚ)` over `𝔽₆₁` has Frobenius
characteristic polynomials `X² − ā_q X + q³`, `ā_q = h(q) + 8·G₂(q)`, at the good primes exactly
when `ρ^{ss} ≅ 1 ⊕ χ̄₆₁³`. -/
theorem eleven_four_galois {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 61) {V : Type*} [AddCommGroup V] [Module (ZMod 61) V]
    [FiniteDimensional (ZMod 61) V] (ρ : Representation (ZMod 61) (L ≃ₐ[ℚ] L) V)
    {S : Finset ℕ} (h11 : 11 ∈ S) (h61 : 61 ∈ S) :
    FrobCondition L ρ a11 S ↔ Nonempty (ρ.semisimplification.Equiv (eisRep hζ)) :=
  frobCondition_iff hζ ρ h61 fun _ hq hqS => a11_prime hq fun h => hqS (h ▸ h11)

end TauTrack.EisensteinCongruences.EisensteinGalois
