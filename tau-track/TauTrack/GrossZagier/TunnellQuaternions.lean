module

public import TauTrack.GrossZagier.Embeddings
public import TauTrack.HurwitzQuaternions.HurwitzClassOne
public import TauTrack.CMCurves.Eta32Form
public import TauTrack.Siegel.TunnellSeries
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Independence
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
public import Mathlib.Tactic

/-!
# Pizer orders of discriminant 32, Brandt theta series, and Tunnell's weight-3/2 coefficients

Inside Hamilton's quaternion algebra `B₂ = ℍ[ℚ, −1, 0, −1]` and the Hurwitz maximal order
`𝒪_H = ℤ⟨1, i, j, ζ⟩` (`ζ = (1 + i + j + k)/2`), let `ω = (−1 + i + j + k)/2` (`ω² + ω + 1 = 0`).

* **Section 1 (The 2-class Pizer order `R₁`, conjugate `R₂`, and connecting ideal `I₁₂`)**:
  - `R1 = ℤ⟨1, ω, 4i, 4j⟩ = ℤ[ω] + 4𝒪_H ⊂ 𝒪_H`, of index 16, reduced discriminant 32, and unit
    group `R₁ˣ = {±1, ±ω, ±ω²}` of cardinality `6` (`w₁ = 3`).
  - With `g = 1 + 2k ∈ 𝒪_H` (`nrd g = 5 ≡ 1 (mod 4)`), the order
    `R2 = {q ∈ 𝒪_H | star g * q * g ∈ R1} = ℤ⟨1, ω − 2i − 2j, 4i, 4j⟩` has index 16 and unit
    group `R₂ˣ = {±1}` of cardinality `2` (`w₂ = 1`).
  - The connecting left-`R₂`, right-`R₁` ideal `I12 = g · R₁ + 4𝒪_H = {q ∈ 𝒪_H | star g * q ∈ R₁}`
    is non-principal (`I12_not_principal`). Every odd-norm ideal `x · R₁ + 4𝒪_H` (`x ∈ 𝒪_H`) lies
    in the class of `R₁` or `I₁₂` (`rightIdealOf_two_classes`), matching the mass
    `1/#R₁ˣ + 1/#R₂ˣ = 1/6 + 1/2 = 2/3` (`mass_R1_R2`).

* **Section 2 (Brandt theta series and level-32 basis problem)**:
  - `gramR1`, `gramR2`, `gramI12 : Gram32` realize `2·nrd` on `R₁`, `R₂`, `I₁₂` as positive
    definite even quaternary lattices of determinant `32² = 1024` and level dividing `32`, giving
    theta forms `θ₁, θ₂, θ₁₂ ∈ M₂(Γ₀(32))`.
  - Using the Sturm bound on `M₂(Γ₀(32))` (`[SL₂(ℤ) : Γ₀(32)] = 48`, checking `q⁰..q⁸`):
    1. `theta_relation32`: **`3·θ₂ = θ₁ + 2·θ₁₂`**.
    2. `form32_eq`: **`(θ₁ − θ₁₂)/6 = η(4z)²η(8z)²`** (`eta32FormGamma0`).
    3. `eis32_eq`: **`θ₁/6 + θ₁₂/2`** equals an explicit linear combination of `correctedE2` at
       levels `2, 4, 8, 16, 32`.
  - `grossTheta32_eq`: Gross's height-pairing form splits as
    `½(c₁²θ₁ + 2c₁c₂θ₁₂ + c₂²θ₂) = (3/4)(c₁ + c₂)²·E₃₂ + ((3c₁ − c₂)²/4)·f₃₂`.

* **Section 3 (Exact `ℤ³` bijection for every `n ≡ 3 (mod 8)`)**:
  - `e1 n` and `e2 n` count embeddings of `O_{-n}` into `R₁` and `R₂`: by Gross's ternary forms,
    `e1 n = #{x² + y² + z² = n : x ≡ y ≡ z (mod 8)}` and
    `e2 n = #{x² + y² + z² = n : x ≡ y ≡ z + 4 (mod 8)}`.
  - Via `(X, Y, Z) ↦ (Y + 2Z, Y − 2Z, X)`, `#{X² + 2Y² + 32w² = n} = 2(e₁ + e₂)` and
    `#{X² + 2Y² + 8Z² = n} = 2e₁ + 6e₂`.
  - `coeff_tunnellSeries_one_eq_emb_sub`: **`coeff n (tunnellSeries 1) = e1 n − e2 n`** for every
    `n ≡ 3 (mod 8)`.
  - `grossTheta32_tunnell`: the `eta32FormGamma0`-component of Gross's height-pairing form at the
    Gross point `c_{-n}` has coefficient **`u² · (coeff n (tunnellSeries 1))² / 16`**.
-/

@[expose] public section

open Quaternion Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma Matrix

namespace TauTrack.GrossZagier.TunnellQuaternions

open TauTrack.GrossZagier TauTrack.EtaQuotients TauTrack.LevelThirtySeven TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.HurwitzQuaternions.HurwitzEmbeddings
  TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.Siegel.Tunnell TauCeti.IntegralLattice
  TauCeti.ModularForm TauCeti.EisensteinSeries

/-! ## Section 1: The 2-class Pizer order `R₁`, conjugate `R₂`, and ideal `I₁₂` -/

/-- Hamilton's rational quaternion algebra `B_{2,∞} = (−1, −1)` over `ℚ`. -/
abbrev B2 := ℍ[ℚ, -1, 0, -1]

/-- The primitive cube root of unity `ω = (−1 + i + j + k)/2 ∈ 𝒪_H`. -/
def omega : B2 := ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

theorem omega_sq_add_omega_add_one : omega * omega + omega + 1 = 0 := by
  ext <;> simp [omega] <;> norm_num

theorem omega_mem_hurwitz : omega ∈ hurwitz := by
  refine ⟨![-1, 0, 0, 1], ?_⟩
  rw [ofCoord_hurB]
  ext <;> simp [omega]
  norm_num

/-- The conjugator `g = 1 + 2k ∈ 𝒪_H`, of reduced norm `5 ≡ 1 (mod 4)`. -/
def gConj : B2 := ⟨1, 0, 0, 2⟩

theorem gConj_mem_hurwitz : gConj ∈ hurwitz :=
  mem_hurwitz_of_int 1 0 0 2

theorem star_gConj_mem_hurwitz : star gConj ∈ hurwitz := by
  have : star gConj = ⟨1, 0, 0, -2⟩ := by ext <;> simp [gConj]
  rw [this]
  exact mem_hurwitz_of_int 1 0 0 (-2)

theorem nrd_gConj : nrd gConj = 5 := by
  simp [nrd, gConj]
  norm_num

theorem gConj_mul_star : gConj * star gConj = ⟨5, 0, 0, 0⟩ := by
  ext <;> simp [gConj]
  norm_num

theorem star_mul_gConj : star gConj * gConj = ⟨5, 0, 0, 0⟩ := by
  ext <;> simp [gConj]
  norm_num

private theorem zsmul_B2 (n : ℤ) (q : B2) : n • q = (n : ℚ) • q :=
  (Int.cast_smul_eq_zsmul ℚ n q).symm

private theorem mk_rat_mul_eq_zsmul (n : ℤ) (q : B2) :
    (⟨(n : ℚ), 0, 0, 0⟩ : B2) * q = n • q := by
  rw [zsmul_B2]
  ext <;> simp

/-! ### The order `R₁ = ℤ⟨1, ω, 4i, 4j⟩ = ℤ[ω] + 4𝒪_H` -/

/-- The `ℤ`-basis `1, ω, 4i, 4j` of the Pizer order `R₁`. -/
def basisR1 : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, omega, ⟨0, 4, 0, 0⟩, ⟨0, 0, 4, 0⟩]

theorem ofCoord_R1 (x : Fin 4 → ℤ) :
    ofCoord basisR1 x = ⟨x 0 - x 1 / 2, x 1 / 2 + 4 * x 2, x 1 / 2 + 4 * x 3, x 1 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR1, omega] <;> ring

private theorem ofCoord_R1_injective : Function.Injective (ofCoord basisR1) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_R1] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by rw [e1] at h0; linarith
    exact_mod_cast this
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by rw [e1] at h1; linarith
    exact_mod_cast this
  have e3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by rw [e1] at h2; linarith
    exact_mod_cast this
  funext i
  fin_cases i <;> assumption

theorem ofCoord_hurB_injective : Function.Injective (ofCoord hurB) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_hurB] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by rw [e3] at h0; linarith
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by rw [e3] at h1; linarith
    exact_mod_cast this
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by rw [e3] at h2; linarith
    exact_mod_cast this
  funext i
  fin_cases i <;> assumption

def mulR1 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - 4 * x 1 * y 2 - 16 * x 2 * y 2 + 16 * x 2 * y 3 - 4 * x 3 * y 1 -
      16 * x 3 * y 2 - 16 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 1 - 4 * x 1 * y 2 + 4 * x 1 * y 3 + 4 * x 2 * y 1 +
      32 * x 2 * y 3 - 4 * x 3 * y 1 - 32 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 - x 2 * y 1 - 4 * x 2 * y 3 + x 3 * y 1 + 4 * x 3 * y 2,
    x 0 * y 3 + x 1 * y 2 - x 1 * y 3 - x 2 * y 1 - 4 * x 2 * y 3 + x 3 * y 0 + 4 * x 3 * y 2]

theorem ofCoord_mul_R1 (x y : Fin 4 → ℤ) :
    ofCoord basisR1 x * ofCoord basisR1 y = ofCoord basisR1 (mulR1 x y) := by
  rw [ofCoord_R1, ofCoord_R1, ofCoord_R1]
  ext <;> simp [mulR1] <;> ring

/-- **The Pizer order `R₁ = ℤ⟨1, ω, 4i, 4j⟩` of reduced discriminant `32`.** -/
def R1 : Subalgebra ℤ B2 where
  carrier := Set.range (ofCoord basisR1)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR1 x y, (ofCoord_mul_R1 x y).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add basisR1 x y⟩
  algebraMap_mem' n := ⟨![n, 0, 0, 0], by rw [ofCoord_R1]; ext <;> simp⟩

theorem mem_R1 {q : B2} : q ∈ R1 ↔ ∃ x, ofCoord basisR1 x = q := Iff.rfl

theorem R1_le_hurwitz : R1 ≤ hurwitz := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![x 0 - x 1, 4 * x 2, 4 * x 3, x 1], ?_⟩
  rw [ofCoord_hurB, ofCoord_R1]
  ext <;> simp <;> ring

theorem mem_R1_ofCoord_hurB (y : Fin 4 → ℤ) :
    ofCoord hurB y ∈ R1 ↔ 4 ∣ y 1 ∧ 4 ∣ y 2 := by
  constructor
  · rintro ⟨x, hx⟩
    have h : ofCoord hurB ![x 0 - x 1, 4 * x 2, 4 * x 3, x 1] = ofCoord hurB y := by
      rw [← hx, ofCoord_hurB, ofCoord_R1]
      ext <;> simp <;> ring
    have heq := ofCoord_hurB_injective h
    exact ⟨⟨x 2, (congrFun heq 1).symm⟩, ⟨x 3, (congrFun heq 2).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![y 0 + y 3, y 3, a, b], ?_⟩
    rw [ofCoord_R1, ofCoord_hurB]
    have ha' : (y 1 : ℚ) = 4 * a := by exact_mod_cast ha
    have hb' : (y 2 : ℚ) = 4 * b := by exact_mod_cast hb
    ext <;> simp [ha', hb'] <;> ring

theorem four_smul_mem_R1 {h : B2} (hh : h ∈ hurwitz) : (4 : ℤ) • h ∈ R1 := by
  obtain ⟨y, rfl⟩ := hh
  have heq : (4 : ℤ) • ofCoord hurB y = ofCoord hurB (fun i ↦ 4 * y i) := by
    rw [zsmul_B2, ofCoord_hurB, ofCoord_hurB]
    ext <;> simp <;> ring
  rw [heq, mem_R1_ofCoord_hurB]
  exact ⟨dvd_mul_right 4 _, dvd_mul_right 4 _⟩

/-- **`R₁ = ℤ[ω] + 4𝒪_H`.** -/
theorem R1_eq_adjoin_omega_add_four_hurwitz (q : B2) :
    q ∈ R1 ↔ ∃ a b : ℤ, ∃ h ∈ hurwitz, q = ((a : ℚ) : B2) + b • omega + (4 : ℤ) • h := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x 0, x 1, ⟨0, x 2, x 3, 0⟩, mem_hurwitz_of_int 0 (x 2) (x 3) 0, ?_⟩
    rw [ofCoord_R1, zsmul_B2, zsmul_B2]
    ext <;> simp [omega] <;> ring
  · rintro ⟨a, b, h, hh, rfl⟩
    have ha : ((a : ℚ) : B2) ∈ R1 := by
      refine ⟨![a, 0, 0, 0], ?_⟩
      rw [ofCoord_R1]
      ext <;> simp
    have hb : b • omega ∈ R1 := by
      refine ⟨![0, b, 0, 0], ?_⟩
      rw [ofCoord_R1, zsmul_B2]
      ext <;> simp [omega] <;> ring
    exact R1.add_mem (R1.add_mem ha hb) (four_smul_mem_R1 hh)

/-- The index `[𝒪_H : R₁] = 16`, witnessed by the quotient `𝒪_H / R₁ ≃+ ZMod 4 × ZMod 4`. -/
noncomputable def hurwitzQuotR1Equiv :
    (hurwitz.toSubring.toAddSubgroup ⧸
        R1.toSubring.toAddSubgroup.addSubgroupOf hurwitz.toSubring.toAddSubgroup) ≃+
      ZMod 4 × ZMod 4 := by
  let coord : hurwitz.toSubring.toAddSubgroup → (Fin 4 → ℤ) := fun q ↦
    Classical.choose (show (q : B2) ∈ hurwitz from q.2)
  have hcoord : ∀ q, ofCoord hurB (coord q) = (q : B2) := fun q ↦
    Classical.choose_spec (show (q : B2) ∈ hurwitz from q.2)
  let φ : hurwitz.toSubring.toAddSubgroup →+ ZMod 4 × ZMod 4 :=
    { toFun := fun q ↦ ((coord q 1 : ZMod 4), (coord q 2 : ZMod 4))
      map_zero' := by
        have h : coord 0 = 0 :=
          ofCoord_hurB_injective ((hcoord 0).trans (ofCoord_zero hurB).symm)
        simp [h]
      map_add' := fun p q ↦ by
        have heq : coord (p + q) = coord p + coord q :=
          ofCoord_hurB_injective ((hcoord (p + q)).trans
            (by rw [ofCoord_add, hcoord p, hcoord q]; rfl))
        ext <;> simp [heq] }
  have hker :
      φ.ker = R1.toSubring.toAddSubgroup.addSubgroupOf hurwitz.toSubring.toAddSubgroup := by
    ext q
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_ofNat]
    rw [← mem_R1_ofCoord_hurB, hcoord q]
    rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    let v : Fin 4 → ℤ := ![0, (a.val : ℤ), (b.val : ℤ), 0]
    let q : hurwitz.toSubring.toAddSubgroup := ⟨ofCoord hurB v, ⟨v, rfl⟩⟩
    refine ⟨q, ?_⟩
    have h : coord q = v := ofCoord_hurB_injective (hcoord q)
    ext <;> simp [φ, h, v]
  exact ((QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj))

/-- **`[𝒪_H : R₁] = 16`.** -/
theorem index_R1_in_hurwitz :
    Nat.card (hurwitz.toSubring.toAddSubgroup ⧸
      R1.toSubring.toAddSubgroup.addSubgroupOf hurwitz.toSubring.toAddSubgroup) = 16 := by
  rw [Nat.card_congr hurwitzQuotR1Equiv.toEquiv, Nat.card_prod, Nat.card_zmod]

private theorem nrd_mul_B2 (a b : B2) : nrd (a * b) = nrd a * nrd b := by
  simp [nrd]
  ring

private theorem star_mem_R1 {q : B2} (hq : q ∈ R1) : star q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp <;> ring

/-- The six units `{±1, ±ω, ±ω²}` of `R₁`. -/
def unitsR1Set : Set B2 :=
  {1, -1, omega, -omega, omega * omega, -(omega * omega)}

theorem isUnit_R1_iff (q : R1) : IsUnit q ↔ nrd (q : B2) = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    have hmul : (q : B2) * (u.inv : B2) = 1 := by
      have := congrArg (fun z : R1 ↦ (z : B2)) u.val_inv
      simpa [hu] using this
    have hn := congrArg nrd hmul
    rw [nrd_mul_B2, show nrd (1 : B2) = 1 by simp [nrd]] at hn
    obtain ⟨m, hm⟩ := exists_nrd_eq_nat (R1_le_hurwitz q.2)
    obtain ⟨k, hk⟩ := exists_nrd_eq_nat (R1_le_hurwitz u.inv.2)
    rw [hm, hk] at hn
    have hnat : m * k = 1 := by exact_mod_cast hn
    have hm1 : m = 1 := (mul_eq_one.mp hnat).1
    rw [hm, hm1, Nat.cast_one]
  · intro hn
    refine ⟨⟨q, ⟨star (q : B2), star_mem_R1 q.2⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (q : B2) * star (q : B2) = 1
      rw [mul_star_eq_nrd, hn]
      simp
    · apply Subtype.ext
      change star (q : B2) * (q : B2) = 1
      have hsq : star (q : B2) * (q : B2) = (q : B2) * star (q : B2) := by
        ext <;> simp <;> ring
      rw [hsq, mul_star_eq_nrd, hn]
      simp

private theorem four_mul_nrd_R1 (x : Fin 4 → ℤ) :
    4 * nrd (ofCoord basisR1 x) =
      (((2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) := by
  rw [ofCoord_R1, nrd]
  push_cast
  ring

/-- **`R₁ˣ = {±1, ±ω, ±ω²}`.** -/
theorem mem_unitsR1_iff (q : R1) : IsUnit q ↔ (q : B2) ∈ unitsR1Set := by
  rw [isUnit_R1_iff]
  constructor
  · intro hn
    obtain ⟨x, hx⟩ := q.2
    have h4 : (2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 = 4 := by
      have hq := four_mul_nrd_R1 x
      rw [hx, hn] at hq
      exact_mod_cast hq.symm
    have hs0 := sq_nonneg (2 * x 0 - x 1)
    have hs1 := sq_nonneg (x 1 + 8 * x 2)
    have hs2 := sq_nonneg (x 1 + 8 * x 3)
    have hs3 := sq_nonneg (x 1)
    have hx1 : -2 ≤ x 1 ∧ x 1 ≤ 2 := by constructor <;> nlinarith
    have hx2 : x 2 = 0 := by
      have hbd : -2 ≤ x 1 + 8 * x 2 ∧ x 1 + 8 * x 2 ≤ 2 := by constructor <;> nlinarith
      omega
    have hx3 : x 3 = 0 := by
      have hbd : -2 ≤ x 1 + 8 * x 3 ∧ x 1 + 8 * x 3 ≤ 2 := by constructor <;> nlinarith
      omega
    rw [hx2, hx3] at h4
    have hred : (2 * x 0 - x 1) ^ 2 + 3 * x 1 ^ 2 = 4 := by linarith
    have hx1_bd : -1 ≤ x 1 ∧ x 1 ≤ 1 := by constructor <;> nlinarith
    have hx1' : x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 := by omega
    rw [← hx, ofCoord_R1, hx2, hx3]
    rcases hx1' with h1 | h1 | h1
    · rw [h1] at hred
      have h0 : x 0 = 0 ∨ x 0 = -1 := by
        have : -2 ≤ 2 * x 0 + 1 ∧ 2 * x 0 + 1 ≤ 2 := by constructor <;> nlinarith
        omega
      rcases h0 with h0 | h0
      · right; right; right; left
        ext <;> simp [h0, h1, omega] <;> norm_num
      · right; right; right; right; left
        ext <;> simp [h0, h1, omega] <;> norm_num
    · rw [h1] at hred
      have h0 : x 0 = 1 ∨ x 0 = -1 := by
        have : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith
        have hne : x 0 ≠ 0 := by intro hc; rw [hc] at hred; norm_num at hred
        omega
      rcases h0 with h0 | h0
      · left; ext <;> simp [h0, h1]
      · right; left; ext <;> simp [h0, h1]
    · rw [h1] at hred
      have h0 : x 0 = 0 ∨ x 0 = 1 := by
        have : -2 ≤ 2 * x 0 - 1 ∧ 2 * x 0 - 1 ≤ 2 := by constructor <;> nlinarith
        omega
      rcases h0 with h0 | h0
      · right; right; left
        ext <;> simp [h0, h1, omega]
        norm_num
      · right; right; right; right; right
        ext <;> simp [h0, h1, omega] <;> norm_num
  · intro hmem
    rcases hmem with h | h | h | h | h | h <;> rw [h] <;> simp [nrd, omega] <;> norm_num

/-- **`#R₁ˣ = 6`** (`w₁ = 3`). -/
theorem card_units_R1 : Nat.card R1ˣ = 6 := by
  classical
  let S : Finset B2 := {1, -1, omega, -omega, omega * omega, -(omega * omega)}
  have hScard : S.card = 6 := by
    have hne : ∀ a b : B2, (a.re ≠ b.re ∨ a.imI ≠ b.imI) → a ≠ b := by
      intro a b h hab
      rw [hab] at h
      exact h.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' constructor
    all_goals exact hne _ _ (by norm_num [omega])
  have hbij : Nonempty (R1ˣ ≃ S) := by
    refine ⟨Equiv.ofBijective (fun u ↦ ⟨((u : R1) : B2), by
      have h := (mem_unitsR1_iff (u : R1)).mp u.isUnit
      simpa [S, unitsR1Set] using h⟩) ⟨?_, ?_⟩⟩
    · intro u v huv
      dsimp only at huv
      apply Units.ext
      apply Subtype.ext
      exact congrArg (fun z : S ↦ (z : B2)) huv
    · rintro ⟨q, hq⟩
      have hqR1 : q ∈ R1 := by
        simp only [S] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        have ho : omega ∈ R1 := ⟨![0, 1, 0, 0], by rw [ofCoord_R1]; ext <;> simp [omega]; norm_num⟩
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact R1.one_mem
        · exact R1.neg_mem R1.one_mem
        · exact ho
        · exact R1.neg_mem ho
        · exact R1.mul_mem ho ho
        · exact R1.neg_mem (R1.mul_mem ho ho)
      have hu : IsUnit (⟨q, hqR1⟩ : R1) :=
        (mem_unitsR1_iff ⟨q, hqR1⟩).mpr (by simpa [S, unitsR1Set] using hq)
      obtain ⟨u, hu'⟩ := hu
      refine ⟨u, Subtype.ext ?_⟩
      exact congrArg (fun z : R1 ↦ (z : B2)) hu'
  rw [Nat.card_congr hbij.some, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]

/-! ### The conjugate order `R₂ = ℤ⟨1, ω − 2i − 2j, 4i, 4j⟩` -/

/-- The `ℤ`-basis `1, ω − 2i − 2j, 4i, 4j` of the second Pizer order `R₂`. -/
def basisR2 : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, -3 / 2, -3 / 2, 1 / 2⟩, ⟨0, 4, 0, 0⟩, ⟨0, 0, 4, 0⟩]

theorem ofCoord_R2 (x : Fin 4 → ℤ) :
    ofCoord basisR2 x =
      ⟨x 0 - x 1 / 2, -(3 * x 1 / 2) + 4 * x 2, -(3 * x 1 / 2) + 4 * x 3, x 1 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR2] <;> ring

def mulR2 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 5 * x 1 * y 1 + 12 * x 1 * y 2 - 16 * x 2 * y 2 + 16 * x 2 * y 3 +
      12 * x 3 * y 1 - 16 * x 3 * y 2 - 16 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 1 + 12 * x 1 * y 2 - 12 * x 1 * y 3 - 12 * x 2 * y 1 +
      32 * x 2 * y 3 + 12 * x 3 * y 1 - 32 * x 3 * y 2,
    x 0 * y 2 + 4 * x 1 * y 2 - 5 * x 1 * y 3 + x 2 * y 0 - 5 * x 2 * y 1 + 12 * x 2 * y 3 +
      5 * x 3 * y 1 - 12 * x 3 * y 2,
    x 0 * y 3 + 5 * x 1 * y 2 - 5 * x 1 * y 3 - 5 * x 2 * y 1 + 12 * x 2 * y 3 + x 3 * y 0 +
      4 * x 3 * y 1 - 12 * x 3 * y 2]

theorem ofCoord_mul_R2 (x y : Fin 4 → ℤ) :
    ofCoord basisR2 x * ofCoord basisR2 y = ofCoord basisR2 (mulR2 x y) := by
  rw [ofCoord_R2, ofCoord_R2, ofCoord_R2]
  ext <;> simp [mulR2] <;> ring

/-- **The second Pizer order `R₂ = ℤ⟨1, ω − 2i − 2j, 4i, 4j⟩` of reduced discriminant `32`.** -/
def R2 : Subalgebra ℤ B2 where
  carrier := Set.range (ofCoord basisR2)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR2 x y, (ofCoord_mul_R2 x y).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add basisR2 x y⟩
  algebraMap_mem' n := ⟨![n, 0, 0, 0], by rw [ofCoord_R2]; ext <;> simp⟩

theorem mem_R2 {q : B2} : q ∈ R2 ↔ ∃ x, ofCoord basisR2 x = q := Iff.rfl

theorem R2_le_hurwitz : R2 ≤ hurwitz := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![x 0 - x 1, 4 * x 2 - 2 * x 1, 4 * x 3 - 2 * x 1, x 1], ?_⟩
  rw [ofCoord_hurB, ofCoord_R2]
  ext <;> simp <;> ring

theorem mem_R2_ofCoord_hurB (y : Fin 4 → ℤ) :
    ofCoord hurB y ∈ R2 ↔ 4 ∣ (y 1 + 2 * y 3) ∧ 4 ∣ (y 2 + 2 * y 3) := by
  constructor
  · rintro ⟨x, hx⟩
    have h : ofCoord hurB ![x 0 - x 1, 4 * x 2 - 2 * x 1, 4 * x 3 - 2 * x 1, x 1] =
        ofCoord hurB y := by
      rw [← hx, ofCoord_hurB, ofCoord_R2]
      ext <;> simp <;> ring
    have heq := ofCoord_hurB_injective h
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h3 := congrFun heq 3
    simp at h1 h2 h3
    exact ⟨⟨x 2, by omega⟩, ⟨x 3, by omega⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![y 0 + y 3, y 3, a, b], ?_⟩
    rw [ofCoord_R2, ofCoord_hurB]
    have ha' : (y 1 : ℚ) = 4 * a - 2 * y 3 := by exact_mod_cast (by omega : y 1 = 4 * a - 2 * y 3)
    have hb' : (y 2 : ℚ) = 4 * b - 2 * y 3 := by exact_mod_cast (by omega : y 2 = 4 * b - 2 * y 3)
    ext <;> simp [ha', hb'] <;> ring

/-- **`R₂` is the local conjugate of `R₁` by `g = 1 + 2k` inside `𝒪_H`**:
`q ∈ R₂ ↔ q ∈ 𝒪_H ∧ star g * q * g ∈ R₁`. -/
theorem mem_R2_iff_conj_mem_R1 {q : B2} :
    q ∈ R2 ↔ q ∈ hurwitz ∧ star gConj * q * gConj ∈ R1 := by
  constructor
  · intro hq
    refine ⟨R2_le_hurwitz hq, ?_⟩
    obtain ⟨x, rfl⟩ := hq
    refine ⟨![5 * x 0, 5 * x 1, -x 1 - 3 * x 2 + 4 * x 3, 2 * x 1 - 4 * x 2 - 3 * x 3], ?_⟩
    rw [ofCoord_R1, ofCoord_R2]
    ext <;> simp [gConj] <;> ring
  · rintro ⟨⟨y, rfl⟩, hconj⟩
    have hcalc : star gConj * ofCoord hurB y * gConj =
        ofCoord hurB ![5 * y 0, -3 * y 1 + 4 * y 2 - 2 * y 3,
          -4 * y 1 - 3 * y 2 - 6 * y 3, 5 * y 3] := by
      rw [ofCoord_hurB, ofCoord_hurB]
      ext <;> simp [gConj] <;> ring
    rw [hcalc, mem_R1_ofCoord_hurB] at hconj
    rw [mem_R2_ofCoord_hurB]
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hconj
    simp at ha hb
    exact ⟨⟨y 1 - y 2 + y 3 + a, by omega⟩, ⟨y 1 + y 2 + 2 * y 3 + b, by omega⟩⟩

private theorem star_mem_R2 {q : B2} (hq : q ∈ R2) : star q ∈ R2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R2, ofCoord_R2]
  ext <;> simp <;> ring

theorem isUnit_R2_iff (q : R2) : IsUnit q ↔ nrd (q : B2) = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    have hmul : (q : B2) * (u.inv : B2) = 1 := by
      have := congrArg (fun z : R2 ↦ (z : B2)) u.val_inv
      simpa [hu] using this
    have hn := congrArg nrd hmul
    rw [nrd_mul_B2, show nrd (1 : B2) = 1 by simp [nrd]] at hn
    obtain ⟨m, hm⟩ := exists_nrd_eq_nat (R2_le_hurwitz q.2)
    obtain ⟨k, hk⟩ := exists_nrd_eq_nat (R2_le_hurwitz u.inv.2)
    rw [hm, hk] at hn
    have hnat : m * k = 1 := by exact_mod_cast hn
    rw [hm, (mul_eq_one.mp hnat).1, Nat.cast_one]
  · intro hn
    refine ⟨⟨q, ⟨star (q : B2), star_mem_R2 q.2⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (q : B2) * star (q : B2) = 1
      rw [mul_star_eq_nrd, hn]
      simp
    · apply Subtype.ext
      change star (q : B2) * (q : B2) = 1
      have hsq : star (q : B2) * (q : B2) = (q : B2) * star (q : B2) := by
        ext <;> simp <;> ring
      rw [hsq, mul_star_eq_nrd, hn]
      simp

private theorem four_mul_nrd_R2 (x : Fin 4 → ℤ) :
    4 * nrd (ofCoord basisR2 x) =
      (((2 * x 0 - x 1) ^ 2 + (-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 +
        x 1 ^ 2 : ℤ) : ℚ) := by
  rw [ofCoord_R2, nrd]
  push_cast
  ring

/-- **`R₂ˣ = {±1}`.** -/
theorem mem_unitsR2_iff (q : R2) : IsUnit q ↔ (q : B2) = 1 ∨ (q : B2) = -1 := by
  rw [isUnit_R2_iff]
  constructor
  · intro hn
    obtain ⟨x, hx⟩ := q.2
    have h4 : (2 * x 0 - x 1) ^ 2 + (-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 +
        x 1 ^ 2 = 4 := by
      have hq := four_mul_nrd_R2 x
      rw [hx, hn] at hq
      exact_mod_cast hq.symm
    have hs0 := sq_nonneg (2 * x 0 - x 1)
    have hs1 := sq_nonneg (-3 * x 1 + 8 * x 2)
    have hs2 := sq_nonneg (-3 * x 1 + 8 * x 3)
    have hs3 := sq_nonneg (x 1)
    have hx1 : -2 ≤ x 1 ∧ x 1 ≤ 2 := by constructor <;> nlinarith
    have hm : -2 ≤ -3 * x 1 + 8 * x 2 ∧ -3 * x 1 + 8 * x 2 ≤ 2 := by constructor <;> nlinarith
    have hm3 : -2 ≤ -3 * x 1 + 8 * x 3 ∧ -3 * x 1 + 8 * x 3 ≤ 2 := by constructor <;> nlinarith
    have hx1_zero : x 1 = 0 := by
      by_cases h2 : x 1 = 2 ∨ x 1 = -2
      · rcases h2 with h2 | h2 <;> rw [h2] at h4
        · have : -3 * 2 + 8 * x 2 = 0 := by nlinarith
          omega
        · have : -3 * (-2) + 8 * x 2 = 0 := by nlinarith
          omega
      · omega
    have hx2_zero : x 2 = 0 := by omega
    have hx3_zero : x 3 = 0 := by omega
    rw [hx1_zero, hx2_zero, hx3_zero] at h4
    have hx0 : x 0 = 1 ∨ x 0 = -1 := by
      have hbd : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith
      have hne : x 0 ≠ 0 := by intro hc; rw [hc] at h4; norm_num at h4
      omega
    rw [← hx, ofCoord_R2, hx1_zero, hx2_zero, hx3_zero]
    rcases hx0 with h0 | h0
    · left; ext <;> simp [h0]
    · right; ext <;> simp [h0]
  · rintro (h | h) <;> rw [h] <;> simp [nrd]

/-- **`#R₂ˣ = 2`** (`w₂ = 1`). -/
theorem card_units_R2 : Nat.card R2ˣ = 2 := by
  classical
  have hne : (-1 : B2) ≠ 1 := by
    intro hc
    have := congrArg QuaternionAlgebra.re hc
    norm_num at this
  let e : R2ˣ ≃ Bool :=
    { toFun := fun u ↦ decide (((u : R2) : B2) = 1)
      invFun := fun b ↦ if b then 1 else -1
      left_inv := fun u ↦ by
        dsimp only
        rcases (mem_unitsR2_iff (u : R2)).mp u.isUnit with h | h
        · simp only [h, decide_true, ite_true]
          exact Units.ext (Subtype.ext h.symm)
        · simp only [h, hne, decide_false, Bool.false_eq_true, ite_false]
          exact Units.ext (Subtype.ext h.symm)
      right_inv := fun b ↦ by
        cases b
        · exact decide_eq_false (by simpa using hne)
        · exact decide_eq_true rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **The Pizer mass of level 32**: `1/#R₁ˣ + 1/#R₂ˣ = 1/6 + 1/2 = 2/3`. -/
theorem mass_R1_R2 : (1 : ℚ) / Nat.card R1ˣ + 1 / Nat.card R2ˣ = 2 / 3 := by
  rw [card_units_R1, card_units_R2]
  norm_num

/-! ### The connecting left-`R₂`, right-`R₁` ideal `I₁₂` and class number 2 -/

/-- A reduced `ℤ`-basis of the connecting ideal `I₁₂ = g·R₁ + 4𝒪_H`. -/
def basisI12 : Fin 4 → B2 :=
  ![⟨1 / 2, -3 / 2, 1 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2, 3 / 2, -1 / 2⟩,
    ⟨-1, -1, -1, -1⟩, ⟨-1, 1, 1, 1⟩]

theorem ofCoord_I12 (x : Fin 4 → ℤ) :
    ofCoord basisI12 x =
      ⟨x 0 / 2 + x 1 / 2 - x 2 - x 3, -(3 * x 0 / 2) - x 1 / 2 - x 2 + x 3,
       x 0 / 2 + 3 * x 1 / 2 - x 2 + x 3, x 0 / 2 - x 1 / 2 - x 2 + x 3⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI12] <;> ring

/-- **The connecting ideal `I₁₂ = g·R₁ + 4𝒪_H`**, as an additive subgroup of `B₂`. -/
def I12 : AddSubgroup B2 where
  carrier := Set.range (ofCoord basisI12)
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add basisI12 x y⟩
  zero_mem' := ⟨0, ofCoord_zero basisI12⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg basisI12 x⟩

theorem I12_le_hurwitz : I12 ≤ hurwitz.toSubring.toAddSubgroup := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![x 1 - 2 * x 3, -2 * x 0, 2 * x 1, x 0 - x 1 - 2 * x 2 + 2 * x 3], ?_⟩
  rw [ofCoord_hurB, ofCoord_I12]
  ext <;> simp <;> ring

/-- **`I₁₂ = {q ∈ 𝒪_H | star g * q ∈ R₁}`.** -/
theorem mem_I12_iff_star_mul_mem_R1 {q : B2} :
    q ∈ I12 ↔ q ∈ hurwitz ∧ star gConj * q ∈ R1 := by
  constructor
  · intro hq
    refine ⟨I12_le_hurwitz hq, ?_⟩
    obtain ⟨x, rfl⟩ := hq
    refine ⟨![x 0 - 2 * x 1 - 2 * x 2 + 4 * x 3, -x 0 - 3 * x 1 + 2 * x 2 + 6 * x 3,
      x 1 - x 2, x 0 + x 1 - x 3], ?_⟩
    rw [ofCoord_R1, ofCoord_I12]
    ext <;> simp [gConj] <;> ring
  · rintro ⟨⟨y, rfl⟩, hmul⟩
    have hcalc : star gConj * ofCoord hurB y =
        ofCoord hurB ![3 * y 0 + 2 * y 3, 2 * y 0 + y 1 + 2 * y 2 + 2 * y 3,
          2 * y 0 - 2 * y 1 + y 2, -4 * y 0 - y 3] := by
      rw [ofCoord_hurB, ofCoord_hurB]
      ext <;> simp [gConj] <;> ring
    rw [hcalc, mem_R1_ofCoord_hurB] at hmul
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hmul
    simp at ha hb
    set u : ℤ := 2 * a - y 0 - y 2 - y 3
    set v : ℤ := 2 * b - y 0 + y 1
    have hy1 : y 1 = 2 * u := by omega
    have hy2 : y 2 = 2 * v := by omega
    have h4a : 4 * (v - a) = -2 * y 0 - y 1 - 2 * y 3 := by omega
    have h4b : 4 * (b + u - y 0) = -2 * y 0 + y 2 := by omega
    refine ⟨![-u, v, v - a, b + u - y 0], ?_⟩
    rw [ofCoord_I12, ofCoord_hurB]
    have hy1' : (y 1 : ℚ) = 2 * u := by exact_mod_cast hy1
    have hy2' : (y 2 : ℚ) = 2 * v := by exact_mod_cast hy2
    have h4a' : (4 : ℚ) * (v - a) = -2 * y 0 - y 1 - 2 * y 3 := by exact_mod_cast h4a
    have h4b' : (4 : ℚ) * (b + u - y 0) = -2 * y 0 + y 2 := by exact_mod_cast h4b
    ext <;> simp <;> linarith

/-- **`I₁₂ = g·R₁ + 4𝒪_H`.** -/
theorem mem_I12_iff_g_mul_R1_add_four {q : B2} :
    q ∈ I12 ↔ ∃ r ∈ R1, ∃ h ∈ hurwitz, q = gConj * r + (4 : ℤ) • h := by
  rw [mem_I12_iff_star_mul_mem_R1]
  constructor
  · rintro ⟨hq, hr⟩
    refine ⟨star gConj * q, hr, -q, hurwitz.neg_mem hq, ?_⟩
    have h5 : gConj * (star gConj * q) = (5 : ℤ) • q := by
      rw [← mul_assoc, gConj_mul_star]
      exact mk_rat_mul_eq_zsmul 5 q
    rw [h5, smul_neg]
    abel
  · rintro ⟨r, hr, h, hh, rfl⟩
    refine ⟨hurwitz.add_mem (hurwitz.mul_mem gConj_mem_hurwitz (R1_le_hurwitz hr))
      (hurwitz.smul_mem hh 4), ?_⟩
    have h5 : star gConj * (gConj * r + (4 : ℤ) • h) =
        (5 : ℤ) • r + (4 : ℤ) • (star gConj * h) := by
      rw [mul_add, ← mul_assoc, star_mul_gConj, mul_smul_comm]
      congr 1
      exact mk_rat_mul_eq_zsmul 5 r
    rw [h5]
    exact R1.add_mem (R1.smul_mem hr 5)
      (four_smul_mem_R1 (hurwitz.mul_mem star_gConj_mem_hurwitz hh))

/-- `I₁₂` is a left `R₂`-module (`R₂ · I₁₂ ⊆ I₁₂`). -/
theorem R2_mul_I12_mem {a b : B2} (ha : a ∈ R2) (hb : b ∈ I12) : a * b ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1] at hb ⊢
  rw [mem_R2_iff_conj_mem_R1] at ha
  refine ⟨hurwitz.mul_mem ha.1 hb.1, ?_⟩
  have h5 : (star gConj * a * gConj) * (star gConj * b) = (5 : ℤ) • (star gConj * (a * b)) := by
    calc (star gConj * a * gConj) * (star gConj * b)
        = star gConj * a * (gConj * star gConj) * b := by noncomm_ring
      _ = star gConj * a * ⟨5, 0, 0, 0⟩ * b := by rw [gConj_mul_star]
      _ = ⟨(5 : ℤ), 0, 0, 0⟩ * (star gConj * (a * b)) := by
          ext <;> simp <;> ring
      _ = (5 : ℤ) • (star gConj * (a * b)) := mk_rat_mul_eq_zsmul 5 _
  have hsub : star gConj * (a * b) =
      (star gConj * a * gConj) * (star gConj * b) - (4 : ℤ) • (star gConj * a * b) := by
    rw [h5, mul_assoc]
    abel
  rw [hsub]
  exact R1.sub_mem (R1.mul_mem ha.2 hb.2)
    (four_smul_mem_R1 (hurwitz.mul_mem (hurwitz.mul_mem star_gConj_mem_hurwitz ha.1) hb.1))

/-- `I₁₂` is a right `R₁`-module (`I₁₂ · R₁ ⊆ I₁₂`). -/
theorem I12_mul_R1_mem {a b : B2} (ha : a ∈ I12) (hb : b ∈ R1) : a * b ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1] at ha ⊢
  exact ⟨hurwitz.mul_mem ha.1 (R1_le_hurwitz hb), by rw [← mul_assoc]; exact R1.mul_mem ha.2 hb⟩

private theorem nrd_I12_ne_one {q : B2} (hq : q ∈ I12) : nrd q ≠ 1 := by
  obtain ⟨x, rfl⟩ := hq
  intro hn
  have h4 : (x 0 + x 1 - 2 * x 2 - 2 * x 3) ^ 2 + (-3 * x 0 - x 1 - 2 * x 2 + 2 * x 3) ^ 2 +
      (x 0 + 3 * x 1 - 2 * x 2 + 2 * x 3) ^ 2 + (x 0 - x 1 - 2 * x 2 + 2 * x 3) ^ 2 = 4 := by
    have hq' : 4 * nrd (ofCoord basisI12 x) =
        (((x 0 + x 1 - 2 * x 2 - 2 * x 3) ^ 2 + (-3 * x 0 - x 1 - 2 * x 2 + 2 * x 3) ^ 2 +
          (x 0 + 3 * x 1 - 2 * x 2 + 2 * x 3) ^ 2 +
          (x 0 - x 1 - 2 * x 2 + 2 * x 3) ^ 2 : ℤ) : ℚ) := by
      rw [ofCoord_I12, nrd]
      push_cast
      ring
    rw [hn] at hq'
    exact_mod_cast hq'.symm
  have hs0 := sq_nonneg (x 0 + x 1 - 2 * x 2 - 2 * x 3)
  have hs1 := sq_nonneg (-3 * x 0 - x 1 - 2 * x 2 + 2 * x 3)
  have hs2 := sq_nonneg (x 0 + 3 * x 1 - 2 * x 2 + 2 * x 3)
  have hs3 := sq_nonneg (x 0 - x 1 - 2 * x 2 + 2 * x 3)
  have ha : -2 ≤ x 0 + x 1 - 2 * x 2 - 2 * x 3 ∧ x 0 + x 1 - 2 * x 2 - 2 * x 3 ≤ 2 := by
    constructor <;> nlinarith
  have hb : -2 ≤ -3 * x 0 - x 1 - 2 * x 2 + 2 * x 3 ∧
      -3 * x 0 - x 1 - 2 * x 2 + 2 * x 3 ≤ 2 := by constructor <;> nlinarith
  have hc : -2 ≤ x 0 + 3 * x 1 - 2 * x 2 + 2 * x 3 ∧
      x 0 + 3 * x 1 - 2 * x 2 + 2 * x 3 ≤ 2 := by constructor <;> nlinarith
  have hd : -2 ≤ x 0 - x 1 - 2 * x 2 + 2 * x 3 ∧
      x 0 - x 1 - 2 * x 2 + 2 * x 3 ≤ 2 := by constructor <;> nlinarith
  have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := by omega
  have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := by omega
  have hx2 : -1 ≤ x 2 ∧ x 2 ≤ 1 := by omega
  have hx3 : -1 ≤ x 3 ∧ x 3 ≤ 1 := by omega
  rcases (by omega : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1) with h0 | h0 | h0 <;>
  rcases (by omega : x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1) with h1 | h1 | h1 <;>
  rcases (by omega : x 2 = -1 ∨ x 2 = 0 ∨ x 2 = 1) with h2 | h2 | h2 <;>
  rcases (by omega : x 3 = -1 ∨ x 3 = 0 ∨ x 3 = 1) with h3 | h3 | h3 <;>
  (rw [h0, h1, h2, h3] at h4; norm_num at h4)

/-- **`I₁₂` is NOT a principal right `R₁`-ideal.** -/
theorem I12_not_principal :
    ∀ α : B2, (fun r ↦ α * r) '' (R1 : Set B2) ≠ (I12 : Set B2) := by
  intro α hEq
  have hαI : α ∈ I12 := by
    have : α ∈ (fun r ↦ α * r) '' (R1 : Set B2) := ⟨1, R1.one_mem, mul_one α⟩
    rwa [hEq] at this
  have hgI : gConj ∈ (I12 : Set B2) :=
    mem_I12_iff_g_mul_R1_add_four.mpr ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
  have h4I : (⟨4, 0, 0, 0⟩ : B2) ∈ (I12 : Set B2) :=
    mem_I12_iff_g_mul_R1_add_four.mpr ⟨0, R1.zero_mem, 1, hurwitz.one_mem, by
      rw [mul_zero, zero_add, ← mk_rat_mul_eq_zsmul 4 1, mul_one]
      rfl⟩
  rw [← hEq] at hgI h4I
  obtain ⟨r₁, hr₁, hgr₁⟩ := hgI
  obtain ⟨r₂, hr₂, h4r₂⟩ := h4I
  obtain ⟨a, ha⟩ := exists_nrd_eq_nat (I12_le_hurwitz hαI)
  obtain ⟨m₁, hm₁⟩ := exists_nrd_eq_nat (R1_le_hurwitz hr₁)
  obtain ⟨m₂, hm₂⟩ := exists_nrd_eq_nat (R1_le_hurwitz hr₂)
  have hdvd5 : a ∣ 5 := by
    have h := congrArg nrd hgr₁
    rw [nrd_mul_B2, nrd_gConj, ha, hm₁] at h
    exact ⟨m₁, (by exact_mod_cast h.symm : 5 = a * m₁)⟩
  have hdvd16 : a ∣ 16 := by
    have h := congrArg nrd h4r₂
    rw [nrd_mul_B2, show nrd (⟨4, 0, 0, 0⟩ : B2) = 16 by simp [nrd]; norm_num, ha, hm₂] at h
    exact ⟨m₂, (by exact_mod_cast h.symm : 16 = a * m₂)⟩
  have ha1 : a = 1 := Nat.dvd_one.mp (Nat.dvd_gcd hdvd5 hdvd16)
  exact nrd_I12_ne_one hαI (by rw [ha, ha1, Nat.cast_one])

/-- The right `R₁`-ideal `x · R₁ + 4𝒪_H` generated locally at `2` by `x ∈ 𝒪_H`. -/
def rightIdealOf (x : B2) : Set B2 :=
  {q | ∃ r ∈ R1, ∃ h ∈ hurwitz, q = x * r + (4 : ℤ) • h}

private def hurMulZMod4 (x y : Fin 4 → ZMod 4) : Fin 4 → ZMod 4 :=
  ![x 0 * y 0 - x 1 * y 1 - x 1 * y 2 - x 1 * y 3 + x 2 * y 1 - x 2 * y 2 - x 3 * y 2 -
      x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 2 + x 2 * y 1 + x 2 * y 3 + x 3 * y 1 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 1 + x 2 * y 3 + x 3 * y 1,
    x 0 * y 3 + 2 * x 1 * y 2 + x 1 * y 3 - 2 * x 2 * y 1 - x 2 * y 3 + x 3 * y 0 - x 3 * y 1 +
      x 3 * y 2 + x 3 * y 3]

private def hurNrdMod2 (x : Fin 4 → ZMod 4) : ZMod 4 :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 * (x 0 + x 1 + x 2) + x 3 ^ 2

private def hurConjCoord (c : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![c 0 + c 3, -c 1, -c 2, -c 3]

private theorem star_ofCoord_hurB (c : Fin 4 → ℤ) :
    star (ofCoord hurB c) = ofCoord hurB (hurConjCoord c) := by
  rw [ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [hurConjCoord] <;> ring

private def u4Hur : List (Fin 4 → ℤ) :=
  [![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, -1, -1, 2]]

private def u12Hur : List (Fin 4 → ℤ) :=
  [![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 1, 1, -2],
   ![0, 0, 0, -1], ![-1, -1, -1, 1], ![0, 0, 1, -1], ![-1, -1, 0, 1],
   ![0, 1, 0, -1], ![-1, 0, -1, 1], ![0, 1, 1, -1], ![-1, 0, 0, 1]]

private def starGHur : Fin 4 → ℤ := ![3, 2, 2, -4]

private theorem ofCoord_hurB_starGHur : ofCoord hurB starGHur = star gConj := by
  rw [ofCoord_hurB]
  ext <;> simp [starGHur, gConj] <;> norm_num

private theorem u4Hur_nrd_one : ∀ u ∈ u4Hur, nrd (ofCoord hurB u) = 1 := by
  intro u hu
  simp only [u4Hur, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> (rw [ofCoord_hurB]; norm_num [nrd])

private theorem u12Hur_nrd_one : ∀ u ∈ u12Hur, nrd (ofCoord hurB u) = 1 := by
  intro u hu
  simp only [u12Hur, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [ofCoord_hurB]; norm_num [nrd])

private theorem mod4_double_coset_cover :
    ∀ x : Fin 4 → ZMod 4, (hurNrdMod2 x = 1 ∨ hurNrdMod2 x = 3) →
      (∃ u ∈ u4Hur,
        let p := hurMulZMod4 (fun i ↦ (hurConjCoord u i : ZMod 4)) x
        p 1 = 0 ∧ p 2 = 0) ∨
      (∃ u ∈ u12Hur,
        let p := hurMulZMod4 (fun i ↦ (starGHur i : ZMod 4))
          (hurMulZMod4 (fun i ↦ (hurConjCoord u i : ZMod 4)) x)
        p 1 = 0 ∧ p 2 = 0) := by
  decide +kernel

private theorem hurMul_mod4_eq (x y : Fin 4 → ℤ) (i : Fin 4) :
    (hurMul x y i : ZMod 4) =
      hurMulZMod4 (fun j ↦ (x j : ZMod 4)) (fun j ↦ (y j : ZMod 4)) i := by
  fin_cases i <;> simp [hurMul, hurMulZMod4]

private theorem rightIdealOf_eq_mul_R1 {x u : B2} (hu : u ∈ hurwitz)
    (hun : nrd u = 1) (hodd : ∃ m : ℤ, nrd x = 2 * m + 1) (hr0 : star u * x ∈ R1) :
    rightIdealOf x = (fun r ↦ u * r) '' (R1 : Set B2) := by
  have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hun]; simp
  have hsu : star u * u = 1 := by
    have : star u * u = u * star u := by ext <;> simp <;> ring
    rw [this, hus]
  have hsu_hur : star u ∈ hurwitz := by
    obtain ⟨c, rfl⟩ := hu
    rw [star_ofCoord_hurB]
    exact ⟨_, rfl⟩
  ext q
  constructor
  · rintro ⟨r, hr, h, hh, rfl⟩
    refine ⟨(star u * x) * r + (4 : ℤ) • (star u * h),
      R1.add_mem (R1.mul_mem hr0 hr) (four_smul_mem_R1 (hurwitz.mul_mem hsu_hur hh)), ?_⟩
    dsimp only
    rw [mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc, hus, one_mul, ← mul_assoc, hus, one_mul]
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨m, hm⟩ := hodd
    set r0 : B2 := star u * x
    have hnr0 : x * star r0 = (2 * m + 1 : ℤ) • u := by
      have hst : star r0 = star x * u := by
        simp only [r0, star_mul, star_star]
      rw [hst, ← mul_assoc, mul_star_eq_nrd, hm]
      change (⟨2 * (m : ℚ) + 1, 0, 0, 0⟩ : B2) * u = _
      rw [← mk_rat_mul_eq_zsmul]
      congr 1
      ext <;> simp
    have hsr0 : star r0 ∈ R1 := star_mem_R1 hr0
    set t : ℤ := m * m + m
    refine ⟨(2 * m + 1 : ℤ) • (star r0 * r), R1.smul_mem (R1.mul_mem hsr0 hr) _,
      (-t) • (u * r), hurwitz.smul_mem (hurwitz.mul_mem hu (R1_le_hurwitz hr)) _, ?_⟩
    dsimp only
    rw [mul_smul_comm, ← mul_assoc, hnr0, smul_mul_assoc, smul_smul, smul_smul, ← add_smul]
    have h1 : (2 * m + 1) * (2 * m + 1) + 4 * (-t) = 1 := by simp only [t]; ring
    rw [h1, one_zsmul]

private theorem rightIdealOf_eq_mul_I12 {x u : B2} (hx : x ∈ hurwitz) (hu : u ∈ hurwitz)
    (hun : nrd u = 1) (hodd : ∃ m : ℤ, nrd x = 2 * m + 1)
    (hr1 : star gConj * (star u * x) ∈ R1) :
    rightIdealOf x = (fun y ↦ u * y) '' (I12 : Set B2) := by
  have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hun]; simp
  have hsu_hur : star u ∈ hurwitz := by
    obtain ⟨c, rfl⟩ := hu
    rw [star_ofCoord_hurB]
    exact ⟨_, rfl⟩
  ext q
  constructor
  · rintro ⟨r, hr, h, hh, rfl⟩
    have hyI : star u * (x * r + (4 : ℤ) • h) ∈ I12 := by
      rw [mem_I12_iff_star_mul_mem_R1]
      refine ⟨hurwitz.mul_mem hsu_hur (hurwitz.add_mem (hurwitz.mul_mem hx (R1_le_hurwitz hr))
        (hurwitz.smul_mem hh 4)), ?_⟩
      have heq : star gConj * (star u * (x * r + (4 : ℤ) • h)) =
          (star gConj * (star u * x)) * r + (4 : ℤ) • (star gConj * (star u * h)) := by
        rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc (star u),
          ← mul_assoc (star gConj)]
      rw [heq]
      exact R1.add_mem (R1.mul_mem hr1 hr)
        (four_smul_mem_R1 (hurwitz.mul_mem star_gConj_mem_hurwitz (hurwitz.mul_mem hsu_hur hh)))
    refine ⟨star u * (x * r + (4 : ℤ) • h), hyI, ?_⟩
    dsimp only
    rw [← mul_assoc, hus, one_mul]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := hodd
    have hy_hur : y ∈ hurwitz := I12_le_hurwitz hy
    have hgy_R1 : star gConj * y ∈ R1 := (mem_I12_iff_star_mul_mem_R1.mp hy).2
    set r1 : B2 := star gConj * (star u * x)
    have hsr1 : star r1 ∈ R1 := star_mem_R1 hr1
    have hprod : x * (star r1 * (star gConj * y)) = (5 * (2 * m + 1) : ℤ) • (u * y) := by
      have hst : star r1 = (star x * u) * gConj := by
        simp only [r1, star_mul, star_star, mul_assoc]
      have h5u : u * (⟨5, 0, 0, 0⟩ : B2) = ⟨5, 0, 0, 0⟩ * u := by ext <;> simp <;> ring
      calc x * (star r1 * (star gConj * y))
          = (x * star x) * (u * (gConj * star gConj)) * y := by rw [hst]; noncomm_ring
        _ = ⟨2 * (m : ℚ) + 1, 0, 0, 0⟩ * (u * ⟨5, 0, 0, 0⟩) * y := by
            rw [mul_star_eq_nrd, hm, gConj_mul_star]; rfl
        _ = ⟨((5 * (2 * m + 1) : ℤ) : ℚ), 0, 0, 0⟩ * (u * y) := by
            rw [h5u]
            ext <;> simp <;> ring
        _ = (5 * (2 * m + 1) : ℤ) • (u * y) := mk_rat_mul_eq_zsmul _ _
    set s : ℤ := 5 * m * m + 5 * m + 1
    refine ⟨(2 * m + 1 : ℤ) • (star r1 * (star gConj * y)),
      R1.smul_mem (R1.mul_mem hsr1 hgy_R1) _,
      (-s) • (u * y), hurwitz.smul_mem (hurwitz.mul_mem hu hy_hur) _, ?_⟩
    dsimp only
    rw [mul_smul_comm, hprod, smul_smul, smul_smul, ← add_smul]
    have h1 : (2 * m + 1) * (5 * (2 * m + 1)) + 4 * (-s) = 1 := by simp only [s]; ring
    rw [h1, one_zsmul]

/-- **Two-class theorem for `R₁`**: every odd-norm right `R₁`-ideal `x·R₁ + 4𝒪_H` (`x ∈ 𝒪_H`) is
isomorphic to either `R₁` or `I₁₂` via left multiplication by a Hurwitz unit. -/
theorem rightIdealOf_two_classes {x : B2} (hx : x ∈ hurwitz)
    (hodd : ∃ m : ℤ, nrd x = 2 * m + 1) :
    (∃ u ∈ hurwitz, nrd u = 1 ∧ rightIdealOf x = (fun r ↦ u * r) '' (R1 : Set B2)) ∨
    (∃ u ∈ hurwitz, nrd u = 1 ∧ rightIdealOf x = (fun y ↦ u * y) '' (I12 : Set B2)) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨m, hm⟩ := hodd
  have hq : hurQ c = 2 * (2 * m + 1) := by
    have h2 := two_nrd c
    rw [hm] at h2
    exact_mod_cast h2.symm
  have hmod : hurNrdMod2 (fun i ↦ (c i : ZMod 4)) = 1 ∨
      hurNrdMod2 (fun i ↦ (c i : ZMod 4)) = 3 := by
    have hn : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 * (c 0 + c 1 + c 2) + c 3 ^ 2 = 2 * m + 1 := by
      unfold hurQ at hq
      linarith
    have hcast : hurNrdMod2 (fun i ↦ (c i : ZMod 4)) = ((2 * m + 1 : ℤ) : ZMod 4) := by
      have := congrArg (Int.cast : ℤ → ZMod 4) hn
      simpa [hurNrdMod2] using this
    rw [hcast]
    rcases Int.emod_two_eq_zero_or_one m with hm2 | hm2
    · left
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rw [hk]; push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination (k : ZMod 4) * h4
    · right
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      rw [hk]; push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination (k : ZMod 4) * h4
  rcases mod4_double_coset_cover (fun i ↦ (c i : ZMod 4)) hmod with ⟨u, hu, hp1, hp2⟩ |
      ⟨u, hu, hp1, hp2⟩
  · left
    refine ⟨ofCoord hurB u, ⟨u, rfl⟩, u4Hur_nrd_one u hu, ?_⟩
    refine rightIdealOf_eq_mul_R1 ⟨u, rfl⟩ (u4Hur_nrd_one u hu) ⟨m, hm⟩ ?_
    rw [star_ofCoord_hurB, ofCoord_hurB_mul, mem_R1_ofCoord_hurB]
    rw [← hurMul_mod4_eq] at hp1 hp2
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp2⟩
  · right
    refine ⟨ofCoord hurB u, ⟨u, rfl⟩, u12Hur_nrd_one u hu, ?_⟩
    refine rightIdealOf_eq_mul_I12 ⟨c, rfl⟩ ⟨u, rfl⟩ (u12Hur_nrd_one u hu) ⟨m, hm⟩ ?_
    rw [star_ofCoord_hurB, ofCoord_hurB_mul, ← ofCoord_hurB_starGHur, ofCoord_hurB_mul,
      mem_R1_ofCoord_hurB]
    have hmul2 : ∀ i : Fin 4, (hurMul starGHur (hurMul (hurConjCoord u) c) i : ZMod 4) =
        hurMulZMod4 (fun j ↦ (starGHur j : ZMod 4))
          (hurMulZMod4 (fun j ↦ (hurConjCoord u j : ZMod 4)) (fun j ↦ (c j : ZMod 4))) i := by
      intro i
      rw [hurMul_mod4_eq]
      congr 1
      ext j
      exact hurMul_mod4_eq (hurConjCoord u) c j
    have hp1' : (hurMul starGHur (hurMul (hurConjCoord u) c) 1 : ZMod 4) = 0 :=
      (hmul2 1).trans hp1
    have hp2' : (hurMul starGHur (hurMul (hurConjCoord u) c) 2 : ZMod 4) = 0 :=
      (hmul2 2).trans hp2
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp1',
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp2'⟩

/-! ## Section 2: Level-32 Brandt theta series and the basis problem -/

/-- An even positive definite quaternary form of determinant `32² = 1024` and level
dividing `32`. -/
structure Gram32 where
  /-- The Gram matrix `G`. -/
  G : Matrix (Fin 4) (Fin 4) ℤ
  /-- `32 · G⁻¹`. -/
  A : Matrix (Fin 4) (Fin 4) ℤ
  symm : G.IsSymm
  even : ∀ i, Even (G i i)
  evenA : ∀ i, Even (A i i)
  mul : G * A = Matrix.diagonal fun _ ↦ (32 : ℤ)
  det : G.det = 32 ^ 2
  pos : ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, ((G i j : ℤ) : ℚ) * x j

namespace Gram32

variable (c : Gram32)

/-- The integral lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `c.G`. -/
noncomputable def lattice : IntegralLattice (Fin 4 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm

theorem isEven_lattice : c.lattice.IsEven :=
  (isEven_ofGramMatrix_iff _ _ _).mpr c.even

theorem isPosDef_lattice : c.lattice.IsPosDef := by
  rw [isPosDef_iff]
  intro x hx
  rw [lattice, form_ofGramMatrix_basisFun_apply]
  exact c.pos x hx

theorem determinant_lattice : c.lattice.determinant = 32 ^ 2 := by
  rw [lattice, determinant_ofGramMatrix, c.det]

instance : c.lattice.IsNondegenerate :=
  ⟨(c.lattice.determinant_ne_zero_iff).mp (by rw [determinant_lattice]; norm_num)⟩

/-- The level of `c.lattice` divides `32`. -/
theorem level_lattice_dvd : c.lattice.level ∣ 32 := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) 32).mpr ?_
  · exact_mod_cast h
  refine ⟨c.A, c.evenA, ?_⟩
  have hG : c.lattice.gramMatrix (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) = c.G :=
    gramMatrix_ofGramMatrix _ _ _
  rw [hG]
  have hmul : c.G.map (Int.cast : ℤ → ℚ) * ((1 / 32 : ℚ) • c.A.map (Int.cast : ℤ → ℚ)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) c.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [Matrix.mul_smul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> norm_num
  rw [Matrix.inv_eq_right_inv hmul, smul_smul]
  norm_num

theorem finrank_lattice : finrank ℤ c.lattice = 4 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

theorem signedDiscr_realModel_lattice :
    ZLattice.signedDiscr (c.lattice.realModel c.isPosDef_lattice) = 32 ^ 2 := by
  rw [signedDiscr_realModel, finrank_lattice, determinant_lattice]
  norm_num

theorem nebentypus_realModel_lattice :
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice).nebentypus ℂ
      ⟨2, by simp [finrank_carrier]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨32, by rw [signedDiscr_realModel_lattice]; ring⟩

/-- **The theta series of `c` as a modular form of weight 2 on `Γ₀(32)`.** -/
noncomputable def thetaForm : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  ModularForm.restrict
    (Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd
      (by rw [level_realModel]; exact c.level_lattice_dvd)))
    (ZLattice.thetaFormGamma0
      ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice)
      (k := 2) (by simp [finrank_carrier])
      c.nebentypus_realModel_lattice)

theorem coe_thetaForm :
    ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef_lattice) := by
  funext z
  unfold thetaForm
  rw [ModularForm.coe_restrict, ZLattice.coe_thetaFormGamma0]

theorem qExpansion_thetaForm_coeff (m : ℕ) :
    (qExpansion 1 c.thetaForm).coeff m = (c.lattice.representationNumber (2 * m) : ℂ) := by
  rw [coe_thetaForm]
  exact c.isEven_lattice.qExpansion_thetaSeries_realModel_coeff c.isPosDef_lattice m

private theorem row_mul (k i : Fin 4) :
    ∑ j, ((c.G k j : ℤ) : ℚ) * ((c.A j i : ℤ) : ℚ) = if k = i then 32 else 0 := by
  have h := congrFun (congrFun c.mul k) i
  rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  exact h'

private theorem form_lattice (x y : Fin 4 → ℚ) :
    c.lattice.form x y = ∑ i, x i * ∑ j, ((c.G i j : ℤ) : ℚ) * y j :=
  form_ofGramMatrix_basisFun_apply _ _ _ _

private theorem coord_sq_le (x : Fin 4 → ℚ) (i : Fin 4) :
    32 * x i ^ 2 ≤ c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
  set y : Fin 4 → ℚ := fun j ↦ ((c.A j i : ℤ) : ℚ) / 32 with hy
  have hGy : ∀ k, ∑ j, ((c.G k j : ℤ) : ℚ) * y j = if k = i then 1 else 0 := by
    intro k
    have h := c.row_mul k i
    simp only [hy, mul_div_assoc']
    rw [← Finset.sum_div, h]
    split_ifs <;> norm_num
  have hxy : c.lattice.form x y = x i := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hyy : c.lattice.form y y = ((c.A i i : ℤ) : ℚ) / 32 := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hy]
  have hyx : c.lattice.form y x = x i := by
    rw [← hxy]
    exact c.lattice.isSymm.eq y x
  have hs : ∀ z, 0 ≤ c.lattice.form z z := by
    intro z
    have hp' := c.isPosDef_lattice
    rw [isPosDef_iff] at hp'
    by_cases hz : z = 0
    · simp [hz]
    · exact (hp' z hz).le
  have hcs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le c.lattice.form hs x y
  rw [hxy, hyx, hyy] at hcs
  linarith

private noncomputable def coordEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] c.lattice :=
  ofGramMatrixBasisFunEquiv c.G c.symm

private theorem coe_coordEquiv (v : Fin 4 → ℤ) :
    (c.coordEquiv v : Fin 4 → ℚ) = fun j ↦ (v j : ℚ) :=
  coe_ofGramMatrixBasisFunEquiv_apply _ _ _

private noncomputable def point (t : ℤ × ℤ × ℤ × ℤ) : c.lattice :=
  c.coordEquiv ![t.1, t.2.1, t.2.2.1, t.2.2.2]

private theorem point_injective : Function.Injective c.point := by
  intro s t h
  have h' := c.coordEquiv.injective h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 := congrFun h' 2
  have h3 := congrFun h' 3
  simp at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

private theorem norm_point (t : ℤ × ℤ × ℤ × ℤ) :
    c.lattice.norm (c.point t : Fin 4 → ℚ) = (qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 : ℤ) := by
  rw [norm_apply, point, coe_coordEquiv, form_lattice]
  simp [Fin.sum_univ_four, qf]
  ring

/-- The representation number is counted over an explicit coordinate box. -/
theorem representationNumber_eq_shellCount (n b0 b1 b2 b3 : ℕ)
    (h0 : (n : ℤ) * c.A 0 0 < 32 * ((b0 : ℤ) + 1) ^ 2)
    (h1 : (n : ℤ) * c.A 1 1 < 32 * ((b1 : ℤ) + 1) ^ 2)
    (h2 : (n : ℤ) * c.A 2 2 < 32 * ((b2 : ℤ) + 1) ^ 2)
    (h3 : (n : ℤ) * c.A 3 3 < 32 * ((b3 : ℤ) + 1) ^ 2) :
    c.lattice.representationNumber (n : ℚ) = shellCount c.G b0 b1 b2 b3 n := by
  classical
  set F : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-(b0 : ℤ)) b0 ×ˢ Finset.Icc (-(b1 : ℤ)) b1 ×ˢ Finset.Icc (-(b2 : ℤ)) b2 ×ˢ
      Finset.Icc (-(b3 : ℤ)) b3).filter fun t ↦ qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 = n with hF
  have hset : c.lattice.vectorsOfNorm (n : ℚ) = c.point '' (F : Set (ℤ × ℤ × ℤ × ℤ)) := by
    ext x
    simp only [mem_vectorsOfNorm, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hx
      set v := c.coordEquiv.symm x with hv
      have hpt : c.point (v 0, v 1, v 2, v 3) = x := by
        rw [point]
        have e : ![v 0, v 1, v 2, v 3] = v := by ext i; fin_cases i <;> rfl
        rw [e, hv, LinearEquiv.apply_symm_apply]
      have hq : qf c.G (v 0) (v 1) (v 2) (v 3) = n := by
        have h := c.norm_point (v 0, v 1, v 2, v 3)
        rw [hpt, hx] at h
        exact_mod_cast h.symm
      have hcoord : ∀ i, ((x : Fin 4 → ℚ) i) = (v i : ℚ) := by
        intro i
        rw [← hpt, point, coe_coordEquiv]
        fin_cases i <;> rfl
      have hbound : ∀ i (b : ℕ), (n : ℤ) * c.A i i < 32 * ((b : ℤ) + 1) ^ 2 →
          -(b : ℤ) ≤ v i ∧ v i ≤ b := by
        intro i b hb
        have h := c.coord_sq_le (x : Fin 4 → ℚ) i
        rw [← norm_apply, hx, hcoord i] at h
        have h' : (32 : ℤ) * v i ^ 2 ≤ (n : ℤ) * c.A i i := by exact_mod_cast h
        have hlt : v i ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith
        have habs := abs_lt_of_sq_lt_sq hlt (by positivity)
        rw [abs_lt] at habs
        constructor <;> omega
      refine ⟨(v 0, v 1, v 2, v 3), ?_, hpt⟩
      rw [hF, Finset.mem_filter]
      refine ⟨?_, hq⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨hbound 0 b0 h0, hbound 1 b1 h1, hbound 2 b2 h2, hbound 3 b3 h3⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hF, Finset.mem_filter] at ht
      rw [c.norm_point t, ht.2]
      norm_cast
  rw [representationNumber_def, hset, Set.ncard_image_of_injective _ c.point_injective,
    Set.ncard_coe_finset, hF, Finset.card_filter, Finset.sum_product, shellCount, sumZ_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [sumZ_eq]

end Gram32

/-! ### Reduced bases and Gram matrices of `R₁`, `R₂`, and `I₁₂` -/

/-- A reduced `ℤ`-basis of `R₁` (box size `441` for `m ≤ 8`). -/
def basisR1Red : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
    ⟨1 / 2, 5 / 2, -3 / 2, -3 / 2⟩, ⟨1 / 2, -3 / 2, 5 / 2, -3 / 2⟩]

theorem ofCoord_R1Red (x : Fin 4 → ℤ) :
    ofCoord basisR1Red x =
      ⟨x 0 - x 1 / 2 + x 2 / 2 + x 3 / 2, x 1 / 2 + 5 * x 2 / 2 - 3 * x 3 / 2,
       x 1 / 2 - 3 * x 2 / 2 + 5 * x 3 / 2, x 1 / 2 - 3 * x 2 / 2 - 3 * x 3 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR1Red] <;> ring

theorem range_ofCoord_basisR1Red : Set.range (ofCoord basisR1Red) = (R1 : Set B2) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 - x 2 - x 3, x 1 - 3 * x 2 - 3 * x 3, x 2, x 3], ?_⟩
    rw [ofCoord_R1, ofCoord_R1Red]
    ext <;> simp <;> ring
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 + x 2 + x 3, x 1 + 3 * x 2 + 3 * x 3, x 2, x 3], ?_⟩
    rw [ofCoord_R1Red, ofCoord_R1]
    ext <;> simp <;> ring

/-- A reduced `ℤ`-basis of `R₂` (box size `189` for `m ≤ 8`). -/
def basisR2Red : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, -1 / 2, -1 / 2, 3 / 2⟩,
    ⟨-1 / 2, 5 / 2, -3 / 2, 1 / 2⟩, ⟨0, 1, 1, 1⟩]

theorem ofCoord_R2Red (x : Fin 4 → ℤ) :
    ofCoord basisR2Red x =
      ⟨x 0 - x 1 / 2 - x 2 / 2, -(x 1 / 2) + 5 * x 2 / 2 + x 3,
       -(x 1 / 2) - 3 * x 2 / 2 + x 3, 3 * x 1 / 2 + x 2 / 2 + x 3⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR2Red] <;> ring

theorem range_ofCoord_basisR2Red : Set.range (ofCoord basisR2Red) = (R2 : Set B2) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 + x 1 + x 3, 3 * x 1 + x 2 + 2 * x 3, x 1 + x 2 + x 3, x 1 + x 3], ?_⟩
    rw [ofCoord_R2, ofCoord_R2Red]
    ext <;> simp <;> ring
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 - x 3, x 1 - x 2 - x 3, x 2 - x 3, -x 1 + x 2 + 2 * x 3], ?_⟩
    rw [ofCoord_R2Red, ofCoord_R2]
    ext <;> simp <;> ring

/-- The Gram matrix of `2·nrd` on `R₁` in `basisR1Red`. -/
def gramR1 : Gram32 where
  G := !![2, -1, 1, 1; -1, 2, -1, -1; 1, -1, 22, -10; 1, -1, -10, 22]
  A := !![22, 10, -1, -1; 10, 22, 1, 1; -1, 1, 2, 1; -1, 1, 1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 3 / 2) (d2 := 64 / 3) (d3 := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 2) (1 / 2) (-1 / 3) (-1 / 3) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The Gram matrix of `2·nrd` on `R₂` in `basisR2Red`. -/
def gramR2 : Gram32 where
  G := !![2, -1, -1, 0; -1, 6, 1, 1; -1, 1, 18, 3; 0, 1, 3, 6]
  A := !![18, 3, 1, -1; 3, 6, 0, -1; 1, 0, 2, -1; -1, -1, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 11 / 2) (d2 := 192 / 11)
      (d3 := 16 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 2) 0 (1 / 11) (2 / 11) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The Gram matrix of `2·nrd` on `I₁₂` in `basisI12`. -/
def gramI12 : Gram32 where
  G := !![6, 3, 0, -2; 3, 6, -2, 0; 0, -2, 8, -4; -2, 0, -4, 8]
  A := !![8, -4, 0, 2; -4, 8, 2, 0; 0, 2, 6, 3; 2, 0, 3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 6) (d1 := 9 / 2) (d2 := 64 / 9)
      (d3 := 16 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (-1 / 3) (-4 / 9) (2 / 9) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem two_mul_nrd_R1Red (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR1Red x) = qf gramR1.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R1Red]
  simp [nrd, qf, gramR1]
  ring

theorem two_mul_nrd_R2Red (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR2Red x) = qf gramR2.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R2Red]
  simp [nrd, qf, gramR2]
  ring

theorem two_mul_nrd_I12 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisI12 x) = qf gramI12.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I12]
  simp [nrd, qf, gramI12]
  ring

/-! ### Shell counts for `m ≤ 8` -/

def shellsR1 : List ℕ := [1, 6, 0, 6, 6, 0, 0, 12, 0]
def shellsR2 : List ℕ := [1, 2, 0, 6, 6, 8, 0, 12, 0]
def shellsI12 : List ℕ := [1, 0, 0, 6, 6, 12, 0, 12, 0]

private theorem shellCount_gramR1 : ∀ m : ℕ, m < 9 →
    shellCount gramR1.G 3 3 1 1 (2 * (m : ℤ)) = shellsR1.getD m 0 := by decide +kernel

private theorem shellCount_gramR2 : ∀ m : ℕ, m < 9 →
    shellCount gramR2.G 3 1 1 1 (2 * (m : ℤ)) = shellsR2.getD m 0 := by decide +kernel

private theorem shellCount_gramI12 : ∀ m : ℕ, m < 9 →
    shellCount gramI12.G 2 2 1 1 (2 * (m : ℤ)) = shellsI12.getD m 0 := by decide +kernel

theorem shells_gramR1 (m : ℕ) (hm : m < 9) :
    gramR1.lattice.representationNumber (2 * m) = shellsR1.getD m 0 := by
  have h := gramR1.representationNumber_eq_shellCount (2 * m) 3 3 1 1
    (by simp [gramR1]; omega) (by simp [gramR1]; omega) (by simp [gramR1]; omega)
    (by simp [gramR1]; omega)
  push_cast at h
  rw [h, shellCount_gramR1 m hm]

theorem shells_gramR2 (m : ℕ) (hm : m < 9) :
    gramR2.lattice.representationNumber (2 * m) = shellsR2.getD m 0 := by
  have h := gramR2.representationNumber_eq_shellCount (2 * m) 3 1 1 1
    (by simp [gramR2]; omega) (by simp [gramR2]; omega) (by simp [gramR2]; omega)
    (by simp [gramR2]; omega)
  push_cast at h
  rw [h, shellCount_gramR2 m hm]

theorem shells_gramI12 (m : ℕ) (hm : m < 9) :
    gramI12.lattice.representationNumber (2 * m) = shellsI12.getD m 0 := by
  have h := gramI12.representationNumber_eq_shellCount (2 * m) 2 2 1 1
    (by simp [gramI12]; omega) (by simp [gramI12]; omega) (by simp [gramI12]; omega)
    (by simp [gramI12]; omega)
  push_cast at h
  rw [h, shellCount_gramI12 m hm]

/-! ### Lifting `η(4z)²η(8z)²` from `Γ₁(32)` to `Γ₀(32)` -/

theorem eta32Form_mem_cuspFormCharSpace_one :
    eta32Form ∈ cuspFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) := by
  rw [mem_cuspFormCharSpace_one_iff]
  rintro - ⟨γ, hγ, rfl⟩
  have hslash := etaQuotient_slash_eq_smul (N := 32) (r := r32) (k := 2)
    (by rw [divisors_32]; decide) (by rw [divisors_32]; decide) (by rw [divisors_32]; decide) hγ
  have hcop : IsCoprime (γ 1 1) (32 : ℤ) := by
    have hrow := γ.isCoprime_row 1
    obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
    exact (hrow.symm.of_isCoprime_of_dvd_right ⟨t, ht⟩)
  have h1 : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one (by simp)
  have h4 : (kroneckerSym ((4 : ℕ) : ℤ) (γ 1 1) : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp
      (hcop.symm.of_isCoprime_of_dvd_left (by norm_num : (4 : ℤ) ∣ 32)))
  have h8 : (kroneckerSym ((8 : ℕ) : ℤ) (γ 1 1) : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp
      (hcop.symm.of_isCoprime_of_dvd_left (by norm_num : (8 : ℤ) ∣ 32)))
  have hchi : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ Nat.divisors 32, (kroneckerSym δ (γ 1 1) : ℂ) ^ r32 δ = 1 := by
    rw [divisors_32]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      r32, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 8 by decide,
      show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 8 by decide,
      show (4 : ℕ) ≠ 8 by decide, show (8 : ℕ) ≠ 4 by decide,
      show (16 : ℕ) ≠ 4 by decide, show (16 : ℕ) ≠ 8 by decide,
      show (32 : ℕ) ≠ 4 by decide, show (32 : ℕ) ≠ 8 by decide,
      or_self, or_true, true_or, ↓reduceIte, zpow_zero, one_mul, mul_one,
      not_false_eq_true, Nat.reduceEqDiff]
    rw [h1, h4, h8, mul_one, mul_one]
  rw [hchi, one_smul] at hslash
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
  simpa only [eta32Form, coe_etaQuotientCuspForm] using hslash

/-- **`η(4z)²η(8z)²` as a cusp form of weight 2 on `Γ₀(32)`** (trivial nebentypus). -/
noncomputable def eta32FormGamma0 : CuspForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  cuspFormCharSpaceOneEquiv 32 2 ⟨eta32Form, eta32Form_mem_cuspFormCharSpace_one⟩

theorem coe_eta32FormGamma0 : ⇑eta32FormGamma0 = ⇑eta32Form :=
  coe_cuspFormCharSpaceOneEquiv_apply _

theorem qExpansion_eta32FormGamma0_coeff (m : ℕ) :
    (qExpansion 1 eta32FormGamma0).coeff m = ((eta32Series.coeff m : ℤ) : ℂ) := by
  have : qExpansion 1 eta32FormGamma0 = qExpansion 1 eta32Form := by
    simp only [qExpansion, coe_eta32FormGamma0]
  rw [this, qExpansion_eta32Form_coeff]

/-! ### Sturm bound on `M₂(Γ₀(32))` and the basis problem -/

/-- The `m`-th `q`-coefficient as a `ℂ`-linear form on `M₂(Γ₀(32))`. -/
noncomputable def coeff32 (m : ℕ) : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 →ₗ[ℂ] ℂ where
  toFun f := (qExpansion 1 f).coeff m
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 32) f g, map_add]
  map_smul' a f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 32) a f, PowerSeries.coeff_smul, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]

theorem coeff32_apply (m : ℕ) (f : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2) :
    coeff32 m f = (qExpansion 1 f).coeff m := rfl

theorem coeff32_thetaForm (c : Gram32) (m : ℕ) :
    coeff32 m c.thetaForm = (c.lattice.representationNumber (2 * m) : ℂ) :=
  c.qExpansion_thetaForm_coeff m

private theorem Gamma0_32_index : (Gamma0 32).index = 48 := by
  simpa using Gamma0_prime_power_index 2 Nat.prime_two 5 (by norm_num)

/-- **Sturm bound for `M₂(Γ₀(32))`**: vanishing of `q⁰..q⁸` (`9` coefficients, as `2·48/12 = 8`)
forces the modular form to vanish identically. -/
theorem modForm32_eq_zero_of_coeff (g : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2)
    (h : ∀ i < 9, coeff32 i g = 0) : g = 0 := by
  apply ModularForm.sturm_bound_finiteIndex_SL2Z
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_32_index]
  refine lt_of_lt_of_le (b := ((9 : ℕ) : ℕ∞)) ?_
    (PowerSeries.nat_le_order _ _ fun i hi ↦ by exact_mod_cast h i hi)
  exact_mod_cast (by decide : ((2 : ℤ) * (48 : ℤ)).toNat / 12 < 9)

/-- **`3·θ₂ = θ₁ + 2·θ₁₂`** on `M₂(Γ₀(32))`. -/
theorem theta_relation32 :
    (3 : ℂ) • gramR2.thetaForm = gramR1.thetaForm + (2 : ℂ) • gramI12.thetaForm := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  rw [map_sub, map_add, map_smul, map_smul, coeff32_thetaForm, coeff32_thetaForm,
    coeff32_thetaForm, shells_gramR1 i hi, shells_gramR2 i hi, shells_gramI12 i hi]
  interval_cases i <;> simp [shellsR1, shellsR2, shellsI12] <;> norm_num

/-- The cusp-form combination `(θ₁ − θ₁₂)/6 ∈ M₂(Γ₀(32))`. -/
noncomputable def form32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 6 : ℂ) • (gramR1.thetaForm - gramI12.thetaForm)

private theorem eta32Series_coeff_one : eta32Series.coeff 1 = 1 := by
  rw [coeff_eta32Series 0 0 le_rfl]
  decide

private theorem eta32Series_coeff_five : eta32Series.coeff 5 = -2 := by
  have h := coeff_eta32Series_prime (p := 5) (by decide) (m₀ := 1) (k := 1)
    (by norm_num) (by norm_num)
  linarith

/-- **Level-32 Brandt basis problem**: `(θ₁ − θ₁₂)/6 = η(4z)²η(8z)²`. -/
theorem form32_eq : form32 = CuspForm.toModularFormₗ eta32FormGamma0 := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hc : coeff32 i (CuspForm.toModularFormₗ eta32FormGamma0) =
      ((eta32Series.coeff i : ℤ) : ℂ) := qExpansion_eta32FormGamma0_coeff i
  rw [map_sub, form32, map_smul, map_sub, coeff32_thetaForm, coeff32_thetaForm, hc,
    shells_gramR1 i hi, shells_gramI12 i hi, smul_eq_mul]
  interval_cases i
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 0) (by decide)]
  · simp [shellsR1, shellsI12, eta32Series_coeff_one]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 2) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 3) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 4) (by decide)]
  · simp [shellsR1, shellsI12, eta32Series_coeff_five]; norm_num
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 6) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 7) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 8) (by decide)]

theorem form32_apply (τ : UpperHalfPlane) : form32 τ = eta32Form τ := by
  rw [form32_eq]
  exact congrFun coe_eta32FormGamma0 τ

/-- The mass-weighted genus Eisenstein series `E₃₂ = θ₁/6 + θ₁₂/2` (constant term `2/3`). -/
noncomputable def eis32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 6 : ℂ) • gramR1.thetaForm + (1 / 2 : ℂ) • gramI12.thetaForm

/-- Explicit expression of `E₃₂` as a linear combination of `correctedE2` at levels
dividing `32`. -/
noncomputable def eis32Explicit : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (-1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨2, by decide⟩ +
  (1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨4, by decide⟩ +
  (-1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨8, by decide⟩ +
  (1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨16, by decide⟩ +
  (-1 / 24 : ℂ) • correctedE2AtLevel 32 ⟨32, by decide⟩

/-- **`θ₁/6 + θ₁₂/2` is an explicit level-32 Eisenstein series** (combination of `correctedE2` at
levels `2, 4, 8, 16, 32`). -/
theorem eis32_eq : eis32 = eis32Explicit := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hs : ∀ k < 9, (σ 1 k : ℕ) = [0, 1, 3, 4, 7, 6, 12, 8, 15].getD k 0 := by decide
  rw [map_sub, eis32, eis32Explicit, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    coeff32_thetaForm, coeff32_thetaForm, shells_gramR1 i hi, shells_gramI12 i hi]
  simp only [coeff32_apply, qExpansion_coeff_correctedE2AtLevel, smul_eq_mul]
  interval_cases i <;> simp [shellsR1, shellsI12, hs] <;> norm_num

/-! ### Exact coefficient identities and Brandt matrices at level 32 -/

/-- **`r₁(2m) − r₁₂(2m) = 6 · a_m(f₃₂)`** for every `m : ℕ`. -/
theorem representationNumber_R1_sub_I12 (m : ℕ) :
    (gramR1.lattice.representationNumber (2 * m) : ℤ) -
      gramI12.lattice.representationNumber (2 * m) = 6 * eta32Series.coeff m := by
  have h := congrArg (coeff32 m) form32_eq
  rw [form32, map_smul, map_sub, coeff32_thetaForm, coeff32_thetaForm, smul_eq_mul] at h
  have hc : coeff32 m (CuspForm.toModularFormₗ eta32FormGamma0) =
      ((eta32Series.coeff m : ℤ) : ℂ) := qExpansion_eta32FormGamma0_coeff m
  rw [hc] at h
  have h' : (((gramR1.lattice.representationNumber (2 * m) : ℤ) -
      gramI12.lattice.representationNumber (2 * m) : ℤ) : ℂ) =
      ((6 * eta32Series.coeff m : ℤ) : ℂ) := by
    push_cast
    linear_combination 6 * h
  exact_mod_cast h'

/-- **`3 · r₂(2m) = r₁(2m) + 2 · r₁₂(2m)`** for every `m : ℕ`. -/
theorem representationNumber_relation32 (m : ℕ) :
    3 * gramR2.lattice.representationNumber (2 * m) =
      gramR1.lattice.representationNumber (2 * m) +
        2 * gramI12.lattice.representationNumber (2 * m) := by
  have h := congrArg (coeff32 m) theta_relation32
  rw [map_smul, map_add, map_smul, coeff32_thetaForm, coeff32_thetaForm, coeff32_thetaForm,
    smul_eq_mul, smul_eq_mul] at h
  exact_mod_cast h

/-- **The level-32 Brandt matrix `B(m)`**: `[[r₁/6, r₁₂/2], [r₁₂/6, r₂/2]]` with `r = r(2m)`. -/
noncomputable def brandt32M (m : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(gramR1.lattice.representationNumber (2 * m) : ℚ) / 6,
      (gramI12.lattice.representationNumber (2 * m) : ℚ) / 2;
    (gramI12.lattice.representationNumber (2 * m) : ℚ) / 6,
      (gramR2.lattice.representationNumber (2 * m) : ℚ) / 2]

/-- Detailed balance `wⱼ Bᵢⱼ = wᵢ Bⱼᵢ` with weights `w = (3, 1)`. -/
theorem brandt32M_detailed_balance (m : ℕ) (i j : Fin 2) :
    (![3, 1] j : ℚ) * brandt32M m i j = (![3, 1] i : ℚ) * brandt32M m j i := by
  fin_cases i <;> fin_cases j <;> simp [brandt32M] <;> ring

/-- **`(3, −1)` is an eigenvector of every `B(m)` with eigenvalue `a_m(f₃₂)`.** -/
theorem brandt32M_mulVec_f (m : ℕ) :
    brandt32M m *ᵥ ![3, -1] = (eta32Series.coeff m : ℚ) • ![3, -1] := by
  have h1 : (3 * gramR2.lattice.representationNumber (2 * m) : ℚ) =
      gramR1.lattice.representationNumber (2 * m) +
        2 * gramI12.lattice.representationNumber (2 * m) := by
    exact_mod_cast representationNumber_relation32 m
  have h2 : ((gramR1.lattice.representationNumber (2 * m) : ℚ) -
      gramI12.lattice.representationNumber (2 * m)) = 6 * (eta32Series.coeff m : ℚ) := by
    exact_mod_cast representationNumber_R1_sub_I12 m
  ext i
  fin_cases i <;> simp [brandt32M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination h2 / 2
  · linear_combination -h1 / 6 - h2 / 6

/-! ### Gross's height-pairing form at level 32 -/

/-- **`∑_m ⟨c, T_m c⟩ q^m`** for `c = c₁ e₁ + c₂ e₂` (`⟨eᵢ, eⱼ⟩ = wᵢ δᵢⱼ`, `w = (3, 1)`):
`½(c₁² θ₁ + 2 c₁ c₂ θ₁₂ + c₂² θ₂)`. -/
noncomputable def grossTheta32 (c₁ c₂ : ℚ) : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  ((c₁ ^ 2 / 2 : ℚ) : ℂ) • gramR1.thetaForm + ((c₁ * c₂ : ℚ) : ℂ) • gramI12.thetaForm +
    ((c₂ ^ 2 / 2 : ℚ) : ℂ) • gramR2.thetaForm

/-- **Brandt splitting of Gross's height-pairing form at level 32**:
`grossTheta32 c₁ c₂ = (3/4)(c₁ + c₂)²·E₃₂ + ((3c₁ − c₂)²/4)·f₃₂`. -/
theorem grossTheta32_eq (c₁ c₂ : ℚ) :
    grossTheta32 c₁ c₂ = ((3 / 4 * (c₁ + c₂) ^ 2 : ℚ) : ℂ) • eis32 +
      (((3 * c₁ - c₂) ^ 2 / 4 : ℚ) : ℂ) • form32 := by
  ext τ
  have h := congrArg (fun f : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 ↦ f τ) theta_relation32
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [grossTheta32, eis32, form32, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  linear_combination ((c₂ : ℂ) ^ 2 / 6) * h

/-! ## Section 3: Exact `ℤ³` bijection and Tunnell's coefficients for `n ≡ 3 (mod 8)` -/

/-- Embeddings of `O_{-n}` into `R₁`. -/
def embR1 (n : ℕ) : Set (Fin 4 → ℤ) := embSet basisR1 (-(n : ℤ))

/-- Embeddings of `O_{-n}` into `R₂`. -/
def embR2 (n : ℕ) : Set (Fin 4 → ℤ) := embSet basisR2 (-(n : ℤ))

/-- `e₁(n) = #Emb(O_{-n}, R₁)`. -/
noncomputable def e1 (n : ℕ) : ℕ := (embR1 n).ncard

/-- `e₂(n) = #Emb(O_{-n}, R₂)`. -/
noncomputable def e2 (n : ℕ) : ℕ := (embR2 n).ncard

private def S_R1 : Matrix (Fin 3) (Fin 3) ℤ := !![3, 8, 8; 8, 64, 0; 8, 0, 64]
private def S_R2 : Matrix (Fin 3) (Fin 3) ℤ := !![19, -24, -24; -24, 64, 0; -24, 0, 64]

private def Q_R1 (x : Fin 4 → ℤ) : ℤ :=
  2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 + 8 * x 1 * x 2 + 8 * x 1 * x 3 +
    32 * x 2 ^ 2 + 32 * x 3 ^ 2

private def Q_R2 (x : Fin 4 → ℤ) : ℤ :=
  2 * x 0 ^ 2 - 2 * x 0 * x 1 + 10 * x 1 ^ 2 - 24 * x 1 * x 2 - 24 * x 1 * x 3 +
    32 * x 2 ^ 2 + 32 * x 3 ^ 2

private theorem tf_S_R1 (a b c : ℤ) :
    tf S_R1 a b c = (a + 8 * b) ^ 2 + (a + 8 * c) ^ 2 + a ^ 2 := by
  simp [tf, S_R1]
  ring

private theorem tf_S_R2 (a b c : ℤ) :
    tf S_R2 a b c = (-3 * a + 8 * b) ^ 2 + (-3 * a + 8 * c) ^ 2 + a ^ 2 := by
  simp [tf, S_R2]
  ring

private theorem ncard_embR1_eq_tern {n : ℕ} (hn : 0 < n) :
    e1 n = (ternSet S_R1 n).ncard := by
  have h := ncard_embSet_eq (b := basisR1) (S := S_R1) (fun a _ _ ↦ -a) Q_R1
    (fun x ↦ by rw [ofCoord_R1]; push_cast; ring)
    (fun x ↦ by rw [ofCoord_R1, nrd, Q_R1]; push_cast; ring)
    (fun x ↦ by rw [Q_R1, tf_S_R1]; ring)
    (fun x ↦ ⟨x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 + 4 * x 1 * x 2 + 4 * x 1 * x 3 +
      16 * x 2 ^ 2 + 16 * x 3 ^ 2, by rw [Q_R1]; ring⟩)
    (D := -(n : ℤ)) (by omega)
  simpa [e1, embR1] using h

private theorem ncard_embR2_eq_tern {n : ℕ} (hn : 0 < n) :
    e2 n = (ternSet S_R2 n).ncard := by
  have h := ncard_embSet_eq (b := basisR2) (S := S_R2) (fun a _ _ ↦ -a) Q_R2
    (fun x ↦ by rw [ofCoord_R2]; push_cast; ring)
    (fun x ↦ by rw [ofCoord_R2, nrd, Q_R2]; push_cast; ring)
    (fun x ↦ by rw [Q_R2, tf_S_R2]; ring)
    (fun x ↦ ⟨x 0 ^ 2 - x 0 * x 1 + 5 * x 1 ^ 2 - 12 * x 1 * x 2 - 12 * x 1 * x 3 +
      16 * x 2 ^ 2 + 16 * x 3 ^ 2, by rw [Q_R2]; ring⟩)
    (D := -(n : ℤ)) (by omega)
  simpa [e2, embR2] using h

/-- The set `C₁(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z (mod 8)}`. -/
def setMod8Eq (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 8 = v.2.2 % 8 ∧ v.2.1 % 8 = v.2.2 % 8}

/-- The set `C₂(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z + 4 (mod 8)}`. -/
def setMod8Shift (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (v.2.2 + 4) % 8 ∧ v.2.1 % 8 = (v.2.2 + 4) % 8}

/-- **`e₁(n) = #{(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z (mod 8)}`** for `n ≡ 3 (mod 8)`. -/
theorem e1_eq_ncard_mod8 {n : ℕ} (hn : n % 8 = 3) : e1 n = (setMod8Eq n).ncard := by
  rw [ncard_embR1_eq_tern (by omega)]
  refine Set.ncard_congr (fun y _ ↦ (y.1 + 8 * y.2.1, y.1 + 8 * y.2.2, y.1)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hy
    simp only [ternSet, Set.mem_ofPred_eq, tf_S_R1] at hy
    exact ⟨hy, by dsimp only; omega, by dsimp only; omega⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
    dsimp only at hsq hx hy
    refine ⟨(z, (x - z) / 8, (y - z) / 8), ?_, ?_⟩
    · simp only [ternSet, Set.mem_ofPred_eq, tf_S_R1]
      have hx' : z + 8 * ((x - z) / 8) = x := by omega
      have hy' : z + 8 * ((y - z) / 8) = y := by omega
      rw [hx', hy']
      exact hsq
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, trivial⟩

/-- **`e₂(n) = #{(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z + 4 (mod 8)}`**
for `n ≡ 3 (mod 8)`. -/
theorem e2_eq_ncard_mod8 {n : ℕ} (hn : n % 8 = 3) : e2 n = (setMod8Shift n).ncard := by
  rw [ncard_embR2_eq_tern (by omega)]
  refine Set.ncard_congr (fun y _ ↦ (-3 * y.1 + 8 * y.2.1, -3 * y.1 + 8 * y.2.2, y.1)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hy
    simp only [ternSet, Set.mem_ofPred_eq, tf_S_R2] at hy
    obtain ⟨_, _, ha⟩ := odd_of_sum_sq hy (by omega)
    exact ⟨hy, by dsimp only; omega, by dsimp only; omega⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
    dsimp only at hsq hx hy
    obtain ⟨_, _, hz⟩ := odd_of_sum_sq hsq (by omega)
    refine ⟨(z, (x + 3 * z) / 8, (y + 3 * z) / 8), ?_, ?_⟩
    · simp only [ternSet, Set.mem_ofPred_eq, tf_S_R2]
      have hx' : -3 * z + 8 * ((x + 3 * z) / 8) = x := by omega
      have hy' : -3 * z + 8 * ((y + 3 * z) / 8) = y := by omega
      rw [hx', hy']
      exact hsq
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, trivial⟩

private theorem finite_sum_sq_box (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    {v : ℤ × ℤ × ℤ | a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}.Finite := by
  let B : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n
  refine B.finite_toSet.subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv
  have h1 : v.1 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have h2 : v.2.1 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have h3 : v.2.2 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have hbnd : ∀ t : ℤ, t ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ t ∧ t ≤ n := fun t ht ↦ by
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  simp only [B, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  exact ⟨hbnd v.1 h1, hbnd v.2.1 h2, hbnd v.2.2 h3⟩

private theorem finite_sub_three_sq (n : ℕ) (P : ℤ × ℤ × ℤ → Prop) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ P v}.Finite :=
  (finite_sum_sq_box 1 1 1 n one_pos one_pos one_pos).subset fun v hv ↦ by
    simpa using hv.1

/-- The set `A_32(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y (mod 8)}`. -/
def setA32 (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 8 = v.2.1 % 8}

/-- The set `A_8(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y (mod 4)}`. -/
private def setA8 (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 4 = v.2.1 % 4}

/-- The difference `A_8(n) \ A_32(n) = {x² + y² + z² = n, x ≡ y + 4 (mod 8)}`. -/
private def setA8Diff (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 8 = (v.2.1 + 4) % 8}

theorem ncard_tunnell32_eq_A32 {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard = (setA32 n).ncard := by
  refine Set.ncard_congr (fun v _ ↦ (v.2.1 + 4 * v.2.2, v.2.1 - 4 * v.2.2, v.1)) ?_ ?_ ?_
  · rintro ⟨X, Y, w⟩ hv
    simp only [Set.mem_ofPred_eq] at hv
    exact ⟨by dsimp only; linear_combination hv, by dsimp only; omega⟩
  · rintro ⟨X, Y, w⟩ ⟨X', Y', w'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hxy⟩
    dsimp only at hsq hxy
    obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq hsq (by omega)
    set Y : ℤ := (x + y) / 2
    set w : ℤ := (x - y) / 8
    have h1 : Y + 4 * w = x := by omega
    have h2 : Y - 4 * w = y := by omega
    refine ⟨(z, Y, w), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [← h1, ← h2] at hsq
      linear_combination hsq
    · simp only [Prod.mk.injEq]
      exact ⟨h1, h2, trivial⟩

private theorem ncard_tunnell8_eq_A8 {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard = (setA8 n).ncard := by
  refine Set.ncard_congr (fun v _ ↦ (v.2.1 + 2 * v.2.2, v.2.1 - 2 * v.2.2, v.1)) ?_ ?_ ?_
  · rintro ⟨X, Y, Z⟩ hv
    simp only [Set.mem_ofPred_eq] at hv
    exact ⟨by dsimp only; linear_combination hv, by dsimp only; omega⟩
  · rintro ⟨X, Y, Z⟩ ⟨X', Y', Z'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hxy⟩
    dsimp only at hsq hxy
    obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq hsq (by omega)
    set Y : ℤ := (x + y) / 2
    set Z : ℤ := (x - y) / 4
    have h1 : Y + 2 * Z = x := by omega
    have h2 : Y - 2 * Z = y := by omega
    refine ⟨(z, Y, Z), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [← h1, ← h2] at hsq
      linear_combination hsq
    · simp only [Prod.mk.injEq]
      exact ⟨h1, h2, trivial⟩

private theorem mod8_odd_cases {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    a % 8 = b % 8 ∨ a % 8 = (b + 4) % 8 ∨ a % 8 = (-b) % 8 ∨ a % 8 = (-b + 4) % 8 := by
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hb8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases ha8 with h1 | h1 | h1 | h1 <;> rcases hb8 with h2 | h2 | h2 | h2 <;>
    first | (left; omega) | (right; left; omega) | (right; right; left; omega) |
      (right; right; right; omega)

theorem ncard_A32_eq {n : ℕ} (hn : n % 8 = 3) :
    (setA32 n).ncard = 2 * (e1 n + e2 n) := by
  rw [e1_eq_ncard_mod8 hn, e2_eq_ncard_mod8 hn]
  let C1 := setMod8Eq n
  let C2 := setMod8Shift n
  let C3 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2) % 8 ∧ v.2.1 % 8 = (-v.2.2) % 8}
  let C4 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2 + 4) % 8 ∧ v.2.1 % 8 = (-v.2.2 + 4) % 8}
  have h13 : C3.ncard = C1.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.1, -v.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, hx, hy⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, y, -z), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simpa using hx, by dsimp only; simpa using hy⟩, by simp⟩
  have h24 : C4.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.1, -v.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, hx, hy⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, y, -z), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simpa using hx, by dsimp only; simpa using hy⟩, by simp⟩
  have hunion : setA32 n = (C1 ∪ C2) ∪ (C3 ∪ C4) := by
    ext ⟨x, y, z⟩
    simp only [setA32, C1, C2, C3, C4, setMod8Eq, setMod8Shift, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsq, hxy⟩
      obtain ⟨hx, _, hz⟩ := odd_of_sum_sq hsq (by omega)
      rcases mod8_odd_cases hx hz with h | h | h | h
      · exact Or.inl (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inl (Or.inr ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inr ⟨hsq, h, by omega⟩)
    · rintro ((⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩) | (⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩)) <;>
        exact ⟨hsq, by omega⟩
  have hd12 : Disjoint C1 C2 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [C1, C2, setMod8Eq, setMod8Shift, Set.mem_ofPred_eq] at h1 h2; omega
  have hd34 : Disjoint C3 C4 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [C3, C4, Set.mem_ofPred_eq] at h1 h2; omega
  have hd1234 : Disjoint (C1 ∪ C2) (C3 ∪ C4) := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [C1, C2, C3, C4, setMod8Eq, setMod8Shift, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with ⟨hsq, hx, _⟩ | ⟨hsq, hx, _⟩ <;>
    obtain ⟨_, _, hz⟩ := odd_of_sum_sq hsq (by omega) <;>
    rcases h2 with ⟨_, hx', _⟩ | ⟨_, hx', _⟩ <;> omega
  have hf1 : C1.Finite := finite_sub_three_sq n _
  have hf2 : C2.Finite := finite_sub_three_sq n _
  have hf3 : C3.Finite := finite_sub_three_sq n _
  have hf4 : C4.Finite := finite_sub_three_sq n _
  rw [hunion, Set.ncard_union_eq hd1234 (hf1.union hf2) (hf3.union hf4),
    Set.ncard_union_eq hd12 hf1 hf2, Set.ncard_union_eq hd34 hf3 hf4, h13, h24]
  dsimp only [C1, C2]
  omega

private theorem ncard_A8Diff_eq {n : ℕ} (hn : n % 8 = 3) :
    (setA8Diff n).ncard = 4 * e2 n := by
  rw [e2_eq_ncard_mod8 hn]
  let C2 := setMod8Shift n
  let D1 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = v.2.2 % 8 ∧ v.2.1 % 8 = (v.2.2 + 4) % 8}
  let D2 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (v.2.2 + 4) % 8 ∧ v.2.1 % 8 = v.2.2 % 8}
  let D3 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2) % 8 ∧ v.2.1 % 8 = (-v.2.2 + 4) % 8}
  let D4 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2 + 4) % 8 ∧ v.2.1 % 8 = (-v.2.2) % 8}
  have hD1 : D1.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.2, v.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, z, y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  have hD2 : D2.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.1, v.2.2, v.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(z, x, y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  have hD3 : D3.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, -v.2.2, v.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, z, -y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simp; omega, by dsimp only; simp; omega⟩, by simp⟩
  have hD4 : D4.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.1, -v.2.2, v.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(z, x, -y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simp; omega, by dsimp only; simp; omega⟩, by simp⟩
  have hunion : setA8Diff n = (D1 ∪ D2) ∪ (D3 ∪ D4) := by
    ext ⟨x, y, z⟩
    simp only [setA8Diff, D1, D2, D3, D4, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsq, hxy⟩
      obtain ⟨hx, _, hz⟩ := odd_of_sum_sq hsq (by omega)
      rcases mod8_odd_cases hx hz with h | h | h | h
      · exact Or.inl (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inl (Or.inr ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inr ⟨hsq, h, by omega⟩)
    · rintro ((⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩) | (⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩)) <;>
        exact ⟨hsq, by omega⟩
  have hd12 : Disjoint D1 D2 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [D1, D2, Set.mem_ofPred_eq] at h1 h2; omega
  have hd34 : Disjoint D3 D4 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [D3, D4, Set.mem_ofPred_eq] at h1 h2; omega
  have hd1234 : Disjoint (D1 ∪ D2) (D3 ∪ D4) := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [D1, D2, D3, D4, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with ⟨hsq, hx, _⟩ | ⟨hsq, hx, _⟩ <;>
    obtain ⟨_, _, hz⟩ := odd_of_sum_sq hsq (by omega) <;>
    rcases h2 with ⟨_, hx', _⟩ | ⟨_, hx', _⟩ <;> omega
  have hf1 : D1.Finite := finite_sub_three_sq n _
  have hf2 : D2.Finite := finite_sub_three_sq n _
  have hf3 : D3.Finite := finite_sub_three_sq n _
  have hf4 : D4.Finite := finite_sub_three_sq n _
  rw [hunion, Set.ncard_union_eq hd1234 (hf1.union hf2) (hf3.union hf4),
    Set.ncard_union_eq hd12 hf1 hf2, Set.ncard_union_eq hd34 hf3 hf4, hD1, hD2, hD3, hD4]
  dsimp only [C2]
  omega

/-- **`#{X² + 2Y² + 32w² = n} = 2 · (e₁(n) + e₂(n))`** for every `n ≡ 3 (mod 8)`. -/
theorem ncard_tunnell32_eq {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard =
      2 * (e1 n + e2 n) :=
  (ncard_tunnell32_eq_A32 hn).trans (ncard_A32_eq hn)

/-- **`#{X² + 2Y² + 8Z² = n} = 2 · e₁(n) + 6 · e₂(n)`** for every `n ≡ 3 (mod 8)`. -/
theorem ncard_tunnell8_eq {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
      2 * e1 n + 6 * e2 n := by
  rw [ncard_tunnell8_eq_A8 hn]
  have hunion : setA8 n = setA32 n ∪ setA8Diff n := by
    ext ⟨x, y, z⟩
    simp only [setA8, setA32, setA8Diff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsq, hxy⟩; omega
    · rintro (⟨hsq, hxy⟩ | ⟨hsq, hxy⟩) <;> exact ⟨hsq, by omega⟩
  have hdisj : Disjoint (setA32 n) (setA8Diff n) := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [setA32, setA8Diff, Set.mem_ofPred_eq] at h1 h2; omega
  rw [hunion, Set.ncard_union_eq hdisj (finite_sub_three_sq n _) (finite_sub_three_sq n _),
    ncard_A32_eq hn, ncard_A8Diff_eq hn]
  omega

private theorem finsum_one_eq_ncard {S : Set (ℤ × ℤ × ℤ)} (hS : S.Finite) :
    (∑ᶠ v ∈ S, (1 : ℤ)) = (S.ncard : ℤ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card S hS]

/-- **Headline `ℤ³` bijection**: for EVERY `n ≡ 3 (mod 8)`, Tunnell's weight-`3/2` coefficient
equals the difference of optimal embedding counts into `R₁` and `R₂`:
`coeff n (tunnellSeries 1) = e₁(n) − e₂(n)`. -/
theorem coeff_tunnellSeries_one_eq_emb_sub {n : ℕ} (hn : n % 8 = 3) :
    (tunnellSeries 1).coeff n = (e1 n : ℤ) - (e2 n : ℤ) := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have h2 := two_mul_coeff_tunnellSeries 1 hodd
  simp only [Nat.cast_one, mul_one] at h2
  have h32f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.Finite := by
    simpa using finite_sum_sq_box 1 2 32 n one_pos (by norm_num) (by norm_num)
  have h8f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.Finite := by
    simpa using finite_sum_sq_box 1 2 8 n one_pos (by norm_num) (by norm_num)
  rw [finsum_one_eq_ncard h32f, finsum_one_eq_ncard h8f] at h2
  have h32 := ncard_tunnell32_eq hn
  have h8 := ncard_tunnell8_eq hn
  rw [h32, h8] at h2
  push_cast at h2
  linarith

/-- **Gross's height-pairing form at the Gross point `c_{-n}` (`n ≡ 3 (mod 8)`)**:
with `h = u · (e₁(n)/6 + e₂(n)/2)`,
`grossTheta32 (e₁ u / 6) (e₂ u / 2) = (3/4) h² · E₃₂ + (u² · c_n² / 16) · f₃₂`,
where `c_n = (tunnellSeries 1).coeff n` and `f₃₂ = η(4z)²η(8z)²`. -/
theorem grossTheta32_tunnell (u : ℚ) {n : ℕ} (hn : n % 8 = 3) :
    grossTheta32 ((e1 n : ℚ) * u / 6) ((e2 n : ℚ) * u / 2) =
      ((3 / 4 * (u * ((e1 n : ℚ) / 6 + (e2 n : ℚ) / 2)) ^ 2 : ℚ) : ℂ) • eis32 +
        ((u ^ 2 * (((tunnellSeries 1).coeff n : ℤ) : ℚ) ^ 2 / 16 : ℚ) : ℂ) •
          CuspForm.toModularFormₗ eta32FormGamma0 := by
  rw [grossTheta32_eq, form32_eq, coeff_tunnellSeries_one_eq_emb_sub hn]
  congr 3 <;> push_cast <;> ring

end TauTrack.GrossZagier.TunnellQuaternions
