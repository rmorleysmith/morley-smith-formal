module

public import TauTrack.HurwitzQuaternions.HurwitzOrbitsQuadratic
public import TauTrack.HurwitzQuaternions.OptimalEmbeddingsCount
public import TauCeti.NumberTheory.QuadraticOrder.NormOne
public import Mathlib.Tactic

/-!
# Counting optimal embeddings into the Hurwitz order (S73 route B, B6)

For `D < 0` and Tau Ceti's order `O_D`:

* `card_units`: the Hurwitz order has `24` units (Hurwitz 1896): the elements of norm `1`,
  `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2`, counted in coordinates on the basis `1, i, j, ζ`.
* `finite_emb`: there are finitely many optimal embeddings `O_D → 𝒪`, since `φ` is determined by
  `φ(ω)`, an element of `𝒪` of norm `(D² − D)/4`.
* `card_stabilizer`: the stabiliser of `φ` in `𝒪ˣ` is `φ(O_Dˣ)` (`centraliser_quadratic`), so it
  has `w = |O_Dˣ|` elements (Tau Ceti's `card_units_of_neg`: `6, 4, 2`).
* **`card_emb_mul`**: `#Emb(O_D, 𝒪) · w = #(Emb/𝒪ˣ) · 24`.

Classical: Eichler (1955); Vignéras (1980, Ch. III §5). No novelty is claimed.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Quaternion Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.HurwitzQuaternions.HurwitzCount

open TauTrack.GrossZagier TauTrack.HurwitzQuaternions.QuaternionOrders TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic
  TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.HurwitzQuaternions.HurwitzOrbits
  TauTrack.HurwitzQuaternions.HurwitzOrbitsQuadratic TauCeti.QuadraticOrder

local notation "𝐇" => ℍ[ℚ, -1, 0, -1]

/-! ## Coordinates -/

/-- The reduced norm in coordinates on `1, i, j, ζ`. -/
def nrdInt (c : Fin 4 → ℤ) : ℤ :=
  c 0 ^ 2 + c 0 * c 3 + c 1 ^ 2 + c 1 * c 3 + c 2 ^ 2 + c 2 * c 3 + c 3 ^ 2

theorem nrd_ofCoord_eq (c : Fin 4 → ℤ) : nrd (ofCoord hurB c) = (nrdInt c : ℚ) := by
  rw [nrd_ofCoord, nrdInt]

theorem ofCoord_injective : Function.Injective (ofCoord hurB) := by
  intro c c' h
  rw [ofCoord_hurB, ofCoord_hurB] at h
  have h3 := congrArg QuaternionAlgebra.imK h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  simp only at h0 h1 h2 h3
  have e3 : (c 3 : ℚ) = c' 3 := by linarith
  have e0 : (c 0 : ℚ) = c' 0 := by linarith
  have e1 : (c 1 : ℚ) = c' 1 := by linarith
  have e2 : (c 2 : ℚ) = c' 2 := by linarith
  funext i
  fin_cases i
  · exact_mod_cast e0
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

/-- `4·nrd` is a sum of four squares. -/
theorem four_nrdInt (c : Fin 4 → ℤ) :
    4 * nrdInt c = (2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 := by
  rw [nrdInt]
  ring

theorem abs_le_of_sq_le {t m : ℤ} (h : t ^ 2 ≤ m) : |t| ≤ m := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h
  · have h1 : |t| ≤ t ^ 2 := by
      rw [← sq_abs]
      have : 1 ≤ |t| := Int.one_le_abs ht
      nlinarith
    linarith

/-- Coordinates of an element of norm `m` are bounded by `4m`. -/
theorem abs_coord_le {c : Fin 4 → ℤ} {m : ℤ} (h : nrdInt c = m) (i : Fin 4) : |c i| ≤ 4 * m := by
  have e := four_nrdInt c
  rw [h] at e
  have s0 := sq_nonneg (2 * c 0 + c 3)
  have s1 := sq_nonneg (2 * c 1 + c 3)
  have s2 := sq_nonneg (2 * c 2 + c 3)
  have s3 := sq_nonneg (c 3)
  have b3 := abs_le_of_sq_le (t := c 3) (m := 4 * m) (by linarith)
  have b0 := abs_le_of_sq_le (t := 2 * c 0 + c 3) (m := 4 * m) (by linarith)
  have b1 := abs_le_of_sq_le (t := 2 * c 1 + c 3) (m := 4 * m) (by linarith)
  have b2 := abs_le_of_sq_le (t := 2 * c 2 + c 3) (m := 4 * m) (by linarith)
  rw [abs_le] at b0 b1 b2 b3
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [abs_le] <;>
    constructor <;> omega

theorem finite_nrdInt (m : ℤ) : {c : Fin 4 → ℤ | nrdInt c = m}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-(4 * m)) (4 * m))
    fun _ => Set.finite_Icc _ _).subset fun c hc i _ => ?_
  have := abs_coord_le hc i
  rw [abs_le] at this
  exact ⟨this.1, this.2⟩

/-- The elements of `𝒪` of norm `m` form a finite set. -/
theorem finite_nrd_eq (m : ℤ) : {q : 𝐇 | q ∈ hurwitz ∧ nrd q = m}.Finite := by
  refine ((finite_nrdInt m).image (ofCoord hurB)).subset ?_
  rintro q ⟨⟨c, rfl⟩, hq⟩
  refine ⟨c, ?_, rfl⟩
  rw [nrd_ofCoord_eq] at hq
  exact_mod_cast hq

/-! ## `|𝒪ˣ| = 24` -/

theorem nrd_eq_one_of_mem_units {u : 𝐇ˣ} (hu : u ∈ hurwitz.toSubmonoid.units) :
    nrd (u : 𝐇) = 1 := by
  rw [Submonoid.mem_units_iff] at hu
  obtain ⟨a, ha⟩ := exists_nrd_eq_nat hu.1
  obtain ⟨b, hb⟩ := exists_nrd_eq_nat hu.2
  have h := nrd_mul (u : 𝐇) ((u⁻¹ : 𝐇ˣ) : 𝐇)
  rw [Units.mul_inv, nrd_one, ha, hb] at h
  have hab : a * b = 1 := by exact_mod_cast h.symm
  rw [ha, Nat.eq_one_of_mul_eq_one_right hab]
  norm_num

/-- The units of `𝒪` in coordinates. -/
noncomputable def unitOfCoord (c : {c : Fin 4 → ℤ // nrdInt c = 1}) :
    hurwitz.toSubmonoid.units :=
  ⟨mkUnit (ofCoord hurB c.1) (by rw [nrd_ofCoord_eq, c.2]; norm_num),
    mem_units_of_nrd_eq_one ⟨c.1, rfl⟩
      (by rw [mkUnit, Units.val_mk, nrd_ofCoord_eq, c.2]; norm_num)⟩

theorem unitOfCoord_bijective : Function.Bijective unitOfCoord := by
  constructor
  · intro c c' h
    have h' := congrArg (fun u : hurwitz.toSubmonoid.units => ((u : 𝐇ˣ) : 𝐇)) h
    simp only [unitOfCoord, mkUnit, Units.val_mk] at h'
    exact Subtype.ext (ofCoord_injective h')
  · intro u
    obtain ⟨c, hc⟩ := mem_hurwitz.mp ((Submonoid.mem_units_iff _ _).mp u.2).1
    have h1 := nrd_eq_one_of_mem_units u.2
    rw [← hc, nrd_ofCoord_eq] at h1
    refine ⟨⟨c, by exact_mod_cast h1⟩, Subtype.ext (Units.ext ?_)⟩
    simp only [unitOfCoord, mkUnit, Units.val_mk]
    exact hc

theorem nrdInt_eq_one_iff (c : Fin 4 → ℤ) :
    nrdInt c = 1 ↔ c ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 2).filter
      (fun c => nrdInt c = 1) := by
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => ⟨fun i => ?_, h⟩, fun h => h.2⟩
  have e := four_nrdInt c
  rw [h] at e
  have s0 := sq_nonneg (2 * c 0 + c 3)
  have s1 := sq_nonneg (2 * c 1 + c 3)
  have s2 := sq_nonneg (2 * c 2 + c 3)
  have s3 := sq_nonneg (c 3)
  have b3 : c 3 ^ 2 ≤ 4 := by linarith
  have b0 : (2 * c 0 + c 3) ^ 2 ≤ 4 := by linarith
  have b1 : (2 * c 1 + c 3) ^ 2 ≤ 4 := by linarith
  have b2 : (2 * c 2 + c 3) ^ 2 ≤ 4 := by linarith
  have a3 : -2 ≤ c 3 ∧ c 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have a0 : -2 ≤ 2 * c 0 + c 3 ∧ 2 * c 0 + c 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have a1 : -2 ≤ 2 * c 1 + c 3 ∧ 2 * c 1 + c 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have a2 : -2 ≤ 2 * c 2 + c 3 ∧ 2 * c 2 + c 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  rw [Finset.mem_Icc]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> omega

theorem card_nrdInt_eq_one : Nat.card {c : Fin 4 → ℤ // nrdInt c = 1} = 24 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight nrdInt_eq_one_iff), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

/-- **The Hurwitz order has `24` units** (Hurwitz 1896). -/
theorem card_units : Nat.card hurwitz.toSubmonoid.units = 24 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ unitOfCoord_bijective)]
  exact card_nrdInt_eq_one

/-! ## Finitely many embeddings, and their stabilisers -/

section Emb

variable (D : ℤ)

/-- Two ring maps `ℚ(√D) → ℍ` agreeing on `ω = (D + √D)/2` are equal. -/
theorem ringHom_ext_generator {φ ψ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇}
    (h : φ (generator D) = ψ (generator D)) : φ = ψ := by
  have e : sqrtD D = 2 * generator D - (D : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    ext
    · simp [sqrtD]
      ring
    · simp [sqrtD]
  have hs : φ (sqrtD D) = ψ (sqrtD D) := by
    rw [e, map_sub, map_mul, map_sub, map_mul, h, map_ofNat, map_ofNat, map_intCast, map_intCast]
  refine RingHom.ext fun z => ?_
  rw [eq_re_add_im z, map_add, map_mul, map_add, map_mul, RingHom.map_rat_algebraMap,
    RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap, hs]

theorem nrd_map_generator (hD : D % 4 = 0 ∨ D % 4 = 1) (hD0 : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇) :
    nrd (φ (generator D)) = ((-((D - D ^ 2) / 4) : ℤ) : ℚ) := by
  have hq : φ (generator D) * φ (generator D) =
      (D : 𝐇) * φ (generator D) - ((-((D - D ^ 2) / 4) : ℤ) : 𝐇) := by
    rw [← map_mul, generator_mul_self D hD, map_sub, map_mul, map_intCast, map_intCast]
  exact (re_nrd_of_sq hq (generator_disc D hD hD0)).2

variable (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]

/-- **Finitely many optimal embeddings**: `φ ↦ φ(ω)` is injective into the elements of `𝒪` of
norm `(D² − D)/4`. -/
theorem finite_emb (hD0 : D < 0) :
    Finite (Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) := by
  have := (finite_nrd_eq (-((D - D ^ 2) / 4))).to_subtype
  let f : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz →
      {q : 𝐇 | q ∈ hurwitz ∧ nrd q = ((-((D - D ^ 2) / 4) : ℤ) : ℚ)} := fun φ =>
    ⟨φ.1 (generator D), (φ.2 _).mpr (mem_one_of_mem D hD (generator_mem D hD)),
      nrd_map_generator D hD hD0 φ.1⟩
  exact Finite.of_injective f fun φ ψ h =>
    Subtype.ext (ringHom_ext_generator D (congrArg Subtype.val h))

/-- **The stabiliser of `φ` in `𝒪ˣ` is `φ(O_Dˣ)`.** -/
theorem card_stabilizer (hD0 : D < 0)
    (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :
    Nat.card (MulAction.stabilizer hurwitz.toSubmonoid.units φ) =
      Nat.card (toSubalgebra D hD)ˣ := by
  let S := toSubalgebra D hD
  have hmem : ∀ x : S, φ.1 (x : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ hurwitz := fun x =>
    (φ.2 _).mpr (mem_one_of_mem D hD x.2)
  let g : S →* 𝐇 := (φ.1 : QuadraticAlgebra ℚ (D : ℚ) 0 →* 𝐇).comp
    (S.val : S →* QuadraticAlgebra ℚ (D : ℚ) 0)
  let f : Sˣ → MulAction.stabilizer hurwitz.toSubmonoid.units φ := fun y =>
    ⟨⟨Units.map g y, (Submonoid.mem_units_iff _ _).mpr ⟨hmem (y : S), hmem ((y⁻¹ : Sˣ) : S)⟩⟩,
      (mem_stabilizer_iff_commute φ _).mpr fun x => by
        show φ.1 _ * φ.1 x = φ.1 x * φ.1 _
        rw [← map_mul, ← map_mul, mul_comm]⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro y y' h
    have h' : φ.1 ((y : S) : QuadraticAlgebra ℚ (D : ℚ) 0) =
        φ.1 ((y' : S) : QuadraticAlgebra ℚ (D : ℚ) 0) :=
      congrArg (fun u : MulAction.stabilizer hurwitz.toSubmonoid.units φ =>
        (((u : hurwitz.toSubmonoid.units) : 𝐇ˣ) : 𝐇)) h
    exact Units.ext (Subtype.ext (φ.1.injective h'))
  · rintro ⟨⟨u, hu⟩, hstab⟩
    have hcomm := (mem_stabilizer_iff_commute φ ⟨u, hu⟩).mp hstab
    obtain ⟨y, hy⟩ := centraliser_quadratic hD0 φ.1 (u : 𝐇) hcomm
    rw [Submonoid.mem_units_iff] at hu
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact u.ne_zero hy.symm
    have hyS : y ∈ S :=
      (mem_rSub_iff D hD).mp (mem_rSub.mpr ((φ.2 y).mp (by rw [hy]; exact hu.1)))
    have hyinv : φ.1 y⁻¹ = ((u⁻¹ : 𝐇ˣ) : 𝐇) := by rw [map_inv₀, hy, Units.val_inv_eq_inv_val]
    have hyS' : y⁻¹ ∈ S :=
      (mem_rSub_iff D hD).mp (mem_rSub.mpr ((φ.2 _).mp (by rw [hyinv]; exact hu.2)))
    refine ⟨⟨⟨y, hyS⟩, ⟨y⁻¹, hyS'⟩, Subtype.ext (mul_inv_cancel₀ hy0),
      Subtype.ext (inv_mul_cancel₀ hy0)⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Units.ext hy))

/-- **Orbit–stabiliser (B6)**: `#Emb(O_D, 𝒪) · w = #(Emb/𝒪ˣ) · 24`, `w = |O_Dˣ|`. -/
theorem card_emb_mul (hD0 : D < 0) :
    Nat.card (Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) *
        Nat.card (toSubalgebra D hD)ˣ =
      Nat.card (EmbClass (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) * 24 := by
  have := finite_emb D hD hD0
  have : Finite hurwitz.toSubmonoid.units :=
    Nat.finite_of_card_ne_zero (by rw [card_units]; norm_num)
  rw [Nat.card_congr embClassEquiv, ← card_units]
  exact card_mul_eq_of_card_stabilizer fun φ => card_stabilizer D hD hD0 φ

/-- B6 with `w` explicit (Tau Ceti's `card_units_of_neg`). -/
theorem card_emb_mul_w (hD0 : D < 0) :
    Nat.card (Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) *
        (if D = -3 then 6 else if D = -4 then 4 else 2) =
      Nat.card (EmbClass (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) * 24 := by
  rw [← card_units_of_neg D hD hD0]
  exact card_emb_mul D hD hD0

end Emb

end TauTrack.HurwitzQuaternions.HurwitzCount
