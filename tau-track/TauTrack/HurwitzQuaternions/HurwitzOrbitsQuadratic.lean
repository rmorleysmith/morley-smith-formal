module

public import TauTrack.HurwitzQuaternions.HurwitzOrbits
public import TauCeti.NumberTheory.QuadraticOrder.Field
public import Mathlib.Tactic

/-!
# The Hurwitz orbit count for the quadratic orders `O_D` (S73 route B, B5)

The inputs of `HurwitzQuaternions/HurwitzOrbits.lean`, witnessed for Tau Ceti's order
`O_D = ℤ[(D + √D)/2] ⊆ ℚ(√D)` (`TauCeti.QuadraticOrder.toSubalgebra D hD`), `D < 0`:

* **`rankTwo`**: `[O_D : m·O_D] = m²`, by `AddSubgroup.relIndex_eq_abs_det` on the `ℚ`-basis
  `1, (D + √D)/2` of `ℚ(√D)`.
* **`exists_intertwiner_quadratic`** (Skolem–Noether for `ℚ(√D) → ℍ`): any two embeddings are
  conjugate, since both send `√D` to a pure quaternion of square `D`
  (`QuaternionOrders.exists_intertwiner`).
* `centraliser_quadratic`: the centraliser of `φ(ℚ(√D))` is `φ(ℚ(√D))`, so the `Pic`-action is
  free (`smul_mk_eq_self_iff_quadratic`, B4).
* **`isDedekindDomain`**: `O_D` is the ring of integers when `D` is fundamental
  (`toSubalgebra_eq_integralClosure_iff`).
* `generator_mul_self`: `ω = (D + √D)/2` has `ω² = Dω − (D² − D)/4`, of odd trace when `D` is odd.
* `sqrt_mul_self`, `one_add_sqrt_mul_self`: for `D = 4d`, `√d` and `1 + √d` lie in `O_D` with
  norms `−d` and `1 − d`; one of them is `≡ 2 (mod 4)` when `d ≡ 2, 3 (mod 4)`.

For `D < 0` fundamental and one optimal embedding `φ : O_D → 𝒪`:

* **`isEmpty_emb_split`**: no optimal embeddings when `D ≡ 1 (mod 8)` (`2` splits).
* **`card_orbits_inert`**: two `Pic(O_D)`-orbits when `D ≡ 5 (mod 8)` (`2` inert).
* **`card_orbits_ramified`**: one orbit when `D ≡ 0 (mod 4)` (`2` ramified).
* **`card_orbits`**: the number of orbits is `1 − χ₈(D)`, `χ₈(D) = (D/2)` the Kronecker symbol.

This is Eichler's local embedding number at the ramified prime `2` of the definite quaternion
algebra of discriminant `2` (Eichler 1955; Vignéras 1980, Ch. III §5), for its maximal order,
which has class number one (Hurwitz 1896).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Quaternion Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.HurwitzQuaternions.HurwitzOrbitsQuadratic

open TauTrack.GrossZagier TauTrack.HurwitzQuaternions.QuaternionOrders TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic
  TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.HurwitzQuaternions.HurwitzOrbits TauCeti.QuadraticOrder

local notation "𝐇" => ℍ[ℚ, -1, 0, -1]

/-! ## `[O_D : m·O_D] = m²` -/

section RankTwo

variable (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]

instance : IsFractionRing (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  rw [← numberFieldOrder_toSubalgebra]
  exact (numberFieldOrder D hD).isFractionRing

/-- Coordinates in the basis `1, ω`, `ω = (D + √D)/2`, as a `ℚ`-linear equivalence. -/
def qEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] QuadraticAlgebra ℚ (D : ℚ) 0 where
  toFun v := ⟨v 0 + v 1 * D / 2, v 1 / 2⟩
  invFun z := ![z.re - D * z.im, 2 * z.im]
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv z := by
    ext
    · simp
      ring
    · simp

/-- The `ℚ`-basis `1, ω` of `ℚ(√D)`. -/
noncomputable def qBasis : Module.Basis (Fin 2) ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  (Pi.basisFun ℚ (Fin 2)).map (qEquiv D)

theorem qBasis_zero : qBasis D 0 = 1 := by
  ext <;> simp [qBasis, qEquiv]

theorem qBasis_one : qBasis D 1 = generator D := by
  ext <;> simp [qBasis, qEquiv]

theorem mem_rSub_iff {x : QuadraticAlgebra ℚ (D : ℚ) 0} :
    x ∈ rSub (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) ↔ x ∈ toSubalgebra D hD := by
  rw [mem_rSub, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem mem_one_of_mem {x : QuadraticAlgebra ℚ (D : ℚ) 0} (hx : x ∈ toSubalgebra D hD) :
    x ∈ (1 : FractionalIdeal (toSubalgebra D hD)⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  mem_rSub.mp ((mem_rSub_iff D hD).mpr hx)

theorem rSub_eq_closure :
    rSub (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) =
      AddSubgroup.closure (Set.range (qBasis D)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨m, n, rfl⟩ := (mem_toSubalgebra_iff D hD x).mp ((mem_rSub_iff D hD).mp hx)
    rw [← qBasis_zero, ← qBasis_one]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self 0)) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self 1)) _)
  · refine (AddSubgroup.closure_le _).mpr
      (Set.range_subset_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
    · rw [SetLike.mem_coe, mem_rSub_iff, qBasis_zero]
      exact (toSubalgebra D hD).one_mem
    · rw [SetLike.mem_coe, mem_rSub_iff, qBasis_one, toSubalgebra_eq_adjoin]
      exact Algebra.subset_adjoin (Set.mem_singleton _)

theorem map_mulLeft_eq_closure {m : ℕ} (hm : (m : ℚ) ≠ 0) :
    (rSub (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0)).map
        (AddMonoidHom.mulLeft (m : QuadraticAlgebra ℚ (D : ℚ) 0)) =
      AddSubgroup.closure
        (Set.range ((qBasis D).map (LinearEquiv.smulOfNeZero ℚ _ (m : ℚ) hm))) := by
  have hb : ∀ i, (qBasis D).map (LinearEquiv.smulOfNeZero ℚ _ (m : ℚ) hm) i =
      (m : QuadraticAlgebra ℚ (D : ℚ) 0) * qBasis D i := by
    intro i
    rw [Module.Basis.map_apply, LinearEquiv.smulOfNeZero_apply, ← nsmul_eq_mul,
      Nat.cast_smul_eq_nsmul]
  rw [rSub_eq_closure, AddMonoidHom.map_closure, ← Set.range_comp]
  exact congrArg (fun f => AddSubgroup.closure (Set.range f)) (funext fun i => (hb i).symm)

/-- The scaling `x ↦ m·x` as a linear map is `m • id`. -/
theorem smulOfNeZero_eq {m : ℕ} (hm : (m : ℚ) ≠ 0) :
    (LinearEquiv.smulOfNeZero ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (m : ℚ) hm).toLinearMap =
      (m : ℚ) • LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- **`[O_D : m·O_D] = m²`.** -/
theorem rankTwo : RankTwo (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  intro m hm
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hle : (rSub (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0)).map
      (AddMonoidHom.mulLeft (m : QuadraticAlgebra ℚ (D : ℚ) 0)) ≤
        rSub (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [AddMonoidHom.coe_mulLeft, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ hx m
  have h := AddSubgroup.relIndex_eq_abs_det _ _ hle
    ((qBasis D).map (LinearEquiv.smulOfNeZero ℚ _ (m : ℚ) hmQ)) (qBasis D)
    (map_mulLeft_eq_closure D hD hmQ) (rSub_eq_closure D hD)
  rw [Module.Basis.coe_map] at h
  change _ = |(qBasis D).det (((LinearEquiv.smulOfNeZero ℚ _ (m : ℚ) hmQ :
    QuadraticAlgebra ℚ (D : ℚ) 0 ≃ₗ[ℚ] _) : _ →ₗ[ℚ] _) ∘ qBasis D)| at h
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, smulOfNeZero_eq, LinearMap.det_smul,
    LinearMap.det_id, mul_one, QuadraticAlgebra.finrank_eq_two, abs_of_nonneg (by positivity)] at h
  exact_mod_cast h

end RankTwo

/-! ## Skolem–Noether for `ℚ(√D) → ℍ` -/

section Embeddings

variable {D : ℤ}

/-- `√D ∈ ℚ(√D)`. -/
def sqrtD (D : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0 := ⟨0, 1⟩

theorem sqrtD_mul_self : sqrtD D * sqrtD D = (D : QuadraticAlgebra ℚ (D : ℚ) 0) := by
  ext <;> simp [sqrtD]

theorem eq_re_add_im (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    z = algebraMap ℚ _ z.re + algebraMap ℚ _ z.im * sqrtD D := by
  ext <;> simp [sqrtD]

theorem map_sqrtD_mul_self (χ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇) :
    χ (sqrtD D) * χ (sqrtD D) = ((D : ℚ) : 𝐇) := by
  rw [← map_mul, sqrtD_mul_self, map_intCast]
  norm_cast

/-- **The centraliser of `φ(ℚ(√D))` in `ℍ` is `φ(ℚ(√D))`**, `D < 0`. -/
theorem centraliser_quadratic (hD0 : D < 0) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇) (b : 𝐇)
    (hb : ∀ x, b * φ x = φ x * b) : ∃ y, φ y = b := by
  obtain ⟨r, s, hrs⟩ := centraliser_of_sq (by norm_num) (by norm_num)
    (by exact_mod_cast hD0 : (D : ℚ) < 0) (map_sqrtD_mul_self φ) (hb (sqrtD D))
  refine ⟨algebraMap ℚ _ r + algebraMap ℚ _ s * sqrtD D, ?_⟩
  rw [map_add, map_mul, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap, hrs,
    Algebra.smul_def, QuaternionAlgebra.coe_algebraMap]

/-- **Skolem–Noether for `ℚ(√D) → ℍ`**, `D < 0`: any two ring maps are conjugate. -/
theorem exists_intertwiner_quadratic [Fact (¬ IsSquare D)] (hD0 : D < 0)
    (φ ψ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇) : ∃ ε : 𝐇ˣ, ψ = conj ε φ := by
  have hsq := @map_sqrtD_mul_self D
  obtain ⟨ε, hε⟩ := QuaternionOrders.exists_intertwiner (by norm_num) (by norm_num)
    (by exact_mod_cast hD0 : (D : ℚ) < 0) (hsq φ) (hsq ψ)
  refine ⟨ε, RingHom.ext fun z => ?_⟩
  have hψ : ψ (sqrtD D) = ε * φ (sqrtD D) * ↑ε⁻¹ := by
    rw [hε, mul_assoc, Units.mul_inv, mul_one]
  rw [conj_apply, eq_re_add_im z, map_add, map_mul, map_add, map_mul, RingHom.map_rat_algebraMap,
    RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap, hψ]
  have e1 : (ε : 𝐇) * algebraMap ℚ 𝐇 z.re * ↑ε⁻¹ = algebraMap ℚ 𝐇 z.re := by
    rw [← Algebra.commutes z.re (ε : 𝐇), mul_assoc, Units.mul_inv, mul_one]
  have e2 : (ε : 𝐇) * (algebraMap ℚ 𝐇 z.im * φ (sqrtD D)) * ↑ε⁻¹ =
      algebraMap ℚ 𝐇 z.im * (ε * φ (sqrtD D) * ↑ε⁻¹) := by
    rw [← mul_assoc (ε : 𝐇), ← Algebra.commutes z.im (ε : 𝐇)]
    simp only [mul_assoc]
  rw [mul_add, add_mul, e1, e2]

end Embeddings

/-! ## Elements of `O_D` of odd trace, or of norm `≡ 2 (mod 4)` -/

section Elements

variable (D : ℤ)

theorem generator_mem (hD : D % 4 = 0 ∨ D % 4 = 1) : generator D ∈ toSubalgebra D hD := by
  rw [toSubalgebra_eq_adjoin]
  exact Algebra.subset_adjoin (Set.mem_singleton _)

/-- `ω² = Dω − n` with `n = (D² − D)/4`; its discriminant `D² − 4n` is `D`. -/
theorem generator_mul_self (hD : D % 4 = 0 ∨ D % 4 = 1) :
    generator D * generator D =
      (D : QuadraticAlgebra ℚ (D : ℚ) 0) * generator D - ((-((D - D ^ 2) / 4) : ℤ) : _) := by
  rw [generator_mul_generator D hD]
  ext <;> simp
  ring

theorem generator_disc (hD : D % 4 = 0 ∨ D % 4 = 1) (hD0 : D < 0) :
    D ^ 2 < 4 * -((D - D ^ 2) / 4) := by
  have h4 : 4 * ((D - D ^ 2) / 4) = D - D ^ 2 := by
    apply Int.mul_ediv_cancel'
    rcases hD with h | h
    · obtain ⟨k, hk⟩ : ∃ k, D = 4 * k := ⟨D / 4, by omega⟩
      exact ⟨k - 4 * k ^ 2, by rw [hk]; ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, D = 4 * k + 1 := ⟨D / 4, by omega⟩
      exact ⟨-(k * (4 * k + 1)), by rw [hk]; ring⟩
  nlinarith

/-- `√d = ω − 2d ∈ O_D` for `D = 4d`, with `(√d)² = d`. -/
theorem sqrt_mem (hD : D % 4 = 0 ∨ D % 4 = 1) {d : ℤ} (hd : D = 4 * d) :
    (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ toSubalgebra D hD := by
  have h : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = generator D - ((2 * d : ℤ) : _) := by
    ext <;> simp [hd]
    ring
  rw [h]
  exact Subalgebra.sub_mem _ (generator_mem D hD) (Subalgebra.intCast_mem _ _)

theorem sqrt_mul_self {d : ℤ} (hd : D = 4 * d) :
    (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ =
      ((0 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ - ((-d : ℤ) : _) := by
  ext <;> simp [hd]
  ring

theorem one_add_sqrt_mem (hD : D % 4 = 0 ∨ D % 4 = 1) {d : ℤ} (hd : D = 4 * d) :
    (⟨1, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ toSubalgebra D hD := by
  have h : (⟨1, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = 1 + ⟨0, 1 / 2⟩ := by ext <;> simp
  rw [h]
  exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (sqrt_mem D hD hd)

theorem one_add_sqrt_mul_self {d : ℤ} (hd : D = 4 * d) :
    (⟨1, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨1, 1 / 2⟩ =
      ((2 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨1, 1 / 2⟩ - ((1 - d : ℤ) : _) := by
  ext <;> simp [hd] <;> ring

end Elements

/-! ## The orbit count at `2` -/

section Count

/-- A negative integer is not a square (the `Fact` that makes `ℚ(√D)` a field). -/
theorem not_isSquare_of_neg {D : ℤ} (hD0 : D < 0) : ¬ IsSquare D := by
  rintro ⟨r, rfl⟩
  nlinarith [mul_self_nonneg r]

variable (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]

/-- **`O_D` is a Dedekind domain when `D` is fundamental**: it is then the ring of integers of
`ℚ(√D)` (`toSubalgebra_eq_integralClosure_iff`). -/
theorem isDedekindDomain (hfund : Int.IsFundamentalDiscr D) :
    IsDedekindDomain (toSubalgebra D hD) := by
  rw [(toSubalgebra_eq_integralClosure_iff D hD).mpr hfund]
  exact (inferInstance :
    IsDedekindDomain (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (D : ℚ) 0)))

/-- The `Pic(O_D)`-orbits on `𝒪ˣ`-classes of optimal embeddings `O_D → 𝒪`. -/
abbrev Orbits : Type :=
  MulAction.orbitRel.Quotient (FractionalIdeal (toSubalgebra D hD)⁰ (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ
    (EmbClass (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz)

/-- **The orbit cover for `O_D`**, `D < 0` fundamental: every class is `[𝔞]φ` or `[𝔞](π⁻¹φπ)`. -/
theorem orbit_cover_quadratic (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (φ ψ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :
    ∃ I : (FractionalIdeal (toSubalgebra D hD)⁰ (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ,
      (⟦ψ⟧ : EmbClass _ _ hurwitz) = I • ⟦φ⟧ ∨ (⟦ψ⟧ : EmbClass _ _ hurwitz) = I • ⟦piConj φ⟧ := by
  have := isDedekindDomain D hD hfund
  obtain ⟨ε, hε⟩ := exists_intertwiner_quadratic hD0 φ.1 ψ.1
  exact orbit_cover (rankTwo D hD) φ ψ ε hε

/-- **Freeness (B4) for `O_D`**: `[𝔞]` fixes the class of `φ` only if `𝔞` is principal. -/
theorem smul_mk_eq_self_iff_quadratic (hD0 : D < 0)
    (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz)
    (I : (FractionalIdeal (toSubalgebra D hD)⁰ (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
    I • (⟦φ⟧ : EmbClass _ _ hurwitz) = ⟦φ⟧ ↔ ∃ (y : _) (hy : y ≠ 0), I = spanUnit y hy :=
  smul_mk_eq_self_iff φ (fun b hb => centraliser_quadratic hD0 φ.1 b hb) I

theorem even_norm_of_split (h8 : D % 8 = 1) : Even (-((D - D ^ 2) / 4)) := by
  obtain ⟨k, hk⟩ : ∃ k, D = 8 * k + 1 := ⟨D / 8, by omega⟩
  have h : D - D ^ 2 = 4 * (-(2 * (k * (8 * k + 1)))) := by rw [hk]; ring
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]
  exact ⟨k * (8 * k + 1), by ring⟩

/-- **No optimal embeddings when `D ≡ 1 (mod 8)`**: `2` splits in `O_D`, and `ω` has odd trace
`D` and even norm `(D² − D)/4`. -/
theorem isEmpty_emb_split (hD0 : D < 0) (h8 : D % 8 = 1) :
    IsEmpty (Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :=
  isEmpty_emb_of_split (mem_one_of_mem D hD (generator_mem D hD)) (generator_mul_self D hD)
    (Int.odd_iff.mpr (by omega)) (even_norm_of_split D h8) (generator_disc D hD hD0)

/-- **Two orbits apart when `D` is odd**: `ω` has odd trace `D`. -/
theorem smul_ne_piConj_quadratic (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (hodd : D % 4 = 1) (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz)
    (I : (FractionalIdeal (toSubalgebra D hD)⁰ (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
    I • (⟦φ⟧ : EmbClass _ _ hurwitz) ≠ ⟦piConj φ⟧ := by
  have := isDedekindDomain D hD hfund
  exact smul_ne_piConj φ (mem_one_of_mem D hD (generator_mem D hD)) (generator_mul_self D hD)
    (Int.odd_iff.mpr (by omega)) (generator_disc D hD hD0) I

/-- **One orbit when `D ≡ 0 (mod 4)`**: `D = 4d` with `d ≡ 2, 3 (mod 4)`, and `√d` or `1 + √d`
has norm `≡ 2 (mod 4)`. -/
theorem exists_smul_eq_piConj_quadratic (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (h4 : D % 4 = 0) (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :
    ∃ I : (FractionalIdeal (toSubalgebra D hD)⁰ (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ,
      I • (⟦φ⟧ : EmbClass _ _ hurwitz) = ⟦piConj φ⟧ := by
  have := isDedekindDomain D hD hfund
  obtain ⟨d, hd⟩ : ∃ d, D = 4 * d := ⟨D / 4, by omega⟩
  have hd' := hfund.2.1 d hd
  have hdneg : d < 0 := by omega
  have hd23 : d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hd23 with h2 | h3
  · exact exists_smul_eq_piConj φ (mem_one_of_mem D hD (sqrt_mem D hD hd)) (sqrt_mul_self D hd)
      (by omega) (by nlinarith)
  · exact exists_smul_eq_piConj φ (mem_one_of_mem D hD (one_add_sqrt_mem D hD hd))
      (one_add_sqrt_mul_self D hd) (by omega) (by nlinarith)

/-- **Two orbits when `D ≡ 5 (mod 8)`** (`2` inert). -/
theorem card_orbits_inert (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D) (h8 : D % 8 = 5)
    (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :
    Nat.card (Orbits D hD) = 2 :=
  card_orbits_eq_two φ (fun ψ => orbit_cover_quadratic D hD hD0 hfund φ ψ)
    (smul_ne_piConj_quadratic D hD hD0 hfund (by omega) φ)

/-- **One orbit when `D ≡ 0 (mod 4)`** (`2` ramified). -/
theorem card_orbits_ramified (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D) (h4 : D % 4 = 0)
    (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :
    Nat.card (Orbits D hD) = 1 := by
  refine card_orbits_eq_one φ fun ψ => ?_
  obtain ⟨I, hI | hI⟩ := orbit_cover_quadratic D hD hD0 hfund φ ψ
  · exact ⟨I, hI⟩
  · obtain ⟨J, hJ⟩ := exists_smul_eq_piConj_quadratic D hD hD0 hfund h4 φ
    exact ⟨I * J, by rw [hI, ← hJ, mul_smul]⟩

/-- **Eichler's count at `2`**: given one optimal embedding `O_D → 𝒪` (`D < 0` fundamental), the
`Pic(O_D)`-orbits on `𝒪ˣ`-classes number `1 − (D/2)`, with `(D/2) = χ₈(D)` the Kronecker
symbol. -/
theorem card_orbits (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :
    (Nat.card (Orbits D hD) : ℤ) = 1 - ZMod.χ₈ D := by
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  rcases hfund.1 with h4 | h4
  · rw [card_orbits_ramified D hD hD0 hfund h4 φ]
    split_ifs <;> omega
  · have h8 : D % 8 = 1 ∨ D % 8 = 5 := by omega
    rcases h8 with h8 | h8
    · exact ((isEmpty_emb_split D hD hD0 h8).false φ).elim
    · rw [card_orbits_inert D hD hD0 hfund h8 φ]
      split_ifs <;> omega

end Count

end TauTrack.HurwitzQuaternions.HurwitzOrbitsQuadratic
