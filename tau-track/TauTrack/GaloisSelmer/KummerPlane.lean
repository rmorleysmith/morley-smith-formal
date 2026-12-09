module

public import TauTrack.GaloisSelmer.RibetSelmerOrder
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# The `ω⁻³` plane by Kummer classes (S74 §3i)

For `5.4.a.a` mod `13` and `11.4.a.a` mod `61` the Ribet side `ω³` has `#H¹ = ℓ`, while the
other side `ω⁻³ = ω^{ℓ-3}` was only bounded, `#H¹(G_{ℚ,S}, κ(ω⁻³)) ≤ ℓ²`. Here that bound is met:
two explicit `S`-units of `ℚ(μ_ℓ)`, projected to the `ω⁴`-eigenspace, give two independent Kummer
classes, so

* `natCard_H1_five_four_nine`: `#H¹(G_{ℚ,{5,13}}, κ(ω⁹)) = 13²`;
* `natCard_H1_eleven_four_fiftySeven`: `#H¹(G_{ℚ,{11,61}}, κ(ω⁵⁷)) = 61²`.

## The construction

* **Kummer cocycle.** For `X` with `X^ℓ = W ∈ F₀ = ℚ(μ_ℓ)`, the map `n ↦ dlog_ζ(nX/X)` is a
  homomorphism on `N₀ = Gal(Ω/F₀)`. If `W` lies in the `ω^a`-eigenspace modulo `ℓ`-th powers, it is
  `ω^j`-equivariant for `a + j = ℓ` (`kummerLog_conj_of_eigen`).
* **Extension without a splitting.** An equivariant homomorphism on a normal subgroup with cyclic
  quotient extends to a cocycle on the whole group along powers of one element `g₁`, here
  `g₁ = g₀^ℓ` with `ω(g₀)` a generator of `(ℤ/ℓ)ˣ` (`extendCocycle_mul`); no Schur–Zassenhaus.
* **Descent to `G_S`.** `F₀(X)/F₀` is unramified outside `S` when `W` is an `S`-unit (TauCeti's
  Kummer criterion on the upper layer, `IsUnramifiedAt.comp` for the tower), so the cocycle factors
  through `G_{ℚ,S}` (`exists_Z1_of_cocycle`).
* **Eigen-projection.** `kummerW ℓ a P ζ = ∏_c P(ζ^c)^{c^{-a}}` lies in the `ω^a`-eigenspace
  (`kummerW_eigen`); it is an `S`-unit when `P` has a cofactor `B` with `P(x) B(x) = N` at every
  primitive root, `N` an `S`-integer.
* **Independence at test primes.** If `y^ℓ = W₁^A W₂^B` in `𝓞 F₀`, reduce along `ζ ↦ r ∈ 𝔽_p` with
  `ℓ m = p − 1`: `(w₁^m)^A (w₂^m)^B = 1`. A prime where `w₁^m = 1 ≠ w₂^m` forces `ℓ ∣ B`, and one
  with the roles swapped forces `ℓ ∣ A` (`pow_mul_pow_eq_one_of_testPrime`, evaluated by `decide`).
* **Count.** Two classes independent on the image of `N₀` span `ℓ²` elements of `H¹`
  (`le_natCard_H1_of_independent`).

## The data (`a = 4`)

* `ℓ = 13`: `1 + ζ` (a cyclotomic unit) and `π = 2 + ζ² + ζ³ + ζ¹⁰ + ζ¹¹ = 2 + η`, `η` the Gauss
  period of `{±1, ±5} ⊂ (ℤ/13)ˣ` at `2`; `π` lies in the cubic subfield and divides `5`.
  Test primes `131` (`ζ ↦ 107`) and `859` (`ζ ↦ 773`).
* `ℓ = 61`: `1 + ζ` and `η₀ − 1 = ζ + ζ¹¹ + ζ⁵⁰ + ζ⁶⁰ − 1`, `η₀` the Gauss period of
  `⟨11⟩ = {±1, ±11} ⊂ (ℤ/61)ˣ`; it lies in the degree-`15` subfield and divides `11`.
  Test primes `8053` (`ζ ↦ 6694`) and `6833` (`ζ ↦ 1917`).

In both cases the second unit sits above the prime `q ∈ S` other than `ℓ`, which splits in the
subfield cut out by `{±1, ±q}`; this is where the second dimension of the plane comes from.
-/

@[expose] public section

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain
  IsCyclotomicExtension.Rat
open scoped Pointwise IntermediateField

namespace TauTrack.GaloisSelmer

/-! ## Extending an equivariant homomorphism to a cocycle -/

section CocycleExtension

variable {G : Type*} [Group G] {κ : Type*} [CommRing κ] {ψ : G →* κ} {N : Subgroup G}
  {f : G → κ} {g₁ : G}

/-- **The extension of `f` from `N` to `G`.** If every `g` has some `g g₁^i ∈ N`, put
`z(g) = f(g g₁^i)`. -/
noncomputable def extendCocycle (f : G → κ) (hgen : ∀ g, ∃ i : ℤ, g * g₁ ^ i ∈ N) (g : G) : κ :=
  f (g * g₁ ^ (hgen g).choose)

variable (hadd : ∀ n ∈ N, ∀ m ∈ N, f (n * m) = f n + f m)
  (htors : ∀ d : ℤ, g₁ ^ d ∈ N → f (g₁ ^ d) = 0)

include hadd htors in
/-- `z(g) = f(g g₁^i)` for **any** `i` with `g g₁^i ∈ N`. -/
theorem extendCocycle_eq (hgen : ∀ g, ∃ i : ℤ, g * g₁ ^ i ∈ N) {g : G} {i : ℤ}
    (hi : g * g₁ ^ i ∈ N) : extendCocycle f hgen g = f (g * g₁ ^ i) := by
  have h₀ := (hgen g).choose_spec
  set i₀ := (hgen g).choose
  have hd : g₁ ^ (i - i₀) ∈ N := by
    have : g₁ ^ (i - i₀) = (g * g₁ ^ i₀)⁻¹ * (g * g₁ ^ i) := by
      rw [zpow_sub]; group
    rw [this]
    exact N.mul_mem (N.inv_mem h₀) hi
  have : g * g₁ ^ i = g * g₁ ^ i₀ * g₁ ^ (i - i₀) := by
    rw [mul_assoc, ← zpow_add, add_sub_cancel]
  rw [extendCocycle, this, hadd _ h₀ _ hd, htors _ hd, add_zero]

include hadd htors in
/-- `z` extends `f`. -/
theorem extendCocycle_of_mem (hgen : ∀ g, ∃ i : ℤ, g * g₁ ^ i ∈ N) {n : G} (hn : n ∈ N) :
    extendCocycle f hgen n = f n := by
  rw [extendCocycle_eq hadd htors hgen (i := 0) (by simpa using hn), zpow_zero, mul_one]

include hadd htors in
/-- **`z` is a cocycle**, when `N` is normal, `ψ` is trivial on `N` and `f` is `ψ`-equivariant. -/
theorem extendCocycle_mul [N.Normal] (hψN : ∀ n ∈ N, ψ n = 1)
    (hconj : ∀ g, ∀ n ∈ N, f (g * n * g⁻¹) = ψ g * f n)
    (hgen : ∀ g, ∃ i : ℤ, g * g₁ ^ i ∈ N) (g h : G) :
    extendCocycle f hgen (g * h) = extendCocycle f hgen g + ψ g * extendCocycle f hgen h := by
  obtain ⟨i, hi⟩ := hgen g
  obtain ⟨j, hj⟩ := hgen h
  have hc : g₁ ^ (-i) * (h * g₁ ^ j) * (g₁ ^ (-i))⁻¹ ∈ N :=
    (inferInstance : N.Normal).conj_mem _ hj _
  have hgh : g * h * g₁ ^ (i + j) = (g * g₁ ^ i) * (g₁ ^ (-i) * (h * g₁ ^ j) * (g₁ ^ (-i))⁻¹) := by
    rw [zpow_neg, inv_inv, zpow_add]
    group
  have hψg : ψ g = ψ (g₁ ^ (-i)) := by
    have : g = (g * g₁ ^ i) * g₁ ^ (-i) := by group
    conv_lhs => rw [this]
    rw [map_mul, hψN _ hi, one_mul]
  rw [extendCocycle_eq hadd htors hgen (hgh ▸ N.mul_mem hi hc), hgh, hadd _ hi _ hc,
    extendCocycle_eq hadd htors hgen hi, extendCocycle_eq hadd htors hgen hj, hconj _ _ hj, hψg]

end CocycleExtension

/-! ## Discrete logarithms in `μ_ℓ` -/

section DLog

variable {R : Type*} [CommRing R] [IsDomain R] {ℓ : ℕ} {ζ : R}

open Classical in
/-- **The discrete logarithm** of `μ` to base `ζ`, in `ℤ/ℓ`; zero off the powers of `ζ`. -/
noncomputable def kdlog (ℓ : ℕ) (ζ μ : R) : ZMod ℓ :=
  if h : ∃ i : ℕ, ζ ^ i = μ then (h.choose : ZMod ℓ) else 0

variable [NeZero ℓ] (hζ : IsPrimitiveRoot ζ ℓ)
include hζ

omit [IsDomain R] in
theorem kdlog_pow (i : ℕ) : kdlog ℓ ζ (ζ ^ i) = i := by
  have h : ∃ k : ℕ, ζ ^ k = ζ ^ i := ⟨i, rfl⟩
  rw [kdlog, dite_eq_left h, ZMod.natCast_eq_natCast_iff]
  have := h.choose_spec
  rwa [(hζ.isOfFinOrder (NeZero.ne ℓ)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at this

theorem kdlog_mul {μ ν : R} (hμ : μ ^ ℓ = 1) (hν : ν ^ ℓ = 1) :
    kdlog ℓ ζ (μ * ν) = kdlog ℓ ζ μ + kdlog ℓ ζ ν := by
  obtain ⟨a, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
  obtain ⟨b, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hν
  rw [← pow_add, kdlog_pow hζ, kdlog_pow hζ, kdlog_pow hζ, Nat.cast_add]

theorem kdlog_pow_of {μ : R} (hμ : μ ^ ℓ = 1) (k : ℕ) :
    kdlog ℓ ζ (μ ^ k) = k * kdlog ℓ ζ μ := by
  obtain ⟨a, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
  rw [← pow_mul, kdlog_pow hζ, kdlog_pow hζ, Nat.cast_mul, mul_comm]

omit [IsDomain R] in
theorem kdlog_one : kdlog ℓ ζ 1 = 0 := by
  simpa using kdlog_pow hζ 0

theorem kdlog_eq_zero_iff {μ : R} (hμ : μ ^ ℓ = 1) : kdlog ℓ ζ μ = 0 ↔ μ = 1 := by
  obtain ⟨a, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
  rw [kdlog_pow hζ, ZMod.natCast_eq_zero_iff, hζ.pow_eq_one_iff_dvd]

end DLog

/-! ## Kummer maps on `Gal(ℚˢ/ℚ(μ_ℓ))` -/

section Kummer

local notation "Ω" => SeparableClosure ℚ

/-- **The Kummer map of `X`**: `h ↦ log_ζ (h X / X)`. On `Gal(ℚˢ/F₀)` it is a homomorphism as
soon as `X^ℓ ∈ F₀ = ℚ(μ_ℓ)` (`kummerLog_mul`). -/
noncomputable def kummerLog (ℓ : ℕ) (ζ X : Ω) (h : AbsoluteGaloisGroup ℚ) : ZMod ℓ :=
  kdlog ℓ ζ (h X / X)

variable {ℓ : ℕ} [NeZero ℓ] {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {ℓ} ℚ F₀]
  {ζ : Ω} {X : Ω}

theorem apply_eq_self_of_mem_fixingSubgroup {n : AbsoluteGaloisGroup ℚ}
    (hn : n ∈ F₀.fixingSubgroup) {y : Ω} (hy : y ∈ F₀) : n y = y :=
  (IntermediateField.mem_fixingSubgroup_iff F₀ n).1 hn y hy

theorem apply_mem_of_normal [Normal ℚ F₀] (g : AbsoluteGaloisGroup ℚ) {y : Ω} (hy : y ∈ F₀) :
    g y ∈ F₀ :=
  IntermediateField.normal_iff_forall_map_le'.1 inferInstance g ⟨y, hy, rfl⟩

omit [NeZero ℓ] [IsCyclotomicExtension {ℓ} ℚ F₀] in
theorem kummer_ratio_pow_eq_one (hX : X ≠ 0) (hXF : X ^ ℓ ∈ F₀) {n : AbsoluteGaloisGroup ℚ}
    (hn : n ∈ F₀.fixingSubgroup) : (n X / X) ^ ℓ = 1 := by
  rw [div_pow, ← map_pow, apply_eq_self_of_mem_fixingSubgroup hn hXF,
    div_self (pow_ne_zero _ hX)]

variable (hζ : IsPrimitiveRoot ζ ℓ)
include hζ

/-- **The Kummer map is a homomorphism** on `Gal(ℚˢ/F₀)`. -/
theorem kummerLog_mul (hX : X ≠ 0) (hXF : X ^ ℓ ∈ F₀) {n m : AbsoluteGaloisGroup ℚ}
    (hn : n ∈ F₀.fixingSubgroup) (hm : m ∈ F₀.fixingSubgroup) :
    kummerLog ℓ ζ X (n * m) = kummerLog ℓ ζ X n + kummerLog ℓ ζ X m := by
  have hμ := kummer_ratio_pow_eq_one hX hXF hm
  have hμF : m X / X ∈ F₀ := mem_of_pow_eq_one F₀ hμ
  have key : (n * m) X = n X * (m X / X) := by
    rw [AlgEquiv.mul_apply]
    conv_lhs => rw [show m X = X * (m X / X) by field_simp]
    rw [map_mul, apply_eq_self_of_mem_fixingSubgroup hn hμF]
  have : (n * m) X / X = (n X / X) * (m X / X) := by rw [key]; ring
  rw [kummerLog, this, kdlog_mul hζ (kummer_ratio_pow_eq_one hX hXF hn) hμ]
  rfl

omit [IsCyclotomicExtension {ℓ} ℚ F₀] in
/-- **Conjugation twists the Kummer map by `ω`**: `K_X(g n g⁻¹) = ω(g) K_{g⁻¹X}(n)`. -/
theorem kummerLog_conj [Normal ℚ F₀] (hX : X ≠ 0) (hXF : X ^ ℓ ∈ F₀) (g : AbsoluteGaloisGroup ℚ)
    {n : AbsoluteGaloisGroup ℚ} (hn : n ∈ F₀.fixingSubgroup) :
    kummerLog ℓ ζ X (g * n * g⁻¹) =
      (cycloCharMod ℚ ℓ g : ZMod ℓ) * kummerLog ℓ ζ (g⁻¹ X) n := by
  set Y := g⁻¹ X with hY
  have hY0 : Y ≠ 0 := by simpa [hY] using hX
  have hYF : Y ^ ℓ ∈ F₀ := by rw [hY, ← map_pow]; exact apply_mem_of_normal _ hXF
  have hμ := kummer_ratio_pow_eq_one hY0 hYF hn
  have hgY : g Y = X := by rw [hY, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have key : (g * n * g⁻¹) X / X = (n Y / Y) ^ (cycloCharMod ℚ ℓ g : ZMod ℓ).val := by
    have h1 : (g * n * g⁻¹) X = g (n Y) := by simp only [AlgEquiv.mul_apply, hY]
    have h2 : n Y = Y * (n Y / Y) := by field_simp
    rw [h1, h2, map_mul, hgY, apply_eq_pow_cycloCharMod ℚ ℓ g hμ]
    field_simp
  rw [kummerLog, key, kdlog_pow_of hζ hμ, ZMod.natCast_zmod_val]
  rfl

/-- **An eigen-radical**: if `σ(X^ℓ) γ^ℓ = (X^ℓ)^E` with `γ ∈ F₀`, then `K_{σX} = E · K_X`
on `Gal(ℚˢ/F₀)`. -/
theorem kummerLog_apply_of_eigen (hX : X ≠ 0) (hXF : X ^ ℓ ∈ F₀) (σ : AbsoluteGaloisGroup ℚ)
    {γ : Ω} (hγ : γ ∈ F₀) {E : ℕ} (hE : σ (X ^ ℓ) * γ ^ ℓ = (X ^ ℓ) ^ E)
    {n : AbsoluteGaloisGroup ℚ} (hn : n ∈ F₀.fixingSubgroup) :
    kummerLog ℓ ζ (σ X) n = E * kummerLog ℓ ζ X n := by
  have hXE : X ^ E ≠ 0 := pow_ne_zero _ hX
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne ℓ), mul_zero, eq_comm] at hE
    exact pow_ne_zero _ (pow_ne_zero _ hX) hE
  have hσX : σ X ≠ 0 := by simpa using hX
  set Z := σ X * γ / X ^ E with hZ
  have hZpow : Z ^ ℓ = 1 := by
    rw [hZ, div_pow, mul_pow, ← map_pow, hE, ← pow_mul, ← pow_mul, mul_comm ℓ E,
      div_self (pow_ne_zero _ hX)]
  have hZF : Z ∈ F₀ := mem_of_pow_eq_one F₀ hZpow
  have hσ : σ X = Z * X ^ E / γ := by rw [hZ]; field_simp
  have hnZ := apply_eq_self_of_mem_fixingSubgroup hn hZF
  have hnγ := apply_eq_self_of_mem_fixingSubgroup hn hγ
  have key : n (σ X) / σ X = (n X / X) ^ E := by
    rw [hσ, map_div₀, map_mul, map_pow, hnZ, hnγ]
    have hZ0 : Z ≠ 0 := by
      rintro h; rw [h, zero_pow (NeZero.ne ℓ)] at hZpow; exact zero_ne_one hZpow
    rw [div_pow]
    field_simp
  rw [kummerLog, key, kdlog_pow_of hζ (kummer_ratio_pow_eq_one hX hXF hn)]
  rfl

end Kummer

/-! ## The Kummer cocycle on `G_ℚ` -/

section KummerCocycle

local notation "Ω" => SeparableClosure ℚ

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero ℓ] {F₀ : IntermediateField ℚ Ω}
  [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀]

/-- `Gal(ℚˢ/ℚ(μ_ℓ))` is the kernel of `ω`. -/
theorem mem_fixingSubgroup_iff_cycloCharMod {g : AbsoluteGaloisGroup ℚ} :
    g ∈ F₀.fixingSubgroup ↔ cycloCharMod ℚ ℓ g = 1 := by
  constructor
  · intro hg
    refine Units.ext ?_
    rw [cycloCharMod_eq_of_forall (m := 1) fun x hx ↦ ?_, Nat.cast_one, Units.val_one]
    rw [pow_one]
    exact apply_eq_self_of_mem_fixingSubgroup hg (mem_of_pow_eq_one F₀ hx)
  · intro hg
    rw [cycloCharMod_eq_galEquivZMod F₀] at hg
    have : g.restrictNormal F₀ = 1 := (galEquivZMod ℓ F₀).injective (hg.trans (map_one _).symm)
    exact (IntermediateField.mem_fixingSubgroup_iff F₀ g).2
      ((AlgEquiv.restrictNormal_eq_one_iff F₀ g).1 this)

omit [NeZero ℓ] in
theorem units_zmod_pow_self (u : (ZMod ℓ)ˣ) : u ^ ℓ = u := by
  have h1 := ZMod.units_pow_card_sub_one_eq_one ℓ u
  calc u ^ ℓ = u ^ (ℓ - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hℓ.out.one_lt.le]
    _ = u := by rw [h1, one_mul]

omit [NeZero ℓ] in
theorem units_zmod_mul_inv_pow {a j : ℕ} (haj : a + j = ℓ) (u : (ZMod ℓ)ˣ) :
    u * u⁻¹ ^ a = u ^ j := by
  have h : u ^ j * u ^ a = u := by rw [← pow_add, add_comm, haj, units_zmod_pow_self]
  calc u * u⁻¹ ^ a = u ^ j * u ^ a * (u ^ a)⁻¹ := by rw [h, inv_pow]
    _ = u ^ j := mul_inv_cancel_right _ _

variable {ζ X : Ω} (hζ : IsPrimitiveRoot ζ ℓ) (hX : X ≠ 0) (hXF : X ^ ℓ ∈ F₀) {a j : ℕ}
  (haj : a + j = ℓ)
  (heig : ∀ σ : AbsoluteGaloisGroup ℚ, ∃ γ ∈ F₀,
    σ (X ^ ℓ) * γ ^ ℓ = (X ^ ℓ) ^ ((cycloCharMod ℚ ℓ σ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val)
include hζ hX hXF haj heig

omit [NumberField F₀] in
/-- **An `ω^a`-eigen radical has an `ω^{1−a}`-equivariant Kummer map**:
`K_X(g n g⁻¹) = ω(g)^j K_X(n)` with `a + j = ℓ`. -/
theorem kummerLog_conj_of_eigen (g : AbsoluteGaloisGroup ℚ) {n : AbsoluteGaloisGroup ℚ}
    (hn : n ∈ F₀.fixingSubgroup) :
    kummerLog ℓ ζ X (g * n * g⁻¹) =
      ((cycloCharMod ℚ ℓ g ^ j : (ZMod ℓ)ˣ) : ZMod ℓ) * kummerLog ℓ ζ X n := by
  obtain ⟨γ, hγ, hE⟩ := heig g⁻¹
  rw [kummerLog_conj hζ hX hXF g hn, kummerLog_apply_of_eigen hζ hX hXF g⁻¹ hγ hE hn,
    ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul, map_inv,
    units_zmod_mul_inv_pow haj]

/-- **The Kummer cocycle.** The `ω^j`-equivariant homomorphism `K_X` on `Gal(ℚˢ/ℚ(μ_ℓ))` extends
to a locally constant cocycle of `G_ℚ` with coefficients `κ(ω^j)`. -/
theorem exists_kummerCocycle (κ : Type) [Field κ] [CharP κ ℓ] :
    ∃ z : AbsoluteGaloisGroup ℚ → κ, (∀ g h, z (g * h) = z g + cycloPow ℚ ℓ κ j g * z h) ∧
      (∀ n ∈ F₀.fixingSubgroup, z n = ZMod.castHom (dvd_refl ℓ) κ (kummerLog ℓ ζ X n)) ∧
      IsLocallyConstant z := by
  classical
  set φ := ZMod.castHom (dvd_refl ℓ) κ
  set f : AbsoluteGaloisGroup ℚ → κ := fun h ↦ φ (kummerLog ℓ ζ X h) with hf
  set N := F₀.fixingSubgroup
  have : N.Normal := (InfiniteGalois.normal_iff_isGalois F₀).2 inferInstance
  obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  obtain ⟨g₀, hg₀⟩ := cycloCharMod_surjective (Kv := ℚ) (ℓ := ℓ)
    (Polynomial.cyclotomic.irreducible_rat hℓ.out.pos) u₀
  have hω1 : cycloCharMod ℚ ℓ (g₀ ^ ℓ) = u₀ := by rw [map_pow, hg₀, units_zmod_pow_self]
  have hadd : ∀ n ∈ N, ∀ m ∈ N, f (n * m) = f n + f m := fun n hn m hm ↦ by
    simp only [f, kummerLog_mul hζ hX hXF hn hm, map_add]
  have hpowf : ∀ n ∈ N, ∀ k : ℕ, f (n ^ k) = k * f n := by
    intro n hn k
    induction k with
    | zero => simp [f, kummerLog, kdlog_one hζ, div_self hX]
    | succ k ih =>
      rw [pow_succ, hadd _ (pow_mem hn k) _ hn, ih]
      push_cast
      ring
  have htors : ∀ d : ℤ, (g₀ ^ ℓ) ^ d ∈ N → f ((g₀ ^ ℓ) ^ d) = 0 := by
    intro d hd
    have h0 : g₀ ^ d ∈ N := by
      rw [mem_fixingSubgroup_iff_cycloCharMod (ℓ := ℓ)] at hd ⊢
      rwa [map_zpow, hω1, ← hg₀, ← map_zpow] at hd
    have : (g₀ ^ ℓ) ^ d = (g₀ ^ d) ^ ℓ := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
    rw [this, hpowf _ h0, CharP.cast_eq_zero, zero_mul]
  have hgen : ∀ g, ∃ i : ℤ, g * (g₀ ^ ℓ) ^ i ∈ N := by
    intro g
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hu₀ (cycloCharMod ℚ ℓ g)⁻¹)
    refine ⟨i, ?_⟩
    rw [mem_fixingSubgroup_iff_cycloCharMod (ℓ := ℓ), map_mul, map_zpow, hω1, hi, mul_inv_cancel]
  have hψN : ∀ n ∈ N, cycloPow ℚ ℓ κ j n = 1 := by
    intro n hn
    rw [cycloPow_apply, cycloCharIn_apply, (mem_fixingSubgroup_iff_cycloCharMod (ℓ := ℓ)).1 hn]
    simp
  have hconj : ∀ g, ∀ n ∈ N, f (g * n * g⁻¹) = cycloPow ℚ ℓ κ j g * f n := by
    intro g n hn
    simp only [f, kummerLog_conj_of_eigen hζ hX hXF haj heig g hn, map_mul]
    congr 1
    rw [cycloPow_apply, cycloCharIn_apply, Units.val_pow_eq_pow_val, map_pow]
    simp [φ]
  refine ⟨extendCocycle f hgen, extendCocycle_mul hadd htors hψN hconj hgen,
    fun n hn ↦ extendCocycle_of_mem hadd htors hgen hn, ?_⟩
  -- locally constant: constant on cosets of `N ∩ Gal(ℚˢ/ℚ(X))`
  have hXint : IsIntegral ℚ X := Algebra.IsIntegral.isIntegral X
  have : FiniteDimensional ℚ ℚ⟮X⟯ := IntermediateField.adjoin.finiteDimensional hXint
  let U : Subgroup (AbsoluteGaloisGroup ℚ) := N ⊓ (ℚ⟮X⟯).fixingSubgroup
  have hU : IsOpen (U : Set (AbsoluteGaloisGroup ℚ)) :=
    F₀.fixingSubgroup_isOpen.inter (ℚ⟮X⟯).fixingSubgroup_isOpen
  have hzU : ∀ u ∈ U, extendCocycle f hgen u = 0 := by
    rintro u ⟨huN, huX⟩
    rw [extendCocycle_of_mem hadd htors hgen huN]
    have : u X = X := (IntermediateField.mem_fixingSubgroup_iff _ u).1 huX X
      (IntermediateField.mem_adjoin_simple_self ℚ X)
    simp [f, kummerLog, this, div_self hX, kdlog_one hζ]
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨g • (U : Set (AbsoluteGaloisGroup ℚ)), hU.leftCoset g, ⟨1, U.one_mem, by simp⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  show extendCocycle f hgen (g * u) = extendCocycle f hgen g
  rw [extendCocycle_mul hadd htors hψN hconj hgen, hzU u hu, mul_zero, add_zero]

end KummerCocycle

section KummerProduct

local notation "Ω" => SeparableClosure ℚ

variable {ℓ : ℕ} [NeZero ℓ] {F₀ : IntermediateField ℚ Ω} {ζ : Ω} (hζ : IsPrimitiveRoot ζ ℓ)
include hζ

/-- `K_{X₁^A X₂^B} = A K_{X₁} + B K_{X₂}` on `Gal(ℚˢ/F₀)`. -/
theorem kummerLog_mul_pow {X₁ X₂ : Ω} (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0) (hF₁ : X₁ ^ ℓ ∈ F₀)
    (hF₂ : X₂ ^ ℓ ∈ F₀) {n : AbsoluteGaloisGroup ℚ} (hn : n ∈ F₀.fixingSubgroup) (A B : ℕ) :
    kummerLog ℓ ζ (X₁ ^ A * X₂ ^ B) n = A * kummerLog ℓ ζ X₁ n + B * kummerLog ℓ ζ X₂ n := by
  have h1 := kummer_ratio_pow_eq_one hX₁ hF₁ hn
  have h2 := kummer_ratio_pow_eq_one hX₂ hF₂ hn
  have hp : ∀ {μ : Ω} (k : ℕ), μ ^ ℓ = 1 → (μ ^ k) ^ ℓ = 1 := fun k h ↦ by
    rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  have key : n (X₁ ^ A * X₂ ^ B) / (X₁ ^ A * X₂ ^ B) = (n X₁ / X₁) ^ A * (n X₂ / X₂) ^ B := by
    rw [map_mul, map_pow, map_pow, div_pow, div_pow, mul_div_mul_comm]
  rw [kummerLog, key, kdlog_mul hζ (hp A h1) (hp B h2), kdlog_pow_of hζ h1, kdlog_pow_of hζ h2]
  rfl

end KummerProduct

/-! ## Descent to `G_{ℚ,S}` and the count -/

section Descent

local notation "Ω" => SeparableClosure ℚ

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {κ : Type} [Field κ]

/-- A function on `G_ℚ` read on `G_{ℚ,S}` through a section of the restriction. -/
noncomputable def descendS (z : AbsoluteGaloisGroup ℚ → κ) : G_S → κ :=
  fun γ ↦ z (Function.surjInv (restrictionS_surjective ℚ Ω S) γ)

variable {S} {ψ₀ : AbsoluteGaloisGroup ℚ →* κ} {z : AbsoluteGaloisGroup ℚ → κ}
  (hz : ∀ g h, z (g * h) = z g + ψ₀ g * z h)
  (hH : ∀ h ∈ (maxUnramifiedOutside ℚ Ω S).fixingSubgroup, z h = 0)
include hz hH

/-- A cocycle killed by `Gal(ℚˢ/ℚ_S)` is constant on the fibres of the restriction. -/
theorem descendS_restrictionS (g : AbsoluteGaloisGroup ℚ) :
    descendS S z (restrictionS ℚ Ω S g) = z g := by
  set g' := Function.surjInv (restrictionS_surjective ℚ Ω S) (restrictionS ℚ Ω S g)
  have h1 : restrictionS ℚ Ω S g' = restrictionS ℚ Ω S g :=
    Function.surjInv_eq (restrictionS_surjective ℚ Ω S) _
  have h2 : g'⁻¹ * g ∈ (maxUnramifiedOutside ℚ Ω S).fixingSubgroup := by
    rw [← restrictionS_eq_one_iff ℚ Ω S, map_mul, map_inv, h1, inv_mul_cancel]
  show z g' = z g
  calc z g' = z (g' * (g'⁻¹ * g)) := by rw [hz, hH _ h2, mul_zero, add_zero]
    _ = z g := by rw [mul_inv_cancel_left]

/-- **The descended cocycle.** A locally constant cocycle of `G_ℚ` with coefficients `κ(ψ₀)`,
killed by `Gal(ℚˢ/ℚ_S)`, is the inflation of a continuous cocycle of `G_{ℚ,S}`. -/
theorem exists_Z1_of_cocycle {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = ψ₀ g) (hlc : IsLocallyConstant z) :
    ∃ c : Z1 G_S (CharMod ψ), ∀ g, (c : G_S → CharMod ψ) (restrictionS ℚ Ω S g) = z g := by
  have hres := descendS_restrictionS hz hH
  have hlc' : IsLocallyConstant (CharMod.ofFun ψ (descendS S z)) := by
    intro s
    rw [← (isQuotientMap_restrictionS ℚ Ω S).isOpen_preimage]
    convert hlc s using 1
    ext g
    show descendS S z _ ∈ s ↔ z g ∈ s
    rw [hres]
  refine ⟨⟨CharMod.ofFun ψ (descendS S z), mem_Z1_iff.2 ⟨hlc'.continuous, fun γ δ ↦ ?_⟩⟩,
    hres⟩
  obtain ⟨g, rfl⟩ := restrictionS_surjective ℚ Ω S γ
  obtain ⟨h, rfl⟩ := restrictionS_surjective ℚ Ω S δ
  rw [CharMod.smul_def]
  show descendS S z _ = ψ _ * descendS S z _ + descendS S z _
  rw [← map_mul, hres, hres, hres, hψ, hz, add_comm]

end Descent

section Count

theorem eq_of_dvd_add_sub {ℓ a a' : ℕ} (ha : a < ℓ) (ha' : a' < ℓ) (h : ℓ ∣ a + (ℓ - a')) :
    a = a' := by
  obtain ⟨k, hk⟩ := h
  rcases k with _ | _ | k
  · omega
  · omega
  · have : ℓ * (k + 1 + 1) ≥ 2 * ℓ := by nlinarith
    omega

variable {G : Type} [Group G] [TopologicalSpace G] {κ : Type} [Field κ]
  {ℓ : ℕ} [CharP κ ℓ] {ψ : G →* κ} [ContinuousSMul G (CharMod ψ)]

/-- **Two independent cocycles give `ℓ²` classes.** If no combination `A c₁ + B c₂` with
`ℓ ∤ A` or `ℓ ∤ B` vanishes on a set where `ψ = 1`, then `H¹` has at least `ℓ²` elements. -/
theorem le_natCard_H1_of_independent [Finite (H1 G (CharMod ψ))] (c₁ c₂ : Z1 G (CharMod ψ))
    (T : Set G) (hT : ∀ γ ∈ T, ψ γ = 1)
    (hind : ∀ A B : ℕ, (∀ γ ∈ T, (A : κ) * (show κ from (c₁ : G → CharMod ψ) γ) +
      (B : κ) * (show κ from (c₂ : G → CharMod ψ) γ) = 0) → ℓ ∣ A ∧ ℓ ∣ B) :
    ℓ ^ 2 ≤ Nat.card (H1 G (CharMod ψ)) := by
  let F : Fin ℓ × Fin ℓ → H1 G (CharMod ψ) :=
    fun p ↦ H1pi G (CharMod ψ) ((p.1 : ℕ) • c₁ + (p.2 : ℕ) • c₂)
  have hF : Function.Injective F := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h0 : H1pi G (CharMod ψ) (((a : ℕ) • c₁ + (b : ℕ) • c₂) -
        ((a' : ℕ) • c₁ + (b' : ℕ) • c₂)) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 h
    obtain ⟨x, hx⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 h0)
    have key : ∀ γ ∈ T, ((a + (ℓ - a') : ℕ) : κ) * (show κ from (c₁ : G → CharMod ψ) γ) +
        ((b + (ℓ - b') : ℕ) : κ) * (show κ from (c₂ : G → CharMod ψ) γ) = 0 := by
      intro γ hγ
      have e := hx γ
      rw [CharMod.smul_def, hT γ hγ, one_mul, sub_self] at e
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply] at e
      set u₁ : κ := (c₁ : G → CharMod ψ) γ
      set u₂ : κ := (c₂ : G → CharMod ψ) γ
      change (0 : κ) = ((a : ℕ) • u₁ + (b : ℕ) • u₂) - ((a' : ℕ) • u₁ + (b' : ℕ) • u₂) at e
      simp only [nsmul_eq_mul] at e
      rw [Nat.cast_add, Nat.cast_sub a'.isLt.le, Nat.cast_add, Nat.cast_sub b'.isLt.le,
        CharP.cast_eq_zero κ ℓ]
      linear_combination -e
    obtain ⟨hA, hB⟩ := hind _ _ key
    rw [Fin.ext (eq_of_dvd_add_sub a.isLt a'.isLt hA),
      Fin.ext (eq_of_dvd_add_sub b.isLt b'.isLt hB)]
  have := Nat.card_le_card_of_injective F hF
  simpa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, sq] using this

end Count

/-! ## Radicals of `S`-units: the tower `ℚ ⊆ F₀ ⊆ F₀(X)` -/

section Tower

local notation "Ω" => SeparableClosure ℚ

/-- **Unramified in a tower.** If `p` is unramified in `A`, and every prime of `A` over `p` is
unramified in `B`, then `p` is unramified in `B` (`Algebra.IsUnramifiedAt.comp`). -/
theorem isUnramifiedIn_of_tower {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] {p : Ideal R}
    (hA : Algebra.IsUnramifiedIn A p)
    (hB : ∀ P : Ideal A, P.IsPrime → P.LiesOver p → Algebra.IsUnramifiedIn B P) :
    Algebra.IsUnramifiedIn B p := by
  intro Q hQ hQp
  have hP : (Q.under A).IsPrime := Ideal.IsPrime.under A Q
  have hQP : Q.LiesOver (Q.under A) := ⟨rfl⟩
  have hPp : (Q.under A).LiesOver p := Ideal.LiesOver.tower_bot Q (Q.under A) p
  have h1 : Algebra.IsUnramifiedAt R (Q.under A) := hA _ hP hPp
  have h2 : Algebra.IsUnramifiedAt A Q := hB _ hP hPp Q hQ hQP
  exact Algebra.IsUnramifiedAt.comp (R := R) (Q.under A) Q

/-- **Radicals of `S`-units of `F₀` lie in `ℚ_S`.** If `F₀ ⊆ ℚ_S` and `Xⁿ = a ∈ F₀`, where `n` and
`a` are units at every prime of `F₀` above a place outside `S`, then `X ∈ ℚ_S`. The Kummer step is
TauCeti's over `F₀`; the descent to `ℚ` is `isUnramifiedIn_of_tower`. -/
theorem mem_maxUnramifiedOutside_of_pow_eq_tower {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    {F₀ : IntermediateField ℚ Ω} [NumberField F₀] (hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S)
    {X : Ω} {n : ℕ} (hn : n ≠ 0) {a : F₀} (hx : X ^ n = algebraMap F₀ Ω a)
    (h : ∀ v ∉ S, ∀ w : HeightOneSpectrum (𝓞 F₀), w.asIdeal.LiesOver v.asIdeal →
      (n : 𝓞 F₀) ∉ w.asIdeal ∧ w.valuation F₀ a = 1) :
    X ∈ maxUnramifiedOutside ℚ Ω S := by
  have hint : IsIntegral F₀ X :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (hx ▸ isIntegral_algebraMap)
  let E : IntermediateField F₀ Ω := F₀⟮X⟯
  have : FiniteDimensional F₀ E := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ E := Module.Finite.trans (F₀ : Type) E
  let L : IntermediateField ℚ Ω := E.restrictScalars ℚ
  let f : E ≃+* L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let e : E ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := f) fun q ↦ Subtype.ext (by
    show ((algebraMap ℚ E q : E) : Ω) = ((algebraMap ℚ L q : L) : Ω)
    rw [eq_ratCast, eq_ratCast]
    simp)
  have : FiniteDimensional ℚ L := e.toLinearEquiv.finiteDimensional
  have hXL : X ∈ L := IntermediateField.mem_adjoin_simple_self (F₀ : Type) X
  refine le_maxUnramifiedOutside (L := L) (fun v hv ↦ ?_) hXL
  refine ((NumberField.RingOfIntegers.mapAlgEquiv (k := ℚ) e).isUnramifiedIn_iff _).1 ?_
  refine isUnramifiedIn_of_tower (A := 𝓞 F₀) ?_ fun P hP hPv ↦ ?_
  · exact le_maxUnramifiedOutside_iff.1 hF₀S v hv
  · have hne : P ≠ ⊥ := by
      rintro rfl
      apply v.ne_bot
      rw [hPv.over]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
    let w : HeightOneSpectrum (𝓞 F₀) := ⟨P, hP, hne⟩
    exact TauCeti.NumberField.isUnramifiedIn_adjoin_simple_of_pow_eq_of_valuation_eq_one hx
      (h v hv w hPv).1 (h v hv w hPv).2

end Tower

/-! ## Explicit units and their `ω^a`-projections -/

section Units

/-- A sparse integer polynomial `∑ cᵢ x^{eᵢ}`, given as a list of pairs `(cᵢ, eᵢ)`. -/
def evalSparse {R : Type*} [CommRing R] (L : List (ℤ × ℕ)) (x : R) : R :=
  (L.map fun p ↦ (p.1 : R) * x ^ p.2).sum

theorem map_evalSparse {R R' F : Type*} [CommRing R] [CommRing R'] [FunLike F R R']
    [RingHomClass F R R'] (f : F) (L : List (ℤ × ℕ)) (x : R) :
    f (evalSparse L x) = evalSparse L (f x) := by
  induction L with
  | nil => simp [evalSparse]
  | cons p L ih =>
    simp only [evalSparse, List.map_cons, List.sum_cons, map_add, map_mul, map_intCast,
      map_pow] at ih ⊢
    rw [ih]

/-- **The `ω^a`-projection identity.** For `u : (ℤ/ℓ)ˣ → M` and `e(c) = (c^{−a}).val`,
`∏ u(dc)^{e(c)} · γ^ℓ = (∏ u(c)^{e(c)})^{(d^a).val}` with an explicit `γ`. -/
theorem prod_units_eigen {M : Type*} [CommMonoid M] {ℓ : ℕ} [NeZero ℓ] (a : ℕ)
    (u : (ZMod ℓ)ˣ → M) (d : (ZMod ℓ)ˣ) :
    (∏ c, u (d * c) ^ ((c⁻¹ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val) *
      (∏ c, u c ^ ((((d ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val *
        ((c⁻¹ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val) / ℓ)) ^ ℓ =
    (∏ c, u c ^ ((c⁻¹ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val) ^ ((d ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val := by
  set e : (ZMod ℓ)ˣ → ℕ := fun c ↦ ((c⁻¹ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val with he
  set D := ((d ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val with hD
  have hre : ∏ c, u (d * c) ^ e c = ∏ c, u c ^ e (d⁻¹ * c) :=
    Fintype.prod_equiv (Equiv.mulLeft d) _ _ fun c ↦ by simp
  rw [hre, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have hmod : e (d⁻¹ * c) = (D * e c) % ℓ := by
    rw [← ZMod.val_natCast, Nat.cast_mul, hD, he, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ← Units.val_mul]
    simp only [mul_inv_rev, inv_inv, mul_pow, mul_comm]
  rw [hmod, mul_comm (e c) D]
  exact Nat.mod_add_div' _ _

theorem evalSparse_mem {R S' : Type*} [CommRing R] [SetLike S' R] [SubringClass S' R] (s : S')
    {y : R} (hy : y ∈ s) (L : List (ℤ × ℕ)) : evalSparse L y ∈ s := by
  induction L with
  | nil => simp [evalSparse, zero_mem]
  | cons p L ih =>
    simp only [evalSparse, List.map_cons, List.sum_cons] at ih ⊢
    exact add_mem (mul_mem (intCast_mem s _) (pow_mem hy _)) ih

/-- **The `ω^a`-projection of the unit `P(t)`**: `∏_{c ∈ (ℤ/ℓ)ˣ} P(t^c)^{(c^{−a}).val}`. -/
def kummerW {R : Type*} [CommRing R] (ℓ : ℕ) [NeZero ℓ] (a : ℕ) (P : List (ℤ × ℕ)) (t : R) : R :=
  ∏ c : (ZMod ℓ)ˣ, evalSparse P (t ^ (c : ZMod ℓ).val) ^ ((c⁻¹ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val

theorem map_kummerW {R R' F : Type*} [CommRing R] [CommRing R'] [FunLike F R R']
    [RingHomClass F R R'] (f : F) (ℓ : ℕ) [NeZero ℓ] (a : ℕ) (P : List (ℤ × ℕ)) (t : R) :
    f (kummerW ℓ a P t) = kummerW ℓ a P (f t) := by
  simp only [kummerW, map_prod, map_pow, map_evalSparse]

end Units

section UnitsGalois

local notation "Ω" => SeparableClosure ℚ

/-- **The projection is an `ω^a`-eigenvector modulo `ℓ`-th powers**: for every `σ ∈ G_ℚ`,
`σ(W) γ^ℓ = W^{(ω(σ)^a).val}` with `γ ∈ ℚ(μ_ℓ)`. -/
theorem kummerW_eigen {F₀ : IntermediateField ℚ Ω} {ℓ : ℕ} [NeZero ℓ] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ ℓ) (hζF : ζ ∈ F₀) (a : ℕ) (P : List (ℤ × ℕ))
    (σ : AbsoluteGaloisGroup ℚ) : ∃ γ ∈ F₀, σ (kummerW ℓ a P ζ) * γ ^ ℓ =
      kummerW ℓ a P ζ ^ ((cycloCharMod ℚ ℓ σ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val := by
  set u : (ZMod ℓ)ˣ → Ω := fun c ↦ evalSparse P (ζ ^ (c : ZMod ℓ).val) with hu
  have hσu : ∀ c, σ (u c) = u (cycloCharMod ℚ ℓ σ * c) := by
    intro c
    rw [hu]
    simp only
    rw [map_evalSparse, map_pow, apply_eq_pow_cycloCharMod ℚ ℓ σ hζ.pow_eq_one, ← pow_mul,
      Units.val_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ.pow_eq_one]
  refine ⟨∏ c, u c ^ ((((cycloCharMod ℚ ℓ σ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val *
    ((c⁻¹ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val) / ℓ), prod_mem fun c _ ↦
      pow_mem (evalSparse_mem F₀ (pow_mem hζF _) P) _, ?_⟩
  have : σ (kummerW ℓ a P ζ) = ∏ c, u (cycloCharMod ℚ ℓ σ * c) ^
      ((c⁻¹ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val := by
    simp only [kummerW, map_prod, map_pow]
    exact Finset.prod_congr rfl fun c _ ↦ by rw [hσu]
  rw [this]
  exact prod_units_eigen a u _

end UnitsGalois

/-! ## The plane -/

section Plane

local notation "Ω" => SeparableClosure ℚ

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {S} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F₀ : IntermediateField ℚ Ω}
  [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀]

omit [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀] hℓ in
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 F₀) : algebraMap (𝓞 F₀) Ω x ∈ F₀ := by
  rw [IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ Ω]
  exact SetLike.coe_mem _

omit [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀] hℓ in
theorem algebraMap_ringOfIntegers_injective :
    Function.Injective (algebraMap (𝓞 F₀) Ω) := by
  rw [IsScalarTower.algebraMap_eq (𝓞 F₀) F₀ Ω]
  exact (algebraMap F₀ Ω).injective.comp fun _ _ h ↦ RingOfIntegers.ext h

/-- **One Kummer class.** Let `P(t) β(t) = N` with `N` a unit outside `S`. The `ω^a`-projection
`W = kummerW ℓ a P t` of the unit `P(t)` has an `ℓ`-th root `X ∈ ℚ_S`, and its Kummer map is the
restriction to `Gal(ℚˢ/F₀)` of a continuous cocycle of `G_{ℚ,S}` with coefficients `κ(ω^j)`,
`a + j = ℓ`. -/
theorem exists_kummerClass (hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S) {t : 𝓞 F₀}
    (ht : IsPrimitiveRoot t ℓ) (hℓS : ∀ v ∉ S, (ℓ : 𝓞 ℚ) ∉ v.asIdeal) {a j : ℕ}
    (haj : a + j = ℓ) {κ : Type} [Field κ] [CharP κ ℓ] {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ κ j g)
    (P B : List (ℤ × ℕ)) (N : ℤ) (hN0 : N ≠ 0)
    (hPB : ∀ c : (ZMod ℓ)ˣ, evalSparse P (t ^ (c : ZMod ℓ).val) *
      evalSparse B (t ^ (c : ZMod ℓ).val) = N)
    (hN : ∀ v ∉ S, (N : 𝓞 ℚ) ∉ v.asIdeal) :
    ∃ X : Ω, X ≠ 0 ∧ X ^ ℓ = algebraMap (𝓞 F₀) Ω (kummerW ℓ a P t) ∧
      ∃ c : Z1 G_S (CharMod ψ), ∀ n ∈ F₀.fixingSubgroup,
        (c : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
          ZMod.castHom (dvd_refl ℓ) κ (kummerLog ℓ (algebraMap (𝓞 F₀) Ω t) X n) := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  set ι := algebraMap (𝓞 F₀) Ω with hιdef
  have hι : Function.Injective ι := algebraMap_ringOfIntegers_injective
  set ζ := ι t with hζdef
  have hζ : IsPrimitiveRoot ζ ℓ := ht.map_of_injective hι
  set W := kummerW ℓ a P t with hWdef
  have hu0 : ∀ c : (ZMod ℓ)ˣ, evalSparse P (t ^ (c : ZMod ℓ).val) ∉ (⊥ : Ideal (𝓞 F₀)) := by
    intro c hc
    rw [Ideal.mem_bot] at hc
    have := hPB c
    rw [hc, zero_mul, eq_comm, Int.cast_eq_zero] at this
    exact hN0 this
  have hW0 : W ≠ 0 := by
    rw [hWdef, kummerW, Finset.prod_ne_zero_iff]
    exact fun c _ ↦ pow_ne_zero _ fun h ↦ hu0 c (h ▸ (⊥ : Ideal (𝓞 F₀)).zero_mem)
  obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (ι W) hℓ.out.pos
  have hX0 : X ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.out.ne_zero, eq_comm, map_eq_zero_iff ι hι] at hX
    exact hW0 hX
  have hXF : X ^ ℓ ∈ F₀ := hX ▸ algebraMap_ringOfIntegers_mem W
  have heig : ∀ σ : AbsoluteGaloisGroup ℚ, ∃ γ ∈ F₀,
      σ (X ^ ℓ) * γ ^ ℓ = (X ^ ℓ) ^ ((cycloCharMod ℚ ℓ σ ^ a : (ZMod ℓ)ˣ) : ZMod ℓ).val := by
    rw [hX, hWdef, map_kummerW]
    exact kummerW_eigen hζ (algebraMap_ringOfIntegers_mem t) a P
  obtain ⟨z, hz, hzN, hlc⟩ := exists_kummerCocycle (F₀ := F₀) hζ hX0 hXF haj heig κ
  have hXS : X ∈ maxUnramifiedOutside ℚ Ω S := by
    refine mem_maxUnramifiedOutside_of_pow_eq_tower hF₀S hℓ.out.ne_zero
      (a := algebraMap (𝓞 F₀) F₀ W) (by rw [hX, IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ Ω])
      fun v hv w hw ↦ ⟨fun h ↦ hℓS v hv ?_, ?_⟩
    · rw [hw.over, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    · rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
      intro hmem
      rw [hWdef, kummerW] at hmem
      obtain ⟨c, -, hc⟩ := (Ideal.IsPrime.prod_mem_iff (hp := w.isPrime)).1 hmem
      have hu := w.isPrime.mem_of_pow_mem _ hc
      have hNw : (N : 𝓞 F₀) ∈ w.asIdeal := hPB c ▸ w.asIdeal.mul_mem_right _ hu
      apply hN v hv
      rw [hw.over, Ideal.under, Ideal.mem_comap, map_intCast]
      exact hNw
  have hH : ∀ h ∈ (maxUnramifiedOutside ℚ Ω S).fixingSubgroup, z h = 0 := by
    intro h hh
    have hN₀ : h ∈ F₀.fixingSubgroup := IntermediateField.fixingSubgroup_le hF₀S hh
    rw [hzN h hN₀, kummerLog,
      (IntermediateField.mem_fixingSubgroup_iff _ h).1 hh X hXS, div_self hX0, kdlog_one hζ,
      map_zero]
  obtain ⟨c, hc⟩ := exists_Z1_of_cocycle hz hH hψ hlc
  exact ⟨X, hX0, hX, c, fun n hn ↦ (hc n).trans (hzN n hn)⟩

/-- **The plane.** Two units `P₁(t)`, `P₂(t)` of `ℚ(μ_ℓ)` away from `S` whose `ω^a`-projections are
independent modulo `ℓ`-th powers give `#H¹(G_{ℚ,S}, κ(ω^j)) ≥ ℓ²`, `a + j = ℓ`. -/
theorem le_natCard_H1_of_kummerPlane (hSfin : S.Finite)
    (hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S) {t : 𝓞 F₀}
    (ht : IsPrimitiveRoot t ℓ) (hℓS : ∀ v ∉ S, (ℓ : 𝓞 ℚ) ∉ v.asIdeal) {a j : ℕ}
    (haj : a + j = ℓ) {κ : Type} [Field κ] [CharP κ ℓ] [Finite κ] {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ κ j g)
    (P₁ B₁ P₂ B₂ : List (ℤ × ℕ)) (N₁ N₂ : ℤ) (hN₁0 : N₁ ≠ 0) (hN₂0 : N₂ ≠ 0)
    (hPB₁ : ∀ c : (ZMod ℓ)ˣ, evalSparse P₁ (t ^ (c : ZMod ℓ).val) *
      evalSparse B₁ (t ^ (c : ZMod ℓ).val) = N₁)
    (hPB₂ : ∀ c : (ZMod ℓ)ˣ, evalSparse P₂ (t ^ (c : ZMod ℓ).val) *
      evalSparse B₂ (t ^ (c : ZMod ℓ).val) = N₂)
    (hN₁ : ∀ v ∉ S, (N₁ : 𝓞 ℚ) ∉ v.asIdeal) (hN₂ : ∀ v ∉ S, (N₂ : 𝓞 ℚ) ∉ v.asIdeal)
    (hind : ∀ A B : ℕ, (∃ y : 𝓞 F₀, y ^ ℓ = kummerW ℓ a P₁ t ^ A * kummerW ℓ a P₂ t ^ B) →
      ℓ ∣ A ∧ ℓ ∣ B) :
    ℓ ^ 2 ≤ Nat.card (H1 G_S (CharMod ψ)) := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨X₁, hX₁0, hX₁, c₁, hc₁⟩ :=
    exists_kummerClass hF₀S ht hℓS haj hψ P₁ B₁ N₁ hN₁0 hPB₁ hN₁
  obtain ⟨X₂, hX₂0, hX₂, c₂, hc₂⟩ :=
    exists_kummerClass hF₀S ht hℓS haj hψ P₂ B₂ N₂ hN₂0 hPB₂ hN₂
  have := finite_H1_charMod_rat S hSfin ψ
  set ι := algebraMap (𝓞 F₀) Ω
  have hι : Function.Injective ι := algebraMap_ringOfIntegers_injective
  have hζ : IsPrimitiveRoot (ι t) ℓ := ht.map_of_injective hι
  have hF₁ : X₁ ^ ℓ ∈ F₀ := hX₁ ▸ algebraMap_ringOfIntegers_mem _
  have hF₂ : X₂ ^ ℓ ∈ F₀ := hX₂ ▸ algebraMap_ringOfIntegers_mem _
  refine le_natCard_H1_of_independent c₁ c₂ (restrictionS ℚ Ω S '' F₀.fixingSubgroup) ?_ ?_
  · rintro _ ⟨n, hn, rfl⟩
    rw [hψ, cycloPow_apply, cycloCharIn_apply, (mem_fixingSubgroup_iff_cycloCharMod (ℓ := ℓ)).1 hn]
    simp
  intro A B hAB
  apply hind A B
  set Y := X₁ ^ A * X₂ ^ B with hYdef
  have hY0 : Y ≠ 0 := mul_ne_zero (pow_ne_zero _ hX₁0) (pow_ne_zero _ hX₂0)
  have hYℓ : Y ^ ℓ = ι (kummerW ℓ a P₁ t ^ A * kummerW ℓ a P₂ t ^ B) := by
    rw [hYdef, mul_pow, ← pow_mul, ← pow_mul, mul_comm A, mul_comm B, pow_mul, pow_mul, hX₁, hX₂,
      map_mul, map_pow, map_pow]
  have hYF : Y ^ ℓ ∈ F₀ := hYℓ ▸ algebraMap_ringOfIntegers_mem _
  -- `Y` is fixed by `Gal(ℚˢ/F₀)`
  have hfix : ∀ n ∈ F₀.fixingSubgroup, n Y = Y := by
    intro n hn
    have h := hAB _ ⟨n, hn, rfl⟩
    rw [hc₁ n hn, hc₂ n hn] at h
    have hK : kummerLog ℓ (ι t) Y n = 0 := by
      rw [hYdef, kummerLog_mul_pow hζ hX₁0 hX₂0 hF₁ hF₂ hn]
      apply (ZMod.castHom (dvd_refl ℓ) κ).injective
      simpa only [map_add, map_mul, map_natCast, map_zero] using h
    have hμ := kummer_ratio_pow_eq_one hY0 hYF hn
    rw [kummerLog, kdlog_eq_zero_iff hζ hμ, div_eq_one_iff_eq hY0] at hK
    exact hK
  have hYmem : Y ∈ F₀ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F₀, IntermediateField.mem_fixedField_iff]
    exact hfix
  -- so `Y` comes from `𝓞 F₀`
  set y₀ : F₀ := ⟨Y, hYmem⟩
  have hy₀ : y₀ ^ ℓ = algebraMap (𝓞 F₀) F₀ (kummerW ℓ a P₁ t ^ A * kummerW ℓ a P₂ t ^ B) := by
    apply (algebraMap F₀ Ω).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hYℓ
  have hint : IsIntegral ℤ y₀ :=
    IsIntegral.of_pow hℓ.out.pos (hy₀ ▸ RingOfIntegers.isIntegral_coe _)
  exact ⟨⟨y₀, hint⟩, RingOfIntegers.ext
    ((map_pow (algebraMap (𝓞 F₀) F₀) ⟨y₀, hint⟩ ℓ).trans hy₀)⟩

end Plane

/-! ## Test primes -/

section TestPrime

/-- **Reduction at a test prime.** If `y^ℓ = W₁^A W₂^B` in `𝓞 ℚ(μ_ℓ)`, then reducing along
`ζ ↦ r ∈ 𝔽_p`, `r` a primitive `ℓ`-th root of unity and `ℓ m = p − 1`, gives
`(w₁^m)^A (w₂^m)^B = 1` for the images `w_i` of `W_i`. -/
theorem pow_mul_pow_eq_one_of_testPrime {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) {p : ℕ}
    [Fact p.Prime] (r : ZMod p) (hr : ∑ i ∈ Finset.range ℓ, r ^ i = 0) {m : ℕ}
    (hm : ℓ * m = p - 1) (a : ℕ) (P₁ P₂ : List (ℤ × ℕ)) (hw₁ : kummerW ℓ a P₁ r ≠ 0)
    (hw₂ : kummerW ℓ a P₂ r ≠ 0) {A B : ℕ}
    (h : ∃ y : 𝓞 K, y ^ ℓ = kummerW ℓ a P₁ hζ.toInteger ^ A * kummerW ℓ a P₂ hζ.toInteger ^ B) :
    (kummerW ℓ a P₁ r ^ m) ^ A * (kummerW ℓ a P₂ r ^ m) ^ B = 1 := by
  obtain ⟨y, hy⟩ := h
  have hmin : minpoly ℤ hζ.integralPowerBasis.gen = Polynomial.cyclotomic ℓ ℤ := by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe,
      IsPrimitiveRoot.coe_toInteger, ← Polynomial.cyclotomic_eq_minpoly hζ hℓ.out.pos]
  have hr' : Polynomial.aeval r (minpoly ℤ hζ.integralPowerBasis.gen) = 0 := by
    rw [hmin, Polynomial.cyclotomic_prime, map_sum]
    simpa using hr
  set φ := hζ.integralPowerBasis.lift r hr'
  have hφ : φ hζ.toInteger = r := by
    rw [← IsPrimitiveRoot.integralPowerBasis_gen hζ]
    exact PowerBasis.lift_gen _ _ _
  have h1 := congrArg φ hy
  rw [map_pow, map_mul, map_pow, map_pow, map_kummerW, map_kummerW, hφ] at h1
  have hy0 : φ y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ.out.ne_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ hw₁) (pow_ne_zero _ hw₂) h1.symm
  calc (kummerW ℓ a P₁ r ^ m) ^ A * (kummerW ℓ a P₂ r ^ m) ^ B =
      (kummerW ℓ a P₁ r ^ A * kummerW ℓ a P₂ r ^ B) ^ m := by ring
    _ = φ y ^ (p - 1) := by rw [← h1, ← pow_mul, hm]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hy0

theorem dvd_of_pow_eq_one_of_prime {M : Type*} [Monoid M] {ℓ : ℕ} [Fact ℓ.Prime] {s : M}
    (hs : s ^ ℓ = 1) (hs1 : s ≠ 1) {B : ℕ} (h : s ^ B = 1) : ℓ ∣ B :=
  orderOf_eq_prime hs hs1 ▸ orderOf_dvd_of_pow_eq_one h

/-- A cofactor identity valid at every primitive `ℓ`-th root of unity holds at all the conjugates
`t^c` of a primitive root `t`. -/
theorem evalSparse_mul_of_forall {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {R : Type*} [CommRing R] [IsDomain R]
    {t : R} (ht : IsPrimitiveRoot t ℓ) {P B : List (ℤ × ℕ)} {N : ℤ}
    (h : ∀ x : R, x ^ ℓ = 1 → ∑ i ∈ Finset.range ℓ, x ^ i = 0 →
      evalSparse P x * evalSparse B x = N) (c : (ZMod ℓ)ˣ) :
    evalSparse P (t ^ (c : ZMod ℓ).val) * evalSparse B (t ^ (c : ZMod ℓ).val) = N := by
  have hc := ht.pow_of_coprime _ (ZMod.val_coe_unit_coprime c)
  exact h _ hc.pow_eq_one (hc.geom_sum_eq_zero hℓ.out.one_lt)

end TestPrime

/-! ## The examples -/

section Data

/-- `1 + ζ`, a cyclotomic unit of `ℚ(μ₁₃)`. -/
def thirteenP₁ : List (ℤ × ℕ) := [(1, 0), (1, 1)]

/-- The cofactor: `thirteenP₁ · thirteenB₁ = 1` modulo `Φ_13`. -/
def thirteenB₁ : List (ℤ × ℕ) := [(-1, 1), (-1, 3), (-1, 5), (-1, 7), (-1, 9), (-1, 11)]

theorem thirteen_cofactor₁ {R : Type*} [CommRing R] (x : R) (_h1 : x ^ 13 = 1)
    (h2 : ∑ i ∈ Finset.range 13, x ^ i = 0) :
    evalSparse thirteenP₁ x * evalSparse thirteenB₁ x = (1 : ℤ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  simp only [evalSparse, thirteenP₁, thirteenB₁, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  linear_combination -h2

/-- `π = 2 + ζ² + ζ³ + ζ¹⁰ + ζ¹¹`, in the cubic subfield of `ℚ(μ₁₃)`, dividing `5`. -/
def thirteenP₂ : List (ℤ × ℕ) := [(2, 0), (1, 2), (1, 3), (1, 10), (1, 11)]

/-- The cofactor: `thirteenP₂ · thirteenB₂ = 5` modulo `Φ_13`. -/
def thirteenB₂ : List (ℤ × ℕ) := [(3, 2), (3, 3), (1, 4), (1, 6), (1, 7), (1, 9), (3, 10), (3, 11)]

theorem thirteen_cofactor₂ {R : Type*} [CommRing R] (x : R) (h1 : x ^ 13 = 1)
    (h2 : ∑ i ∈ Finset.range 13, x ^ i = 0) :
    evalSparse thirteenP₂ x * evalSparse thirteenB₂ x = (5 : ℤ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  simp only [evalSparse, thirteenP₂, thirteenB₂, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  linear_combination ((12) * x ^ 0 + (7) * x ^ 1 + (1) * x ^ 2 + (1) * x ^ 3 + (2) * x ^ 4 +
    (1) * x ^ 5 + (1) * x ^ 6 + (4) * x ^ 7 + (6) * x ^ 8 + (3) * x ^ 9) * h1 + (7) * h2

/-- `1 + ζ`, a cyclotomic unit of `ℚ(μ₆₁)`. -/
def sixtyOneP₁ : List (ℤ × ℕ) := [(1, 0), (1, 1)]

/-- The cofactor: `sixtyOneP₁ · sixtyOneB₁ = 1` modulo `Φ_61`. -/
def sixtyOneB₁ : List (ℤ × ℕ) := [(-1, 1), (-1, 3), (-1, 5), (-1, 7), (-1, 9), (-1, 11), (-1, 13),
    (-1, 15), (-1, 17), (-1, 19), (-1, 21), (-1, 23), (-1, 25), (-1, 27), (-1, 29), (-1, 31),
    (-1, 33), (-1, 35), (-1, 37), (-1, 39), (-1, 41), (-1, 43), (-1, 45), (-1, 47), (-1, 49),
    (-1, 51), (-1, 53), (-1, 55), (-1, 57), (-1, 59)]

theorem sixtyOne_cofactor₁ {R : Type*} [CommRing R] (x : R) (_h1 : x ^ 61 = 1)
    (h2 : ∑ i ∈ Finset.range 61, x ^ i = 0) :
    evalSparse sixtyOneP₁ x * evalSparse sixtyOneB₁ x = (1 : ℤ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  simp only [evalSparse, sixtyOneP₁, sixtyOneB₁, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  linear_combination -h2

/-- `η₀ − 1 = −1 + ζ + ζ¹¹ + ζ⁵⁰ + ζ⁶⁰`, `η₀` the Gauss period of `⟨11⟩ = {±1, ±11}`,
dividing `11`. -/
def sixtyOneP₂ : List (ℤ × ℕ) := [(-1, 0), (1, 1), (1, 11), (1, 50), (1, 60)]

/-- The cofactor: `sixtyOneP₂ · sixtyOneB₂ = 11` modulo `Φ_61`. -/
def sixtyOneB₂ : List (ℤ × ℕ) := [(-3, 0), (-5, 2), (-5, 3), (-2, 4), (-5, 5), (-5, 6), (-1, 7),
    (-3, 8), (-4, 9), (-4, 13), (-3, 14), (1, 15), (-1, 16), (-2, 17), (1, 18), (-1, 19), (-4, 20),
    (-4, 21), (-5, 22), (-4, 23), (-4, 24), (-3, 25), (-1, 26), (-3, 27), (-5, 28), (-3, 29),
    (-3, 30), (-3, 31), (-3, 32), (-5, 33), (-3, 34), (-1, 35), (-3, 36), (-4, 37), (-4, 38),
    (-5, 39), (-4, 40), (-4, 41), (-1, 42), (1, 43), (-2, 44), (-1, 45), (1, 46), (-3, 47),
    (-4, 48),
    (-4, 52), (-3, 53), (-1, 54), (-5, 55), (-5, 56), (-2, 57), (-5, 58), (-5, 59)]

theorem sixtyOne_cofactor₂ {R : Type*} [CommRing R] (x : R) (h1 : x ^ 61 = 1)
    (h2 : ∑ i ∈ Finset.range 61, x ^ i = 0) :
    evalSparse sixtyOneP₂ x * evalSparse sixtyOneB₂ x = (11 : ℤ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  simp only [evalSparse, sixtyOneP₂, sixtyOneB₂, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  linear_combination ((-5) * x ^ 1 + (-13) * x ^ 2 + (-8) * x ^ 3 + (-5) * x ^ 4 + (-11) * x ^ 5 +
    (-8) * x ^ 6 + (-4) * x ^ 7 + (-10) * x ^ 8 + (-9) * x ^ 9 + (-4) * x ^ 10 + (-5) * x ^ 11 +
    (-8) * x ^ 12 + (-7) * x ^ 13 + (-2) * x ^ 14 + (-2) * x ^ 15 + (-5) * x ^ 16 + (-4) * x ^ 17 +
    (-4) * x ^ 18 + (-7) * x ^ 19 + (-7) * x ^ 20 + (-8) * x ^ 21 + (-9) * x ^ 22 + (-7) * x ^ 23 +
    (-4) * x ^ 24 + (-4) * x ^ 25 + (-7) * x ^ 26 + (-9) * x ^ 27 + (-8) * x ^ 28 + (-7) * x ^ 29 +
    (-7) * x ^ 30 + (-4) * x ^ 31 + (-4) * x ^ 32 + (-5) * x ^ 33 + (-2) * x ^ 34 + (-2) * x ^ 35 +
    (-7) * x ^ 36 + (-8) * x ^ 37 + (-5) * x ^ 38 + (-4) * x ^ 39 + (-4) * x ^ 40 + (-5) * x ^ 41 +
    (-2) * x ^ 42 + (-3) * x ^ 43 + (-6) * x ^ 44 + (-4) * x ^ 45 + (-5) * x ^ 46 + (-9) * x ^ 47 +
    (-5) * x ^ 48 + (-4) * x ^ 51 + (-3) * x ^ 52 + (-1) * x ^ 53 + (-5) * x ^ 54 + (-5) * x ^ 55 +
    (-2) * x ^ 56 + (-5) * x ^ 57 + (-5) * x ^ 58) * h1 + (-8) * h2

end Data

section Examples

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenPlane : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOnePlane : Fact (Nat.Prime 61) := ⟨by norm_num⟩
local instance factPrime131Plane : Fact (Nat.Prime 131) := ⟨by norm_num⟩
local instance factPrime859Plane : Fact (Nat.Prime 859) := ⟨by norm_num⟩
local instance factPrime6833Plane : Fact (Nat.Prime 6833) := ⟨by norm_num⟩
local instance factPrime8053Plane : Fact (Nat.Prime 8053) := ⟨by norm_num⟩

/-- **Independence for `ℓ = 13`**: the `ω⁴`-projections of `1 + ζ` and `π` are independent modulo
`13`-th powers. Test primes `131` (`ζ ↦ 107`) and `859` (`ζ ↦ 773`). -/
theorem thirteen_indep {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {13} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 13) (A B : ℕ)
    (h : ∃ y : 𝓞 K, y ^ 13 =
      kummerW 13 4 thirteenP₁ hζ.toInteger ^ A * kummerW 13 4 thirteenP₂ hζ.toInteger ^ B) :
    13 ∣ A ∧ 13 ∣ B := by
  have h131 := pow_mul_pow_eq_one_of_testPrime hζ (p := 131) 107 (by decide) (m := 10)
    (by norm_num) 4 thirteenP₁ thirteenP₂ (by decide) (by decide) h
  have h859 := pow_mul_pow_eq_one_of_testPrime hζ (p := 859) 773 (by decide) (m := 66)
    (by norm_num) 4 thirteenP₁ thirteenP₂ (by decide) (by decide) h
  have e1 : kummerW 13 4 thirteenP₁ (107 : ZMod 131) ^ 10 = 1 := by decide
  have e2 : kummerW 13 4 thirteenP₂ (773 : ZMod 859) ^ 66 = 1 := by decide
  rw [e1, one_pow, one_mul] at h131
  rw [e2, one_pow, mul_one] at h859
  exact ⟨dvd_of_pow_eq_one_of_prime (by decide) (by decide) h859,
    dvd_of_pow_eq_one_of_prime (by decide) (by decide) h131⟩

/-- **Independence for `ℓ = 61`**: the `ω⁴`-projections of `1 + ζ` and `η₀ − 1` are independent
modulo `61`-st powers. Test primes `8053` (`ζ ↦ 6694`) and `6833` (`ζ ↦ 1917`). -/
theorem sixtyOne_indep {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {61} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 61) (A B : ℕ)
    (h : ∃ y : 𝓞 K, y ^ 61 =
      kummerW 61 4 sixtyOneP₁ hζ.toInteger ^ A * kummerW 61 4 sixtyOneP₂ hζ.toInteger ^ B) :
    61 ∣ A ∧ 61 ∣ B := by
  have h8053 := pow_mul_pow_eq_one_of_testPrime hζ (p := 8053) 6694 (by decide +kernel) (m := 132)
    (by norm_num) 4 sixtyOneP₁ sixtyOneP₂ (by decide +kernel) (by decide +kernel) h
  have h6833 := pow_mul_pow_eq_one_of_testPrime hζ (p := 6833) 1917 (by decide +kernel) (m := 112)
    (by norm_num) 4 sixtyOneP₁ sixtyOneP₂ (by decide +kernel) (by decide +kernel) h
  have e1 : kummerW 61 4 sixtyOneP₁ (6694 : ZMod 8053) ^ 132 = 1 := by decide +kernel
  have e2 : kummerW 61 4 sixtyOneP₂ (1917 : ZMod 6833) ^ 112 = 1 := by decide +kernel
  rw [e1, one_pow, one_mul] at h8053
  rw [e2, one_pow, mul_one] at h6833
  exact ⟨dvd_of_pow_eq_one_of_prime (by decide +kernel) (by decide +kernel) h6833,
    dvd_of_pow_eq_one_of_prime (by decide +kernel) (by decide +kernel) h8053⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **`5.4.a.a` mod 13, the `ω⁻³ = ω⁹` plane.** With `S = {5, 13}` and `κ ≅ 𝔽₁₃`,
`#H¹(G_{ℚ,S}, κ(ω⁹)) = 13²`. The upper bound is `natCard_H1_five_four_nine_le` (Stickelberger,
local Euler characteristic and the strict condition at `13`); the lower bound is the Kummer plane of
`1 + ζ` and `π = 2 + ζ² + ζ³ + ζ¹⁰ + ζ¹¹` projected to the `ω⁴`-eigenspace. -/
theorem natCard_H1_five_four_nine {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) :
    Nat.card (H1 G_S (CharMod ψ)) = 13 ^ 2 := by
  refine le_antisymm (natCard_H1_five_four_nine_le S hκ hS hψ) ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 13
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {13} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {13} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {13} ℚ F₀
  have hℓS : ∀ v ∉ S, ((13 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := fun v hv ↦
    natCast_notMem_asIdeal_rat (by norm_num) fun h ↦ hv ((hS v).2 (Or.inr h))
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ 13 (hℓS v hv) Q
  have hζ' := IsCyclotomicExtension.zeta_spec 13 ℚ F₀
  have ht := hζ'.toInteger_isPrimitiveRoot
  exact le_natCard_H1_of_kummerPlane (finite_of_forall_natGenerator hS) hF₀S ht hℓS
    (a := 4) (j := 9) (by norm_num) hψ thirteenP₁ thirteenB₁ thirteenP₂ thirteenB₂ 1 5
    one_ne_zero (by norm_num) (evalSparse_mul_of_forall ht thirteen_cofactor₁)
    (evalSparse_mul_of_forall ht thirteen_cofactor₂)
    (fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)))
    (fun v hv ↦ by
      simpa using natCast_notMem_asIdeal_rat (v := v) (ℓ := 5) (by norm_num)
        fun h ↦ hv ((hS v).2 (Or.inl h)))
    (thirteen_indep hζ')

/-- **`11.4.a.a` mod 61, the `ω⁻³ = ω⁵⁷` plane.** With `S = {11, 61}` and `κ ≅ 𝔽₆₁`,
`#H¹(G_{ℚ,S}, κ(ω⁵⁷)) = 61²`: the upper bound `natCard_H1_eleven_four_fiftySeven_le` and the Kummer
plane of `1 + ζ` and `η₀ − 1` projected to the `ω⁴`-eigenspace. -/
theorem natCard_H1_eleven_four_fiftySeven {κ : Type} [Field κ] [CharP κ 61] [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) :
    Nat.card (H1 G_S (CharMod ψ)) = 61 ^ 2 := by
  refine le_antisymm (natCard_H1_eleven_four_fiftySeven_le S hκ hS hψ) ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 61
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {61} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {61} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {61} ℚ F₀
  have hℓS : ∀ v ∉ S, ((61 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := fun v hv ↦
    natCast_notMem_asIdeal_rat (by norm_num) fun h ↦ hv ((hS v).2 (Or.inr h))
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ 61 (hℓS v hv) Q
  have hζ' := IsCyclotomicExtension.zeta_spec 61 ℚ F₀
  have ht := hζ'.toInteger_isPrimitiveRoot
  exact le_natCard_H1_of_kummerPlane (finite_of_forall_natGenerator hS) hF₀S ht hℓS
    (a := 4) (j := 57) (by norm_num) hψ sixtyOneP₁ sixtyOneB₁ sixtyOneP₂ sixtyOneB₂ 1 11
    one_ne_zero (by norm_num) (evalSparse_mul_of_forall ht sixtyOne_cofactor₁)
    (evalSparse_mul_of_forall ht sixtyOne_cofactor₂)
    (fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)))
    (fun v hv ↦ by
      simpa using natCast_notMem_asIdeal_rat (v := v) (ℓ := 11) (by norm_num)
        fun h ↦ hv ((hS v).2 (Or.inl h)))
    (sixtyOne_indep hζ')

end Examples

end TauTrack.GaloisSelmer
