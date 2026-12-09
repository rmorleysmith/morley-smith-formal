module

public import TauTrack.GaloisSelmer.RibetClass

/-!
# The Ribet class at a prime of the level: the Frobenius criterion

Step 3 (b) of S74 (`docs/S74-GALOIS-SELMER.md`). At a prime `q ∣ N` of a newform of weight `k` with
`q ∥ N` and trivial character, `ρ_f` restricted to the decomposition group is a twist of Steinberg:
inertia acts unipotently, through the tame character (Carayol 1986, local–global compatibility;
`π_q ≅ St ⊗ μ`, `μ(q) = a_q/q^{(k−2)/2}`, see Loeffler–Weinstein, arXiv:1008.2796 `[cited]`). So
`ρ(I_q)` is unipotent and an arithmetic Frobenius `F` acts on it by `q`-th powers.

* `law_one`, `law_mul_of_one`, `law_pow`, `law_conj`: for a cocycle `c` of `κ(ψ)` and `t` with
  `ψ(t) = 1`, `c` is additive along `t`, `c(tⁿ) = n c(t)`, and `c(F t F⁻¹) = ψ(F) c(t)`.
* **`law_eq_zero_of_frob`**: if moreover `c(F t F⁻¹) = c(t^q)` and `ψ(F) ≠ q`, then `c(t) = 0`.
* `res_diag_eq_one_of_unipotent`, `extChar_eq_one_of_unipotent`: a unipotent element with
  upper-triangular reduction has trivial residual characters, so `ψ = 1` on unipotent inertia.
* `conj_eq_of_eq`: equal values of `ρ` give equal values on every lattice, so the relation
  `ρ(F t F⁻¹) = ρ(t)^q` passes to the lattice of the class.
* **`ribet_class_unramified_at`, `ribet_class_swap_unramified_at`**: the nonzero class of
  `ribet_class` (resp. the swapped one) vanishes on a set `I` where `ρ` is unipotent and `F` acts by
  `q`-th powers, provided `ψ(F) ≠ q`.

Classical: the equivariance of the restriction to inertia, `H¹(I_q, k(ψ))^{Frob} =
Hom(I_q^{tame}, k)(ψ)^{Frob}`, which vanishes when `ψ(Frob_q) ≠ q`, is standard (e.g. the local
Euler characteristic computation at `q ≠ ℓ`) `[memory]`. Here only the cocycle identity is used.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

/-! ## Cocycles on a subgroup where the character is trivial -/

section law

variable {κ : Type*} [Field κ] {G : Type*} [Group G] {ψ : G →* κ} {c : G → κ}

theorem law_one (hc : ∀ g h, c (g * h) = ψ g * c h + c g) : c 1 = 0 := by
  have := hc 1 1
  simp only [mul_one, map_one, one_mul] at this
  linear_combination -this

/-- On a subgroup where `ψ` is trivial the cocycle is additive. -/
theorem law_mul_of_one (hc : ∀ g h, c (g * h) = ψ g * c h + c g) {t : G} (ht : ψ t = 1)
    (t' : G) : c (t * t') = c t + c t' := by
  rw [hc, ht, one_mul, add_comm]

theorem law_pow (hc : ∀ g h, c (g * h) = ψ g * c h + c g) {t : G} (ht : ψ t = 1) (n : ℕ) :
    c (t ^ n) = n * c t := by
  induction n with
  | zero => simp [law_one hc]
  | succ n ih =>
    rw [pow_succ, hc, map_pow, ht, one_pow, one_mul, ih]
    push_cast
    ring

/-- `c(F t F⁻¹) = ψ(F) c(t)` when `ψ(t) = 1`: Frobenius acts on the restriction to inertia through
`ψ`. -/
theorem law_conj (hc : ∀ g h, c (g * h) = ψ g * c h + c g) {t : G} (ht : ψ t = 1) (F : G) :
    c (F * t * F⁻¹) = ψ F * c t := by
  have h1 := hc (F * t) F⁻¹
  have h2 := hc F t
  have h3 := hc F F⁻¹
  rw [mul_inv_cancel, law_one hc] at h3
  rw [h1, h2, map_mul, ht, mul_one]
  linear_combination -h3

/-- **The Frobenius criterion.** If `ψ(t) = 1`, `c(F t F⁻¹) = c(t^q)` and `ψ(F) ≠ q`, then `c(t) = 0`. -/
theorem law_eq_zero_of_frob (hc : ∀ g h, c (g * h) = ψ g * c h + c g) {t F : G} (ht : ψ t = 1)
    {q : ℕ} (hrel : c (F * t * F⁻¹) = c (t ^ q)) (hF : ψ F ≠ q) : c t = 0 := by
  rw [law_conj hc ht, law_pow hc ht] at hrel
  have : (ψ F - q) * c t = 0 := by linear_combination hrel
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hF)

end law

/-! ## The Ribet lattice -/

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type u} [Group G]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

theorem cocycleLaw_of_mem {ψ : G →* ResidueField O} {c : G → ResidueField O}
    (hc : c ∈ cocycles₁ (charRep.{u} ψ)) : ∀ g h, c (g * h) = ψ g * c h + c g := by
  intro g h
  have := (mem_cocycles₁_iff (A := charRep.{u} ψ) c).1 hc g h
  rwa [charRep_ρ_apply] at this

omit [IsDiscreteValuationRing O] in
/-- Equal values of `ρ` give equal values on every lattice. -/
theorem conj_eq_of_eq {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0) (h : ∀ g, ρ g * P = P * σ g)
    {x y : G} (hxy : ρ x = ρ y) : σ x = σ y :=
  cancel_left hP (by rw [← h, ← h, hxy])

/-- A unipotent element (`(M − 1)² = 0`) with upper-triangular reduction has trivial diagonal
characters. -/
theorem res_diag_eq_one_of_unipotent (hϖ : Irreducible ϖ) {M : M₂} (hc : ϖ ∣ M 1 0)
    (hu : (M - 1) ^ 2 = 0) : residue O (M 0 0) = 1 ∧ residue O (M 1 1) = 1 := by
  have h00 := congrFun (congrFun hu 0) 0
  have h11 := congrFun (congrFun hu 1) 1
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero, Matrix.zero_apply] at h00 h11
  have r00 := congrArg (residue O) h00
  have r11 := congrArg (residue O) h11
  simp only [map_add, map_mul, map_sub, map_one, map_zero, residue_eq_zero_of_dvd hϖ hc,
    mul_zero, zero_mul, add_zero, zero_add] at r00 r11
  exact ⟨sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [sq]; exact r00)),
    sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [sq]; exact r11))⟩

/-- `ψ = ā/d̄` is trivial on unipotent elements. -/
theorem extChar_eq_one_of_unipotent (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {t : G} (hu : (ρ t - 1) ^ 2 = 0) : extChar hϖ ρ hc t = 1 := by
  obtain ⟨h0, h1⟩ := res_diag_eq_one_of_unipotent hϖ (hc t) hu
  rw [extChar_apply, resA, resD, h0, h1, inv_one, mul_one]

theorem extCharSwap_eq_one_of_unipotent (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {t : G} (hu : (ρ t - 1) ^ 2 = 0) : extCharSwap hϖ ρ hc t = 1 := by
  obtain ⟨h0, h1⟩ := res_diag_eq_one_of_unipotent hϖ (hc t) hu
  rw [extCharSwap_apply, resA, resD, h0, h1, inv_one, mul_one]

/-- **The Ribet class is unramified at a subgroup `I`** when `ρ` is unipotent on `I`, a Frobenius
`F` acts on `ρ(I)` by `q`-th powers, and `ψ(F) ≠ q`. -/
theorem ribet_class_unramified_at (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (I : Set G) (F : G) (q : ℕ) (hu : ∀ t ∈ I, (ρ t - 1) ^ 2 = 0)
    (hrel : ∀ t ∈ I, ρ (F * t * F⁻¹) = ρ t ^ q) (hF : extChar hϖ ρ hc F ≠ q) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extChar hϖ ρ hc)) z ≠ 0 ∧ ∀ t ∈ I, z t = 0 := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0⟩ := ribet_class hϖ ρ hc hb hspan
  refine ⟨P, σ, hP, hρσ, z, hz, hz0, fun t ht ↦ ?_⟩
  have hlaw := cocycleLaw_of_mem z.2
  refine law_eq_zero_of_frob hlaw (extChar_eq_one_of_unipotent hϖ ρ hc (hu t ht)) ?_ hF
  show (⇑z) (F * t * F⁻¹) = (⇑z) (t ^ q)
  rw [hz]
  unfold extFun resB resD
  rw [conj_eq_of_eq hP hρσ (x := F * t * F⁻¹) (y := t ^ q) (by rw [hrel t ht, map_pow])]

/-- **The other order**, character `d̄/ā`. -/
theorem ribet_class_swap_unramified_at (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (1 : Fin 2) (0 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (I : Set G) (F : G) (q : ℕ) (hu : ∀ t ∈ I, (ρ t - 1) ^ 2 = 0)
    (hrel : ∀ t ∈ I, ρ (F * t * F⁻¹) = ρ t ^ q) (hF : extCharSwap hϖ ρ hc F ≠ q) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extCharSwap hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extCharSwap hϖ ρ hc)) z ≠ 0 ∧ ∀ t ∈ I, z t = 0 := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0⟩ := ribet_class_swap hϖ ρ hc hb hspan
  refine ⟨P, σ, hP, hρσ, z, hz, hz0, fun t ht ↦ ?_⟩
  have hlaw := cocycleLaw_of_mem z.2
  refine law_eq_zero_of_frob hlaw (extCharSwap_eq_one_of_unipotent hϖ ρ hc (hu t ht)) ?_ hF
  show (⇑z) (F * t * F⁻¹) = (⇑z) (t ^ q)
  rw [hz]
  unfold extFun resB resD
  rw [conj_eq_of_eq hP hρσ (x := F * t * F⁻¹) (y := t ^ q) (by rw [hrel t ht, map_pow])]

end TauTrack.GaloisSelmer
