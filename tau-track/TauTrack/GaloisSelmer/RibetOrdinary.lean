module

public import TauTrack.GaloisSelmer.RibetLocalTrivial

/-!
# The Ribet class at `ℓ` for an ordinary form

Step 3 (c) of S74 (`docs/S74-GALOIS-SELMER.md`), in the ordinary case. For an eigenform `f` of weight
`k` that is ordinary at `ℓ` (`a_ℓ` a unit), `ρ_f` restricted to `D_ℓ` stabilises a line on which
inertia acts by `χ^{k−1}` (Wiles 1988, Thm 2.1.4; Mazur–Wiles; `[memory]`, cited). Its residual
character is `ω^{k−1}` on inertia. On the walk's lattice of the `χ̄^{1−k}` class the sub character
is trivial there. A second stable line with a different character splits the reduction, so the
class is zero on `D_ℓ`.

* `exists_eq_pow_smul_primitive`: a nonzero vector of `O²` is `ϖⁿ` times a primitive one.
* `adjugate_mul_eq_of_mul_eq`: `ρ P = P σ` gives `adj P · ρ = σ · adj P`, so an eigenvector `w` of
  `ρ` gives the eigenvector `adj P · w` of `σ`.
* **`resSplit_of_eigenvector`**: if `σ` has upper-triangular reduction and a primitive eigenvector
  whose eigencharacter differs from `ā` somewhere, the reduction splits (`ResSplit`).
* **`ribet_class_res_eq_zero_of_eigenline`**: for `ι : H → G` and an eigenvector `w ≠ 0` of
  `ρ ∘ ι` with character `ε`, `ε̄ ≠ ā` somewhere, the nonzero Ribet class restricts to zero in
  `H¹(H, k(ψ ∘ ι))`.

The ordinary shape at `ℓ` is a hypothesis (an eigenvector of `ρ ∘ ι`), not proved here.
`OrdinaryExamples.lean` checks `a_ℓ ≡ 1` for `5.4.a.a` and `11.4.a.a` from the congruences of `EisensteinCongruences/`.

Classical: the ordinary filtration and the local splitting of Ribet's extension at `ℓ` are in
Ribet (1976) and Wiles (1990) `[memory]`. Here the splitting is read on the walk's lattice: the
eigenline of `ρ` is carried to the lattice `P O²` by `adj P`.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-- **A primitive vector.** A nonzero `w ∈ O²` is `ϖⁿ • w'` with `w'` not divisible by `ϖ`. -/
theorem exists_eq_pow_smul_primitive (hϖ : Irreducible ϖ) {w : Fin 2 → O} (hw : w ≠ 0) :
    ∃ (n : ℕ) (w' : Fin 2 → O), w = ϖ ^ n • w' ∧ ¬ (ϖ ∣ w' 0 ∧ ϖ ∣ w' 1) := by
  classical
  have hex : ∃ n, ¬ (ϖ ^ n ∣ w 0 ∧ ϖ ^ n ∣ w 1) := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hϖ
    refine ⟨m + 1, fun h ↦ ?_⟩
    have hdvd : ϖ ^ (m + 1) ∣ w i := by
      fin_cases i
      exacts [h.1, h.2]
    rw [hv, pow_succ, mul_comm (v : O)] at hdvd
    have := (mul_dvd_mul_iff_left (pow_ne_zero m hϖ.ne_zero)).mp hdvd
    exact hϖ.not_isUnit (isUnit_of_dvd_unit this v.isUnit)
  have hspec := Nat.find_spec hex
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
    rw [h] at hspec
    simp at hspec
  have hmin : ϖ ^ m ∣ w 0 ∧ ϖ ^ m ∣ w 1 := by
    have := Nat.find_min hex (show m < Nat.find hex by omega)
    exact not_not.mp this
  obtain ⟨x0, hx0⟩ := hmin.1
  obtain ⟨x1, hx1⟩ := hmin.2
  refine ⟨m, ![x0, x1], funext fun i ↦ ?_, fun ⟨h0, h1⟩ ↦ hspec ?_⟩
  · fin_cases i
    · simp [hx0]
    · simp [hx1]
  · rw [hm, pow_succ, hx0, hx1]
    exact ⟨mul_dvd_mul_left _ h0, mul_dvd_mul_left _ h1⟩

omit [IsDiscreteValuationRing O] in
/-- `ρ P = P σ` gives `adj P · ρ = σ · adj P`. -/
theorem adjugate_mul_eq_of_mul_eq {P A B : M₂} (hP : P.det ≠ 0) (h : A * P = P * B) :
    P.adjugate * A = B * P.adjugate := by
  have key : P.det • (P.adjugate * A) = P.det • (B * P.adjugate) := by
    calc P.det • (P.adjugate * A) = P.adjugate * A * (P * P.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = P.adjugate * (A * P) * P.adjugate := by simp only [mul_assoc]
      _ = P.adjugate * P * B * P.adjugate := by rw [h]; simp only [mul_assoc]
      _ = P.det • (B * P.adjugate) := by
          rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  exact smul_right_injective _ hP key

omit [IsDiscreteValuationRing O] in
/-- An eigenvector of `ρ` gives the eigenvector `adj P · w` of `σ`, nonzero if `w` is. -/
theorem adjugate_mulVec_eigen {P A B : M₂} (hP : P.det ≠ 0) (h : A * P = P * B)
    {w : Fin 2 → O} {e : O} (hw : A *ᵥ w = e • w) :
    B *ᵥ (P.adjugate *ᵥ w) = e • (P.adjugate *ᵥ w) := by
  rw [mulVec_mulVec, ← adjugate_mul_eq_of_mul_eq hP h, ← mulVec_mulVec, hw, mulVec_smul]

omit [IsDiscreteValuationRing O] in
theorem adjugate_mulVec_ne_zero {P : M₂} (hP : P.det ≠ 0) {w : Fin 2 → O} (hw : w ≠ 0) :
    P.adjugate *ᵥ w ≠ 0 := by
  intro h
  have := congrArg (P *ᵥ ·) h
  simp only [mulVec_mulVec, mul_adjugate, mulVec_zero, smul_mulVec, one_mulVec] at this
  exact hw ((smul_eq_zero.mp this).resolve_left hP)

/-- **A second eigenline splits the reduction.** If `σ` has upper-triangular reduction and a
primitive eigenvector `w` with eigencharacter `ε`, and `ε̄(t) ≠ ā(t)` for some `t`, then the
reduction splits: `b̄ = x(d̄ − ā)` with `x = w̄₀/w̄₁`. -/
theorem resSplit_of_eigenvector (hϖ : Irreducible ϖ) {H : Type*} [Group H] (σ : H →* M₂)
    (hσ : ∀ g, ϖ ∣ σ g 1 0) {w : Fin 2 → O} (hw : ¬ (ϖ ∣ w 0 ∧ ϖ ∣ w 1)) {ε : H → O}
    (he : ∀ g, σ g *ᵥ w = ε g • w) (ht : ∃ t, residue O (ε t) ≠ residue O (σ t 0 0)) :
    ResSplit σ := by
  set u := residue O (w 0)
  set v := residue O (w 1)
  have e0 : ∀ g, residue O (σ g 0 0) * u + residue O (σ g 0 1) * v = residue O (ε g) * u := by
    intro g
    have := congrArg (residue O) (congrFun (he g) 0)
    simpa only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul] using this
  have e1 : ∀ g, residue O (σ g 1 1) * v = residue O (ε g) * v := by
    intro g
    have := congrArg (residue O) (congrFun (he g) 1)
    simpa only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, residue_eq_zero_of_dvd hϖ (hσ g), zero_mul, zero_add] using this
  have hv : v ≠ 0 := by
    intro hv0
    obtain ⟨t, ht⟩ := ht
    have hu : u ≠ 0 := fun hu0 ↦
      hw ⟨dvd_of_residue_eq_zero hϖ hu0, dvd_of_residue_eq_zero hϖ hv0⟩
    have := e0 t
    rw [hv0, mul_zero, add_zero] at this
    exact ht (mul_right_cancel₀ hu this).symm
  refine ⟨u / v, fun g ↦ ?_⟩
  have h1 : residue O (σ g 1 1) = residue O (ε g) := mul_right_cancel₀ hv (e1 g)
  have := e0 g
  rw [← h1] at this
  field_simp
  linear_combination this

/-- **The Ribet class is zero on a subgroup with a second eigenline.** Let `ι : H → G`, and let
`w ≠ 0` be an eigenvector of `ρ ∘ ι` with character `ε` such that `ε̄(t) ≠ ā(t)` for some `t`. Then
the nonzero Ribet class of `ribet_class` restricts to zero in `H¹(H, k(ψ ∘ ι))`. At `ℓ`, for an
ordinary form, `w` spans the ordinary line and `ε̄ = ω^{k−1}` on inertia. -/
theorem ribet_class_res_eq_zero_of_eigenline (hϖ : Irreducible ϖ) {G : Type u} [Group G]
    (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    {H : Type u} [Group H] (ι : H →* G) {w : Fin 2 → O} (hw : w ≠ 0) {ε : H → O}
    (he : ∀ h, ρ (ι h) *ᵥ w = ε h • w) (ht : ∃ t, residue O (ε t) ≠ residue O (ρ (ι t) 0 0)) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extChar hϖ ρ hc)) z ≠ 0 ∧
        H1π (charRep.{u} ((extChar hϖ ρ hc).comp ι)) (resCocycle ι z) = 0 := by
  obtain ⟨P, σ, hP, hρσ, hdiag, hns⟩ := ribet_lemma hϖ ρ hc hb hspan
  have hσ : ∀ g, ϖ ∣ σ g 1 0 := fun g ↦ (hdiag g).1
  have hψ : ∀ g, extChar hϖ ρ hc g = resA σ g * (resD σ g)⁻¹ := fun g ↦ by
    rw [extChar_apply, resA, resD, resA, resD, (hdiag g).2.1, (hdiag g).2.2]
  refine ⟨P, σ, hP, hρσ, extCocycle hϖ σ hσ hψ, rfl,
    fun h ↦ hns ((H1π_extCocycle_eq_zero_iff hϖ σ hσ hψ).mp h), ?_⟩
  -- the eigenline, carried to the lattice `P O²` and made primitive
  obtain ⟨n, w', hw', hprim⟩ := exists_eq_pow_smul_primitive hϖ (adjugate_mulVec_ne_zero hP hw)
  have he' : ∀ h, (σ.comp ι) h *ᵥ w' = ε h • w' := by
    intro h
    have h1 := adjugate_mulVec_eigen hP (hρσ (ι h)) (he h)
    rw [hw', mulVec_smul, smul_comm] at h1
    exact smul_right_injective _ (pow_ne_zero n hϖ.ne_zero) h1
  have hsplit : ResSplit (σ.comp ι) := by
    refine resSplit_of_eigenvector hϖ (σ.comp ι) (fun h ↦ hσ (ι h)) hprim he' ?_
    obtain ⟨t, ht⟩ := ht
    exact ⟨t, by rw [MonoidHom.comp_apply, (hdiag (ι t)).2.1]; exact ht⟩
  have hψ' : ∀ h, ((extChar hϖ ρ hc).comp ι) h = resA (σ.comp ι) h * (resD (σ.comp ι) h)⁻¹ :=
    fun h ↦ hψ (ι h)
  have heq : resCocycle ι (extCocycle hϖ σ hσ hψ) =
      extCocycle hϖ (σ.comp ι) (fun h ↦ hσ (ι h)) hψ' := rfl
  rw [heq]
  exact (H1π_extCocycle_eq_zero_iff hϖ (σ.comp ι) _ hψ').mpr hsplit

end TauTrack.GaloisSelmer
