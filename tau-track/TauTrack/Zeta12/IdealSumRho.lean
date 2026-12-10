module

public import TauTrack.Zeta12.TatePoleRho
public import TauTrack.GaussianSurface.IdealSum
public import TauTrack.Zeros.IdealCount
public import TauTrack.CMCurves.Level27Series
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Primary

/-!
# `L(H²(E_ρ × E_ρ)/ℚ(√−3), s)` as sums over the ideals of `ℤ[ρ]`

`GaussianSurface/IdealSum.lean` for the Eisenstein integers: ZETA12 task 1, last item. Over `ℚ(√−3)` all four
classes of `NS(E_ρ × E_ρ)` are defined, and the transcendental part of `H²` is a pair of Hecke
characters `ψ`, `ψ̄`. Here `ψ(𝔞) = α²` for the generator `α` of `𝔞` that is **primary**
(`α ≡ 2 mod 3`, TauCeti's `IsPrimaryEisenstein`), and `ψ(𝔞) = 0` when `3 ∣ N𝔞`.

## The character

* `psiRhoElt`: `α ↦ α²` on primary `α`, and `0` otherwise. In the coordinates `α = x₁ + x₀ρ`,
  primary means `x₁ ≡ 2` and `x₀ ≡ 0 (mod 3)` (`isPrimaryEisenstein_eisCoord`), and
  `α² = (x₁² − x₀²) + (2x₀x₁ − x₀²)ρ` (`psiRhoCoord_of_primary`).
* `psiRhoIdeal 𝔞 = Σ_u psiRhoElt(u·gen 𝔞)`, summed over the six units. TauCeti's
  `existsUnique_isPrimaryEisenstein_unit_mul` says exactly one associate is primary when
  `3 ∤ N𝔞`, so this is `α²` for the primary generator. `psiRhoIdeal_eq_zero_of_three_dvd`: it
  vanishes when `3 ∣ N𝔞`, since a primary element has norm prime to `3`. So the conductor is a
  power of `(1 − ρ)`.

## The ideal sums

* `idealCoeff_psiRhoIdeal`: **`Σ_{N𝔞 = n} ψ(𝔞) = c(n)`, the `n`-th coefficient of
  `η(3z)²η(9z)²Θ_{A₂}(3z)`.** The six units make `(𝔞, u) ↦ u·gen 𝔞` a bijection onto the elements
  of norm `n`. The primary ones correspond to S54's `heckeFibre` points `(A, B)`, with
  `A² + 27B² = 4n` and `A ≡ 2 (mod 3)`, by `x₀ = 3B`, `x₁ = (3B − A)/2`. Under this map
  `4(x₁² − x₀²) = A² − 27B² − 6AB` and `2x₀x₁ − x₀² = −3AB`. The `AB` terms cancel under `B ↦ −B`,
  and `Σ(A² − 27B²) = 4c(n)` is S54's `four_mul_coeff_eta27HexSeries`.
* `idealLSeries_psiRho`: `L(ψ, s) = L(ψ̄, s) = L(η(3z)²η(9z)²Θ_{A₂}(3z), s)` on `Re s > 5/2`.
* `LH2Eis_eq`: **`L(H²/ℚ(√−3), s) = ζ_{ℚ(√−3)}(s − 1)⁴ L(ψ, s) L(ψ̄, s)
  = (ζ(s − 1)L(χ₋₃, s − 1))⁴ L(f, s)²`**, the Tate classes by the Dedekind zeta function.
* `tate_ErhoErho_ideals`: its pole at `s = 2` has order `4`, equal to the rank of the
  Frobenius-fixed part of the model of `NS(E_ρ × E_ρ)` at split primes (fixed by definition of the
  model; the pole order is the analytic content).
* `psiRhoIdeal` is a function on ideals; its multiplicativity is not proved (not needed here).

The half-plane is `Re s > 5/2` (TauCeti's `LSeries_qExpansion_coeff_eq` for weight 3), not S62's
`Re s > 2`, which needed a coefficient bound.
-/

@[expose] public section

open NumberField Ideal Complex

namespace TauTrack.Zeta12

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder TauTrack.GaussianSurface TauTrack.HeckeCharacters TauTrack.TatePoles

/-! ### Coordinates and primary elements -/

/-- Primary in coordinates `x₁ + x₀ρ`: `x₁ ≡ 2`, `x₀ ≡ 0 (mod 3)`. -/
def IsPrimaryCoord (x : Fin 2 → ℤ) : Prop := x 1 % 3 = 2 ∧ x 0 % 3 = 0

instance : DecidablePred IsPrimaryCoord := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The real-basis part of `α²`: `x₁² − x₀²` on primary `α`. -/
def primRe (x : Fin 2 → ℤ) : ℤ := if IsPrimaryCoord x then x 1 ^ 2 - x 0 ^ 2 else 0

/-- The `ρ`-part of `α²`: `2x₀x₁ − x₀²` on primary `α`. -/
def primIm (x : Fin 2 → ℤ) : ℤ := if IsPrimaryCoord x then 2 * x 0 * x 1 - x 0 ^ 2 else 0

/-- `ψ` in coordinates. -/
noncomputable def psiRhoCoord (x : Fin 2 → ℤ) : ℂ := (primRe x : ℂ) + (primIm x : ℂ) * rho

theorem psiRhoCoord_of_primary {x : Fin 2 → ℤ} (h : IsPrimaryCoord x) :
    psiRhoCoord x = ((x 1 : ℂ) + x 0 * rho) ^ 2 := by
  simp only [psiRhoCoord, primRe, primIm, ite_eq_left h]
  push_cast
  linear_combination (-(x 0 : ℂ) ^ 2) * rho_sq

theorem psiRhoCoord_of_not_primary {x : Fin 2 → ℤ} (h : ¬ IsPrimaryCoord x) :
    psiRhoCoord x = 0 := by
  simp [psiRhoCoord, primRe, primIm, h]

/-! ### The lattice sums -/

/-- The lattice points of norm `n`: `x₀² − x₀x₁ + x₁² = n`. -/
def normSetRho (n : ℕ) : Set (Fin 2 → ℤ) := {x | x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = (n : ℤ)}

/-- From primary lattice points to S54's `heckeFibre`: `(A, B) = (3b − 2x₁, b)`, `x₀ = 3b`. -/
def toHecke (x : Fin 2 → ℤ) : ℤ × ℤ := (3 * (x 0 / 3) - 2 * x 1, x 0 / 3)

/-- The inverse: `x₀ = 3B`, `x₁ = (3B − A)/2`. -/
def ofHecke (v : ℤ × ℤ) : Fin 2 → ℤ := ![3 * v.2, (3 * v.2 - v.1) / 2]

theorem even_of_mem_heckeFibre {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ heckeFibre n) :
    Even (3 * v.2 - v.1) := by
  have hev : Even (v.1 ^ 2 + 27 * v.2 ^ 2) := ⟨2 * n, by rw [hv.1]; ring⟩
  simp only [parity_simps] at hev ⊢
  tauto

theorem toHecke_bij (n : ℕ) (w : (Fin 2 → ℤ) → ℤ) (g : ℤ × ℤ → ℤ)
    (hw : ∀ x, IsPrimaryCoord x → w x = g (toHecke x)) :
    ∑ᶠ x ∈ normSetRho n ∩ {x | IsPrimaryCoord x}, w x = ∑ᶠ v ∈ heckeFibre n, g v := by
  refine finsum_mem_bij toHecke ofHecke ?_ ?_ ?_ ?_ fun x hx ↦ hw x hx.2
  · rintro x ⟨hx, h1, h0⟩
    simp only [normSetRho, Set.mem_ofPred_eq] at hx
    obtain ⟨b, hb⟩ : ∃ b, x 0 = 3 * b := ⟨x 0 / 3, by omega⟩
    have hb' : x 0 / 3 = b := by omega
    simp only [heckeFibre, toHecke, Set.mem_ofPred_eq, hb']
    refine ⟨?_, by omega⟩
    rw [hb] at hx
    push_cast
    linear_combination 4 * hx
  · rintro v hv
    obtain ⟨m, hm⟩ := even_of_mem_heckeFibre hv
    have hm' : (3 * v.2 - v.1) / 2 = m := by omega
    have hv' := hv
    simp only [heckeFibre, Set.mem_ofPred_eq] at hv'
    have h2m : 2 * m = 3 * v.2 - v.1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [normSetRho, ofHecke, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, hm']
      have h4 : (4 : ℤ) * ((3 * v.2) ^ 2 - 3 * v.2 * m + m ^ 2) = 4 * n := by
        linear_combination hv'.1 - (3 * v.2 - 2 * m + v.1) * h2m
      linarith
    · simp only [ofHecke, Matrix.cons_val_one, Matrix.cons_val_zero, hm']
      omega
    · simp [ofHecke]
  · rintro x ⟨-, h1, h0⟩
    funext i
    fin_cases i
    all_goals (simp [ofHecke, toHecke]; try omega)
  · rintro v hv
    obtain ⟨m, hm⟩ := even_of_mem_heckeFibre hv
    simp only [toHecke, ofHecke, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext <;> simp <;> omega

theorem finsum_normSetRho_eq (n : ℕ) (f : (Fin 2 → ℤ) → ℤ)
    (hf : ∀ x, ¬ IsPrimaryCoord x → f x = 0) :
    ∑ᶠ x ∈ normSetRho n, f x = ∑ᶠ x ∈ normSetRho n ∩ {x | IsPrimaryCoord x}, f x := by
  refine finsum_mem_inter_support_eq' f _ _ fun x hx ↦ ?_
  have : IsPrimaryCoord x := by
    by_contra h
    exact hx (hf x h)
  simp [this]

theorem finsum_AB_heckeFibre (n : ℕ) : ∑ᶠ v ∈ heckeFibre n, v.1 * v.2 = 0 :=
  finsum_mem_involution (heckeFibre_finite n) (fun v ↦ (v.1, -v.2))
    (fun v hv ↦ by
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linarith [hv.1], hv.2⟩)
    (fun v _ ↦ by simp) (fun v _ ↦ by ring)

/-- **The `ρ`-part sums to zero**: `Σ (2x₀x₁ − x₀²) = −3 Σ AB = 0`. -/
theorem finsum_primIm (n : ℕ) : ∑ᶠ x ∈ normSetRho n, primIm x = 0 := by
  rw [finsum_normSetRho_eq n primIm fun x h ↦ by simp [primIm, h]]
  have := toHecke_bij n primIm (fun v ↦ -3 * (v.1 * v.2)) fun x hx ↦ by
    obtain ⟨b, hb⟩ : ∃ b, x 0 = 3 * b := ⟨x 0 / 3, by have := hx.2; omega⟩
    have hb' : x 0 / 3 = b := by omega
    simp only [primIm, toHecke, hx, ↓reduceIte]
    rw [hb', hb]
    ring
  rw [this, ← mul_finsum_mem, finsum_AB_heckeFibre, mul_zero]

/-- **The real part is the coefficient**: `Σ (x₁² − x₀²) = c(n)`. -/
theorem finsum_primRe (n : ℕ) : ∑ᶠ x ∈ normSetRho n, primRe x = PowerSeries.coeff n eta27HexSeries := by
  have h4 : 4 * ∑ᶠ x ∈ normSetRho n, primRe x = 4 * PowerSeries.coeff n eta27HexSeries := by
    rw [mul_finsum_mem, finsum_normSetRho_eq n _ fun x h ↦ by simp [primRe, h]]
    have := toHecke_bij n (fun x ↦ 4 * primRe x)
      (fun v ↦ (v.1 ^ 2 - 27 * v.2 ^ 2) - 6 * (v.1 * v.2)) fun x hx ↦ by
        obtain ⟨b, hb⟩ : ∃ b, x 0 = 3 * b := ⟨x 0 / 3, by have := hx.2; omega⟩
        have hb' : x 0 / 3 = b := by omega
        simp only [primRe, toHecke, hx, ↓reduceIte]
        rw [hb', hb]
        ring
    rw [this, finsum_mem_sub_distrib _ _ (heckeFibre_finite _),
      ← mul_finsum_mem, finsum_AB_heckeFibre, mul_zero, sub_zero,
      four_mul_coeff_eta27HexSeries]
  linarith

/-! ### The Eisenstein integers -/

section Eis

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

instance : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K

/-- `x ↦ x₁ + x₀ρ`, as an equivalence. -/
noncomputable def eisCoordEquiv : (Fin 2 → ℤ) ≃ 𝓞 K :=
  Equiv.ofBijective (eisCoord K) (eisCoord_bijective K)

theorem isPrimaryEisenstein_eisCoord (x : Fin 2 → ℤ) :
    TauCeti.IsPrimaryEisenstein (eisCoord K x) ↔ IsPrimaryCoord x := by
  rw [eisCoord, (IsCyclotomicExtension.zeta_spec 3 ℚ K).isPrimaryEisenstein_add_mul_iff,
    IsPrimaryCoord, Int.ModEq, Int.ModEq]
  norm_num

/-- **`ψ` on elements**: `α ↦ α²` if `α` is primary, `0` otherwise, with `ρ ↦ e^{2πi/3}`. -/
noncomputable def psiRhoElt (α : 𝓞 K) : ℂ := psiRhoCoord ((eisCoordEquiv K).symm α)

theorem psiRhoElt_eisCoord (x : Fin 2 → ℤ) : psiRhoElt K (eisCoord K x) = psiRhoCoord x := by
  rw [psiRhoElt, show eisCoord K x = eisCoordEquiv K x from rfl, Equiv.symm_apply_apply]

theorem psiRhoElt_eq_sq {α : 𝓞 K} (h : TauCeti.IsPrimaryEisenstein α) :
    ∃ x : Fin 2 → ℤ, eisCoord K x = α ∧ psiRhoElt K α = ((x 1 : ℂ) + x 0 * rho) ^ 2 := by
  obtain ⟨x, rfl⟩ := (eisCoordEquiv K).surjective α
  refine ⟨x, rfl, ?_⟩
  have hx : eisCoordEquiv K x = eisCoord K x := rfl
  rw [hx, isPrimaryEisenstein_eisCoord] at h
  rw [hx, psiRhoElt_eisCoord, psiRhoCoord_of_primary h]

theorem psiRhoElt_of_not_primary {α : 𝓞 K} (h : ¬ TauCeti.IsPrimaryEisenstein α) :
    psiRhoElt K α = 0 := by
  obtain ⟨x, rfl⟩ := (eisCoordEquiv K).surjective α
  have hx : eisCoordEquiv K x = eisCoord K x := rfl
  rw [hx, isPrimaryEisenstein_eisCoord] at h
  rw [hx, psiRhoElt_eisCoord, psiRhoCoord_of_not_primary h]

theorem card_units_eis : Nat.card (𝓞 K)ˣ = 6 := by
  have : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by norm_num)
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr (finrank_eisenstein K),
    discr_eisenstein K]
  norm_num

instance : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by rw [card_units_eis]; norm_num)

/-- **`ψ` on ideals**: the sum of `ψ` over the six generators. Exactly one of them is primary when
`3 ∤ N𝔞` (`psiRhoIdeal_eq_primary`), so this is `α²` for the primary generator `α`. As defined it is
a function on ideals; its multiplicativity (which makes it the Hecke character) is not proved here,
and nothing below uses it: the ideal sums are coefficient identities. -/
noncomputable def psiRhoIdeal (I : Ideal (𝓞 K)) : ℂ :=
  ∑ᶠ u : (𝓞 K)ˣ, psiRhoElt K (u * Submodule.IsPrincipal.generator I)

/-- Generators of ideals of norm `n ≠ 0` are pairs (ideal, unit), for `ℤ[ρ]`. -/
noncomputable def idealUnitEquivRho {n : ℕ} (hn : n ≠ 0) :
    {I : Ideal (𝓞 K) // absNorm I = n} × (𝓞 K)ˣ ≃ {α : 𝓞 K // absNorm (span {α}) = n} := by
  have key : ∀ (I : Ideal (𝓞 K)) (u : (𝓞 K)ˣ),
      span {(u : 𝓞 K) * Submodule.IsPrincipal.generator I} = I := fun I u => by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, Ideal.span_singleton_generator]
  refine Equiv.ofBijective (fun p => ⟨(p.2 : 𝓞 K) * Submodule.IsPrincipal.generator p.1.1, by
    rw [key]; exact p.1.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨I, hI⟩, u⟩ ⟨⟨I', hI'⟩, u'⟩ h
    have h1 : (u : 𝓞 K) * Submodule.IsPrincipal.generator I =
        (u' : 𝓞 K) * Submodule.IsPrincipal.generator I' := congrArg Subtype.val h
    have hII : I = I' := by
      rw [← key I u, ← key I' u', h1]
    subst hII
    have hg : Submodule.IsPrincipal.generator I ≠ 0 := by
      intro h0
      have hbot : I = ⊥ := by
        rw [← Ideal.span_singleton_generator I, h0]
        simp
      rw [hbot] at hI
      simp at hI
      exact hn hI.symm
    have hu : (u : 𝓞 K) = u' := mul_right_cancel₀ hg h1
    rw [Units.ext hu]
  · rintro ⟨α, hα⟩
    have hassoc : Associated (Submodule.IsPrincipal.generator (span {α})) α :=
      Ideal.span_singleton_eq_span_singleton.mp (Ideal.span_singleton_generator _)
    obtain ⟨u, hu⟩ := hassoc
    exact ⟨⟨⟨span {α}, hα⟩, u⟩, Subtype.ext ((mul_comm _ _).trans hu)⟩

theorem idealUnitEquivRho_apply {n : ℕ} (hn : n ≠ 0)
    (p : {I : Ideal (𝓞 K) // absNorm I = n} × (𝓞 K)ˣ) :
    ((idealUnitEquivRho K hn p : {α : 𝓞 K // absNorm (span {α}) = n}) : 𝓞 K) =
      (p.2 : 𝓞 K) * Submodule.IsPrincipal.generator p.1.1 := rfl

/-- Lattice points of norm `n` and elements of `ℤ[ρ]` generating ideals of norm `n`. -/
noncomputable def coordNormEquivRho (n : ℕ) :
    normSetRho n ≃ {α : 𝓞 K // absNorm (span {α}) = n} :=
  Equiv.subtypeEquiv (eisCoordEquiv K) fun x => by
    rw [eisCoordEquiv, Equiv.ofBijective_apply, normSetRho, Set.mem_ofPred_eq,
      ← absNorm_span_eisCoord K x, Nat.cast_inj]

/-- **`η(3z)²η(9z)²Θ_{A₂}(3z)` is the theta series of `ψ` over the ideals of `ℤ[ρ]`**:
`Σ_{N𝔞 = n} ψ(𝔞) = c(n)`. -/
theorem idealCoeff_psiRhoIdeal {n : ℕ} (hn : n ≠ 0) :
    idealCoeff K (psiRhoIdeal K) n = ((PowerSeries.coeff n eta27HexSeries : ℤ) : ℂ) := by
  have : Finite {α : 𝓞 K // absNorm (span {α}) = n} := Finite.of_equiv _ (idealUnitEquivRho K hn)
  have hfin : (normSetRho n).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (coordNormEquivRho K n).symm)
  let := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
  let := Fintype.ofFinite (𝓞 K)ˣ
  let := Fintype.ofFinite {α : 𝓞 K // absNorm (span {α}) = n}
  let := hfin.fintype
  -- `Σ_𝔞 Σ_u ψ(u·gen 𝔞) = Σ_α ψ(α)`
  have h1 : idealCoeff K (psiRhoIdeal K) n =
      ∑ α : {α : 𝓞 K // absNorm (span {α}) = n}, psiRhoElt K α := by
    rw [idealCoeff, finsum_eq_sum_of_fintype]
    simp only [psiRhoIdeal, finsum_eq_sum_of_fintype]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (idealUnitEquivRho K hn)
      (fun p ↦ psiRhoElt K ((p.2 : 𝓞 K) * Submodule.IsPrincipal.generator p.1.1))
      (fun α ↦ psiRhoElt K α) (fun p ↦ by rw [idealUnitEquivRho_apply])]
  -- `Σ_α ψ(α) = Σ_{x ∈ normSetRho n} ψ(x)`
  have h2 : ∑ α : {α : 𝓞 K // absNorm (span {α}) = n}, psiRhoElt K α =
      ∑ x ∈ hfin.toFinset, psiRhoCoord x := by
    rw [← Fintype.sum_equiv (coordNormEquivRho K n) (fun x ↦ psiRhoCoord x)
      (fun α ↦ psiRhoElt K α) (fun x ↦ ?_)]
    · rw [Set.Finite.toFinset]
      exact Finset.sum_set_coe (f := fun x ↦ psiRhoCoord x) (normSetRho n)
    · exact (psiRhoElt_eisCoord K x).symm
  have hRe := finsum_primRe n
  have hIm := finsum_primIm n
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hRe hIm
  rw [h1, h2]
  simp only [psiRhoCoord, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← Int.cast_sum, ← Int.cast_sum, hRe, hIm]
  simp

/-- `N(ρ − 1) = 3`: `ρ − 1` is the prime over `3`. -/
theorem absNorm_span_zeta_sub_one :
    absNorm (span {(IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1}) = 3 := by
  have h := absNorm_span_eisCoord K ![1, -1]
  have e : eisCoord K ![1, -1] = (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1 := by
    simp [eisCoord]; ring
  rw [e] at h
  have h3 : (absNorm (span {(IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1}) : ℤ) = 3 := by
    rw [h]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  exact_mod_cast h3

/-- **`ψ(𝔞)` is `α²` for the primary generator** when `3 ∤ N𝔞`: exactly one of the six generators
is primary (TauCeti's `existsUnique_isPrimaryEisenstein_unit_mul`), and `ψ` vanishes on the
others. -/
theorem psiRhoIdeal_eq_primary (I : Ideal (𝓞 K)) (h : ¬ 3 ∣ absNorm I) :
    ∃ α : 𝓞 K, span {α} = I ∧ TauCeti.IsPrimaryEisenstein α ∧ psiRhoIdeal K I = psiRhoElt K α := by
  set g := Submodule.IsPrincipal.generator I
  have hg : ¬ (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1 ∣ g := by
    intro hd
    apply h
    rw [← absNorm_span_zeta_sub_one K, ← Ideal.span_singleton_generator I]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr hd)
  obtain ⟨u, hu, huniq⟩ := (IsCyclotomicExtension.zeta_spec 3 ℚ K).existsUnique_isPrimaryEisenstein_unit_mul hg
  refine ⟨u * g, ?_, hu, ?_⟩
  · rw [Ideal.span_singleton_mul_left_unit u.isUnit, Ideal.span_singleton_generator]
  · rw [psiRhoIdeal]
    exact finsum_eq_single _ u fun v hv ↦
      psiRhoElt_of_not_primary K fun hp ↦ hv (huniq v hp)

/-- **`ψ` vanishes when `3 ∣ N𝔞`**: a primary element has norm prime to `3`. So the conductor of
`ψ` is a power of `(1 − ρ)`, the prime over `3`. -/
theorem psiRhoIdeal_eq_zero_of_three_dvd {I : Ideal (𝓞 K)} (h : 3 ∣ absNorm I) :
    psiRhoIdeal K I = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun u ↦ psiRhoElt_of_not_primary K fun hp ↦ ?_
  have hc := hp.absNorm_span_singleton_coprime_three
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, Ideal.span_singleton_generator] at hc
  have := Nat.Coprime.coprime_dvd_left h hc
  norm_num at this

/-- `ψ̄ = conj ∘ ψ`. -/
noncomputable def psiBarRhoIdeal (I : Ideal (𝓞 K)) : ℂ := starRingEnd ℂ (psiRhoIdeal K I)

theorem idealCoeff_psiBarRhoIdeal {n : ℕ} (hn : n ≠ 0) :
    idealCoeff K (psiBarRhoIdeal K) n = ((PowerSeries.coeff n eta27HexSeries : ℤ) : ℂ) := by
  let := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
  have h := idealCoeff_psiRhoIdeal K hn
  rw [idealCoeff, finsum_eq_sum_of_fintype] at h ⊢
  simp only [psiBarRhoIdeal]
  rw [← map_sum, h, ← Complex.ofReal_intCast, Complex.conj_ofReal]

/-- The Dirichlet series of `c(n)` is `L(η(3z)²η(9z)²Θ_{A₂}(3z), s)` on `Re s > 5/2`. -/
theorem LSeries_eta27Hex {s : ℂ} (hs : 5 / 2 < s.re) :
    LSeries (fun n ↦ ((PowerSeries.coeff n eta27HexSeries : ℤ) : ℂ)) s =
      ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s := by
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 3) eta27HexForm
    (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  rw [← h]
  congr 1
  funext n
  exact (qExpansion_eta27HexForm_coeff n).symm

/-- **`L(ψ, s) = L(η(3z)²η(9z)²Θ_{A₂}(3z), s)` as a sum over the ideals of `ℤ[ρ]`**, on
`Re s > 5/2`. -/
theorem idealLSeries_psiRho {s : ℂ} (hs : 5 / 2 < s.re) :
    idealLSeries K (psiRhoIdeal K) s =
      ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s := by
  rw [idealLSeries, LSeries_congr (g := fun n ↦ ((PowerSeries.coeff n eta27HexSeries : ℤ) : ℂ))
    (fun {n} hn ↦ idealCoeff_psiRhoIdeal K hn) s]
  exact LSeries_eta27Hex hs

theorem idealLSeries_psiBarRho {s : ℂ} (hs : 5 / 2 < s.re) :
    idealLSeries K (psiBarRhoIdeal K) s =
      ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s := by
  rw [idealLSeries, LSeries_congr (g := fun n ↦ ((PowerSeries.coeff n eta27HexSeries : ℤ) : ℂ))
    (fun {n} hn ↦ idealCoeff_psiBarRhoIdeal K hn) s]
  exact LSeries_eta27Hex hs

/-- **`L(H²(E_ρ × E_ρ)/ℚ(√−3), s)` as sums over the ideals of `ℤ[ρ]`**, *defined* as the product
of four copies of `ζ_{ℚ(√−3)}(s − 1)`, one for each class of `NS`, and the ideal series of `ψ`, `ψ̄`.
That this product is the L-function of `H²` (Künneth and the CM decomposition) is the reading, not a
theorem here; `LH2Eis_eq` evaluates the product. -/
noncomputable def LH2Eis (s : ℂ) : ℂ :=
  idealLSeries K (fun I ↦ (absNorm I : ℂ)) s ^ 4 * idealLSeries K (psiRhoIdeal K) s *
    idealLSeries K (psiBarRhoIdeal K) s

/-- **`L(H²/ℚ(√−3), s) = (ζ(s − 1)L(χ₋₃, s − 1))⁴ · L(f, s)²`** on `Re s > 5/2`. -/
theorem LH2Eis_eq {s : ℂ} (hs : 5 / 2 < s.re) :
    LH2Eis K s = (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
      ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2 := by
  rw [LH2Eis, idealLSeries_absNorm, dedekindZeta_eisenstein K (by simp; linarith),
    idealLSeries_psiRho K hs, idealLSeries_psiBarRho K hs]
  ring

/-- **The shape of Tate's conjecture over `ℚ(√−3)`, by ideals**: the product `LH2Eis` of ideal
series agrees on `Re s > 5/2` with a function that has a pole of order `4` at `s = 2`. The order is
stated as the rank of the Frobenius-fixed part of the model of `NS(E_ρ × E_ρ)` at split primes
(`galoisInvRho splitRho`, `GaloisRho.lean`), where the fixing holds by the model's definition: the
two conjuncts are independent facts (an analytic pole order, a count in the model) that agree. -/
theorem tate_ErhoErho_ideals :
    (∀ s : ℂ, 5 / 2 < s.re → LH2Eis K s =
      (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) ∧
    HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) 2
      (Module.finrank ℤ (galoisInvRho splitRho)) := by
  refine ⟨fun s hs ↦ LH2Eis_eq K hs, ?_⟩
  rw [tate_shape_eisenstein.2]
  exact tate_shape_eisenstein.1

end Eis

end TauTrack.Zeta12
