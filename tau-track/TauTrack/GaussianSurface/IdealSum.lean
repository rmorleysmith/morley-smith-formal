module

public import TauTrack.GaussianSurface.GaloisTate
public import TauTrack.GaussianSurface.HeckeBridge
public import TauTrack.Zeros.IdealCount

/-!
# `L(H²(E_i × E_i)/ℚ(i), s)` as sums over the ideals of `ℤ[i]`

Over `ℚ(i)` the four algebraic classes of `H²(E_i × E_i)` are fixed by every Frobenius, and the
transcendental part splits as the two Hecke characters `ψ(α) = λ(α)α²` and `ψ̄` (S41's `psiGauss`).
Here every factor is written as a sum over the ideals of `𝓞 K = ℤ[i]`, using Mathlib's ideals and
its `dedekindZeta`, not as a series over pairs `(a, b)`.

* `idealCoeff_psiIdeal`: **`Σ_{N𝔞 = n} ψ(𝔞) = c(n)`**, the `n`-th coefficient of `η(4z)⁶`. The
  four units of `ℤ[i]` make the map `(𝔞, u) ↦ u·gen(𝔞)` a bijection onto the elements of norm `n`,
  and `ψ` is unit-invariant, so this is `¼ Σ_{a²+b²=n} ψ(a + bi)`, S41's `psiCoeff`.
* `psiIdeal_eq_zero_of_even`: `ψ` vanishes on ideals of even norm (conductor at `(1 + i)`).
* `idealLSeries_absNorm`: `Σ_𝔞 N𝔞^{1−s} = ζ_{ℚ(i)}(s − 1)`.
* `idealLSeries_psi`, `idealLSeries_psiBar`: `L(ψ, s) = L(ψ̄, s) = L(η(4z)⁶, s)` on `Re s > 2`.
* `LH2Gauss_eq`: `L(H²/ℚ(i), s) = (ζ(s − 1)L(χ₋₄, s − 1))⁴ L(η(4z)⁶, s)²`.
* `LH2Gauss_mul_eq`: **`(1 − 2^{1−s}) L(H²/ℚ(i), s) = L(H², s) L(H² ⊗ χ₋₄, s)`**. GaloisTate's
  coefficientwise twist differs from the true base change only by the Euler factor of one copy of
  `ζ_{ℚ(i)}(s − 1)` at `(1 + i)`: that is the factor at `2`, now explained.
* `tate_EiEi_ideals`: the pole of order `4 = rank NS` at `s = 2`, from the ideal sums.
* `idealLSeries_absNorm_eq_realEisenstein`: for `K = ℚ(i)`, the Tate-class factor is the orbit
  sum `¼E*(i, s − 1)` of the square lattice: ideal counts from the Eisenstein series.

## Status (29 Nov 2026)

* Done: the whole of `L(H²/ℚ(i), s)` as ideal sums, its factorisation, the factor at `2`, and the
  pole of order `4`; standard axioms only.
* Not done: `ψ` as Mathlib's idelic `HeckeCharacter` (`NumberField.HeckeCharacter.LFunction`).
  Ours is S41's `HeckeCharacterPID` on generators; the bridge needs the idèle class group of `ℚ(i)`
  with modulus `(1 + i)³`. Moderate.
* Not done, and not feasible on today's libraries: étale `H²(E_i × E_i, ℚ_ℓ)` and the cycle class
  map. Survey of 29 Nov 2026: Mathlib has the étale site and an `EllAdicCohomology` definition with
  no theorems, and no Tate module, cycle class map or Weil conjectures; TauCeti has
  `tateModuleGaloisRepresentation` and `mapLinearMap` but no `trace(Frob | T_ℓ) = a_q`; AxiomMath's
  Weil project has `Hⁿ_ét` with Frobenius on Lean v4.34.0-rc2; Stacks' unreviewed frontier has
  Künneth and an abstract `CycleClassMap` on v4.36.0 (ours: v4.37.0-rc1). The nearest route is
  `End(T_ℓ E_i)` through TauCeti, giving `H¹ ⊗ H¹` and so the `Hom` part of `H²` by Künneth by hand.
-/

@[expose] public section

open NumberField Ideal Complex

namespace TauTrack.GaussianSurface

open TauTrack.HeckeCharacters TauTrack.TatePoles TauTrack.LatticeLadder
open scoped GaussianInt

section Gauss

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

instance : IsPrincipalIdealRing (𝓞 K) := TauCeti.isPrincipalIdealRing_ringOfIntegers_four K

/-- The coordinates `(a, b) ↦ b + a i` of `𝓞 K`, as an equivalence. -/
noncomputable def gaussCoordEquiv : (Fin 2 → ℤ) ≃ 𝓞 K :=
  Equiv.ofBijective _ (gaussCoord_bijective K)

theorem gaussCoord_mul (x y : Fin 2 → ℤ) :
    gaussCoord K x * gaussCoord K y =
      gaussCoord K ![x 1 * y 0 + x 0 * y 1, x 1 * y 1 - x 0 * y 0] := by
  have hsq := (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger_isPrimitiveRoot.sq_eq_neg_one
  unfold gaussCoord
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination ((x 0 : 𝓞 K) * y 0) * hsq

theorem gaussCoord_one : gaussCoord K ![0, 1] = 1 := by
  simp [gaussCoord]

/-- **`𝓞(ℚ(i)) → GaussianInt`**, `b + a i ↦ b + a i`. -/
noncomputable def toZi (α : 𝓞 K) : GaussianInt :=
  ⟨(gaussCoordEquiv K).symm α 1, (gaussCoordEquiv K).symm α 0⟩

theorem toZi_gaussCoord (x : Fin 2 → ℤ) : toZi K (gaussCoord K x) = ⟨x 1, x 0⟩ := by
  have h : (gaussCoordEquiv K).symm (gaussCoord K x) = x := (gaussCoordEquiv K).symm_apply_apply x
  simp [toZi, h]

theorem toZi_mul (α β : 𝓞 K) : toZi K (α * β) = toZi K α * toZi K β := by
  obtain ⟨x, rfl⟩ := (gaussCoord_bijective K).2 α
  obtain ⟨y, rfl⟩ := (gaussCoord_bijective K).2 β
  rw [gaussCoord_mul, toZi_gaussCoord, toZi_gaussCoord, toZi_gaussCoord]
  apply Zsqrtd.ext <;> simp; ring

theorem toZi_one : toZi K 1 = 1 := by
  rw [← gaussCoord_one, toZi_gaussCoord]; rfl

theorem isUnit_toZi (u : (𝓞 K)ˣ) : IsUnit (toZi K u) :=
  isUnit_iff_exists_inv.mpr ⟨toZi K (u⁻¹ : (𝓞 K)ˣ), by rw [← toZi_mul, Units.mul_inv, toZi_one]⟩

/-- S41's `ψ(α) = λ(α)α²` on `𝓞 K`. -/
noncomputable def psiK (α : 𝓞 K) : ℂ := psiGauss (toZi K α)

theorem psiK_unit_mul (u : (𝓞 K)ˣ) (α : 𝓞 K) : psiK K (u * α) = psiK K α := by
  rw [psiK, psiK, toZi_mul, HeckeCharacterPID.map_mul, ← (isUnit_toZi K u).unit_spec,
    HeckeCharacterPID.map_unit, one_mul]

/-- **`ψ` on the ideals of `GaussianInt`**: its value at the generator, which does not depend on the
choice since `ψ` is trivial on units. -/
noncomputable def psiIdeal (I : Ideal (𝓞 K)) : ℂ := psiK K (Submodule.IsPrincipal.generator I)

/-- The sum of `f` over the ideals of norm `n`. -/
noncomputable def idealCoeff (f : Ideal (𝓞 K) → ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ I : {I : Ideal (𝓞 K) // absNorm I = n}, f I

instance (n : ℕ) : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype

theorem card_units_gauss : Nat.card (𝓞 K)ˣ = 4 := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hmin := hζ.minpoly_toInteger_eq_X_sq_add_one
  have hgen : Algebra.adjoin ℚ {(hζ.toInteger : K)} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hK : Module.finrank ℚ K = 2 := TauCeti.NumberField.GaussianRationals.finrank_eq_two hmin hgen
  have hdisc : discr K = -4 := TauCeti.NumberField.GaussianRationals.discr_eq_neg_four hmin hgen
  have : IsTotallyComplex K := TauCeti.NumberField.GaussianRationals.isTotallyComplex hmin
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, ite_eq_left hdisc]

instance : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by rw [card_units_gauss]; norm_num)

/-- Generators of ideals of norm `n ≠ 0` are pairs (ideal, unit). -/
noncomputable def idealUnitEquiv {n : ℕ} (hn : n ≠ 0) :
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

theorem idealUnitEquiv_apply {n : ℕ} (hn : n ≠ 0) (p : {I : Ideal (𝓞 K) // absNorm I = n} × (𝓞 K)ˣ) :
    ((idealUnitEquiv K hn p : {α : 𝓞 K // absNorm (span {α}) = n}) : 𝓞 K) =
      (p.2 : 𝓞 K) * Submodule.IsPrincipal.generator p.1.1 := rfl

/-- Lattice points of norm `n` and elements of `𝓞 K` generating ideals of norm `n`. -/
noncomputable def coordNormEquiv (n : ℕ) :
    {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} ≃ {α : 𝓞 K // absNorm (span {α}) = n} :=
  Equiv.subtypeEquiv (gaussCoordEquiv K) fun x => by
    rw [gaussCoordEquiv, Equiv.ofBijective_apply, ← absNorm_span_gaussCoord K x, Nat.cast_inj]

/-- Lattice points of norm `n` and S41's `normPairs n`, `x ↦ (x₁, x₀)`. -/
def coordPairsEquiv (n : ℕ) :
    {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} ≃ normPairs n where
  toFun x := ⟨(x.1 1, x.1 0), by
    have h := x.2
    simp only [normPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by linarith⟩ <;>
      nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 0 - 1),
        sq_nonneg (x.1 1 - 1), sq_nonneg (x.1 0 + 1), sq_nonneg (x.1 1 + 1)]⟩
  invFun p := ⟨![p.1.2, p.1.1], by
    have h := p.2
    simp only [normPairs, Finset.mem_filter] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [h.2]⟩
  left_inv x := by
    apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv p := by
    apply Subtype.ext; rfl

theorem finite_absNorm_span (n : ℕ) : Finite {α : 𝓞 K // absNorm (span {α}) = n} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : {α : 𝓞 K // absNorm (span {α}) = 0} ≃ {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = ((0 : ℕ) : ℤ)} :=
      (coordNormEquiv K 0).symm
    have : Finite {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = ((0 : ℕ) : ℤ)} :=
      Finite.of_equiv _ (coordPairsEquiv 0).symm
    exact Finite.of_equiv _ (coordNormEquiv K 0)
  · exact Finite.of_equiv _ (idealUnitEquiv K hn)

/-- **`η(4z)⁶` is the theta series of `ψ` over the ideals of `GaussianInt`**:
`Σ_{N𝔞 = n} ψ(𝔞) = c(n)`, the `n`-th coefficient of `η(4z)⁶`. -/
theorem idealCoeff_psiIdeal {n : ℕ} (hn : n ≠ 0) :
    idealCoeff K (psiIdeal K) n = (rungIFun 2 n : ℂ) := by
  have := finite_absNorm_span K n
  let := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
  let := Fintype.ofFinite (𝓞 K)ˣ
  let := Fintype.ofFinite {α : 𝓞 K // absNorm (span {α}) = n}
  have : Finite {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} :=
    Finite.of_equiv _ (coordNormEquiv K n).symm
  let := Fintype.ofFinite {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)}
  -- `4 Σ_𝔞 ψ(𝔞) = Σ_α ψ(α)`
  have h4 : (4 : ℂ) * ∑ I : {I : Ideal (𝓞 K) // absNorm I = n}, psiIdeal K I =
      ∑ α : {α : 𝓞 K // absNorm (span {α}) = n}, psiK K α := by
    rw [← Fintype.sum_equiv (idealUnitEquiv K hn) (fun p ↦ psiIdeal K p.1)
      (fun α ↦ psiK K α) (fun p ↦ ?_), Fintype.sum_prod_type]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Fintype.card_eq_nat_card, card_units_gauss]
      push_cast; ring
    · rw [idealUnitEquiv_apply, psiK_unit_mul]; rfl
  -- `Σ_α ψ(α) = Σ_{normPairs} ψ = 4 psiCoeff n`
  have hα : ∑ α : {α : 𝓞 K // absNorm (span {α}) = n}, psiK K α =
      ∑ p ∈ normPairs n, psiGauss ⟨p.1, p.2⟩ := by
    rw [← Finset.sum_coe_sort (normPairs n)]
    rw [← Fintype.sum_equiv ((coordNormEquiv K n).symm.trans (coordPairsEquiv n))
      (fun α ↦ psiK K α) (fun p ↦ psiGauss ⟨p.1.1, p.1.2⟩) (fun α ↦ ?_)]
    obtain ⟨x, rfl⟩ := (coordNormEquiv K n).surjective α
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hx : ((coordNormEquiv K n x : {α : 𝓞 K // absNorm (span {α}) = n}) : 𝓞 K) =
        gaussCoord K x := rfl
    rw [hx, psiK, toZi_gaussCoord]
    rfl
  have hc := psiCoeff_eq_rungFun n
  rw [psiCoeff] at hc
  rw [idealCoeff, finsum_eq_sum_of_fintype, ← hc]
  have : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ this
  rw [h4, hα]
  ring

/-- **`ψ` vanishes on the ideals of even norm**: the conductor of `ψ` is a power of `(1 + i)`, the
prime over `2`. So the Euler factor of `L(ψ, s)` at `(1 + i)` is `1`. -/
theorem psiIdeal_eq_zero_of_even {I : Ideal (𝓞 K)} (h : Even (absNorm I)) : psiIdeal K I = 0 := by
  obtain ⟨x, hx⟩ := (gaussCoord_bijective K).2 (Submodule.IsPrincipal.generator I)
  have hN := absNorm_span_gaussCoord K x
  rw [hx, Ideal.span_singleton_generator] at hN
  rw [psiIdeal, ← hx, psiK, toZi_gaussCoord, psiGauss_apply]
  have h0 : gaussSign ⟨x 1, x 0⟩ = 0 := by
    by_contra h0
    have ho := odd_norm_of_gaussSign_ne_zero h0
    have e : (⟨x 1, x 0⟩ : GaussianInt).norm = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Zsqrtd.norm_def]; ring
    rw [e, ← hN] at ho
    exact (Int.not_even_iff_odd.mpr ho) (by exact_mod_cast h)
  rw [h0]; simp

/-- `ψ̄ = conj ∘ ψ`, the conjugate character (`ψ(ᾱ) = conj ψ(α)`, S41's `psiGauss_star`). -/
noncomputable def psiBarIdeal (I : Ideal (𝓞 K)) : ℂ := starRingEnd ℂ (psiIdeal K I)

theorem idealCoeff_psiBarIdeal {n : ℕ} (hn : n ≠ 0) :
    idealCoeff K (psiBarIdeal K) n = (rungIFun 2 n : ℂ) := by
  let := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
  have h := idealCoeff_psiIdeal K hn
  rw [idealCoeff, finsum_eq_sum_of_fintype] at h ⊢
  simp only [psiBarIdeal]
  rw [← map_sum, h, ← Complex.ofReal_intCast, Complex.conj_ofReal]

/-- The `L`-series of `f` summed over the ideals of `ℤ[i]`: `Σ_𝔞 f(𝔞) N𝔞^{−s}`. -/
noncomputable def idealLSeries (f : Ideal (𝓞 K) → ℂ) (s : ℂ) : ℂ := LSeries (idealCoeff K f) s

omit [IsCyclotomicExtension {4} ℚ K] in
theorem idealCoeff_absNorm (n : ℕ) :
    idealCoeff K (fun I ↦ (absNorm I : ℂ)) n =
      (n : ℂ) * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ) := by
  let := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
  rw [idealCoeff, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun I _ ↦ by rw [I.2],
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

omit [IsCyclotomicExtension {4} ℚ K] in
/-- **`Σ_𝔞 N𝔞 · N𝔞^{−s} = ζ_{ℚ(i)}(s − 1)`**, with Mathlib's Dedekind zeta function. -/
theorem idealLSeries_absNorm (s : ℂ) :
    idealLSeries K (fun I ↦ (absNorm I : ℂ)) s = dedekindZeta K (s - 1) := by
  rw [idealLSeries, funext (idealCoeff_absNorm K), LSeries_mul_self]
  rfl

/-- **`L(ψ, s) = L(η(4z)⁶, s)` as a sum over the ideals of `ℤ[i]`**, on `Re s > 2`. -/
theorem idealLSeries_psi {s : ℂ} (hs : 2 < s.re) :
    idealLSeries K (psiIdeal K) s =
      ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s := by
  rw [idealLSeries, LSeries_congr (g := TauTrack.LatticeLadder.rungICoeff 2) (fun {n} hn ↦ idealCoeff_psiIdeal K hn) s]
  exact LSeries_rungCoeff_two_eq_L hs

theorem idealLSeries_psiBar {s : ℂ} (hs : 2 < s.re) :
    idealLSeries K (psiBarIdeal K) s =
      ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s := by
  rw [idealLSeries,
    LSeries_congr (g := TauTrack.LatticeLadder.rungICoeff 2) (fun {n} hn ↦ idealCoeff_psiBarIdeal K hn) s]
  exact LSeries_rungCoeff_two_eq_L hs

/-- **`L(H²(E_i × E_i)/ℚ(i), s)` as sums over the ideals of `ℤ[i]`**: four copies of the Tate class
`ζ_{ℚ(i)}(s − 1)`, one for each curve, and the two Hecke characters `ψ`, `ψ̄`. -/
noncomputable def LH2Gauss (s : ℂ) : ℂ :=
  idealLSeries K (fun I ↦ (absNorm I : ℂ)) s ^ 4 * idealLSeries K (psiIdeal K) s *
    idealLSeries K (psiBarIdeal K) s

/-- **`L(H²/ℚ(i), s) = (ζ(s − 1)L(χ₋₄, s − 1))⁴ · L(η(4z)⁶, s)²`** on `Re s > 2`. -/
theorem LH2Gauss_eq {s : ℂ} (hs : 2 < s.re) :
    LH2Gauss K s = (riemannZeta (s - 1) * chiFour.LFunction (s - 1)) ^ 4 *
      ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s ^ 2 := by
  rw [LH2Gauss, idealLSeries_absNorm, dedekindZeta_gaussian K (by simp; linarith),
    idealLSeries_psi K hs, idealLSeries_psiBar K hs]
  ring

/-- **The coefficientwise twist was off only at `2`**: `(1 − 2^{1−s}) · L(H²/ℚ(i), s) =
L(H², s) · L(H² ⊗ χ₋₄, s)`. The factor is the Euler factor at `(1 + i)` of one copy of
`ζ_{ℚ(i)}(s − 1)`, which the twist loses. -/
theorem LH2Gauss_mul_eq {s : ℂ} (hs : 2 < s.re) :
    (1 - (2 : ℂ) ^ (-(s - 1))) * LH2Gauss K s = LH2 s * LH2tw s := by
  have hs2 : s ≠ 2 := fun h ↦ by rw [h] at hs; norm_num at hs
  rw [LH2_mul_LH2tw hs2, LH2Gauss_eq K hs]

open TauTrack.HeckeCharacters TauTrack.TatePoles in
/-- **The shape of Tate's conjecture over `ℚ(i)`, by ideals**: `L(H²/ℚ(i), s)`, written as sums
over the ideals of `ℤ[i]`, continues past `Re s > 2` to a function with a pole of order `4` at
`s = 2`, the rank of `NS(E_i × E_i)`, all of which is fixed by Frobenius at the split primes. -/
theorem tate_EiEi_ideals :
    (∀ s : ℂ, 2 < s.re → LH2Gauss K s =
      (riemannZeta (s - 1) * chiFour.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s ^ 2) ∧
    HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiFour.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) TauTrack.LatticeLadder.eta16Form s ^ 2) 2
      (Module.finrank ℤ (galoisInv splitPrimes)) := by
  refine ⟨fun s hs ↦ LH2Gauss_eq K hs, ?_⟩
  rw [finrank_galoisInv_splitPrimes]
  exact tate_shape_gauss.1

end Gauss

open UpperHalfPlane in
/-- **The Tate classes over `ℚ(i)` are the orbit sum at `i`**: for real `s > 2`,
`Σ_𝔞 N𝔞^{1−s} = ζ_{ℚ(i)}(s − 1) = ¼E*(i, s − 1)`, the Epstein zeta of the square lattice. So the
algebraic part of `L(H²/ℚ(i), s)` is `(¼E*(i, s − 1))⁴`. -/
theorem idealLSeries_absNorm_eq_realEisenstein {s : ℝ} (hs : 2 < s) :
    idealLSeries (CyclotomicField 4 ℚ) (fun I ↦ (absNorm I : ℂ)) s =
      (realEisenstein (s - 1) I : ℂ) / 4 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [idealLSeries_absNorm, realEisenstein_I_eq_dedekindZeta (by linarith)]
  push_cast
  ring

end TauTrack.GaussianSurface
