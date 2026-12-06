module

public import TauTrack.LevelEleven.Basic
public import TauTrack.ElevenFunctionalEquation.CentralValue
public import TauCeti.NumberTheory.ModularForms.LFunction.Period
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Integral
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
import Mathlib.Tactic

/-!
# Manin's argument at level 11: where the 5 in `L(f, 1)` comes from

Let `f(z) = η(z)² η(11z)² = ∑ a(n) qⁿ` (`eta11Form`, the newform of the curve 11a) and write
`∫_α^β` for TauCeti's `cuspIntegral` of `f(z) dz` along the geodesic between two cusps.

**The Hecke relation as an identity of functions** (`slash_diagRep_add_heckeSlashUpperTri`). For a
prime `p ≠ 11`,

`p f(pz) + (1/p) ∑_{b < p} f((z + b)/p) = a(p) f(z)`,

by comparing `q`-expansions (TauCeti's coefficient formulas for the two kinds of Hecke
representatives) with the recursion `a(pj) + p a(j/p) = a(p) a(j)` (`newform11_hecke`).

**Manin's relation** (`manin_relation`). Integrating it from `0` to `i∞`: the representative
`diag(p, 1)` fixes both cusps, `(1 b; 0 p)` moves `0` to `b/p` and fixes `i∞`, so

`(1 + p − a(p)) ∫₀^{i∞} f(z) dz = ∑_{b < p} ∫₀^{b/p} f(z) dz`.

**The periods** (`period11`, `periodLattice11`). For `γ ∈ Γ₀(11)` the integral `∫_α^{γα} f(z) dz`
does not depend on the cusp `α` (`cuspIntegral_smul_self`) and is additive in `γ`
(`period11_mul`); the values form the period group `Λ_f ⊆ ℂ`. Each cusp `b/p` with `0 < b < p` is
`γ 0` for some `γ ∈ Γ₀(11)`, so every term on the right is a period (`cuspIntegral_zero_div_mem`):

**Manin's theorem at level 11** (`manin_mem_periodLattice11`): for every prime `p ≠ 11`,
`(1 + p − a(p)) ∫₀^{i∞} f(z) dz ∈ Λ_f`.

**The 5** (`five_mul_cuspIntegral`, `five_mul_L_eq`). At `p = 2`, `1 + 2 − a(2) = 5`, the single
cusp is `1/2 = γ₀ 0` with `γ₀ = (6 1; 11 2) ∈ Γ₀(11)`, and by TauCeti's identification of the
period with the central `L`-value, `∫₀^{i∞} f(z) dz = L(f, 1)/(−2πi)`:

`5 ∫₀^{i∞} f(z) dz = ∫₀^{1/2} f(z) dz = period of γ₀`,   `5 L(f, 1) = −2πi · (period of γ₀)`.

**The central value is positive** (`L_one_eq_two_pi_integral`, `L_one_pos`, both in
`TauTrack.ElevenFunctionalEquation.CentralValue`). On the imaginary axis
`η(iy) = e^{−2πy/24} ∏ (1 − e^{−2πny})` is real and nonzero (`eta_I_mul_re`), so
`f(iy) = η(iy)² η(11iy)² > 0`, and `L(f, 1) = 2π ∫₀^∞ f(iy) dy > 0`. Hence the period of `γ₀` is
not zero (`period11_gamma0Eleven_ne_zero`).

Geometrically: `z ↦ ∫_{i∞}^z f(w) dw` maps `X₀(11)` to the torus `ℂ/Λ_f`, sending the cusp `∞` to
`0` and the cusp `0` to `−∫₀^{i∞} f`; the theorem says that this image is a point of order
dividing 5. For good `p`, `1 + p − a(p)` is the number of points of the curve modulo `p`, and
`ElevenFive` shows that 5 divides it for every `p ≠ 11`, so `p = 2`, where it equals 5, already
gives the sharpest bound this argument can give.

## Not proved here

* That `∫₀^{i∞} f` itself is **not** a period (so that the order is exactly 5). The classical
  argument uses the Abel–Jacobi map (the two cusps are distinct points of a curve of genus 1) or
  an explicit set of generators of `Γ₀(11)`; neither is formalised. (The statement itself is proved
  later by another route: `Manin/Level11Order.lean`.)
* That `Λ_f` is a lattice (proved later: `Manin/Level11Lattice.lean`) and `ℂ/Λ_f ≅ X₀(11)`, and the comparison with the period lattice of the
  curve 11a1 (Manin constant 1), which turn the statement into `L(E, 1)/Ω_E = 1/5`.

## References

* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66; English translation Math. USSR-Izv. **6** (1972), 19–64,
  doi:10.1070/IM1972v006n01ABEH001867.
* LMFDB, curve 11.a2 (Cremona 11a1): real period `Ω = 1.2692093042795534…`; numerically
  `2π · |period of γ₀| = Ω`, so `5 L(f, 1) = Ω` (`scripts/numerics/level11_manin.py`).
* J. E. Cremona, *Algorithms for modular elliptic curves*, 2nd ed., Cambridge, 1997, §2.8
  (from memory).

Part of S35 in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real

namespace TauTrack.Manin

/-! ## Weight-2 cusp forms: integrals between cusps -/

section WeightTwo

theorem two_eq_zero_add_two : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2 := by norm_num

/-- The constant binary form `1`, of degree `0`. -/
noncomputable def one0 : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0 :=
  ⟨1, (MvPolynomial.mem_homogeneousSubmodule 0 1).mpr (MvPolynomial.isHomogeneous_one _ _)⟩

theorem periodIntegrand_one0 (f : ℍ → ℂ) : periodIntegrand f one0 = f := by
  funext z
  simp [one0]

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : Type*} [FunLike F ℍ ℂ]
  [CuspFormClass F Γ 2]

include Γ


/-- **Additivity** of the integrals of `f(z) dz` between cusps, for a cusp form of weight 2. -/
theorem cuspIntegral_add_adjacent' (f : F) (a b c : OnePoint ℚ) :
    cuspIntegral f a b + cuspIntegral f b c = cuspIntegral f a c := by
  simpa only [periodIntegrand_one0] using
    cuspIntegral_periodIntegrand_add_adjacent (Γ := Γ) f two_eq_zero_add_two one0 a b c

/-- The integrand `f ∣[2] g` is integrable along the imaginary axis. -/
theorem integrableOn_resToImagAxis_slash (f : F) {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) :
    IntegrableOn (resToImagAxis (⇑f ∣[(2 : ℤ)] g)) (Ioi 0) := by
  simpa only [periodIntegrand_one0] using
    integrableOn_resToImagAxis_periodIntegrand_slash (Γ := Γ) f two_eq_zero_add_two one0 hg

end WeightTwo


/-! ## The Hecke relation for `f = η(z)² η(11z)²` as an identity of functions -/

section Hecke

/-- **The Hecke recursion of the coefficients**: `a(pj) + p a(j/p) = a(p) a(j)` for a prime
`p ≠ 11`, where `a(j/p) = 0` unless `p ∣ j`. -/
theorem newform11_hecke {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) (j : ℕ) :
    newform11 (p * j) + (if p ∣ j then (p : ℤ) * newform11 (j / p) else 0) =
      newform11 p * newform11 j := by
  have h := newform11_mul j hp.ne_zero
  have h11 : ¬ 11 ∣ p := fun hd ↦ hp11 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm
  by_cases hpj : p ∣ j
  · obtain ⟨m, rfl⟩ := hpj
    have hg : Nat.gcd (p * m) p = p := Nat.gcd_eq_right (dvd_mul_right p m)
    have hdiv : p * m * p / p ^ 2 = m := by
      rw [show p * m * p = m * p ^ 2 by ring]
      exact Nat.mul_div_cancel _ (pow_pos hp.pos 2)
    rw [hg, hp.divisors, Finset.sum_pair hp.one_lt.ne] at h
    simp only [Nat.dvd_one, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_one, one_pow, Nat.div_one,
      one_mul, h11, hdiv] at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right p m)), Nat.mul_div_cancel_left m hp.pos,
      mul_comm (newform11 p), h, show p * (p * m) = p * m * p by ring]
  · have hcop : Nat.gcd j p = 1 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpj)
    rw [hcop] at h
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.dvd_one, OfNat.ofNat_ne_one,
      ↓reduceIte, Nat.cast_one, one_pow, Nat.div_one, one_mul] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpj), add_zero, mul_comm (newform11 p), h, mul_comm j p]

/-- The diagonal Hecke representative `diag(p, 1)`, as a rational matrix. -/
noncomputable abbrev diagRep (p : ℕ) : GL (Fin 2) ℚ := natDiagGL 2 ![p, 1]

/-- **`Tₚ f = a(p) f` as functions on `ℍ`**: for a prime `p ≠ 11`,
`f ∣ diag(p, 1) + ∑_{b < p} f ∣ (1 b; 0 p) = a(p) f`, that is
`p f(pz) + (1/p) ∑_{b < p} f((z + b)/p) = a(p) f(z)`. -/
theorem slash_diagRep_add_heckeSlashUpperTri {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) :
    (⇑eta11Form ∣[(2 : ℤ)] diagRep p) + heckeSlashUpperTri 2 p eta11Form =
      (newform11 p : ℂ) • ⇑eta11Form := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hper : Function.Periodic (⇑eta11Form ∘ ofComplex) ((1 : ℕ) : ℝ) := by
    simpa using SlashInvariantFormClass.periodic_comp_ofComplex eta11Form one_mem_strictPeriods_Γ₁₁
  have hhol := ModularFormClass.holo eta11Form
  have hbdd := ModularFormClass.bdd_at_infty eta11Form
  funext τ
  have h1 := TauCeti.hasSum_slash_natDiagGL_d_one (d := p) 2 one_pos hper hhol hbdd τ
  have h2 := hasSum_qExpansion_heckeSlashUpperTri 2 p hp.pos (by simpa using hper) hhol hbdd τ
  have h3 := (UpperHalfPlane.hasSum_qExpansion (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)) hper hhol
    hbdd τ).mul_left (newform11 p : ℂ)
  simp only [Nat.cast_one] at h1 h3
  refine (h1.add h2).unique (h3.congr_fun fun j ↦ ?_)
  simp only [newform11_spec, smul_eq_mul]
  have hc := congrArg (fun z : ℤ ↦ (z : ℂ)) (newform11_hecke hp hp11 j)
  push_cast at hc
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  split_ifs at hc ⊢ with hpj
  · rw [h21, zpow_one]
    linear_combination (Function.Periodic.qParam 1 (τ : ℂ) ^ j) * hc
  · linear_combination (Function.Periodic.qParam 1 (τ : ℂ) ^ j) * hc

end Hecke

/-! ## Manin's relation -/

section Relation

/-- The cusp `0`. -/
local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-- Integrals from `0` to `i∞` are additive in integrands integrable along the imaginary axis. -/
theorem cuspIntegral_zero_infty_sum {ι : Type*} (s : Finset ι) {G : ι → ℍ → ℂ}
    (hG : ∀ i ∈ s, IntegrableOn (resToImagAxis (G i)) (Ioi 0)) :
    cuspIntegral (∑ i ∈ s, G i) 𝟎 ∞ = ∑ i ∈ s, cuspIntegral (G i) 𝟎 ∞ := by
  have h := cuspIntegral_sum s (F := G) (g := 1) (fun i hi ↦ by simpa using hG i hi)
  simpa using h

/-- The `p + 1` Hecke representatives: `diag(p, 1)` and `(1 b; 0 p)` for `b < p`. -/
noncomputable def heckeRep (p : ℕ) : Option (Fin p) → GL (Fin 2) ℚ
  | Option.none => diagRep p
  | Option.some b => upperTriRep p b

theorem det_heckeRep_pos {p : ℕ} (hp : 0 < p) (o : Option (Fin p)) :
    0 < ((heckeRep p o : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
  cases o with
  | none =>
    rw [heckeRep, natDiagGL_coe 2 ![p, 1] (fun i ↦ by fin_cases i <;> simp [hp])]
    simp [Matrix.det_diagonal, Fin.prod_univ_two, hp]
  | some b =>
    rw [heckeRep, coe_upperTriRep]
    simp [Matrix.det_fin_two, hp]

theorem heckeRep_none_smul_zero {p : ℕ} (hp : 0 < p) : heckeRep p none • 𝟎 = 𝟎 := by
  rw [smul_some_eq_ite]
  simp [heckeRep, natDiagGL_coe 2 ![p, 1] (fun i ↦ by fin_cases i <;> simp [hp])]

theorem heckeRep_none_smul_infty {p : ℕ} (hp : 0 < p) : heckeRep p none • (∞ : OnePoint ℚ) = ∞ := by
  rw [smul_infty_eq_ite]
  simp [heckeRep, natDiagGL_coe 2 ![p, 1] (fun i ↦ by fin_cases i <;> simp [hp])]

theorem heckeRep_some_smul_zero {p : ℕ} (hp : 0 < p) (b : Fin p) :
    heckeRep p (Option.some b) • 𝟎 = (((b : ℚ) / p : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite]
  simp [heckeRep, hp.ne']

theorem heckeRep_some_smul_infty {p : ℕ} (b : Fin p) :
    heckeRep p (Option.some b) • (∞ : OnePoint ℚ) = ∞ := by
  rw [smul_infty_eq_ite]
  simp [heckeRep]

/-- **Manin's relation** at level 11: for a prime `p ≠ 11`,

`(1 + p − a(p)) ∫₀^{i∞} f(z) dz = ∑_{b < p} ∫₀^{b/p} f(z) dz`,

obtained by integrating `Tₚ f = a(p) f` from `0` to `i∞`: the representative `diag(p, 1)` fixes
both cusps, and `(1 b; 0 p)` moves `0` to `b/p` and fixes `i∞`. -/
theorem manin_relation {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) :
    (1 + p - newform11 p : ℂ) * cuspIntegral eta11Form 𝟎 ∞ =
      ∑ b : Fin p, cuspIntegral eta11Form 𝟎 (((b : ℚ) / p : ℚ) : OnePoint ℚ) := by
  have hsum : (⇑eta11Form ∣[(2 : ℤ)] diagRep p) + heckeSlashUpperTri 2 p eta11Form =
      ∑ o : Option (Fin p), ⇑eta11Form ∣[(2 : ℤ)] heckeRep p o := by
    rw [Fintype.sum_option, heckeSlashUpperTri_def]
    rfl
  have hH := congrArg (fun G ↦ cuspIntegral G 𝟎 ∞) (slash_diagRep_add_heckeSlashUpperTri hp hp11)
  rw [cuspIntegral_smul, hsum, cuspIntegral_zero_infty_sum _
    (fun o _ ↦ integrableOn_resToImagAxis_slash eta11Form (det_heckeRep_pos hp.pos o)),
    Fintype.sum_option] at hH
  simp only [cuspIntegral_slash _ (det_heckeRep_pos hp.pos _), heckeRep_none_smul_zero hp.pos,
    heckeRep_none_smul_infty hp.pos, heckeRep_some_smul_zero hp.pos,
    heckeRep_some_smul_infty] at hH
  have hadd (b : Fin p) := cuspIntegral_add_adjacent' eta11Form 𝟎
    (((b : ℚ) / p : ℚ) : OnePoint ℚ) ∞
  have hb : ∑ b : Fin p, cuspIntegral eta11Form (((b : ℚ) / p : ℚ) : OnePoint ℚ) ∞ =
      p * cuspIntegral eta11Form 𝟎 ∞ -
        ∑ b : Fin p, cuspIntegral eta11Form 𝟎 (((b : ℚ) / p : ℚ) : OnePoint ℚ) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    simp only [add_comm (cuspIntegral eta11Form (((_ : ℚ) / p : ℚ) : OnePoint ℚ) ∞), hadd,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hb] at hH
  linear_combination hH

end Relation

/-! ## The periods of `f` over `Γ₀(11)` -/

section Periods

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

theorem det_mapGL_pos (γ : SL(2, ℤ)) :
    0 < ((mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
  exact one_pos

/-- **Invariance**: `∫_{γa}^{γb} f(z) dz = ∫_a^b f(z) dz` for `γ ∈ Γ₀(11)`. -/
theorem cuspIntegral_mapGL_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (a b : OnePoint ℚ) :
    cuspIntegral eta11Form (mapGL ℚ γ • a) (mapGL ℚ γ • b) = cuspIntegral eta11Form a b := by
  rw [← cuspIntegral_slash _ (det_mapGL_pos γ), ModularForm.rat_slash_mapGL,
    SlashInvariantFormClass.slash_action_eq eta11Form _ (Subgroup.mem_map_of_mem _ hγ)]

/-- **The period of `γ ∈ Γ₀(11)`**: `∫_{i∞}^{γ i∞} f(z) dz`. -/
noncomputable def period11 (γ : SL(2, ℤ)) : ℂ := cuspIntegral eta11Form ∞ (mapGL ℚ γ • ∞)

/-- The period does not depend on the base point: `∫_α^{γα} f(z) dz = period11 γ` for every
cusp `α`. -/
theorem cuspIntegral_smul_self {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (α : OnePoint ℚ) :
    cuspIntegral eta11Form α (mapGL ℚ γ • α) = period11 γ := by
  have h1 := cuspIntegral_add_adjacent' eta11Form α ∞ (mapGL ℚ γ • α)
  have h2 := cuspIntegral_add_adjacent' eta11Form ∞ (mapGL ℚ γ • ∞) (mapGL ℚ γ • α)
  have h3 := cuspIntegral_mapGL_smul hγ ∞ α
  have h4 := cuspIntegral_symm (⇑eta11Form) α ∞
  rw [period11]
  linear_combination -h1 - h2 + h3 + h4

theorem period11_one : period11 1 = 0 := by
  simp [period11]

/-- **The period map is a homomorphism** on `Γ₀(11)`. -/
theorem period11_mul {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) :
    period11 (γ * δ) = period11 γ + period11 δ := by
  have h1 := cuspIntegral_add_adjacent' eta11Form ∞ (mapGL ℚ γ • ∞) (mapGL ℚ γ • mapGL ℚ δ • ∞)
  have h2 := cuspIntegral_mapGL_smul hγ ∞ (mapGL ℚ δ • ∞)
  rw [period11, map_mul, mul_smul, ← h1, h2]
  rfl

/-- **The period group** `Λ_f = {∫_{i∞}^{γ i∞} f(z) dz : γ ∈ Γ₀(11)}`, a subgroup of `ℂ`.
(That it is a lattice, with `ℂ/Λ_f` the curve `X₀(11)`, is not proved here.) -/
noncomputable def periodLattice11 : AddSubgroup ℂ where
  carrier := {z | ∃ γ ∈ Gamma0 11, period11 γ = z}
  zero_mem' := ⟨1, Subgroup.one_mem _, period11_one⟩
  add_mem' := by
    rintro _ _ ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
    exact ⟨γ * δ, Subgroup.mul_mem _ hγ hδ, period11_mul (δ := δ) hγ⟩
  neg_mem' := by
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨γ⁻¹, Subgroup.inv_mem _ hγ, ?_⟩
    have h := period11_mul (δ := γ⁻¹) hγ
    rw [mul_inv_cancel, period11_one] at h
    linear_combination -h

theorem period11_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) : period11 γ ∈ periodLattice11 :=
  ⟨γ, hγ, rfl⟩

/-- For a prime `p ≠ 11` and `b < p`, the cusp `b/p` is `Γ₀(11)`-equivalent to `0`, so
`∫₀^{b/p} f(z) dz` is a period. -/
theorem cuspIntegral_zero_div_mem {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) (b : Fin p) :
    cuspIntegral eta11Form 𝟎 (((b : ℚ) / p : ℚ) : OnePoint ℚ) ∈ periodLattice11 := by
  rcases Nat.eq_zero_or_pos (b : ℕ) with hb | hb
  · rw [hb, Nat.cast_zero, zero_div, cuspIntegral_same]
    exact periodLattice11.zero_mem
  have hcop : Nat.Coprime p (11 * b) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hp (by decide)).mpr hp11)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt hb b.isLt))
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  let γ : SL(2, ℤ) := ⟨!![u, (b : ℤ); -(11 * w), (p : ℤ)], by
    rw [Matrix.det_fin_two_of]
    push_cast at huw
    linear_combination huw⟩
  have hγ : γ ∈ Gamma0 11 := by
    rw [Gamma0_mem]
    simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_neg, Int.cast_mul]
    rw [show ((11 : ℤ) : ZMod 11) = 0 from rfl, zero_mul, neg_zero]
  have hγ0 : mapGL ℚ γ • 𝟎 = (((b : ℚ) / p : ℚ) : OnePoint ℚ) := by
    have h : ((mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        !![(u : ℚ), b; -(11 * w), p] := by
      rw [mapGL_coe_matrix, map_apply_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [γ]
    rw [smul_some_eq_ite, h]
    simp [hp.ne_zero]
  rw [← hγ0, cuspIntegral_smul_self hγ]
  exact period11_mem hγ

/-- **Manin's theorem at level 11**: for every prime `p ≠ 11`,
`(1 + p − a(p)) ∫₀^{i∞} f(z) dz` is a period of `f`. -/
theorem manin_mem_periodLattice11 {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) :
    (1 + p - newform11 p : ℂ) * cuspIntegral eta11Form 𝟎 ∞ ∈ periodLattice11 := by
  rw [manin_relation hp hp11]
  exact AddSubgroup.sum_mem _ fun b _ ↦ cuspIntegral_zero_div_mem hp hp11 b

/-- The matrix `γ₀ = (6 1; 11 2) ∈ Γ₀(11)`, which sends `0` to `1/2`. -/
def gamma0Eleven : SL(2, ℤ) := ⟨!![6, 1; 11, 2], by norm_num [Matrix.det_fin_two_of]⟩

theorem gamma0Eleven_mem : gamma0Eleven ∈ Gamma0 11 := by
  rw [Gamma0_mem]
  simp [gamma0Eleven]
  rfl

theorem gamma0Eleven_smul_zero :
    mapGL ℚ gamma0Eleven • 𝟎 = (((1 : ℚ) / 2 : ℚ) : OnePoint ℚ) := by
  have h : ((mapGL ℚ gamma0Eleven : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![6, 1; 11, 2] := by
    rw [mapGL_coe_matrix, map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma0Eleven]
  rw [smul_some_eq_ite, h]
  norm_num

/-- **The 5 at level 11**: `5 ∫₀^{i∞} f(z) dz = ∫₀^{1/2} f(z) dz`, the period of
`γ₀ = (6 1; 11 2)`. This is Manin's relation at `p = 2`, where `1 + 2 − a(2) = 5`. -/
theorem five_mul_cuspIntegral :
    5 * cuspIntegral eta11Form 𝟎 ∞ = period11 gamma0Eleven := by
  have h := manin_relation Nat.prime_two (by norm_num)
  rw [newform11_two, Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, cuspIntegral_same, Fin.val_one,
    Nat.cast_one, zero_add, Nat.cast_ofNat] at h
  rw [← cuspIntegral_smul_self gamma0Eleven_mem 𝟎, gamma0Eleven_smul_zero, ← h]
  push_cast
  ring

/-- **The period is the central `L`-value**: `∫₀^{i∞} f(z) dz = L(f, 1)/(−2πi)`
(TauCeti's `cuspIntegral_mul_pow_zero_infty_eq_L`, for Mathlib's `ModularForm.L`). -/
theorem cuspIntegral_zero_infty_eq_L :
    cuspIntegral eta11Form 𝟎 ∞ = ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form 1 /
      (-2 * π * I) := by
  have h := TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L (by norm_num : (0 : ℤ) < 2) eta11Form 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    Nat.cast_zero] at h
  rw [show (fun τ : ℍ ↦ eta11Form τ) = ⇑eta11Form from rfl] at h
  rw [h]
  ring

/-- **`5 L(f, 1) = −2πi · (period of γ₀)`**: the central value of `L(f, s)` for
`f = η(z)² η(11z)²`, multiplied by 5, is `−2πi` times a period of `f`. -/
theorem five_mul_L_eq :
    5 * ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form 1 =
      -2 * π * I * period11 gamma0Eleven := by
  rw [← five_mul_cuspIntegral, cuspIntegral_zero_infty_eq_L]
  have : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

end Periods

/-! ## `L(f, 1) > 0`: the period of `γ₀` is not zero -/

section Positivity

/-- **The period of `γ₀` is not zero**, so neither is `∫₀^{i∞} f`. -/
theorem period11_gamma0Eleven_ne_zero : period11 gamma0Eleven ≠ 0 := by
  intro h
  have h5 := five_mul_L_eq
  rw [h, mul_zero, L_one_eq_two_pi_integral] at h5
  have := L_one_pos
  have h0 : (2 * π * ∫ t in Ioi (0 : ℝ), (resToImagAxis eta11Form t).re : ℝ) = 0 := by
    exact_mod_cast (mul_eq_zero.mp h5).resolve_left (by norm_num)
  linarith

end Positivity

end TauTrack.Manin
