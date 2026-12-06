module

public import TauTrack.RankinSelberg.TwoForms
public import TauTrack.Dedekind.Ramanujan
import Mathlib.Tactic

/-!
# The symmetric square

For a normalised level-one eigenform `f = ∑ aₙ qⁿ` of weight `k`, with `q = p^{k−1}` and
`a_p = α + β`, `αβ = q`:

* **the Euler factor of `∑ aₙ² n^{−s}`** (`powerSeries_sq_of_recurrence`):
  `∑_r a(p^r)² X^r = (1 + qX) / ((1 − α²X)(1 − qX)(1 − β²X))`, i.e.
  `(1 − (a_p² − 2q)X + q²X²)(1 − qX) · ∑_r a(p^r)² X^r = 1 + qX`, from the Hecke recursion
  `a(p^{r+2}) = a_p a(p^{r+1}) − q a(p^r)` alone;
* `L(Sym² f, s) = ζ(2s − 2k + 2) D(s) / ζ(s − k + 1)`, as an arithmetic function `symSq`, has the
  Euler factor `1/((1 − α²X)(1 − qX)(1 − β²X))` at every prime (`bellSeries_symSq`,
  `bellSeries_symSq_satake`), which is Shimura's definition of the symmetric square `L`-function;
* `ζ(s − k + 1) L(Sym² f, s) = ζ(2s − 2k + 2) ∑ aₙ² n^{−s}` for `Re s > k`
  (`LSeries_symSq_mul_riemannZeta`);
* **the special value**: `L(Sym² f, s) → (π/2)(4π)ᵏ/Γ(k) · ⟨f, f⟩` as `s → k⁺`
  (`tendsto_LSeries_symSq`), from the Rankin–Selberg residue (`tendsto_residue`). The formula
  `L(Sym² f, k) = 2^{2k−1}π^{k+1}/(k−1)! · ⟨f, f⟩` is cited from memory (Zagier 1977) and was not
  checked against the paper (`docs/PROOF-OUTLINES.md`, S34(b)).

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg).
-/

@[expose] public section

open PowerSeries

namespace TauTrack.RankinSelberg

/-- **The Euler factor of `∑ aₙ²n^{−s}`**: if `c₀ = 1`, `c₁ = a` and
`c_{r+2} = a c_{r+1} − q c_r`, then `(1 − (a² − 2q)X + q²X²)(1 − qX) ∑ c_r² X^r = 1 + qX`. -/
theorem powerSeries_sq_of_recurrence {R : Type*} [CommRing R] (a q : R) (c : ℕ → R)
    (h0 : c 0 = 1) (h1 : c 1 = a) (hrec : ∀ r, c (r + 2) = a * c (r + 1) - q * c r) :
    (1 - C (a ^ 2 - 2 * q) * X + C (q ^ 2) * X ^ 2) * (1 - C q * X) *
      PowerSeries.mk (fun r ↦ c r ^ 2) = 1 + C q * X := by
  set B := PowerSeries.mk (fun r ↦ c r ^ 2)
  have e : (1 - C (a ^ 2 - 2 * q) * X + C (q ^ 2) * X ^ 2) * (1 - C q * X) * B =
      B - C (a ^ 2 - q) * (X ^ 1 * B) + C (q * a ^ 2 - q ^ 2) * (X ^ 2 * B) -
        C (q ^ 3) * (X ^ 3 * B) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [e]
  generalize hu : a ^ 2 - q = u
  generalize hv : q * a ^ 2 - q ^ 2 = v
  generalize hw : q ^ 3 = w
  ext m
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_one, coeff_X, B, coeff_mk]
  subst hu hv hw
  rcases m with _ | _ | _ | m
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, hrec 0]
    ring
  · have e3 : m + 1 + 1 + 1 = m + 3 := by omega
    simp only [e3, show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, ↓reduceIte,
      show 3 ≤ m + 3 by omega, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega, show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega]
    rw [show m + 3 = (m + 1) + 2 by omega, hrec (m + 1), hrec m]
    ring

/-! ## The arithmetic functions of a level-one eigenform -/

open ArithmeticFunction Complex Filter Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups Real ComplexConjugate
open CuspForm TauCeti HeckeRing.GL2

local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

variable {k : ℤ}

/-- The coefficients `aₙ` of a level-one newform, as an arithmetic function. -/
noncomputable def eigenAF (F : Newform 1 k) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ (qExpansion 1 F.toCuspForm).coeff n

theorem eigenAF_apply (F : Newform 1 k) {n : ℕ} (hn : n ≠ 0) :
    eigenAF F n = (qExpansion 1 F.toCuspForm).coeff n := by
  simp [eigenAF, toArithmeticFunction, hn]

/-- **Hecke multiplicativity**: `a_{mn} = a_m a_n` for coprime `m, n`, and `a₁ = 1`. -/
theorem isMultiplicative_eigenAF (F : Newform 1 k) : (eigenAF F).IsMultiplicative := by
  refine ⟨by rw [eigenAF_apply F one_ne_zero]; exact F.isNorm, fun {m n} hmn ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [eigenAF_apply F (mul_ne_zero hm hn), eigenAF_apply F hm, eigenAF_apply F hn]
  exact F.toEigenformAwayFromLevel.qExpansion_coeff_mul F.isNorm
    (m := ⟨m, Nat.pos_of_ne_zero hm⟩) (n := ⟨n, Nat.pos_of_ne_zero hn⟩) hmn
    (Nat.coprime_one_right _) (Nat.coprime_one_right _)

/-- **The Hecke recursion** `a_{p^{r+2}} = a_p a_{p^{r+1}} − p^{k−1} a_{p^r}`. -/
theorem eigenAF_prime_pow_add_two (F : Newform 1 k) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    eigenAF F (p ^ (r + 2)) =
      eigenAF F p * eigenAF F (p ^ (r + 1)) - (p : ℂ) ^ ((k : ℂ) - 1) * eigenAF F (p ^ r) := by
  have hpn : ∀ j, p ^ j ≠ 0 := fun j ↦ pow_ne_zero j hp.ne_zero
  rw [eigenAF_apply F (hpn _), eigenAF_apply F (hpn _), eigenAF_apply F (hpn _),
    eigenAF_apply F hp.ne_zero]
  have h := F.toEigenformAwayFromLevel.qExpansion_coeff_prime_pow_add_two F.isNorm
    (p := ⟨p, hp.pos⟩) hp (Nat.coprime_one_right _) r
  have hχ : ∀ u : (ZMod 1)ˣ, (F.toEigenformAwayFromLevel.χ u : ℂ) = 1 := fun u ↦ by
    rw [Subsingleton.elim u 1, map_one, Units.val_one]
  rw [hχ, one_mul] at h
  have hq : (p : ℂ) ^ ((k : ℂ) - 1) = (p : ℂ) ^ (k - 1) := by
    rw [← Complex.cpow_intCast]
    push_cast
    rfl
  rw [hq]
  exact h

/-- `n ↦ aₙ²`. -/
noncomputable def eigenSqAF (F : Newform 1 k) : ArithmeticFunction ℂ := pmul (eigenAF F) (eigenAF F)

theorem bellSeries_eigenSqAF (F : Newform 1 k) (p : ℕ) :
    bellSeries p (eigenSqAF F) = PowerSeries.mk fun r ↦ eigenAF F (p ^ r) ^ 2 := by
  ext r
  simp [eigenSqAF, pmul_apply, sq]

theorem bellSeries_pmul_moebius_powC {p : ℕ} (hp : p.Prime) (c : ℂ) :
    bellSeries p (pmul μC (powC c)) = 1 - C ((p : ℂ) ^ c) * X := by
  ext j
  rw [coeff_bellSeries, pmul_apply, intCoe_apply, powC_prime_pow hp, map_sub, coeff_one, coeff_C_mul,
    coeff_X]
  rcases j with _ | _ | j
  · simp
  · simp [moebius_apply_prime hp]
  · rw [moebius_apply_prime_pow hp (by omega)]
    simp

theorem bellSeries_sqLift_powC_mul {p : ℕ} (hp : p.Prime) (c : ℂ) :
    (1 - C ((p : ℂ) ^ c) * X ^ 2) * bellSeries p (sqLift (powC c)) = 1 := by
  generalize ht : (p : ℂ) ^ c = t
  have hG : ∀ r, sqLift (powC c) (p ^ r) = if Even r then t ^ (r / 2) else 0 := fun r ↦ by
    rw [sqLift_prime_pow _ hp, powC_prime_pow hp, ht]
  ext m
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one]
  simp only [coeff_bellSeries, hG]
  rcases m with _ | _ | m
  · simp
  · simp
  · have h2 : m + 2 - 2 = m := by omega
    simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, h2, show m + 2 ≠ 0 by omega]
    by_cases hm : Even m
    · have hm2 : Even (m + 2) := hm.add even_two
      have hd : (m + 2) / 2 = m / 2 + 1 := by omega
      simp only [hm, hm2, ↓reduceIte, hd, pow_succ]
      ring
    · have hm2 : ¬ Even (m + 2) := fun h ↦ hm (by simpa [Nat.even_add] using h)
      simp [hm, hm2]

/-- **The symmetric square** `L(Sym² f, s) = ζ(2s − 2k + 2) ∑ aₙ² n^{−s} / ζ(s − k + 1)`, as an
arithmetic function. -/
noncomputable def symSq (F : Newform 1 k) : ArithmeticFunction ℂ :=
  eigenSqAF F * pmul μC (powC ((k : ℂ) - 1)) * sqLift (powC (2 * ((k : ℂ) - 1)))

/-- **The Euler factor of the symmetric square**: with `q = p^{k−1}`,
`∑_r Sym(p^r) X^r = 1/((1 − (a_p² − 2q)X + q²X²)(1 − qX))`. -/
theorem bellSeries_symSq (F : Newform 1 k) {p : ℕ} (hp : p.Prime) :
    bellSeries p (symSq F) * ((1 - C (eigenAF F p ^ 2 - 2 * (p : ℂ) ^ ((k : ℂ) - 1)) * X +
      C (((p : ℂ) ^ ((k : ℂ) - 1)) ^ 2) * X ^ 2) * (1 - C ((p : ℂ) ^ ((k : ℂ) - 1)) * X)) = 1 := by
  set q := (p : ℂ) ^ ((k : ℂ) - 1) with hq
  have hA := powerSeries_sq_of_recurrence (eigenAF F p) q (fun r ↦ eigenAF F (p ^ r))
    (by simp [(isMultiplicative_eigenAF F).map_one]) (by simp)
    (fun r ↦ eigenAF_prime_pow_add_two F hp r)
  rw [← bellSeries_eigenSqAF] at hA
  have hG := bellSeries_sqLift_powC_mul hp (2 * ((k : ℂ) - 1))
  have hq2 : (p : ℂ) ^ (2 * ((k : ℂ) - 1)) = q ^ 2 := by
    rw [hq, ← Complex.cpow_nat_mul]
    push_cast
    ring_nf
  rw [hq2] at hG
  rw [symSq, bellSeries_mul hp, bellSeries_mul hp, bellSeries_pmul_moebius_powC hp]
  simp only [map_pow] at hA hG ⊢
  linear_combination (1 - C q * X) * bellSeries p (sqLift (powC (2 * ((k : ℂ) - 1)))) * hA + hG

/-- The same Euler factor in terms of the Satake parameters: if `α + β = a_p` and `αβ = p^{k−1}`,
`∑_r Sym(p^r) X^r = 1/((1 − α²X)(1 − αβX)(1 − β²X))`. -/
theorem bellSeries_symSq_satake (F : Newform 1 k) {p : ℕ} (hp : p.Prime) {α β : ℂ}
    (hs : α + β = eigenAF F p) (hm : α * β = (p : ℂ) ^ ((k : ℂ) - 1)) :
    bellSeries p (symSq F) * ((1 - C (α ^ 2) * X) * (1 - C (α * β) * X) * (1 - C (β ^ 2) * X)) = 1 := by
  have h := bellSeries_symSq F hp
  rw [← hs, ← hm] at h
  convert h using 2
  simp only [map_sub, map_mul, map_pow, map_add, map_ofNat]
  ring

/-! ## The `L`-series identity and the special value -/

/-- For an eigenform (real coefficients) `|aₙ|² = aₙ²`. -/
theorem rsCoeff_basis_eq (F : Newform 1 k) {n : ℕ} (hn : n ≠ 0) :
    rsCoeff (levelOneNewformBasis k F) n = eigenSqAF F n := by
  rw [rsCoeff, eigenSqAF, pmul_apply, eigenAF_apply F hn, coe_levelOneNewformBasis_apply,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_coeff_newform]

theorem LSeries_eigenSqAF (F : Newform 1 k) (s : ℂ) :
    LSeries (fun n ↦ eigenSqAF F n) s = rsL (levelOneNewformBasis k F) s :=
  LSeries_congr (fun hn ↦ (rsCoeff_basis_eq F hn).symm) s

theorem LSeriesSummable_eigenSqAF (hk : 0 < k) (F : Newform 1 k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ eigenSqAF F n) s := by
  rw [LSeriesSummable_congr s fun hn ↦ (rsCoeff_basis_eq F hn).symm]
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_rsCoeff_le hk _).trans_lt (by exact_mod_cast hs))

/-- **`ζ(s − k + 1) L(Sym² f, s) = ζ(2s − 2k + 2) ∑ aₙ² n^{−s}`** for `Re s > k`. -/
theorem LSeries_symSq_mul_riemannZeta (hk : 0 < k) (F : Newform 1 k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    LSeries (fun n ↦ symSq F n) s * riemannZeta (s - k + 1) =
      riemannZeta (2 * s - 2 * k + 2) * rsL (levelOneNewformBasis k F) s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 < (s - ((k : ℂ) - 1)).re := by simp; linarith
  have h2 : 1 < (2 * s - 2 * ((k : ℂ) - 1)).re := by simp; linarith
  have sA := LSeriesSummable_eigenSqAF hk F hs
  have sM : LSeriesSummable (fun n ↦ pmul μC (powC ((k : ℂ) - 1)) n) s := by
    rw [LSeriesSummable_pmul_powC]
    exact (LSeriesSummable_moebius_iff.mpr h1).congr fun n ↦ by simp [intCoe_apply]
  have sG : LSeriesSummable (fun n ↦ sqLift (powC (2 * ((k : ℂ) - 1))) n) s := by
    rw [LSeriesSummable_sqLift]
    exact LSeriesSummable_powC h2
  have hμ : riemannZeta (s - ((k : ℂ) - 1)) * LSeries (fun n ↦ μC n) (s - ((k : ℂ) - 1)) = 1 := by
    rw [← LSeries_zeta_eq_riemannZeta h1]
    have := LSeries_zeta_mul_Lseries_moebius h1
    convert this using 2
    exact LSeries_congr (fun _ ↦ intCoe_apply) _
  rw [symSq, LSeries_mul' (LSeriesSummable_mul sA sM) sG, LSeries_mul' sA sM, LSeries_pmul_powC,
    LSeries_sqLift, LSeries_powC h2, LSeries_eigenSqAF,
    show s - k + 1 = s - ((k : ℂ) - 1) by ring,
    show 2 * s - 2 * k + 2 = 2 * s - 2 * ((k : ℂ) - 1) by ring]
  linear_combination (rsL (levelOneNewformBasis k F) s *
    riemannZeta (2 * s - 2 * ((k : ℂ) - 1))) * hμ

/-- **The special value of the symmetric square**: for a normalised level-one eigenform `f` of
weight `k`, `L(Sym² f, s) → (π/2)(4π)ᵏ/Γ(k) · ⟨f, f⟩` as `s → k⁺`. -/
theorem tendsto_LSeries_symSq (hk : 0 < k) (F : Newform 1 k) :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ symSq F n) s) (𝓝[>] (k : ℝ))
      (𝓝 (((π / 2 * (4 * π) ^ (k : ℝ) / Real.Gamma k *
        (peterssonInner k ModularGroup.fd (levelOneNewformBasis k F)
          (levelOneNewformBasis k F)).re : ℝ) : ℂ))) := by
  set f := levelOneNewformBasis k F
  set R := 3 / π * (4 * π) ^ (k : ℝ) / Real.Gamma k *
    (peterssonInner k ModularGroup.fd f f).re
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- `ζ(2s − 2k + 2) → ζ(2)`
  have hZ2 : Tendsto (fun s : ℝ ↦ riemannZeta (2 * s - 2 * k + 2)) (𝓝[>] (k : ℝ))
      (𝓝 (riemannZeta 2)) := by
    have hc : Continuous fun s : ℝ ↦ (2 * s - 2 * k + 2 : ℂ) := by fun_prop
    have h := (hc.tendsto (k : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (k : ℝ)))
    simp only [show (2 : ℂ) * (k : ℝ) - 2 * k + 2 = 2 by push_cast; ring] at h
    exact ((differentiableAt_riemannZeta (by norm_num)).continuousAt.tendsto).comp h
  -- `(s − k) D(s) → R`
  have hD : Tendsto (fun s : ℝ ↦ ((((s - k) *
      ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-s)) : ℝ) : ℂ))
      (𝓝[>] (k : ℝ)) (𝓝 (R : ℂ)) :=
    (continuous_ofReal.tendsto _).comp (tendsto_residue hk f)
  -- `(s − k) ζ(s − k + 1) → 1`
  have hζ : Tendsto (fun s : ℝ ↦ ((s : ℂ) - k) * riemannZeta (s - k + 1)) (𝓝[>] (k : ℝ))
      (𝓝 1) := by
    have hmap : Tendsto (fun s : ℝ ↦ ((s : ℂ) - k + 1)) (𝓝[>] (k : ℝ)) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun s : ℝ ↦ ((s : ℂ) - k + 1) := by fun_prop
        have h := (hc.tendsto (k : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (k : ℝ)))
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro h
        have h' := congrArg Complex.re (Set.mem_singleton_iff.mp h)
        simp at h'
        have : (k : ℝ) < s := hs
        linarith
    refine (riemannZeta_residue_one.comp hmap).congr fun s ↦ ?_
    simp only [Function.comp_apply]
    ring_nf
  have h := (hZ2.mul hD).div hζ one_ne_zero
  have hval : riemannZeta 2 * (R : ℂ) / 1 = (((π / 2 * (4 * π) ^ (k : ℝ) / Real.Gamma k *
      (peterssonInner k ModularGroup.fd f f).re : ℝ) : ℂ)) := by
    rw [riemannZeta_two]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    simp only [R]
    push_cast
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (k : ℝ) < s := hs
  have hsk : (s : ℂ) - k ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hz : riemannZeta (s - k + 1) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hid := LSeries_symSq_mul_riemannZeta hk F (s := s) (by simpa using hs')
  rw [rsL_ofReal hk f hs'] at hid
  simp only [Pi.div_apply]
  rw [div_eq_iff (mul_ne_zero hsk hz), ofReal_mul, ofReal_sub, ofReal_intCast]
  linear_combination (-((s : ℂ) - k)) * hid

end TauTrack.RankinSelberg
