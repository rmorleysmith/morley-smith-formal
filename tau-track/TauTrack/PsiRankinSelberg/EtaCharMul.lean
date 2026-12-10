module

public import TauTrack.PsiRankinSelberg.Eta26Form

/-!
# The character of an eta quotient is multiplicative in the exponents

The eta-quotient criterion of Newman, Gordon–Hughes and Ligozat (TauCeti,
`DedekindEta/Nebentypus.lean`) attaches to an admissible exponent vector `r` of level `N` and
weight `k` the character `χ_r(d) = ((−1)^k ∏_δ δ^{r_δ} / d)` modulo `N` (`etaQuotientChar`).
Since the Kronecker symbol is multiplicative in its numerator,

  `χ_{r + s} = χ_r · χ_s`   (`etaQuotientChar_add`).

So the admissible exponent vectors of level `N` form an additive monoid graded by the character,
and those with trivial character form a submonoid. With the other three additive facts,

* `etaQuotient_add`: `η^{r + s} = η^r η^s` on the upper half-plane;
* `etaQuotientOrder_add`: Ligozat's cusp orders are linear in `r`;
* `mul_mem_functionCharSpace`: `M_k(χ) · M_l(ψ) ⊆ M_{k+l}(χψ)`;
* `admissible_add`: weight and Newman's two congruences are additive,

**the eta-quotient map is a homomorphism of graded monoids** (`etaQuotientModularForm_add`): from
the holomorphic admissible exponent vectors to `⊕_{k, χ} M_k(Γ₁(N), χ)`, graded by weight and
character. See `docs/ETA-MONOID.md`. This is the corrected form of the June 2026
statement "admissibility is linear" (an unpublished working note), which put every
admissible eta quotient on `Γ₀(N)` and left out the nebentypus.
-/

@[expose] public section

open TauCeti TauCeti.ModularForm
open scoped UpperHalfPlane MatrixGroups

namespace TauTrack.PsiRankinSelberg.EtaCharMul

/-- `(δ / d) ≠ 0` for `δ ∣ N` and `d` prime to `N`. -/
theorem kroneckerSym_ne_zero_of_dvd {N : ℕ} {δ : ℕ} (hδ : δ ∣ N) {d : ℤ}
    (hd : IsCoprime d N) : (kroneckerSym δ d : ℂ) ≠ 0 := by
  rw [Int.cast_ne_zero, Ne, kroneckerSym_eq_zero_iff, not_not, ← Int.isCoprime_iff_gcd_eq_one]
  exact hd.symm.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hδ)

theorem kroneckerSym_neg_one_ne_zero (d : ℤ) : (kroneckerSym (-1) d : ℂ) ≠ 0 := by
  rw [Int.cast_ne_zero, Ne, kroneckerSym_eq_zero_iff, not_not]
  simp

/-- **The character of an eta quotient is multiplicative in the exponent vector**:
`χ_{r + s} = χ_r · χ_s`, with weights adding. -/
theorem etaQuotientChar_add {N : ℕ} [NeZero N] {r s : ℕ → ℤ} {k l : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (h24 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hl : ∑ δ ∈ N.divisors, s δ = 2 * l) (h24s : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * s δ)
    (h24s' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * s δ)
    (hkl : ∑ δ ∈ N.divisors, (r + s) δ = 2 * (k + l))
    (h24rs : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * (r + s) δ)
    (h24rs' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * (r + s) δ) :
    etaQuotientChar N (r + s) (k + l) hkl h24rs h24rs' =
      etaQuotientChar N r k hk h24 h24' * etaQuotientChar N s l hl h24s h24s' := by
  ext u
  set d : ℤ := ((u : ZMod N).val : ℤ)
  have hd : (d : ZMod N) = u := by simp [d]
  have hcop : IsCoprime d N :=
    Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u)
  rw [MonoidHom.mul_apply, Units.val_mul, etaQuotientChar_apply hkl h24rs h24rs' u hd,
    etaQuotientChar_apply hk h24 h24' u hd, etaQuotientChar_apply hl h24s h24s' u hd,
    zpow_add₀ (kroneckerSym_neg_one_ne_zero d)]
  have hprod : ∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ (r + s) δ =
      (∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ r δ) *
        ∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ s δ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    rw [Pi.add_apply, zpow_add₀ (kroneckerSym_ne_zero_of_dvd (Nat.dvd_of_mem_divisors hδ) hcop)]
  rw [hprod]
  ring


/-! ### The graded monoid -/

/-- **Exponents add**: `η^{r + s} = η^r η^s` on the upper half-plane. -/
theorem etaQuotient_add (N : ℕ) (r s : ℕ → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    etaQuotient N (r + s) τ = etaQuotient N r τ * etaQuotient N s τ := by
  simp only [etaQuotient_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  rw [Pi.add_apply, zpow_add₀ (_root_.ModularForm.eta_ne_zero (by
    simpa using mul_pos (Nat.cast_pos.2 (Nat.pos_of_mem_divisors hδ)) hτ))]

/-- **The cusp orders are additive** (Ligozat's orders are linear in the exponents). -/
theorem etaQuotientOrder_add (N : ℕ) (r s : ℕ → ℤ) (c : ℤ) :
    etaQuotientOrder N (r + s) c = etaQuotientOrder N r c + etaQuotientOrder N s c := by
  simp only [etaQuotientOrder_def, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  push_cast
  ring

/-- **Characters multiply under products**: `M_k(χ) · M_l(ψ) ⊆ M_{k+l}(χψ)` on functions. -/
theorem mul_mem_functionCharSpace {N : ℕ} [NeZero N] {k l : ℤ} {χ ψ : (ZMod N)ˣ →* ℂˣ}
    {f g : ℍ → ℂ} (hf : f ∈ functionCharSpace k χ) (hg : g ∈ functionCharSpace l ψ) :
    f * g ∈ functionCharSpace (k + l) (χ * ψ) := by
  rw [mem_functionCharSpace_iff] at hf hg ⊢
  intro γ
  have hdet : (((Matrix.SpecialLinearGroup.mapGL ℝ) (γ : SL(2, ℤ))).det : ℝ) = 1 := by simp
  rw [ModularForm.mul_slash, hf γ, hg γ, hdet, abs_one, one_smul, MonoidHom.mul_apply,
    Units.val_mul, smul_mul_smul_comm]

/-- The admissibility conditions are additive. -/
theorem admissible_add {N : ℕ} {r s : ℕ → ℤ} {k l : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (h24 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hl : ∑ δ ∈ N.divisors, s δ = 2 * l) (h24s : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * s δ)
    (h24s' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * s δ) :
    ∑ δ ∈ N.divisors, (r + s) δ = 2 * (k + l) ∧
      (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * (r + s) δ ∧
      (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * (r + s) δ := by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact ⟨by rw [hk, hl], dvd_add h24 h24s, dvd_add h24' h24s'⟩

/-- **The eta-quotient map is a homomorphism of graded monoids**: the modular form of `r + s`
is the product of those of `r` and `s` (weights add), and it lies in the character space of
`χ_r χ_s`. -/
theorem etaQuotientModularForm_add {N : ℕ} [NeZero N] {r s : ℕ → ℤ} {k l : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (h24 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hord : ∀ d ∈ N.divisors, 0 ≤ etaQuotientOrder N r d)
    (hl : ∑ δ ∈ N.divisors, s δ = 2 * l) (h24s : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * s δ)
    (h24s' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * s δ)
    (hords : ∀ d ∈ N.divisors, 0 ≤ etaQuotientOrder N s d) :
    ⇑(etaQuotientModularForm N (r + s) (k + l) (admissible_add hk h24 h24' hl h24s h24s').1
        (admissible_add hk h24 h24' hl h24s h24s').2.1
        (admissible_add hk h24 h24' hl h24s h24s').2.2
        (fun d hd ↦ by rw [etaQuotientOrder_add]; exact add_nonneg (hord d hd) (hords d hd))) =
      ⇑((etaQuotientModularForm N r k hk h24 h24' hord).mul
        (etaQuotientModularForm N s l hl h24s h24s' hords)) ∧
    etaQuotientModularForm N (r + s) (k + l) (admissible_add hk h24 h24' hl h24s h24s').1
        (admissible_add hk h24 h24' hl h24s h24s').2.1
        (admissible_add hk h24 h24' hl h24s h24s').2.2
        (fun d hd ↦ by rw [etaQuotientOrder_add]; exact add_nonneg (hord d hd) (hords d hd)) ∈
      modFormCharSpace (k + l) (etaQuotientChar N r k hk h24 h24' *
        etaQuotientChar N s l hl h24s h24s') := by
  refine ⟨?_, ?_⟩
  · funext τ
    simp only [coe_etaQuotientModularForm, ModularForm.coe_mul, Pi.mul_apply]
    exact etaQuotient_add N r s τ.im_pos
  · rw [← etaQuotientChar_add]
    exact etaQuotientModularForm_mem_modFormCharSpace _ _ _ _ _ _ _

end TauTrack.PsiRankinSelberg.EtaCharMul
