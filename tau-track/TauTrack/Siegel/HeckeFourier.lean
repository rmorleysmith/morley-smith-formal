module

public import TauTrack.Siegel.HeckeRep
public import TauTrack.Siegel.FourierDegreeTwo
public import TauTrack.Siegel.JacobiV
import Mathlib.Tactic

/-!
# The Fourier coefficients of `T(p) F` in degree two

For a Siegel modular form `F` of degree two and weight `k` write `A(n, r, m) = F.coeff₂ (n, r, m)`
for its coefficient at `(2n r; r 2m)`, so that `F(Z) = ∑ A(n, r, m) e^{2πi(nτ + rz + mτ')}` for
`Z = (τ z; z τ')`. For `p` prime, `coeff₂_hecke`:

  `A*(n, r, m) = A(pn, pr, pm) + p^{2k−3} A(n/p, r/p, m/p) + p^{k−2} A(pn, r, m/p)`
  `            + p^{k−2} ∑_{v mod p} A((n + rv + mv²)/p, r + 2mv, pm)`

are the coefficients of `T(p) F = hecke k p F`; a term is omitted when one of its arguments is not
an integer. The weight `k` is any integer (for even `k` this is the formula in Skoruppa,
*Computations of Siegel modular forms of genus two*, §2, where the third term is written
`A(m/p, r, pn)`; the two agree by `A(n, r, m) = (−1)^k A(m, r, n)`).

Corollaries: `coeff₂_hecke_left` (the coefficients `A*(n, 0, 0)` are `(1 + p^{k−2})` times the
degree one operator `T_p` applied to `n ↦ A(n, 0, 0)`), `coeff₂_hecke_zero` (the constant term is
multiplied by `(1 + p^{k−1})(1 + p^{k−2})`).

## Proof

`T(p) F = p^{k−3} ∑_γ F ∣[k] (γ/√p)` over the `p³ + p² + p + 1` representatives `γ = (A B; 0 D)`
of `HeckeRep.lean`, and `(F ∣[k] (γ/√p))(Z) = (det D / p)^{−k} F((A Z + B) Aᵀ / p)`. Each family is
expanded with the Fourier series of `F`:

| `γ` | point `(γ/√p)·Z` | factor | sum over the parameters |
|---|---|---|---|
| `rep₀` | `pZ` | `p^k` | `∑ A(t) e(pt·Z)` |
| `rep₁ S` | `(Z + S)/p` | `p^{−k}` | `∑_S e(t·S/p) = p³` if `p ∣ t`, else `0` |
| `rep₂ a` | `((τ + a)/p, z; z, pτ')` | `1` | `∑_a e(na/p) = p` if `p ∣ n`, else `0` |
| `rep₃ b a` | `(pτ, z − bτ; z − bτ, (b²τ − 2bz + τ' + a)/p)` | `1` | `∑_a e(ma/p) = p` if `p ∣ m`, else `0` |

In each family the surviving terms are reindexed by an injective map of `ℤ³` so that the
exponential becomes `e(N·Z)` (`hasSum_extend`, `Function.Injective.hasSum_iff`), and the
coefficient of `e(N·Z)` is read off by uniqueness (`coeff₂_eq_of_hasSum`).

Batch S18(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {k : ℤ} {p : ℕ}

theorem qexp_rep₀ [NeZero p] (t : ℤ × ℤ × ℤ) (Z : SiegelUpperHalfSpace (Fin 2)) :
    qexp t ((rep₀ p).toReal • Z).1 = qexp ((p : ℤ) * t.1, (p : ℤ) * t.2.1, (p : ℤ) * t.2.2) Z.1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [smul_val_of_blocks (rep₀ p) rfl Z, qexp, qexp]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, ci]
  field_simp

theorem qexp_rep₁ [NeZero p] (a b c : ℤ) (t : ℤ × ℤ × ℤ) (Z : SiegelUpperHalfSpace (Fin 2)) :
    qexp t ((rep₁ p a b c).toReal • Z).1 =
      cexp (2 * π * I * ((t.1 * Z.1 0 0 + t.2.1 * Z.1 0 1 + t.2.2 * Z.1 1 1) / p)) *
        (cexp (2 * π * I * (t.1 * (a / p))) * cexp (2 * π * I * (t.2.1 * (b / p))) *
          cexp (2 * π * I * (t.2.2 * (c / p)))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [smul_val_of_blocks (rep₁ p a b c) rfl Z, qexp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, ci]
  field_simp
  ring

theorem qexp_rep₂ [NeZero p] (a : ℤ) (t : ℤ × ℤ × ℤ) (Z : SiegelUpperHalfSpace (Fin 2)) :
    qexp t ((rep₂ p a).toReal • Z).1 =
      cexp (2 * π * I * (t.1 * Z.1 0 0 / p + t.2.1 * Z.1 0 1 + t.2.2 * p * Z.1 1 1)) *
        cexp (2 * π * I * (t.1 * (a / p))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [smul_val_of_blocks (rep₂ p a) rfl Z, qexp, ← Complex.exp_add]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, ci]
  field_simp
  ring

theorem qexp_rep₃ [NeZero p] (b a : ℤ) (t : ℤ × ℤ × ℤ) (Z : SiegelUpperHalfSpace (Fin 2)) :
    qexp t ((rep₃ p b a).toReal • Z).1 =
      cexp (2 * π * I * (t.1 * p * Z.1 0 0 + t.2.1 * (Z.1 0 1 - b * Z.1 0 0) +
        t.2.2 * ((b ^ 2 * Z.1 0 0 - 2 * b * Z.1 0 1 + Z.1 1 1) / p))) *
        cexp (2 * π * I * (t.2.2 * (a / p))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h10 : Z.1 1 0 = Z.1 0 1 := Z.2.1.apply 0 1
  rw [smul_val_of_blocks (rep₃ p b a) rfl Z, qexp, ← Complex.exp_add]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, ci, h10]
  field_simp
  ring

/-! ## Reindexing -/

theorem hasSum_extend {ι : Type*} {g : ι → ι} (hg : Function.Injective g) {c e : ι → ℂ} {S : ℂ}
    (h : HasSum (fun t => c t * e (g t)) S) :
    HasSum (fun N => Function.extend g c 0 N * e N) S := by
  refine (hg.hasSum_iff (fun N hN => ?_)).mp ?_
  · rw [Function.extend_apply' _ _ _ (by simpa using hN)]
    simp
  · convert h using 1
    funext t
    simp only [Function.comp_apply, hg.extend_apply]

theorem extend_eq_ite {ι : Type*} {g : ι → ι} (hg : Function.Injective g) (c : ι → ℂ) (N : ι)
    (P : Prop) [Decidable P] (t₀ : ι) (h1 : P → g t₀ = N) (h2 : N ∈ Set.range g → P) :
    Function.extend g c 0 N = if P then c t₀ else 0 := by
  split_ifs with h
  · rw [← h1 h, hg.extend_apply]
  · rw [Function.extend_apply' _ _ _ (fun hN => h (h2 hN))]
    rfl

/-- `(n, r, m) ↦ (pn, pr, pm)`. -/
def scaleT (p : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p * t.1, p * t.2.1, p * t.2.2)

/-- `(n, r, m) ↦ (pn, r, m)`. -/
def scale₁ (p : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p * t.1, t.2.1, t.2.2)

/-- `(n, r, m) ↦ (n, r, pm)`. -/
def scale₃ (p : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.1, t.2.1, p * t.2.2)

/-- `(n, r, m) ↦ (pn − br + b²m, r − 2bm, m)`. -/
def shear (p b : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p * t.1 - b * t.2.1 + b ^ 2 * t.2.2, t.2.1 - 2 * b * t.2.2, t.2.2)

theorem scaleT_injective {p : ℤ} (hp : p ≠ 0) : Function.Injective (scaleT p) := by
  rintro ⟨n, r, m⟩ ⟨n', r', m'⟩ h
  simp only [scaleT, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [mul_left_cancel₀ hp h1, mul_left_cancel₀ hp h2, mul_left_cancel₀ hp h3]

theorem scale₁_injective {p : ℤ} (hp : p ≠ 0) : Function.Injective (scale₁ p) := by
  rintro ⟨n, r, m⟩ ⟨n', r', m'⟩ h
  simp only [scale₁, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [mul_left_cancel₀ hp h1, h2, h3]

theorem scale₃_injective {p : ℤ} (hp : p ≠ 0) : Function.Injective (scale₃ p) := by
  rintro ⟨n, r, m⟩ ⟨n', r', m'⟩ h
  simp only [scale₃, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, mul_left_cancel₀ hp h3]

theorem shear_injective {p : ℤ} (hp : p ≠ 0) (b : ℤ) : Function.Injective (shear p b) := by
  rintro ⟨n, r, m⟩ ⟨n', r', m'⟩ h
  simp only [shear, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h3
  have hr : r = r' := by linarith
  subst hr
  have hn : p * n = p * n' := by linarith
  rw [mul_left_cancel₀ hp hn]

/-! ## The expansion of each family of terms -/

theorem sum_cexp_fin [NeZero p] (n : ℤ) :
    ∑ a : Fin p, cexp (2 * π * I * (n * ((((a : ℕ) : ℤ) : ℂ) / p))) =
      if (p : ℤ) ∣ n then (p : ℂ) else 0 := by
  rw [← sum_cexp_range (Nat.pos_of_ne_zero (NeZero.ne p)) n,
    ← Fin.sum_univ_eq_sum_range (fun b : ℕ => cexp (2 * π * I * (n * ((b : ℂ) / p))))]
  simp

theorem sum_triple (X : ℂ) (f g h : Fin p → ℂ) :
    ∑ a, ∑ b, ∑ c, X * (f a * g b * h c) = X * ((∑ a, f a) * (∑ b, g b) * (∑ c, h c)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- The term of `diag(p, p, 1, 1)`: `F(pZ) = ∑ A(N/p) e(N·Z)`. -/
theorem hasSum_rep₀ [NeZero p] (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun N => Function.extend (scaleT p) F.coeff₂ 0 N * qexp N Z.1)
      (F ((rep₀ p).toReal • Z)) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine hasSum_extend (scaleT_injective hp) ?_
  have h := F.hasSum_coeff₂ ((rep₀ p).toReal • Z)
  simp_rw [qexp_rep₀] at h
  exact h

/-- The terms of `(1 S; 0 p)`, summed over `S` modulo `p`: `∑_S F((Z + S)/p) = p³ ∑ A(pN) e(N·Z)`. -/
theorem hasSum_rep₁ [NeZero p] (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun N => (p : ℂ) ^ 3 * F.coeff₂ (scaleT p N) * qexp N Z.1)
      (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
        F ((rep₁ p ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) ((c : ℕ) : ℤ)).toReal • Z)) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h1 : ∀ a b c : Fin p, HasSum (fun t : ℤ × ℤ × ℤ => F.coeff₂ t *
      (cexp (2 * π * I * ((t.1 * Z.1 0 0 + t.2.1 * Z.1 0 1 + t.2.2 * Z.1 1 1) / p)) *
        (cexp (2 * π * I * (t.1 * ((((a : ℕ) : ℤ) : ℂ) / p))) *
          cexp (2 * π * I * (t.2.1 * ((((b : ℕ) : ℤ) : ℂ) / p))) *
          cexp (2 * π * I * (t.2.2 * ((((c : ℕ) : ℤ) : ℂ) / p))))))
      (F ((rep₁ p ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) ((c : ℕ) : ℤ)).toReal • Z)) := by
    intro a b c
    have h := F.hasSum_coeff₂ ((rep₁ p ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) ((c : ℕ) : ℤ)).toReal • Z)
    simp_rw [qexp_rep₁] at h
    exact h
  have h2 := hasSum_sum (s := Finset.univ) fun a _ =>
    hasSum_sum (s := Finset.univ) fun b _ => hasSum_sum (s := Finset.univ) fun c _ => h1 a b c
  have h3 : ∀ t : ℤ × ℤ × ℤ, (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, F.coeff₂ t *
      (cexp (2 * π * I * ((t.1 * Z.1 0 0 + t.2.1 * Z.1 0 1 + t.2.2 * Z.1 1 1) / p)) *
        (cexp (2 * π * I * (t.1 * ((((a : ℕ) : ℤ) : ℂ) / p))) *
          cexp (2 * π * I * (t.2.1 * ((((b : ℕ) : ℤ) : ℂ) / p))) *
          cexp (2 * π * I * (t.2.2 * ((((c : ℕ) : ℤ) : ℂ) / p)))))) =
      F.coeff₂ t * cexp (2 * π * I * ((t.1 * Z.1 0 0 + t.2.1 * Z.1 0 1 + t.2.2 * Z.1 1 1) / p)) *
        ((if (p : ℤ) ∣ t.1 then (p : ℂ) else 0) * (if (p : ℤ) ∣ t.2.1 then (p : ℂ) else 0) *
          (if (p : ℤ) ∣ t.2.2 then (p : ℂ) else 0)) := by
    intro t
    simp_rw [← mul_assoc (F.coeff₂ t)]
    rw [sum_triple, sum_cexp_fin, sum_cexp_fin, sum_cexp_fin]
  simp_rw [h3] at h2
  have h4 := ((scaleT_injective hp).hasSum_iff (fun t ht => ?_)).mpr h2
  · convert h4 using 1
    funext N
    simp only [Function.comp_apply, scaleT, dvd_mul_right, ite_true]
    have e : cexp (2 * π * I * (((((p : ℤ) * N.1 : ℤ) : ℂ) * Z.1 0 0 +
        (((p : ℤ) * N.2.1 : ℤ) : ℂ) * Z.1 0 1 + (((p : ℤ) * N.2.2 : ℤ) : ℂ) * Z.1 1 1) / p)) =
        qexp N Z.1 := by
      rw [qexp]
      congr 1
      push_cast
      field_simp
    rw [e]
    ring
  · have hnot : ¬ ((p : ℤ) ∣ t.1 ∧ (p : ℤ) ∣ t.2.1 ∧ (p : ℤ) ∣ t.2.2) := by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
      exact ht ⟨(x, y, z), by simp [scaleT, ← hx, ← hy, ← hz]⟩
    by_cases d1 : (p : ℤ) ∣ t.1
    · by_cases d2 : (p : ℤ) ∣ t.2.1
      · have d3 : ¬ (p : ℤ) ∣ t.2.2 := fun d3 => hnot ⟨d1, d2, d3⟩
        simp [d3]
      · simp [d2]
    · simp [d1]

/-- The terms of `rep₂ a`, summed over `a` modulo `p`. -/
theorem hasSum_rep₂ [NeZero p] (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun N => Function.extend (scale₃ p) (fun t => (p : ℂ) * F.coeff₂ (scale₁ p t)) 0 N *
        qexp N Z.1)
      (∑ a : Fin p, F ((rep₂ p ((a : ℕ) : ℤ)).toReal • Z)) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine hasSum_extend (scale₃_injective hp) ?_
  have h1 : ∀ a : Fin p, HasSum (fun t : ℤ × ℤ × ℤ => F.coeff₂ t *
      (cexp (2 * π * I * (t.1 * Z.1 0 0 / p + t.2.1 * Z.1 0 1 + t.2.2 * p * Z.1 1 1)) *
        cexp (2 * π * I * (t.1 * ((((a : ℕ) : ℤ) : ℂ) / p)))))
      (F ((rep₂ p ((a : ℕ) : ℤ)).toReal • Z)) := by
    intro a
    have h := F.hasSum_coeff₂ ((rep₂ p ((a : ℕ) : ℤ)).toReal • Z)
    simp_rw [qexp_rep₂] at h
    exact h
  have h2 := hasSum_sum (s := Finset.univ) fun a _ => h1 a
  have h3 : ∀ t : ℤ × ℤ × ℤ, (∑ a : Fin p, F.coeff₂ t *
      (cexp (2 * π * I * (t.1 * Z.1 0 0 / p + t.2.1 * Z.1 0 1 + t.2.2 * p * Z.1 1 1)) *
        cexp (2 * π * I * (t.1 * ((((a : ℕ) : ℤ) : ℂ) / p))))) =
      F.coeff₂ t * cexp (2 * π * I * (t.1 * Z.1 0 0 / p + t.2.1 * Z.1 0 1 + t.2.2 * p * Z.1 1 1)) *
        (if (p : ℤ) ∣ t.1 then (p : ℂ) else 0) := by
    intro t
    rw [← sum_cexp_fin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h3] at h2
  have h4 := ((scale₁_injective hp).hasSum_iff (fun t ht => ?_)).mpr h2
  · convert h4 using 1
    funext N
    simp only [Function.comp_apply, scale₁, scale₃, dvd_mul_right, ite_true]
    have e : cexp (2 * π * I * ((((p : ℤ) * N.1 : ℤ) : ℂ) * Z.1 0 0 / p + (N.2.1 : ℂ) * Z.1 0 1 +
        (N.2.2 : ℂ) * p * Z.1 1 1)) = qexp (N.1, N.2.1, (p : ℤ) * N.2.2) Z.1 := by
      rw [qexp]
      congr 1
      push_cast
      field_simp
    rw [e]
    ring
  · have d1 : ¬ (p : ℤ) ∣ t.1 := by
      rintro ⟨x, hx⟩
      exact ht ⟨(x, t.2.1, t.2.2), by simp [scale₁, ← hx]⟩
    simp [d1]

/-- The terms of `rep₃ b a`, summed over `a` modulo `p`. -/
theorem hasSum_rep₃ [NeZero p] (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) (b : ℤ) :
    HasSum (fun N => Function.extend (shear p b) (fun t => (p : ℂ) * F.coeff₂ (scale₃ p t)) 0 N *
        qexp N Z.1)
      (∑ a : Fin p, F ((rep₃ p b ((a : ℕ) : ℤ)).toReal • Z)) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine hasSum_extend (shear_injective hp b) ?_
  have h1 : ∀ a : Fin p, HasSum (fun t : ℤ × ℤ × ℤ => F.coeff₂ t *
      (cexp (2 * π * I * (t.1 * p * Z.1 0 0 + t.2.1 * (Z.1 0 1 - b * Z.1 0 0) +
          t.2.2 * ((b ^ 2 * Z.1 0 0 - 2 * b * Z.1 0 1 + Z.1 1 1) / p))) *
        cexp (2 * π * I * (t.2.2 * ((((a : ℕ) : ℤ) : ℂ) / p)))))
      (F ((rep₃ p b ((a : ℕ) : ℤ)).toReal • Z)) := by
    intro a
    have h := F.hasSum_coeff₂ ((rep₃ p b ((a : ℕ) : ℤ)).toReal • Z)
    simp_rw [qexp_rep₃] at h
    exact h
  have h2 := hasSum_sum (s := Finset.univ) fun a _ => h1 a
  have h3 : ∀ t : ℤ × ℤ × ℤ, (∑ a : Fin p, F.coeff₂ t *
      (cexp (2 * π * I * (t.1 * p * Z.1 0 0 + t.2.1 * (Z.1 0 1 - b * Z.1 0 0) +
          t.2.2 * ((b ^ 2 * Z.1 0 0 - 2 * b * Z.1 0 1 + Z.1 1 1) / p))) *
        cexp (2 * π * I * (t.2.2 * ((((a : ℕ) : ℤ) : ℂ) / p))))) =
      F.coeff₂ t * cexp (2 * π * I * (t.1 * p * Z.1 0 0 + t.2.1 * (Z.1 0 1 - b * Z.1 0 0) +
          t.2.2 * ((b ^ 2 * Z.1 0 0 - 2 * b * Z.1 0 1 + Z.1 1 1) / p))) *
        (if (p : ℤ) ∣ t.2.2 then (p : ℂ) else 0) := by
    intro t
    rw [← sum_cexp_fin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h3] at h2
  have h4 := ((scale₃_injective hp).hasSum_iff (fun t ht => ?_)).mpr h2
  · convert h4 using 1
    funext N
    simp only [Function.comp_apply, scale₃, shear, dvd_mul_right, ite_true]
    have e : cexp (2 * π * I * ((N.1 : ℂ) * p * Z.1 0 0 + (N.2.1 : ℂ) * (Z.1 0 1 - b * Z.1 0 0) +
        (((p : ℤ) * N.2.2 : ℤ) : ℂ) * ((b ^ 2 * Z.1 0 0 - 2 * b * Z.1 0 1 + Z.1 1 1) / p))) =
        qexp ((p : ℤ) * N.1 - b * N.2.1 + b ^ 2 * N.2.2, N.2.1 - 2 * b * N.2.2, N.2.2) Z.1 := by
      rw [qexp]
      congr 1
      push_cast
      field_simp
      ring
    rw [e]
    ring
  · have d1 : ¬ (p : ℤ) ∣ t.2.2 := by
      rintro ⟨x, hx⟩
      exact ht ⟨(t.1, t.2.1, x), by simp [scale₃, ← hx]⟩
    simp [d1]

/-! ## The automorphy factors -/

theorem sqrt_inv_pow_card_two (p : ℕ) [NeZero p] :
    ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card (Fin 2) = (p : ℂ)⁻¹ := by
  rw [Fintype.card_fin, pow_two, sqrt_inv_mul_sqrt_inv]

theorem heckeTerm_rep₀ [NeZero p] (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    heckeTerm F (Sim.mk (rep₀ p)) Z = (p : ℂ) ^ k * F ((rep₀ p).toReal • Z) := by
  rw [heckeTerm_of_blocks F (rep₀ p) rfl Z, sqrt_inv_pow_card_two]
  congr 1
  rw [show ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det : ℂ) = 1 by simp [Matrix.det_fin_two],
    mul_one, _root_.inv_zpow', neg_neg]

theorem heckeTerm_rep₁ [NeZero p] (F : SiegelModularForm (Fin 2) k) (a b c : ℤ)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    heckeTerm F (Sim.mk (rep₁ p a b c)) Z = (p : ℂ) ^ (-k) * F ((rep₁ p a b c).toReal • Z) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [heckeTerm_of_blocks F (rep₁ p a b c) rfl Z, sqrt_inv_pow_card_two]
  congr 2
  rw [show ((!![(p : ℤ), 0; 0, p] : Matrix (Fin 2) (Fin 2) ℤ).det : ℂ) = p * p by
    simp [Matrix.det_fin_two]]
  field_simp

theorem heckeTerm_rep₂ [NeZero p] (F : SiegelModularForm (Fin 2) k) (a : ℤ)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    heckeTerm F (Sim.mk (rep₂ p a)) Z = F ((rep₂ p a).toReal • Z) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [heckeTerm_of_blocks F (rep₂ p a) rfl Z, sqrt_inv_pow_card_two,
    show ((!![(p : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det : ℂ) = p by
      simp [Matrix.det_fin_two],
    inv_mul_cancel₀ hp0, _root_.one_zpow, one_mul]

theorem heckeTerm_rep₃ [NeZero p] (F : SiegelModularForm (Fin 2) k) (b a : ℤ)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    heckeTerm F (Sim.mk (rep₃ p b a)) Z = F ((rep₃ p b a).toReal • Z) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [heckeTerm_of_blocks F (rep₃ p b a) rfl Z, sqrt_inv_pow_card_two,
    show ((!![1, b; 0, (p : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det : ℂ) = p by
      simp [Matrix.det_fin_two],
    inv_mul_cancel₀ hp0, _root_.one_zpow, one_mul]

/-! ## The expansion of `T(p) F` -/

/-- The coefficient function of `T(p) F`, before the conditions are written out. -/
noncomputable def heckeCoeff (k : ℤ) (p : ℕ) (A : ℤ × ℤ × ℤ → ℂ) (N : ℤ × ℤ × ℤ) : ℂ :=
  (p : ℂ) ^ (k - 3) * ((p : ℂ) ^ k * Function.extend (scaleT p) A 0 N +
    (p : ℂ) ^ (-k) * ((p : ℂ) ^ 3 * A (scaleT p N)) +
    Function.extend (scale₃ p) (fun t => (p : ℂ) * A (scale₁ p t)) 0 N +
    ∑ b : Fin p, Function.extend (shear p ((b : ℕ) : ℤ)) (fun t => (p : ℂ) * A (scale₃ p t)) 0 N)

theorem hasSum_hecke [NeZero p] (hp : p.Prime) (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun N => heckeCoeff k p F.coeff₂ N * qexp N Z.1) (hecke k p F Z) := by
  have e : hecke k p F Z = (p : ℂ) ^ (k - 3) * heckeSum p F Z := rfl
  rw [e, heckeSum_eq_sum_rep hp]
  simp_rw [heckeTerm_rep₀ (p := p), heckeTerm_rep₁ (p := p), heckeTerm_rep₂ (p := p),
    heckeTerm_rep₃ (p := p), ← Finset.mul_sum]
  have h := ((((hasSum_rep₀ (p := p) F Z).mul_left ((p : ℂ) ^ k)).add
    ((hasSum_rep₁ (p := p) F Z).mul_left ((p : ℂ) ^ (-k)))).add (hasSum_rep₂ (p := p) F Z)).add
    (hasSum_sum (s := Finset.univ) fun (b : Fin p) _ => hasSum_rep₃ (p := p) F Z ((b : ℕ) : ℤ))
  convert h.mul_left ((p : ℂ) ^ (k - 3)) using 1
  funext N
  simp only [heckeCoeff, ← Finset.sum_mul]
  ring

/-- The coefficients of `T(p) F`, in the form produced by the proof. -/
theorem coeff₂_hecke_eq_heckeCoeff [NeZero p] (hp : p.Prime) (F : SiegelModularForm (Fin 2) k)
    (N : ℤ × ℤ × ℤ) : (hecke k p F).coeff₂ N = heckeCoeff k p F.coeff₂ N :=
  (hecke k p F).coeff₂_eq_of_hasSum (fun Z => hasSum_hecke hp F Z) N

/-- **The Fourier coefficients of `T(p) F`** for a Siegel modular form `F` of degree two and
weight `k`, and `p` prime. With `A(n, r, m)` the coefficient of `F` at `(2n r; r 2m)`,

  `A*(n, r, m) = A(pn, pr, pm) + p^{2k−3} A(n/p, r/p, m/p) + p^{k−2} A(pn, r, m/p)`
  `            + p^{k−2} ∑_{v mod p} A((n + rv + mv²)/p, r + 2mv, pm)`,

where a term is omitted when one of its arguments is not an integer. -/
theorem coeff₂_hecke [NeZero p] (hp : p.Prime) (F : SiegelModularForm (Fin 2) k) (n r m : ℤ) :
    (hecke k p F).coeff₂ (n, r, m) =
      F.coeff₂ (p * n, p * r, p * m) +
      (if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then
        (p : ℂ) ^ (2 * k - 3) * F.coeff₂ (n / p, r / p, m / p) else 0) +
      (if (p : ℤ) ∣ m then (p : ℂ) ^ (k - 2) * F.coeff₂ (p * n, r, m / p) else 0) +
      ∑ v ∈ Finset.range p, if (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 then
        (p : ℂ) ^ (k - 2) * F.coeff₂ ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m)
        else 0 := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hz1 : (p : ℂ) ^ (k - 3) * (p : ℂ) ^ k = (p : ℂ) ^ (2 * k - 3) := by
    rw [← zpow_add₀ hp0]
    congr 1
    ring
  have hz2 : (p : ℂ) ^ (k - 3) * (p : ℂ) ^ (-k) * (p : ℂ) ^ 3 = 1 := by
    rw [← zpow_natCast (p : ℂ) 3, ← zpow_add₀ hp0, ← zpow_add₀ hp0]
    have : k - 3 + -k + ((3 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [this, zpow_zero]
  have hz3 : (p : ℂ) ^ (k - 3) * (p : ℂ) = (p : ℂ) ^ (k - 2) := by
    rw [← zpow_add_one₀ hp0]
    congr 1
    ring
  have x0 : Function.extend (scaleT p) F.coeff₂ 0 (n, r, m) =
      if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then F.coeff₂ (n / p, r / p, m / p) else 0 :=
    extend_eq_ite (scaleT_injective hp') _ _ _ _
      (fun ⟨d1, d2, d3⟩ => by
        simp only [scaleT, Int.mul_ediv_cancel' d1, Int.mul_ediv_cancel' d2,
          Int.mul_ediv_cancel' d3])
      (by
        rintro ⟨t, ht⟩
        simp only [scaleT, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩)
  have x2 : Function.extend (scale₃ p) (fun t => (p : ℂ) * F.coeff₂ (scale₁ p t)) 0 (n, r, m) =
      if (p : ℤ) ∣ m then (p : ℂ) * F.coeff₂ (p * n, r, m / p) else 0 :=
    extend_eq_ite (scale₃_injective hp') _ _ _ (n, r, m / p)
      (fun d => by simp only [scale₃, Int.mul_ediv_cancel' d])
      (by
        rintro ⟨t, ht⟩
        simp only [scale₃, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        exact dvd_mul_right _ _)
  have x3 : ∀ v : ℤ, Function.extend (shear p v) (fun t => (p : ℂ) * F.coeff₂ (scale₃ p t)) 0
      (n, r, m) = if (p : ℤ) ∣ n + r * v + m * v ^ 2 then
        (p : ℂ) * F.coeff₂ ((n + r * v + m * v ^ 2) / p, r + 2 * m * v, p * m) else 0 := by
    intro v
    refine extend_eq_ite (shear_injective hp' v) _ _ _
      ((n + r * v + m * v ^ 2) / p, r + 2 * m * v, m) (fun d => ?_) ?_
    · simp only [shear, Int.mul_ediv_cancel' d, Prod.mk.injEq]
      refine ⟨by ring, by ring, trivial⟩
    · rintro ⟨t, ht⟩
      simp only [shear, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨t.1, by ring⟩
  rw [coeff₂_hecke_eq_heckeCoeff hp, heckeCoeff, x0, x2]
  simp_rw [x3]
  have e0 : (p : ℂ) ^ (k - 3) * ((p : ℂ) ^ k *
      (if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then F.coeff₂ (n / p, r / p, m / p) else 0)) =
      if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then
        (p : ℂ) ^ (2 * k - 3) * F.coeff₂ (n / p, r / p, m / p) else 0 := by
    split_ifs
    · rw [← mul_assoc, hz1]
    · rw [mul_zero, mul_zero]
  have e1 : (p : ℂ) ^ (k - 3) * ((p : ℂ) ^ (-k) * ((p : ℂ) ^ 3 * F.coeff₂ (scaleT p (n, r, m)))) =
      F.coeff₂ (p * n, p * r, p * m) := by
    rw [← mul_assoc, ← mul_assoc, hz2]
    exact one_mul _
  have e2 : (p : ℂ) ^ (k - 3) *
      (if (p : ℤ) ∣ m then (p : ℂ) * F.coeff₂ (p * n, r, m / p) else 0) =
      if (p : ℤ) ∣ m then (p : ℂ) ^ (k - 2) * F.coeff₂ (p * n, r, m / p) else 0 := by
    split_ifs
    · rw [← mul_assoc, hz3]
    · rw [mul_zero]
  have e3 : (p : ℂ) ^ (k - 3) * ∑ b : Fin p,
      (if (p : ℤ) ∣ n + r * ((b : ℕ) : ℤ) + m * ((b : ℕ) : ℤ) ^ 2 then (p : ℂ) *
        F.coeff₂ ((n + r * ((b : ℕ) : ℤ) + m * ((b : ℕ) : ℤ) ^ 2) / p, r + 2 * m * ((b : ℕ) : ℤ),
          p * m) else 0) =
      ∑ v ∈ Finset.range p, if (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 then
        (p : ℂ) ^ (k - 2) * F.coeff₂ ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m)
        else 0 := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun v : ℕ =>
      if (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 then
        (p : ℂ) ^ (k - 2) * F.coeff₂ ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m)
        else 0) p]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [← mul_assoc, hz3]
    · rw [mul_zero]
  rw [mul_add, mul_add, mul_add, e0, e1, e2, e3]
  ring

/-- **The coefficients `A(n, 0, 0)` of `T(p) F`**: they are `(1 + p^{k−2})` times the result of
the degree one Hecke operator `T_p` applied to the sequence `n ↦ A(n, 0, 0)`, which is the
sequence of coefficients of `Φ F`. -/
theorem coeff₂_hecke_left [NeZero p] (hp : p.Prime) (F : SiegelModularForm (Fin 2) k) (n : ℤ) :
    (hecke k p F).coeff₂ (n, 0, 0) = (1 + (p : ℂ) ^ (k - 2)) * (F.coeff₂ (p * n, 0, 0) +
      if (p : ℤ) ∣ n then (p : ℂ) ^ (k - 1) * F.coeff₂ (n / p, 0, 0) else 0) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h1 : (p : ℂ) * (p : ℂ) ^ (k - 2) = (p : ℂ) ^ (k - 1) := by
    rw [← zpow_one_add₀ hp0]
    congr 1
    ring
  have h2 : (p : ℂ) ^ (2 * k - 3) = (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (k - 2) := by
    rw [← zpow_add₀ hp0]
    congr 1
    ring
  rw [coeff₂_hecke hp]
  simp only [mul_zero, zero_mul, add_zero, Int.zero_ediv, dvd_zero, and_true, ite_true,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  split_ifs
  · rw [h2, ← mul_assoc (p : ℂ), h1]
    ring
  · ring

/-- The constant term of `T(p) F` is `(1 + p^{k−1})(1 + p^{k−2})` times that of `F`. -/
theorem coeff₂_hecke_zero [NeZero p] (hp : p.Prime) (F : SiegelModularForm (Fin 2) k) :
    (hecke k p F).coeff₂ (0, 0, 0) =
      (1 + (p : ℂ) ^ (k - 1)) * (1 + (p : ℂ) ^ (k - 2)) * F.coeff₂ (0, 0, 0) := by
  rw [coeff₂_hecke_left hp]
  simp only [mul_zero, dvd_zero, ite_true, Int.zero_ediv]
  ring

end TauTrack.Siegel
