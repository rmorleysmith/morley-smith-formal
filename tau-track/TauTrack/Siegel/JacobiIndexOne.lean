module

public import TauTrack.Siegel.JacobiUnique
public import TauTrack.Siegel.MaassLift

/-!
# The coefficients of a Jacobi form of index one depend only on `4n − r²`

For a Jacobi form `φ` of index `m` with coefficients `c(n, r)`, the elliptic law
`φ(τ, z + lτ) = e^{−2πi m(l²τ + 2lz)} φ(τ, z)` says that
`c(n + rl + ml², r + 2ml) = c(n, r)` (`coef_shift`, here for `m = 1`), by the uniqueness of the
coefficients (`coef_eq_of_hasSum_two`). For `m = 1` the orbits of `(n, r) ↦ (n + rl + l², r + 2l)` are
the classes of `4n − r²`: every `(n, r)` moves to `r ∈ {0, 1}`.

* `indexOneC c N`: `c(N/4, 0)` if `N ≡ 0 (mod 4)`, `c((N + 1)/4, 1)` if `N ≡ 3 (mod 4)`, `0` otherwise.
* **`jc_indexOneC`**: `c(n, r) = indexOneC c (4n − r²)` for every `(n, r)`.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

/-- **The elliptic law on coefficients.** -/
theorem coef_shift {k : ℤ} (φ : JacobiForm k 1) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r l : ℤ) : c (n + r * l + l ^ 2) (r + 2 * l) = c n r := by
  let c' : ℤ → ℤ → ℂ := fun n' r' ↦ c (n' - r' * l + l ^ 2) (r' - 2 * l)
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun nr ↦ (nr.1 + nr.2 * l + l ^ 2, nr.2 + 2 * l)
      invFun := fun nr ↦ (nr.1 - nr.2 * l + l ^ 2, nr.2 - 2 * l)
      left_inv := fun nr ↦ by ext <;> simp <;> ring
      right_inv := fun nr ↦ by ext <;> simp <;> ring }
  have hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z) := by
    intro τ hτ z
    have h1 := (hc τ hτ (z + l * τ)).mul_left (cexp (2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z)))
    have hel := φ.elliptic l 0 τ z
    simp only [Int.cast_zero, add_zero] at hel
    have hval : cexp (2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z)) * φ.toFun τ (z + l * τ) =
        φ.toFun τ z := by
      rw [hel, ← mul_assoc, ← Complex.exp_add]
      push_cast
      rw [show 2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z) +
          -(2 * π * I * 1 * ((l : ℂ) ^ 2 * τ + 2 * l * z)) = 0 by ring, Complex.exp_zero, one_mul]
    rw [hval] at h1
    rw [← σ.hasSum_iff]
    convert h1 using 1
    funext nr
    simp only [Function.comp_apply, c', σ, Equiv.coe_fn_mk]
    have e1 : nr.1 + nr.2 * l + l ^ 2 - (nr.2 + 2 * l) * l + l ^ 2 = nr.1 := by ring
    have e2 : nr.2 + 2 * l - 2 * l = nr.2 := by ring
    rw [e1, e2, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h := coef_eq_of_hasSum_two hc' hc (n + r * l + l ^ 2) (r + 2 * l)
  rw [← h]
  simp only [c']
  congr 1 <;> ring

/-- `c₀(N)` read off at `r ∈ {0, 1}`. -/
def indexOneC (c : ℤ → ℤ → ℂ) (N : ℤ) : ℂ :=
  if N % 4 = 0 then c (N / 4) 0 else if N % 4 = 3 then c ((N + 1) / 4) 1 else 0

/-- **`c(n, r) = c₀(4n − r²)`** for a Jacobi form of index one. -/
theorem jc_indexOneC {k : ℤ} (φ : JacobiForm k 1) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r : ℤ) : jc (indexOneC c) n r = c n r := by
  unfold jc indexOneC
  obtain ⟨l, hl | hl⟩ := Int.even_or_odd' r
  · subst hl
    have e : 4 * n - (2 * l) ^ 2 = 4 * (n - l ^ 2) := by ring
    rw [e, if_pos (by omega), show 4 * (n - l ^ 2) / 4 = n - l ^ 2 by omega]
    have := coef_shift φ hc (n - l ^ 2) 0 l
    rw [← this]
    congr 1 <;> ring
  · subst hl
    have e : 4 * n - (2 * l + 1) ^ 2 = 4 * (n - l ^ 2 - l) - 1 := by ring
    rw [e, if_neg (by omega), if_pos (by omega),
      show (4 * (n - l ^ 2 - l) - 1 + 1) / 4 = n - l ^ 2 - l by omega]
    have := coef_shift φ hc (n - l ^ 2 - l) 1 l
    rw [← this]
    congr 1 <;> ring

end TauTrack.Siegel
