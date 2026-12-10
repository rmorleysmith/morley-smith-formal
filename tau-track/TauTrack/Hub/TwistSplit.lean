module

public import TauTrack.Hub.RelativePencil
public import TauTrack.Hub.LocalFactors

/-!
# Hub: the quadratic twist splits a count into an even and an odd part

The quadratic twist of a curve or abelian variety over `𝔽_q` replaces Frobenius `π` by `−π`. It acts in
three places, each by an involution.

* **On local factors** it is `T ↦ −T`, the rescaling of the Cauchy algebra by `−1`. On a Witt vector
  `Σ[αᵢ]` of Frobenius eigenvalues it is multiplication by the Teichmüller vector `[−1]`
  (`twist_witt`), and doing it twice is the identity (`twist_twist`).
* **On the real Weil polynomial** it is `β ↦ −β`. The Weil polynomial of `P⁺(−Y)` at `−α` is
  `(−1)^g` times that of `P⁺` at `α` (`weilOf_twist`). So the Riemann hypothesis, read over `K⁺`, is
  twist-invariant (`rh_twist_iff`).
* **On counts** a function `W` on Frobenius polynomials splits uniquely as `W = W⁺ + W⁻`, with `W⁺`
  even and `W⁻` odd under the twist (`evenPart`, `oddPart`, `even_add_odd`, `split_unique`). This is
  linear algebra on the `±1` eigenspaces of an involution.

In genus three the even part of the curve count is the count of principally polarised threefolds, which
is Cohen's `H` over the cubic field `K⁺`. The odd part is Serre's obstruction: a non-hyperelliptic
Jacobian descends to `𝔽_q` either as itself or as its twist (`scripts/numerics/genus_three_twist.py`,
`docs/CENTRAL-OBJECT.md` G9).

Credits: Serre for the obstruction (letters, and Lauter's appendix, 2001). Lachaud–Ritzenthaler–Zykin
(2010) detect it with Klein's modular form `χ₁₈`.
-/

@[expose] public section

open Polynomial Complex TauCeti.BigWitt TauTrack.CauchyDirichlet

namespace TauTrack.Hub

section Split

variable {α : Type*} (σ : α → α) (f : α → ℂ)

/-- The part of `f` that is even under the involution `σ`. -/
noncomputable def evenPart : α → ℂ := fun x ↦ (f x + f (σ x)) / 2

/-- The part of `f` that is odd under the involution `σ`. -/
noncomputable def oddPart : α → ℂ := fun x ↦ (f x - f (σ x)) / 2

theorem even_add_odd (x : α) : evenPart σ f x + oddPart σ f x = f x := by
  simp only [evenPart, oddPart]; ring

variable {σ}

theorem evenPart_comp (hσ : Function.Involutive σ) (x : α) :
    evenPart σ f (σ x) = evenPart σ f x := by
  simp only [evenPart, hσ x]; ring

theorem oddPart_comp (hσ : Function.Involutive σ) (x : α) :
    oddPart σ f (σ x) = -oddPart σ f x := by
  simp only [oddPart, hσ x]; ring

/-- **The split is unique.** If `f = e + o` with `e` even and `o` odd under `σ`, then `e` and `o`
are the even and odd parts. -/
theorem split_unique (e o : α → ℂ) (hf : ∀ x, f x = e x + o x) (he : ∀ x, e (σ x) = e x)
    (ho : ∀ x, o (σ x) = -o x) : e = evenPart σ f ∧ o = oddPart σ f := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
  · simp only [evenPart, oddPart, hf, he, ho]; ring

end Split

/-! ### The twist on local factors -/

/-- **The twist is the Teichmüller vector `[−1]`.** Rescaling `T ↦ −T` multiplies the Witt vector
`Σ[αᵢ]` of Frobenius eigenvalues by `[−1]`: the twisted eigenvalues are `−αᵢ`. -/
theorem twist_witt {ι : Type*} (s : Finset ι) (b : ι → ℂ) :
    PowerSeries.rescale (-1 : ℂ) (wittSeries (∑ i ∈ s, teichmuller (b i)).coeff) =
      wittSeries (teichmuller (-1 : ℂ) * ∑ i ∈ s, teichmuller (b i)).coeff :=
  rescale_wittSeries_teich s b (-1)

/-- The twist is an involution of the Cauchy algebra. -/
theorem twist_twist (F : PowerSeries ℂ) :
    PowerSeries.rescale (-1 : ℂ) (PowerSeries.rescale (-1 : ℂ) F) = F := by
  ext n
  simp only [PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
  norm_num

/-! ### The twist on the real Weil polynomial -/

/-- **The twist is `β ↦ −β`.** The Weil polynomial of `P⁺(−Y)`, at `−α`, is `(−1)^g` times the Weil
polynomial of `P⁺` at `α`. -/
theorem weilOf_twist {g : ℕ} {q : ℝ} {Pp : ℂ[X]} (hdeg : Pp.natDegree ≤ g) {α : ℂ} (hα : α ≠ 0) :
    (weilOf g q (Pp.comp (-X))).eval (-α) = (-1) ^ g * (weilOf g q Pp).eval α := by
  have hdeg' : (Pp.comp (-X)).natDegree ≤ g := by
    refine (natDegree_comp_le).trans ?_
    simpa using hdeg
  rw [weilOf_eval hdeg' (neg_ne_zero.mpr hα), weilOf_eval hdeg hα, eval_comp]
  simp only [eval_neg, eval_X]
  have h : -(-α + (q : ℂ) / -α) = α + q / α := by
    rw [div_neg]; ring
  rw [h, neg_pow]
  ring

/-- **The Riemann hypothesis is twist-invariant**, read over `K⁺`: the roots of `P⁺` are real in
`[−2√q, 2√q]` if and only if those of `P⁺(−Y)` are. -/
theorem rh_twist_iff {q : ℝ} {Pp : ℂ[X]} :
    (∀ β : ℂ, Pp.eval β = 0 → β.im = 0 ∧ β.re ^ 2 ≤ 4 * q) ↔
      ∀ β : ℂ, (Pp.comp (-X)).eval β = 0 → β.im = 0 ∧ β.re ^ 2 ≤ 4 * q := by
  constructor
  · intro h β hβ
    simp only [eval_comp, eval_neg, eval_X] at hβ
    obtain ⟨h1, h2⟩ := h (-β) hβ
    exact ⟨by simpa using h1, by simpa using h2⟩
  · intro h β hβ
    obtain ⟨h1, h2⟩ := h (-β) (by simpa [eval_comp] using hβ)
    exact ⟨by simpa using h1, by simpa using h2⟩

end TauTrack.Hub
