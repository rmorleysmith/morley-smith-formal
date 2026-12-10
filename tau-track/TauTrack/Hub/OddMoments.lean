module

public import Mathlib

/-!
# Hub: odd moments see only the twist-odd part

Let `σ` be an involution of a set of Frobenius data that preserves a finite set `s`. In our use, `σ` is
the quadratic twist `π ↦ −π`, which acts on genus-three data by `(s₁, s₂, s₃) ↦ (−s₁, s₂, −s₃)`. Every
weight `W : α → R` splits into a `σ`-even part and a `σ`-odd part:
`W⁺(x) = (W(x) + W(σx))/2` and `W⁻(x) = (W(x) − W(σx))/2`.

* `twistEven_add_twistOdd`: `W = W⁺ + W⁻`.
* `sum_of_odd`: a `σ`-odd function sums to zero over `s`.
* `moment_odd`: if `f ∘ σ = −f`, then `Σ_s W·f = Σ_s W⁻·f`. **Odd moments of the count see only the odd
  part.**
* `moment_even`: if `f ∘ σ = f`, then `Σ_s W·f = Σ_s W⁺·f`.
* `twistEven_moment_odd`: `Σ_s W⁺·f = 0` for odd `f`. The even part has no odd moments.
* `abs_twistOdd_le`: if `W ≥ 0`, then `|W⁻| ≤ W⁺`.

**The reading in genus three.** `W` counts curves of genus three over `𝔽_q`. `W⁺` is the count of
principally polarised abelian threefolds (`scripts/numerics/genus_three_twist.py`, R2). The element
`−1 ∈ Aut(A, λ)` acts on Siegel modular forms of weight `k` by `(−1)^k`, so odd-weight data vanish on
`A₃`, as `twistEven_moment_odd` says. On `M₃`, `−1` is not an automorphism of a non-hyperelliptic curve,
and the odd part `W⁻` is Serre's obstruction. It carries the odd moments (`moment_odd`), as Teichmüller's
form `χ₉ = √χ₁₈` (Ichikawa) does for odd weights. So `M₃ → A₃` behaves like a double cover. The twist
reverses the sign, and the twist taken twice is the identity (`Hub.twist_twist`), like a spinor that
needs two full turns.

Credits: Serre (letters, 2003; Lauter's appendix) for the obstruction; Ichikawa (1995) for `χ₉`;
Lachaud–Ritzenthaler–Zykin (2010) for the criterion "a Jacobian iff `χ₁₈` is a square"; Bergström,
Faber and van der Geer (2014) for odd local systems on `M₃` and Teichmüller forms.
-/

@[expose] public section

namespace TauTrack.Hub

variable {α R : Type*} [Field R] [CharZero R]

/-- The twist-even part `(W(x) + W(σx))/2`. -/
def twistEven (σ : α → α) (W : α → R) (x : α) : R := (W x + W (σ x)) / 2

/-- The twist-odd part `(W(x) − W(σx))/2`. -/
def twistOdd (σ : α → α) (W : α → R) (x : α) : R := (W x - W (σ x)) / 2

theorem twistEven_add_twistOdd (σ : α → α) (W : α → R) (x : α) :
    twistEven σ W x + twistOdd σ W x = W x := by
  unfold twistEven twistOdd; ring

theorem twistEven_comp {σ : α → α} (hσ : Function.Involutive σ) (W : α → R) (x : α) :
    twistEven σ W (σ x) = twistEven σ W x := by
  unfold twistEven; rw [hσ x]; ring

theorem twistOdd_comp {σ : α → α} (hσ : Function.Involutive σ) (W : α → R) (x : α) :
    twistOdd σ W (σ x) = -twistOdd σ W x := by
  unfold twistOdd; rw [hσ x]; ring

/-- A `σ`-odd function sums to zero over a `σ`-stable finite set. -/
theorem sum_of_odd {σ : α → α} (hσ : Function.Involutive σ) {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) (F : α → R) (hF : ∀ x, F (σ x) = -F x) :
    ∑ x ∈ s, F x = 0 := by
  have h : ∑ x ∈ s, F (σ x) = ∑ x ∈ s, F x :=
    Finset.sum_nbij' σ σ hs hs (fun x _ ↦ hσ x) (fun x _ ↦ hσ x) (fun x _ ↦ rfl)
  simp only [hF, Finset.sum_neg_distrib] at h
  have h2 : (2 : R) * ∑ x ∈ s, F x = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The even part has no odd moments.** -/
theorem twistEven_moment_odd {σ : α → α} (hσ : Function.Involutive σ) {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) (W f : α → R) (hf : ∀ x, f (σ x) = -f x) :
    ∑ x ∈ s, twistEven σ W x * f x = 0 :=
  sum_of_odd hσ hs _ fun x ↦ by rw [twistEven_comp hσ, hf]; ring

theorem twistOdd_moment_even {σ : α → α} (hσ : Function.Involutive σ) {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) (W f : α → R) (hf : ∀ x, f (σ x) = f x) :
    ∑ x ∈ s, twistOdd σ W x * f x = 0 :=
  sum_of_odd hσ hs _ fun x ↦ by rw [twistOdd_comp hσ, hf]; ring

/-- **Odd moments see only the odd part.** If `f ∘ σ = −f`, then `Σ W·f = Σ W⁻·f`. -/
theorem moment_odd {σ : α → α} (hσ : Function.Involutive σ) {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) (W f : α → R) (hf : ∀ x, f (σ x) = -f x) :
    ∑ x ∈ s, W x * f x = ∑ x ∈ s, twistOdd σ W x * f x := by
  have h := twistEven_moment_odd hσ hs W f hf
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← twistEven_add_twistOdd σ W x]; ring

/-- Even moments see only the even part. -/
theorem moment_even {σ : α → α} (hσ : Function.Involutive σ) {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) (W f : α → R) (hf : ∀ x, f (σ x) = f x) :
    ∑ x ∈ s, W x * f x = ∑ x ∈ s, twistEven σ W x * f x := by
  have h := twistOdd_moment_even hσ hs W f hf
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← twistEven_add_twistOdd σ W x]; ring

/-- For a non-negative count, the odd part is bounded by the even part: `|W⁻| ≤ W⁺`. -/
theorem abs_twistOdd_le {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (σ : α → α) (W : α → R) (hW : ∀ x, 0 ≤ W x) (x : α) :
    |twistOdd σ W x| ≤ twistEven σ W x := by
  unfold twistOdd twistEven
  have h1 := hW x; have h2 := hW (σ x)
  rw [abs_le]; constructor <;> linarith

/-- The genus-three twist `(s₁, s₂, s₃) ↦ (−s₁, s₂, −s₃)` is an involution. -/
def twist3 (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-x.1, x.2.1, -x.2.2)

theorem twist3_involutive : Function.Involutive twist3 := by
  intro x; simp [twist3]

/-- A monomial `s₁^a s₂^b s₃^c` is twist-odd exactly when `a + c` is odd. -/
theorem monomial_twist3 (a b c : ℕ) (x : ℤ × ℤ × ℤ) :
    ((twist3 x).1 : ℚ) ^ a * ((twist3 x).2.1 : ℚ) ^ b * ((twist3 x).2.2 : ℚ) ^ c =
      (-1) ^ (a + c) * ((x.1 : ℚ) ^ a * (x.2.1 : ℚ) ^ b * (x.2.2 : ℚ) ^ c) := by
  simp only [twist3, Int.cast_neg]
  rw [neg_pow (x.1 : ℚ), neg_pow (x.2.2 : ℚ), pow_add]; ring

end TauTrack.Hub
