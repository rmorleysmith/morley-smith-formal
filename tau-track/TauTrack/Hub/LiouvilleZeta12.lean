module

public import TauTrack.Hub.LiouvilleTwelve

/-!
# Liouville's step as the prime `1 + i` of `ℤ[ζ₁₂]`

`ℤ[ρ]² = ℤ[ρ] ⊕ iℤ[ρ] = ℤ[ζ₁₂]`, and `N(u) + N(v)` is the norm form of `LiouvilleTwelve`. The Gaussian
integers act by `(a + bi)·(u, v) = (au − bv, av + bu)` (`gaussAct`), commuting with `ρ`
(`gaussAct_rot`). This file proves:

* `NmSum_gaussAct`: **`N((a + bi)p) = (a² + b²)·N(p)`**, so `ℤ[ρ]²` is a `ℤ[ζ₁₂]`-lattice and the form is
  multiplicative for the `ℤ[i]`-action;
* `gaussAct_I_I`: `i·i = −1`; `gaussAct_one_add_I_sq`: **`(1 + i)² = 2i`** (2 ramifies in `ℚ(i)`);
* `mem_range_one_add_I_iff`: **the multiples of `1 + i` are exactly the isotropic line**
  `{cl z₁ = cl z₂}` of `LiouvilleTwelve`. Since `2` is inert in `ℤ[ρ]`, the ideal `𝔭 = (1 + i)` of
  `ℤ[ζ₁₂]` has residue field `𝔽₄`, and `𝔭² = (2)`;
* `card_prime_multiples`: `#{p ∈ 𝔭 : N(p) = 2m} = #T(m)`.

So Liouville's lattice identity reads, with `𝔭` above `2` in `ℤ[ζ₁₂]`:
`3·#Q(n) = #T(n) − 2·#(𝔭 ∩ T(n)) + 4·#(𝔭² ∩ T(n))`.
-/

@[expose] public section

namespace TauTrack.Hub.LiouvilleTwelve

/-- `(a + bi)·(u, v) = (au − bv, av + bu)` on `ℤ[ρ]²`, coordinates of `ℤ[ρ]` written in `ℤ²`. -/
def gaussAct (a b : ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((a * p.1.1 - b * p.2.1, a * p.1.2 - b * p.2.2), (a * p.2.1 + b * p.1.1, a * p.2.2 + b * p.1.2))

/-- The norm form `N(u) + N(v)`. -/
def NmSum (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := Nm p.1 + Nm p.2

/-- **The norm is multiplicative for the `ℤ[i]`-action.** -/
theorem NmSum_gaussAct (a b : ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    NmSum (gaussAct a b p) = (a ^ 2 + b ^ 2) * NmSum p := by
  simp only [NmSum, gaussAct, Nm]; ring

/-- The `ℤ[i]`-action is `ℤ[ρ]`-linear: it commutes with `ρ` on both coordinates. -/
theorem gaussAct_rot (a b : ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    gaussAct a b (rot p.1, rot p.2) = (rot (gaussAct a b p).1, rot (gaussAct a b p).2) := by
  simp only [gaussAct, rot, Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- It is an action of the ring `ℤ[i]`: `(a + bi)(c + di)`. -/
theorem gaussAct_mul (a b c d : ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    gaussAct a b (gaussAct c d p) = gaussAct (a * c - b * d) (a * d + b * c) p := by
  simp only [gaussAct, Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem gaussAct_I_I (p : (ℤ × ℤ) × (ℤ × ℤ)) : gaussAct 0 1 (gaussAct 0 1 p) = gaussAct (-1) 0 p := by
  rw [gaussAct_mul]; norm_num

/-- **`(1 + i)² = 2i`.** -/
theorem gaussAct_one_add_I_sq (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    gaussAct 1 1 (gaussAct 1 1 p) = gaussAct 0 2 p := by
  rw [gaussAct_mul]; norm_num

/-- **The ideal `(1 + i)` is the isotropic line `cl z₁ = cl z₂`.** -/
theorem mem_range_one_add_I_iff (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    (∃ q, gaussAct 1 1 q = p) ↔ cl p.1 = cl p.2 := by
  obtain ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ := p
  constructor
  · rintro ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hq⟩
    simp only [gaussAct, Prod.mk.injEq] at hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only [cl, Prod.mk.injEq]
    constructor <;> omega
  · intro h
    simp only [cl, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨(((x₁ + x₂) / 2, (y₁ + y₂) / 2), ((x₂ - x₁) / 2, (y₂ - y₁) / 2)), ?_⟩
    simp only [gaussAct, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- **`(1 + i)² = (2)`**: the multiples of `2i`, i.e. of `2`, are `2ℤ[ρ]²`. -/
theorem mem_range_two_iff (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    (∃ q, gaussAct 1 1 (gaussAct 1 1 q) = p) ↔
      (2 ∣ p.1.1 ∧ 2 ∣ p.1.2 ∧ 2 ∣ p.2.1 ∧ 2 ∣ p.2.2) := by
  simp only [gaussAct_one_add_I_sq]
  obtain ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ := p
  constructor
  · rintro ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hq⟩
    simp only [gaussAct, Prod.mk.injEq] at hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨((c, d), (-a, -b)), ?_⟩
    simp only [gaussAct, Prod.mk.injEq] at ha hb hc hd ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- **`#{p ∈ (1 + i) : N(p) = 2m} = #T(m)`**: Liouville's second step in ideal form. -/
theorem card_prime_multiples (m : ℤ) [DecidablePred fun p => ∃ q, gaussAct 1 1 q = p] :
    ((Tf (2 * m)).filter fun p => ∃ q, gaussAct 1 1 q = p).card = (Tf m).card := by
  rw [← card_diag_two_mul]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, mem_range_one_add_I_iff]

end TauTrack.Hub.LiouvilleTwelve
