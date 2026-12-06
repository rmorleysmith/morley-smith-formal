module

public import TauTrack.WeilClasses.Family
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# The shape of Markman's theorem, with semiregularity as a named input

Markman's proof that the Weil classes are algebraic has two sides (the unpublished plan of S48).

* **The Hodge side.** On an abelian variety of Weil type of signature `(n, n)` the Weil classes are Hodge classes, and
  they stay Hodge on the whole family. This is S47's `weilClasses_circle_iff`, a theorem.
* **The algebraic side.** At the special member `X × X̂` the Weil classes come from a sheaf `E` (Orlov's equivalence
  applied to secant sheaves), and `E` is semiregular. The semiregularity theorem (Buchweitz and Flenner) says that a
  semiregular sheaf deforms to every member of a connected family on which its class stays of Hodge type. It enters
  here as a hypothesis.

In S47's coordinates: `K ⊗ ℝ = ℂ`, the space is `ℂ^{p+q}`, the members of the family are the complex structures
`Jfam p q P` for invertible `P`, and the Weil classes are the real and imaginary parts of the `K`-determinant.

* `WClass p q`: real classes of degree `p + q` (real-valued functions of `p + q` vectors); `weilRe`, `weilIm`.
* `IsHodgeAt P φ`: `φ` is fixed by the Deligne circle of the member `P`.
* `isHodgeAt_weil_iff`: **the two Weil classes are Hodge at a member iff `p = q`** (S47, restated).
* `fixed_iff_weight_eq_zero`: a non-zero complex-valued class on which the circle acts through `e^{iwθ}` (weight
  `w = a − b` for a class of type `(a, b)`) is fixed by the circle iff `w = 0`.
* `weilForm_weight`: the `K`-determinant has weight `p − q` at every member.
* `IsPolarisedBy H P`: the member `P` is polarised by the hermitian form `H` (the Riemann conditions for
  `E = Im H`); `isPolarisedBy_one`: the base member `J₀` is polarised by `diag(1, …, 1, −1, …, −1)`.
* `IsKRational d H`: `d` is a positive rational and the entries of `H` lie in `K = ℚ(√−d)`, an imaginary quadratic
  field; `isKRational_sigForm`. Over `ℂ` every member is polarised
  by some hermitian form (`(P⁻¹)ᴴ·H·P⁻¹`); it is an abelian variety when a `K`-rational one polarises it.
* `SemiregularTransport d H Fam Alg φ`: **the named input**: on a connected family of members polarised by one
  `K`-rational `H`, if `φ` is algebraic at one member (the seed) and Hodge at every member, it is algebraic at every
  member. (S51 stage 15(b):
  without the polarisation the input is false for natural `Alg`, since S47's family contains non-algebraic tori.)
* `semiregularTransport_hodge`, `semiregularTransport_empty`: the input can hold, and it holds with no algebraic
  classes at all, so it does not make any class algebraic without the seed.
* Witnesses for the input as stated: `transport_antecedents_one` (for every positive rational `d` the antecedents
  other than the seed are met, at the base member) and `semiregularTransport_not_conclusion` (the input holds while
  its conclusion fails, so it does not contain the conclusion).
* `weil_algebraic_of_semiregularTransport`: **the shape of Markman's theorem**: for signature `(n, n)`, if the two Weil
  classes are algebraic at one member and have semiregular transport along a connected family, they are algebraic at
  every member.
* `not_weil_algebraic_of_ne`: for signature `(p, q)` with `p ≠ q`, if algebraic classes are Hodge classes then the
  two Weil classes are not both algebraic at any member.

`Alg P` (the algebraic classes at the member `P`) is a parameter. Nothing here proves that any class is algebraic.
S48 stage 13(a) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

namespace TauTrack.WeilSeed

open TauTrack.HodgeStructures TauTrack.WeilClasses Matrix Complex
open scoped ComplexOrder

section Weight

/-- `e^{iwθ} = 1` for every real `θ` iff `w = 0`. -/
theorem exp_weight_eq_one_iff (w : ℤ) : (∀ θ : ℝ, exp ((w : ℂ) * (θ * I)) = 1) ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    have hwR : (w : ℝ) ≠ 0 := by exact_mod_cast hw
    have h1 := h (Real.pi / (w : ℝ))
    have harg : (w : ℂ) * (((Real.pi / (w : ℝ) : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
      push_cast
      field_simp
    rw [harg, exp_pi_mul_I] at h1
    norm_num at h1
  · rintro rfl θ
    simp

/-- **A class of weight `w` is fixed by the circle iff `w = 0`.** Here `φ` is a complex-valued function on a set
with an action `h(θ)` of the circle, `φ(h(θ)x) = e^{iwθ}·φ(x)`, and `φ` is not identically zero. For a class of type
`(a, b)` the weight is `a − b`, so the classes fixed by the circle are those of type `(a, a)`. -/
theorem fixed_iff_weight_eq_zero {X : Type*} (h : ℝ → X → X) (φ : X → ℂ) (w : ℤ)
    (hw : ∀ θ x, φ (h θ x) = exp ((w : ℂ) * (θ * I)) * φ x) (hne : ∃ x, φ x ≠ 0) :
    (∀ θ x, φ (h θ x) = φ x) ↔ w = 0 := by
  rw [← exp_weight_eq_one_iff]
  constructor
  · intro hfix θ
    obtain ⟨x, hx⟩ := hne
    have h1 := hfix θ x
    rw [hw] at h1
    exact mul_right_cancel₀ hx (h1.trans (one_mul _).symm)
  · intro hone θ x
    rw [hw, hone, one_mul]

end Weight

section Shape

variable (p q : ℕ)

/-- Real classes of degree `p + q` on `ℂ^{p+q}`: real-valued functions of `p + q` vectors. -/
abbrev WClass := (Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)) → ℝ

/-- **The first Weil class**: the real part of the `K`-determinant. -/
noncomputable def weilRe : WClass p q := fun v => (weilForm p q v).re

/-- **The second Weil class**: the imaginary part of the `K`-determinant. -/
noncomputable def weilIm : WClass p q := fun v => (weilForm p q v).im

variable {p q}

/-- **`φ` is a Hodge class at the member `P`**: it is fixed by the Deligne circle of the complex structure
`Jfam p q P`. -/
def IsHodgeAt (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (φ : WClass p q) : Prop :=
  ∀ (θ : ℝ) (v : Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)),
    φ (fun k => deligneCircle (Jreal P) θ (v k)) = φ v

/-- **The two Weil classes are Hodge at a member iff the signature is `(p, p)`** (S47's `weilClasses_circle_iff`). -/
theorem isHodgeAt_weil_iff {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    IsHodgeAt P (weilRe p q) ∧ IsHodgeAt P (weilIm p q) ↔ p = q := by
  rw [← weilClasses_circle_iff hP]
  constructor
  · rintro ⟨h1, h2⟩ θ v
    exact ⟨h1 θ v, h2 θ v⟩
  · intro h
    exact ⟨fun θ v => (h θ v).1, fun θ v => (h θ v).2⟩

/-- **The `K`-determinant has weight `p − q`**: the Deligne circle of every member multiplies it by `e^{i(p−q)θ}`. -/
theorem weilForm_weight {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) (θ : ℝ)
    (v : Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)) :
    weilForm p q (fun k => deligneCircle (Jreal P) θ (v k)) =
      exp ((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * (θ * I)) * weilForm p q v := by
  simp_rw [deligneCircle_Jreal, weilForm_mulVec, det_circleMat_Jfam_eq_exp hP]
  push_cast
  rfl

/-- **A polarisation of the member `P` by the `K`-hermitian form `H`**: `H` is hermitian, the complex structure
`J = Jfam p q P` is `H`-unitary (`JᴴHJ = H`), and `−i·H·J` is positive definite. For `E = Im H` these are the Riemann
conditions `E(Jx, Jy) = E(x, y)` and `E(x, Jx) > 0` for `x ≠ 0`, since `Im(xᴴHJx) = xᴴ(−i·HJ)x` when `JᴴHJ = H` and
`J² = −1`. Every member is polarised by some complex `H`; what matters is a `K`-rational one (`IsKRational`). S47's
family (all invertible `P`) contains members that no `K`-rational `H` polarises: complex tori that are not abelian
varieties. -/
def IsPolarisedBy (H P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : Prop :=
  H.IsHermitian ∧ (Jfam p q P)ᴴ * H * Jfam p q P = H ∧ ((-I) • (H * Jfam p q P)).PosDef

/-- The standard hermitian form of signature `(p, q)`: `diag(1, …, 1, −1, …, −1)`. -/
noncomputable def sigForm : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

/-- **`H` is `K`-rational** for `K = ℚ(√−d)`, `d` a positive rational: its entries lie in `K`, embedded in `ℂ` by
`√−d ↦ i√d`. Then `Im H / √d` is a rational alternating form on `K^{p+q}`, and a member polarised by `H` is an abelian
variety (of Weil type when `p = q`). Without rationality the condition says nothing: `J = PJ₀P⁻¹` is polarised by
`(P⁻¹)ᴴ·H·P⁻¹`. `K` depends on `d` only up to rational squares, so a squarefree positive integer would do as well. -/
def IsKRational (d : ℚ) (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : Prop :=
  0 < d ∧ ∀ i j, ∃ a b : ℚ, H i j = (a : ℂ) + (b : ℂ) * (I * (Real.sqrt d : ℂ))

theorem isKRational_sigForm {d : ℚ} (hd : 0 < d) : IsKRational d (sigForm (p := p) (q := q)) := by
  refine ⟨hd, fun i j => ?_⟩
  by_cases h : i = j
  · subst h
    rcases i with i | i
    · exact ⟨1, 0, by simp [sigForm]⟩
    · exact ⟨-1, 0, by simp [sigForm]⟩
  · exact ⟨0, 0, by simp [sigForm, diagonal_apply_ne _ h]⟩

/-- **Witness**: the base member `J₀` (`P = 1`) is polarised by `diag(1, …, 1, −1, …, −1)`. -/
theorem isPolarisedBy_one : IsPolarisedBy (sigForm (p := p) (q := q)) 1 := by
  have hJ : Jfam p q 1 = J0 p q := by rw [Jfam, inv_one, Matrix.mul_one, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [IsHermitian, sigForm, diagonal_conjTranspose]
    congr 1
    funext k
    rcases k with k | k <;> simp
  · rw [hJ, sigForm, J0, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    rcases k with k | k <;> simp [sigEigen]
  · have h1 : (-I) • (sigForm (p := p) (q := q) * Jfam p q 1) = 1 := by
      rw [hJ, sigForm, J0, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
      congr 1
      funext k
      rcases k with k | k <;> simp [sigEigen]
    rw [h1]
    exact PosDef.one

/-- **Semiregular transport**, the named input. `H` is the polarisation, `K`-rational for `K = ℚ(√−d)`, `Fam` a set
of members, `Alg P` the algebraic classes at `P`. The statement: if `H` is `K`-rational, `Fam` is connected, every
member of `Fam` is polarised by `H` (so every member is an abelian variety of Weil type), `φ` is
algebraic at one member `P₀` of `Fam` (the seed), and `φ` is a Hodge class at every member of `Fam`, then `φ` is
algebraic at every member of `Fam`.

For the two Weil classes and signature `(n, n)` it is the Lefschetz `(1, 1)` theorem at `n = 1` and Markman's theorem
at `n = 2` (the unpublished plan of S48), and at `n = 3` for discriminant `−1` (Markman 2025, Thm 1.5.1); otherwise it
is open. Without the polarisation it would be false for natural
`Alg`: S47's family contains complex tori that are not algebraic, and on general tori of Weil type the Weil classes
are not Chern classes of coherent sheaves (Voisin 2002, `[source, S]`; `docs/batches/S43-notes.md`).

This is the variational Hodge conjecture (Grothendieck) for the one class `φ` along `Fam`. For the Weil classes on
the family of Weil type through `X × X̂`, Markman obtains it from a sheaf at `P₀ = X × X̂` that is semiregular, with
the semiregularity theorem of Buchweitz and Flenner. Their theorem needs the seed to be the class of a semiregular
sheaf; the antecedent here asks only that it be algebraic, so for a general class this input says more than their
theorem. The seed itself is a separate hypothesis of `weil_algebraic_of_semiregularTransport`, and
`semiregularTransport_empty` shows that the transport alone makes no class algebraic. -/
def SemiregularTransport (d : ℚ) (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (Fam : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ))
    (Alg : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ → Set (WClass p q)) (φ : WClass p q) : Prop :=
  IsKRational d H → IsPreconnected Fam → (∀ P ∈ Fam, IsPolarisedBy H P) → (∃ P₀ ∈ Fam, φ ∈ Alg P₀) → (∀ P ∈ Fam, IsHodgeAt P φ) →
    ∀ P ∈ Fam, φ ∈ Alg P

/-- The named input can hold: it does when the algebraic classes at each member are its Hodge classes. -/
theorem semiregularTransport_hodge (d : ℚ) (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (Fam : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) (φ : WClass p q) :
    SemiregularTransport d H Fam (fun P => {ψ | IsHodgeAt P ψ}) φ :=
  fun _ _ _ _ h => h

/-- **The seed cannot be dropped.** With no algebraic classes at any member, the transport holds (its seed is
missing), and `φ` is algebraic nowhere. So the transport by itself makes no class algebraic; algebraicity at every
member needs the seed as well. -/
theorem semiregularTransport_empty (d : ℚ) (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (Fam : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) (φ : WClass p q) :
    SemiregularTransport d H Fam (fun _ => ∅) φ :=
  fun _ _ _ ⟨_, _, h⟩ _ => h.elim

/-- **Witness: the antecedents can be met for every positive rational `d`.** On the one-member family `{J₀}`, the
form `diag(1, …, 1, −1, …, −1)` is `K`-rational and polarises the member, and the family is connected. -/
theorem transport_antecedents_one {d : ℚ} (hd : 0 < d) :
    IsKRational d (sigForm (p := p) (q := q)) ∧
      IsPreconnected ({1} : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) ∧
      ∀ P ∈ ({1} : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)), IsPolarisedBy (sigForm (p := p) (q := q)) P :=
  ⟨isKRational_sigForm hd, isPreconnected_singleton, by rintro P rfl; exact isPolarisedBy_one⟩

/-- **Witness: the input does not contain its conclusion.** For every rational `d` there are a form, a
non-empty family and algebraic classes for which `SemiregularTransport` holds and its conclusion, "`φ` is algebraic at
every member", fails. -/
theorem semiregularTransport_not_conclusion {d : ℚ} (φ : WClass p q) :
    SemiregularTransport d (sigForm (p := p) (q := q)) {1} (fun _ => ∅) φ ∧
      ¬ ∀ P ∈ ({1} : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)), φ ∈ (∅ : Set (WClass p q)) :=
  ⟨semiregularTransport_empty d _ _ φ, fun h => h 1 rfl⟩

/-- **The shape of Markman's theorem.** For signature `(n, n)`, on a connected family of members: if the two Weil
classes are algebraic at one member `P₀` (the seed; for Markman, `X × X̂`) and have semiregular transport along a
family polarised by one `K`-rational `H`, they are algebraic at every member. The remaining hypothesis of the transport, "Hodge at
every member", is S47's theorem. -/
theorem weil_algebraic_of_semiregularTransport {n : ℕ}
    {Fam : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)} (hFam : ∀ P ∈ Fam, IsUnit P.det)
    (hconn : IsPreconnected Fam) {d : ℚ} {H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hH : IsKRational d H)
    (hpol : ∀ P ∈ Fam, IsPolarisedBy H P)
    {Alg : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ → Set (WClass n n)}
    {P₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hP₀ : P₀ ∈ Fam)
    (hseed : weilRe n n ∈ Alg P₀ ∧ weilIm n n ∈ Alg P₀)
    (hRe : SemiregularTransport d H Fam Alg (weilRe n n))
    (hIm : SemiregularTransport d H Fam Alg (weilIm n n)) :
    ∀ P ∈ Fam, weilRe n n ∈ Alg P ∧ weilIm n n ∈ Alg P := fun P hP =>
  ⟨hRe hH hconn hpol ⟨P₀, hP₀, hseed.1⟩ (fun Q hQ => ((isHodgeAt_weil_iff (hFam Q hQ)).2 rfl).1) P hP,
    hIm hH hconn hpol ⟨P₀, hP₀, hseed.2⟩ (fun Q hQ => ((isHodgeAt_weil_iff (hFam Q hQ)).2 rfl).2) P hP⟩

/-- **The signature condition is necessary.** If `p ≠ q` and the algebraic classes at a member are Hodge classes
there, the two Weil classes are not both algebraic at that member. -/
theorem not_weil_algebraic_of_ne (hpq : p ≠ q) {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hP : IsUnit P.det) {AlgP : Set (WClass p q)} (hAlg : ∀ φ ∈ AlgP, IsHodgeAt P φ) :
    ¬ (weilRe p q ∈ AlgP ∧ weilIm p q ∈ AlgP) := fun h =>
  hpq ((isHodgeAt_weil_iff hP).1 ⟨hAlg _ h.1, hAlg _ h.2⟩)

end Shape

end TauTrack.WeilSeed
