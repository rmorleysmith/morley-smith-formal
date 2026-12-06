module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Algebraic Hecke characters of a principal ideal domain, written on generators

Let `R` be a commutative ring, `σ : R →+* ℂ` an embedding, `m` an ideal of `R` (the modulus) and
`k ∈ ℕ`. A `HeckeCharacterPID R σ m k` is a function `ψ : R → ℂ` that is

* multiplicative: `ψ(αβ) = ψ(α) ψ(β)`;
* trivial on units, so that `ψ(α)` depends only on the principal ideal `(α)` (`map_associated`);
* `σ(α)^k` on `α ≡ 1 (mod m)`: infinity type `z^k`;
* `0` on `α` not prime to `m`.

For `R` the ring of integers of an imaginary quadratic field of class number one, this is the
classical algebraic Hecke character (Hecke, Deuring) of modulus `m` and infinity type `z^k`, read
on generators. Its L-series is `L(ψ, s) = ∑_{(α)} ψ(α) N(α)^{−s}`; when `ψ` is primitive of
conductor `m`, `∑_{(α)} ψ(α) q^{N(α)}` is a newform of weight `k + 1` and level `|d_K| N(m)`
(Hecke; see Ribet, *Galois representations attached to eigenforms with Nebentypus*, LNM 601
(1977), §3, on forms with complex multiplication).

* `HeckeCharacterPID.map_associated`: `ψ` is constant on associates.
* `HeckeCharacterPID.onIdeal`, `onIdeal_span`, `onIdeal_mul`: in a principal ideal domain, `ψ`
  descends to a multiplicative function on ideals.

TauCeti's `HeckeCharacter K` (a continuous character of the idele class group) and its
`idealCharacter` are the general, idelic notion. The bridge from a `HeckeCharacterPID` to an
idelic character with this ideal character is not built here (an open problem in
`docs/batches/S41-progress.md`).

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

namespace TauTrack.HeckeCharacters

/-- **An algebraic Hecke character on generators**: modulus `m`, infinity type `σ^k`. -/
structure HeckeCharacterPID (R : Type*) [CommRing R] (σ : R →+* ℂ) (m : Ideal R) (k : ℕ) where
  /-- The value on a generator. -/
  toFun : R → ℂ
  map_mul' (α β : R) : toFun (α * β) = toFun α * toFun β
  map_unit' (u : Rˣ) : toFun u = 1
  map_one_mod' (α : R) : α - 1 ∈ m → toFun α = σ α ^ k
  map_not_coprime' (α : R) : ¬ IsCoprime (Ideal.span {α}) m → toFun α = 0

namespace HeckeCharacterPID

variable {R : Type*} [CommRing R] {σ : R →+* ℂ} {m : Ideal R} {k : ℕ}
  (ψ : HeckeCharacterPID R σ m k)

instance : CoeFun (HeckeCharacterPID R σ m k) (fun _ ↦ R → ℂ) := ⟨toFun⟩

theorem map_mul (α β : R) : ψ (α * β) = ψ α * ψ β := ψ.map_mul' α β

theorem map_unit (u : Rˣ) : ψ u = 1 := ψ.map_unit' u

theorem map_one : ψ 1 = 1 := by simpa using ψ.map_unit' 1

theorem map_one_mod {α : R} (h : α - 1 ∈ m) : ψ α = σ α ^ k := ψ.map_one_mod' α h

theorem map_not_coprime {α : R} (h : ¬ IsCoprime (Ideal.span {α}) m) : ψ α = 0 :=
  ψ.map_not_coprime' α h

theorem map_pow (α : R) (n : ℕ) : ψ (α ^ n) = ψ α ^ n := by
  induction n with
  | zero => simpa using ψ.map_one
  | succ n ih => rw [pow_succ, map_mul, ih, pow_succ]

/-- **`ψ` depends only on the ideal `(α)`.** -/
theorem map_associated {α β : R} (h : Associated α β) : ψ α = ψ β := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul, map_unit, mul_one]

section PID

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- `ψ` on ideals: its value at a generator. -/
noncomputable def onIdeal (I : Ideal R) : ℂ := ψ (Submodule.IsPrincipal.generator I)

theorem onIdeal_span (α : R) : ψ.onIdeal (Ideal.span {α}) = ψ α :=
  ψ.map_associated (Ideal.span_singleton_eq_span_singleton.mp
    (Ideal.span_singleton_generator (Ideal.span {α})))

/-- **`ψ` is multiplicative on ideals.** -/
theorem onIdeal_mul (I J : Ideal R) : ψ.onIdeal (I * J) = ψ.onIdeal I * ψ.onIdeal J := by
  have h : I * J = Ideal.span {Submodule.IsPrincipal.generator I *
      Submodule.IsPrincipal.generator J} := by
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_generator,
      Ideal.span_singleton_generator]
  rw [h, onIdeal_span, map_mul]
  rfl

end PID

end HeckeCharacterPID

end TauTrack.HeckeCharacters
