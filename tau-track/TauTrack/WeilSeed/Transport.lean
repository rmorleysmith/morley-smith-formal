module

public import TauTrack.WeilSeed.MarkmanShape
public import TauTrack.WeilSeed.Member
import Mathlib.Tactic

/-!
# The shape of Markman's theorem, with the seed member supplied

S48's `weil_algebraic_of_semiregularTransport` with `P₀ = seedP Z`, the member that `WeilSeed/Coordinates.lean`
(`seed_member`) identifies with `X × X̂`. This is a specialisation: no property of `seedP Z` is used,
and the theorem holds unchanged for any `P₀`. The content of stage 13 is the identification in `WeilSeed/Coordinates.lean`.

`hseed` (the Weil classes are algebraic at `seedP Z`) is the conclusion at the seed, kept as a hypothesis because
`Alg` is abstract. At `X × X̂` it holds because the Weil classes are polynomials in divisor classes: S48's `weil_mem`
puts `weilClassRe/Im` (`WeilClasses/HodgeOnProduct.lean`) in `ℝ[A, B, π]`, with `A`, `B`, `π` divisor classes (`[hand]`). That these
are MarkmanShape's `weilRe/weilIm` under the `K`-coordinates `Φ` is `[script]` (S48 stage 6(a)), not Lean. (The two
files each declare a `weilRe`: `TauTrack.WeilSeed.weilRe` and `TauTrack.WeilClasses.weilRe`. Until the files were
regrouped by subject they had one name and could not be imported together; the identification is not yet stated.)
S51 stage 13 (`docs/batches/S51-progress.md`).
-/

@[expose] public section

namespace TauTrack.WeilSeed

open Matrix Complex TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.WeilClasses TauTrack.Siegel

section Seed

variable {k : ℕ}

/-- **The shape of Markman's theorem with the seed member supplied.** S48's
`weil_algebraic_of_semiregularTransport`, with `P₀ = seedP Z` (the member that `seed_member` identifies with
`X × X̂`). Its hypotheses that remain: the family contains `seedP Z`, consists of invertible members polarised by
one `K`-rational `H`, and is connected; the two Weil classes are algebraic at `seedP Z` (polynomials in divisor classes there); and the
transport (Markman's semiregular sheaf, with Buchweitz–Flenner, supplies the transport, not the seed). -/
theorem weil_algebraic_of_seed (Z : SiegelUpperHalfSpace (Fin k))
    {Fam : Set (Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ)} (hFam : ∀ P ∈ Fam, IsUnit P.det)
    (hconn : IsPreconnected Fam) (hZ : seedP Z ∈ Fam) {d : ℚ} {H : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ}
    (hH : TauTrack.WeilSeed.IsKRational d H) (hpol : ∀ P ∈ Fam, TauTrack.WeilSeed.IsPolarisedBy H P)
    {Alg : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ → Set (TauTrack.WeilSeed.WClass k k)}
    (hseed : TauTrack.WeilSeed.weilRe k k ∈ Alg (seedP Z) ∧ TauTrack.WeilSeed.weilIm k k ∈ Alg (seedP Z))
    (hRe : TauTrack.WeilSeed.SemiregularTransport d H Fam Alg (TauTrack.WeilSeed.weilRe k k))
    (hIm : TauTrack.WeilSeed.SemiregularTransport d H Fam Alg (TauTrack.WeilSeed.weilIm k k)) :
    ∀ P ∈ Fam, TauTrack.WeilSeed.weilRe k k ∈ Alg P ∧ TauTrack.WeilSeed.weilIm k k ∈ Alg P :=
  TauTrack.WeilSeed.weil_algebraic_of_semiregularTransport hFam hconn hH hpol hZ hseed hRe hIm

end Seed

end TauTrack.WeilSeed
