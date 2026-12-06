module

public import TauTrack.HodgeStructures.HodgeConjectureFor
public import TauTrack.FermatVarieties.KunnethCount
import Mathlib.Tactic

/-!
# A rank criterion for `HodgeConjectureFor`, applied to models of `X × X` and `Y`

* `hodgeConjectureFor_of_equiv_kunnethModel`: for `H⁴(X × X)` of the Fermat quartic, from the Künneth model of S42 9(d)
  (404 Hodge classes) and 404 independent cycle classes.
* `yModel`, `finrank_hodgeClasses_yModel` (= 142), `hodgeConjectureFor_of_equiv_yModel`: for `H⁴(Y)` of the Fermat
  quartic fourfold, from a model with Hodge numbers `(0, 21, 142, 21, 0)` and the 142 independent plane
  classes.

The geometric inputs (Künneth and the Hodge types; that cycle classes are Hodge classes; the ranks of the
spans of explicit cycles, computed by script) are named hypotheses. `H` and `Alg` are arbitrary: with the
proved counts of the models, the three hypotheses together are equivalent to the conclusion
(`hodgeConjectureFor_iff_finrank`). The theorems record the shape of the argument "count the Hodge classes,
exhibit as many independent cycles"; the Hodge conjecture for these varieties is known (Shioda; Ramón-Marí;
see an unpublished working note) and is not proved here.

Batch S43 (`docs/batches/S43-progress.md`).
-/

@[expose] public section

namespace TauTrack.FermatVarieties

open TauTrack.HodgeStructures

open TauTrack.HodgeStructures TauTrack.FermatVarieties TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Module

variable {V Vℂ : Type*} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}

/-! ## `X × X`, the Fermat quartic squared -/

/-- **The Hodge conjecture for `H⁴(X × X)`**, given the geometric inputs as hypotheses: `hKunneth`
(Künneth, `H²(X) = NS ⊕ T` and the Hodge types, as in S42 9(d)), `hAlgHodge` (cycle classes are Hodge
classes) and `hAlg` (the classes of `pt × X`, `X × pt`, the 400 products of lines, `Δ_T` and the graph of
`σ` span a lattice of rank 404: `fermat_quartic_table.py`). -/
theorem hodgeConjectureFor_of_equiv_kunnethModel [Module.Finite ℤ V] (H : HodgeStructure hℂ n)
    (hKunneth : hodgeClasses H 2 ≃ₗ[ℤ] hodgeClasses kunnethModel 2) {Alg : Submodule ℤ V}
    (hAlgHodge : Alg ≤ hodgeClasses H 2) (hAlg : finrank ℤ Alg = 404) :
    HodgeConjectureFor H 2 Alg :=
  hodgeConjectureFor_of_equiv H kunnethModel 2 2 hKunneth hAlgHodge
    (hAlg.trans finrank_hodgeClasses_kunnethModel.symm)

/-! ## `Y`, the Fermat quartic fourfold -/

/-- **A model of `H⁴(Y)`**: Hodge numbers `(h^{4,0}, h^{3,1}, h^{2,2}, h^{1,3}, h^{0,4}) = (0, 21, 142, 21, 0)`,
with all of `H^{2,2}` rational (the 141 primitive characters of type `(2,2)` are Galois-stable, S42 8(e),
plus the square of the hyperplane class): a pure `(2,2)` piece of rank 142 and a piece of type
`(3,1) + (1,3)` of rank 42; total `184 = b₄(Y)`. -/
noncomputable def yModel :=
  hsProd (pureHodgeStructure (Fin 71) 2) (offHodgeStructure (Fin 21) 2)

/-- The Hodge classes of the model of `H⁴(Y)` as a free module. -/
noncomputable def yModelEquiv :
    hodgeClasses yModel 2 ≃ₗ[ℤ] StandardWeightOne.Lattice (Fin 71) × (Fin 0 → ℤ) := by
  haveI := subsingleton_hodgeClasses_off (l := Fin 21) 2
  exact (hodgeClassesProdEquiv _ _ 2).trans
    (LinearEquiv.prodCongr (pureEquiv 2) (LinearEquiv.ofSubsingleton _ _))

/-- **The model of `H⁴(Y)` has 142 independent Hodge classes.** -/
theorem finrank_hodgeClasses_yModel : finrank ℤ (hodgeClasses yModel 2) = 142 := by
  rw [yModelEquiv.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]
  simp

/-- **The Hodge conjecture for `H⁴(Y)`**, given `hY` (the Hodge classes of `H⁴(Y)` are those of the
model), `hAlgHodge`, and `hAlg` (the 960 planes span a lattice of rank 142: `s42_evidence.py`,
`fermat_fourfold.py`). -/
theorem hodgeConjectureFor_of_equiv_yModel [Module.Finite ℤ V] (H : HodgeStructure hℂ n)
    (hY : hodgeClasses H 2 ≃ₗ[ℤ] hodgeClasses yModel 2) {Alg : Submodule ℤ V}
    (hAlgHodge : Alg ≤ hodgeClasses H 2) (hAlg : finrank ℤ Alg = 142) :
    HodgeConjectureFor H 2 Alg :=
  hodgeConjectureFor_of_equiv H yModel 2 2 hY hAlgHodge
    (hAlg.trans finrank_hodgeClasses_yModel.symm)

end TauTrack.FermatVarieties
