### `ExplicitFormula`: Barner–Weil real-space explicit formulas and `sech` positivity

Derives Weil's explicit formulas from TauCeti's Riesz formulas across `ζ`, primitive Dirichlet `L`-functions, and Dedekind `ζ_K`, transforms the archimedean terms into Barner's real-space integrals, proves the positivity converse, and constructs the contour-shifted `sech` test family behind Odlyzko–Poitou.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| Weil explicit formula and positivity for `ζ`, Dirichlet `L(s, χ)`, and Dedekind `ζ_K`. | `TauTrack.ExplicitFormula.zetaExplicitFormula`, `TauTrack.ExplicitFormula.weil_positivity_of_riemannHypothesis`, `TauTrack.ExplicitFormula.dirichlet_weil_positivity_paperLib`, `TauTrack.ExplicitFormula.dedekind_weil_positivity_paperLib` | `ExplicitFormula/ArchCompare.lean` | Lean | S80 |
| Barner real-space explicit formula for `ζ` and non-archimedean prime-side identities for Dirichlet and Dedekind zeta functions. | `TauTrack.ExplicitFormula.zeta_barnerExplicitFormula`, `TauTrack.ExplicitFormula.tsum_barnerDirichletNonArchimedean_eq_primeSide`, `TauTrack.ExplicitFormula.tsum_barnerDedekindNonArchimedean_eq_primeSide` | `ExplicitFormula/BarnerRealSpace.lean` | Lean | S81 |
