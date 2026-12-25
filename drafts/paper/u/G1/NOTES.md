G1 DONE. Files in the tree: Grassmannian/Relative/Ample.lean, Modules/ExteriorPower/FiniteType.lean, Algebra/Category/ModuleCat/Sheaf/ExteriorPower/Mul/Epi.lean.
Review repair done (quasi-coherence dropped from isFiniteType_exteriorPower; EGA I 9.8 cited). Check.lean derives the Stmts83 form.
DEFERRED:
* `Relative/RankOne.lean`: `(grassmannianOneIso E).inv` is the morphism classifying `universalQuotient X E` (so the iso matches the universal quotient
  with `O(1)`). Not needed: Ample.lean only uses that the classifying morphism `P(E) -> G(1,E)` is separated. Needs a computation on D_+(x) in a chart.
* `FiniteLocallyFreeSheaf.isFiniteType_exteriorPower` (VectorBundle/ExteriorPower/Basic.lean) follows from the new
  `Scheme.Modules.isFiniteType_exteriorPower` and can be removed.
* The module and presheaf lemmas of `Mul/Epi.lean` could move into `ModuleCat/ExteriorPower/Mul.lean`, `Presheaf/ExteriorPower/Mul.lean` and
  `Sheaf/ExteriorPower/Mul.lean`, where their symmetric-power analogues are (needs edits to existing files).
* `isFiniteType_exteriorPower` could be stated for sheaves of modules on a site once `Scheme.Modules.isFiniteType_of_epi` is.
