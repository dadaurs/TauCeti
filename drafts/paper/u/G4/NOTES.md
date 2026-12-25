# G4 notes: DONE (proved, built, linted, axioms checked). Check.lean derives the statements of Stmts83.
Files: RingTheory/Filtration/Demazure/Principal.lean, Algebra/Module/ProjectiveLattice/DemazureChain/ExactType.lean,
LinearAlgebra/ExteriorPower/Spanning.lean, RingTheory/Perfect/PointModule/ExteriorPower.lean,
AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/PluckerSections.lean.
Q3 (after the repair round): eq_of_hasExactType over any perfect ring; IsDemazureChain.nonempty_linearEquiv_iff and hasExactType_iff_forall_span_eq_top over a
local ring, any pi (local is needed: nonfree graded pieces); exists_section_demazureGradedDet is about field points.
REPAIR ROUND DONE: findings 1 and 2 fixed; Principal.lean rewritten around the private maps powSymbol, gradedMul.
DEFERRED (edits of existing files):
* `Ideal.DemazureFiltration.N_eq_maximalIdeal_pow_smul_top` (DVR) is now the case π = uniformizer of `N_eq_span_singleton_pow_smul_top`; could be derived/generalised in Demazure.lean.
* `toDemazureFiltration` and `mk_mem_toDemazureFiltration_N_iff` in DemazureChain/Basic.lean could be public (ExactType.lean uses `import all` for them).
* `exteriorPower.exists_ιMulti_comp_ne_zero_iff` could move into LinearAlgebra/ExteriorPower/Basic.lean, next to `span_singleton_ιMulti_eq_top_iff`.
* `exists_forall_N_eq_maximalIdeal_pow_smul_top_iff` in Demazure.lean (DVR): its forward direction is a case of `nonempty_linearEquiv_of_forall_N_eq`.
