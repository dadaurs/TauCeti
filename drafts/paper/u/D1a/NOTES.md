# D1a notes
Design: TauCeti.detLine (LinearAlgebra/Determinant/Line) gives AdicDet = detLine K (AdicGraded), LinearEquiv.detLineCongr, AlternatingMap.map_sum_smul.
Files: Adic/Graded (AdicGraded, adicSymbol, component, map/congr, AdicDet), Adic/Adapted (AdaptedFamily, existence), Adic/Basic (kappa), maybe Adic/Refine.
Independence of family: transition matrix C, C_ij=0 if d i<d' j; det C0 = det C by sums of degrees.
Drafts in u/D1a/src/D1aD (compile with mk.sh Name). DONE (compile): Graded, Sigma (LinearIndependent/Sigma), WeightTriangular (Matrix/Determinant), WedgeCongr (ExteriorAlgebra; wedgeKer), Adapted.
LEFT: Basic (kappa: line equiv from generators; independence by transition matrix), refinement (index lists idx a b, regroup adapted family), congr, Demazure special case, docs, move into tree, CHANGES.md.
Basic: all but refinement compiles (kappa, values, congr).
Basic: only sorry left is detLineRefineOfEqZero_tprod_wedge_join (induction via detLineRefine_succ_tmul)
ALL PROVED in drafts (src/D1aD, backup src0). Now restructuring/documenting: final target files see bottom.
Graded, WedgeKer, Adapted restructured+documented in src/; Basic being restructured
Files are in the tree now (Adic/{Graded,Adapted,Basic}, LinearIndependent/Sigma, Matrix/Determinant/WeightTriangular, ExteriorAlgebra/WedgeKer). Left: lint, axioms, CHANGES.md
DONE: all files in the tree, built with lake build, #lint clean, axioms standard, CHANGES.md written.
DEFERRED (edits to existing files): Submodule.one_tmul_subquotient_mk_eq_zero_iff (Adic/Graded.lean) and the private
Submodule.one_tmul_subquotient_mk_eq_sum_smul_iff (Adic/Adapted.lean) belong in LinearAlgebra/TensorProduct/Subquotient.lean;
DeterminantLine.lean docstring could mention the Adic files.
REPAIR round: fix.py applied to tree (7 findings); left: build, lint, axioms
REPAIR DONE: 7 findings fixed, built, linted; adicDetCongr_refl added
REPAIR DONE: 7 findings fixed, built, #lint clean, axioms standard; adicDetCongr_refl/_trans added
