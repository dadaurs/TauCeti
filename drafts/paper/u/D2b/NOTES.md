# D2b notes
DESIGN (simpler than PLAN): no quotient filtrations, no induction over A. Three files:
1. Order/ModularLattice/CovByChain.lean: IsCovByChain f n a b; two families of saturated chains (semimodular lattices) are connected by moves
   changing one step j (same j for all i): Relation.ReflTransGen.
2. RingTheory/Filtration/Demazure/CompleteFlag.lean: complete flags = DemazureFiltration (fun _ : Unit => d) for I maximal; refinement
   (via Mathlib Flag), connectivity of families from 1.
3. RingTheory/WittVector/DeterminantLine/Existence.lean: over prod V_i, saturate every flag family by A3; adjacent flags F,G: H = F ⊓ G
   (Filtration inf, automatically I-stable); split index set F_i=G_i or not by exists_..._of_isVCover (Bool family); then existence & uniqueness.
files 1, 2 in the tree, build. 3: draft Ex.lean
file 3 in tree (Existence.lean); left: imports minimization, lint, CHANGES.md
DONE: 3 files in tree, build, linted (lint.lean), axioms standard, no removable imports, no proof over 50 lines, CHANGES.md updated.
Q3 counterexamples: hA/PerfectRing: uniqueness fails for F_p[e] (nilpotent units); reflTransGen_completeFlag, I maximal: A = R[x,y,z,w]/(x^2+..+w^2-1), I = 0,
M = A^3: flags are maps S^3 -> Fl(R^3), one-step changes preserve the homotopy class, pi_3 = Z. exists_of_isCovByChain, hI: A = Z, I = (2), M = Z/3, d = 1.
DEFERRED (existing files, not edited):
* DeterminantLine/Canonical.lean, module docstring: "Existence ... is not shown here" can point to DeterminantLine/Existence.lean.
* CategoryTheory/Functor/OfCubeEdges.lean, map_eq_comp: hUW, hVW can use CovBy.covBy_sup_of_ne (Order/ModularLattice/CovByChain.lean).
REPAIR ROUND 1 DONE: hjl removed (2x), local hε removed, CovBy.covBy_sup_of_ne public, relation of IsCovByChain with RelSeries documented. Built, linted.
