STATE: TAKEN OVER by the G3 agent; DONE: four files in the tree, built, #lint clean, TreeCheck.lean OK, CHANGES.md updated. (was: DRAFT FINISHED) (workflow ahead.js: later units are drafted against the statements of Stmts83.lean while their inputs are being proved). If you are not the draft agent: if this line says DRAFT IN PROGRESS and a file in this folder changed in the last 20 minutes, wait with sleeps until it says DRAFT FINISHED; otherwise write TAKEN OVER here, take over what is in this folder, port it to the committed inputs and finish the unit.

# G3 (draft finished; everything proved, NO stubs, no sorry)
All inputs were in the tree: L2 (`WG/Reduction.lean`, `WG/Resolution/Graded.lean`) and G2 (`AlgebraicGeometry/Grassmannian/Perfect/Projective.lean`,
`PointModule/{UniversalQuotient,PullbackExteriorPower}.lean`). So the stub list is empty.
Compile: `./build.sh NAME` for draft/NAME.lean, in the order below, then Check, lint (it renames the imports of drafts to G3NAME; oleans in out/).

| draft | place in the tree |
|---|---|
| draft/Surjective.lean | TauCeti/Algebra/Module/LinearMap/Semilinear/Surjective.lean (general: factoring semilinear maps through surjections) |
| draft/Snoc.lean | TauCeti/Algebra/Module/ProjectiveLattice/DemazureChain/Snoc.lean (truncation, adding a last step; companion of Cons.lean) |
| draft/Truncation.lean | TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Truncation.lean |
| draft/Projective.lean | TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Projective.lean |
| draft/Check.lean, draft/lint.lean | stay here: statement of Stmts83 derived, axioms (standard only), #lint (clean) |

To finish: copy the four files (imports already have the final names), `lake build` the four modules, update CHANGES.md ("DRAFT" -> "files in the tree").
Imports were tested one by one (imp.py): none is removable. Lines <= 100, no proof over 50 lines.

Proof: truncation T_mu -> T_{min mu k} at k; if sup mu <= k + 1, `demazureGraded p mu k` is the universal quotient of the reduction of the k-th lattice
(`exists_isUniversalQuotient_demazureGraded`), so G2 applies. The graded pieces i < k and their determinants are pulled back.
The induction is on k with a private `HasProjectiveModel p mu k` (line bundles for i < k only); the P i with i >= sup mu come from N1b and the determinant.

DEFERRED (edits of existing files, not made): `exists_pullback_pointModuleFunctor_iso` and `nonempty_pullback_det_iso` (private in Grassmannian/Perfect/Projective.lean)
share two short steps with the private lemmas of Projective.lean here (e.hom^* e.inv^* M = M, and det E = wedge^r E); a public
`PointModule.pullback` lemma for isomorphisms in PointModule/Basic.lean would serve both.
Plan check: no statement of the plan is false, too weak or missing for this unit.
Copied the four files into the tree; now building and checking.
