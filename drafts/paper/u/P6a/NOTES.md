TAKEN on 24 December, 18:05 UTC, by a separate agent (workflow side.js). If you are not that agent, do not work on P6a: wait with sleeps until it is committed (git log), then check the committed files and report 'proved' with their paths.

Plan: draft in A.lean here. On perfect schemes p-power roots of sections are unique and exist, so sections of L^m|_{B^perf}
extend themselves (surjectivity), which is stronger than the 'eventually' statement; the latter follows by tensorPowSection.

DONE: TauCeti/AlgebraicGeometry/LineBundle/Perfection/AugmentedBaseLocus.lean (built, lint clean, axioms standard; not committed).
Eventually.lean derives the original 'eventually' statement of Stmts83.lean.

Q3: quasi-compactness in isSemiample_pullback_fromPerfection_iff is needed (disjoint union of schemes with torsion bundles of order p^i);
augmentedBaseLocus_eq_preimage... needs no finiteness of X. Quasi-separatedness there, and semiampleness of l and m > 0 in the extension
theorem, are taken over from the results used; no counterexamples were worked out.

DEFERRED (edits of existing files, not made):
* LineBundle/Frobenius/Extension.lean: `Scheme.Hom.mapTensorPowIso_hom_app_pullbackSections` is private; if public (better in
  Modules/Tensor/PowerSections.lean) it replaces the two `pullbackSectionsLE_self` rewrites in the new file.
* LineBundle/Semiample/AugmentedBaseLocus.lean: `isSemiample_of_extendsSectionsUpToPowers` is private; if public (it does not need a closed
  immersion) it proves `isSemiample_pullback_fromPerfection_iff` at once, as `X^perf -> X` is surjective.
* `extendsSectionsUpToPowers_fromPerfection` could move to LineBundle/Perfection/Sections.lean (which would import Frobenius/Extension).

REPAIR after review (24 Dec), done in the tree and rebuilt: the second half of augmentedBaseLocus_eq_preimage... now calls
augmentedBaseLocus_pullback_subset; the root argument is the single private lemma exists_pullbackSections_eq_of_isPerfect, used by both
surjectivity lemmas. No public statement changed. The deferred public mapTensorPowIso_hom_app_pullbackSections would now replace the
`pullbackSectionsLE_self` rewrite at one place only.

COMMITTED as 6e899a8579a. Rechecked afterwards: builds, both Stmts83 statements derived in Final.lean, axioms standard. Nothing left.

REPAIR 2 (24 Dec), in the tree, built, NOT committed: augmentedBaseLocus_eq_preimage... now gets quasi-compactness and
quasi-separatedness of X from quasiSeparatedSpace_of_surjective instead of a homeomorphism. No statement changed. Final.lean compiles.
