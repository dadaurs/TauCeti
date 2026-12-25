# L2 notes: DONE (24 Dec)
Files in the tree (copies in tree/): Algebra/Module/ProjectiveLattice/{Rank,Reduction}, Algebra/Category/ModuleCat/Presheaf/Quotient, RingTheory/Perfect/PointModule/Quotient,
AlgebraicGeometry/AffineGrassmannian/Witt/Reduction, .../Witt/Resolution/Graded. All build; lint.lean (linters, axioms) and Check.lean (statements of Stmts83) pass.
Design: value of latticeReduction = A ⊗[W A] Λ, transition by LinearMap.liftBaseChangeSemilinear; graded piece = quotient of the pulled back reduction by the point modificationEquiv (c (i+1)).

Quality pass
* Q1/Q2: searched quotients of PresheafOfModules (only cokernel in the abelian category and Submodule), rankAtStalk of lattices, Grassmannian reductionEquiv/SMulTop (quotients of M/IM over A/I,
  no lattices), RigidifiedLattice.awayNatCastReductionMap (needs a trivialization; W-semilinear only). Reused: ker_mk_one_of_surjective, mk_one_bijective_of_ker_le_annihilator,
  mkSemilinear, liftBaseChangeSemilinear, exists_isModification_toSubmodule_eq, denseRange_comap_of_injective. Open PRs not searched.
* Q3: rankAtStalk_toSubmodule: localization needed (B = Z, K = V = Z[sqrt 2], Λ = K has rank 2), injectivity needed (B = k × k, K = V = k, Λ = V has rank 0 at one point).
  modificationEquiv: π invertible needed (π = 0, B = C = K = V a field, Λ = V, r = 1: N = 0 is a point, but 0 is not a lattice). hC, hπC: C is a model of B/(π).
* Q3, repair round: isVectorBundle_of_surjective needs no spanning condition (surjection of finite projectives of equal rank); IsCartesian.of_surjective deleted (unused);
  appAt_demazureGradedMk_latticeReductionMk takes x in the step lattice, no hx; Presheaf/Quotient.lean has desc, mkQ_desc, ι_mkQ, desc_app_mkQ_app, Epi mkQ. All builds, lint.lean and Check.lean pass.
* Q5: longest proof about 40 lines (isCartesian_latticeReduction).
DEFERRED (edits to existing files): demazureResolutionStep could be an abbrev, or exposed; then demazureGradedMk could be applied to classes of elements of c.val i directly.
ProjectiveLattice/Modification.lean and Reduction.lean could form a directory Modification/{Basic,Grassmannian}.lean.
Optional nonempty_wittDemazureFunctor_equiv not done (not used for Theorem 8.3).
