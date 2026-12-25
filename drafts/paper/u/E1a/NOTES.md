E1a: done. File WG/Resolution/Local.lean in the tree, builds; Check.lean (statement of Stmts83, #lint, axioms) passes.

Quality pass
* Q1: nothing in Mathlib (no Witt vector lattices, no v-covers).
* Q2: searched demazureResolution, IsDemazureChain, IsVCover with families, existsUnique_demazureFiltration_pi_valuationRing: no duplicates in the tree. Open PRs not searched.
* Q3: main theorem: hle derived from h, S any set instead of a finite one. h kept: without it (Lambda = p^-1 W(A)^n, Lambda0 standard) no chain exists over a nonzero B.
  hK in the statement on fields kept: over A = K x K, S = {mu, nu} incomparable, Lambda of exact type mu on one factor and nu on the other has no chain of one type.
  exists_isVCover_and_demazureResolutionEnd_eq: h kept (Lambda not contained in the standard lattice).
  private exists_isDemazureChain_pi_valuationRing: hle is derived from h in the proof (chains are antitone, incidence ideal vanishes at all K i). No other hypothesis follows from the rest.
* Q4: only p, n, S, A as variables, all used. * Q5: longest proof about 40 lines.

DEFERRED: nothing (1-fpd and torsion come from ProjectiveLattice.isFPD_one_and_isTorsion'_quotient_iff).

Repair round 1 (done): hle derived, le_of_forall_isDemazureChain deleted, existing lemma reused, BS17 Remark 8.5 cited. Public statements unchanged.
Builds without warnings, #lint and axioms fine (Check.lean), every import is needed (removed one at a time).
