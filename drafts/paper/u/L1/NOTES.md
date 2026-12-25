# L1 notes: DONE (24 Dec)
Files in the tree (copies in tree/): TauCeti/Algebra/Module/PseudoCoherent/RegularElement.lean, TauCeti/Algebra/Module/ProjectiveLattice/{Modification,DemazureChain/Basic,DemazureChain/BaseChange}.lean,
TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Basic.lean. Review findings (general BaseChange file, references, dead opens) are applied. All build; lint.lean (linters, axioms) and Check.lean (statements of Stmts83) pass.

Quality pass
* Q1/Q2: searched IsModification, DemazureChain, chains of lattices, submodules of RelQuotient, IsFPD of B/(x)-projectives, rank-zero modules in Mathlib and TauCeti: no duplicates.
  TauCeti.AlgebraicGeometry.IsModification (birational modifications of schemes) is another notion in another namespace. Open PRs not searched (gh graphql is blocked).
* Q3: dropped `halg` from map_baseChange_demazureChainEquiv_N, pi a nonzerodivisor of B, flatness, IsLocalization. Kept: hpi (pi invertible in K) in demazureChainEquiv: for
  B = k[e], pi = e, K = V = k(t)[e], L0 = B + tB, L = B, mu = (2), the filtration of L0/L = B by eB comes from no chain (the preimage B + etB is not projective);
  in exists_isModification_toSubmodule_eq: P = 0, pi = 0, B = K = V a field. `h : L <= L0` in demazureChainEquiv: a chain from L0 to L forces it.
  IsRelQuotientBaseChange.eq: h0 kept, without it the condition on e can be empty.
  IsFPD.quotient_span_singleton_tensor: regularity (R = M = Q = k[e], x = e), surjectivity (M = 0, Q = k).
* Q5: longest proof about 35 lines.

DEFERRED (edits to existing files): RegularElement.lean could be merged into PseudoCoherent/RegularSequence.lean.
