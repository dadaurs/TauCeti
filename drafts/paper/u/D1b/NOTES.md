# D1b notes
Drafts in u/D1b/src: BaseChange.lean, FQuotient.lean (Filtration/Quotient), AQuotient.lean (Adic/Quotient).
Design: adicGradedBaseChangeEquiv via directSumRight + reducedSubquotientBaseChangeEquiv; det = LinearEquiv.detLineBaseChange (existing).
Common bottom step: Y adapted to F (h+1 steps) -> Y.quotient adapted to F/P (ker of gr M -> gr M/P is adicSymbolSpan P);
Z adapted to G with last step replaced by Y's (choose + linearIndependent_sigma_of_mkQ); independence of the lift is
exteriorAlgebra_map_mul_eq_of_mem_projectiveDeterminant (ProjectiveDeterminant/ShortExact).
BaseChange.lean: ALL PROVED (needs docs, header; J.IsMaximal weakened to Nontrivial). Next FQuotient.lean, DQuotient.lean (DeterminantLine/Quotient), AQuotient.lean
In tree: Filtration/Quotient.lean, Filtration/DeterminantLine/Quotient.lean (done). AQuotient in progress
AQuotient: all proved except ιMulti_symbol_last_mul_eq (in progress, via Fintype.linearCombination)
ALL PROVED in src/. Left: docs/restructure -> src/final, tree, build, lint, axioms, CHANGES.md
All 4 files in tree. Left: build, lint, axioms, CHANGES.md, interface check
DONE: 4 files in tree, built with lake build, #lint clean, axioms standard, Demazure/interface checks in lint.lean, chk.lean, CHANGES.md written.
DEFERRED (edits to existing files):
* LinearAlgebra/Determinant/BaseChange.lean: add LinearEquiv.coe_detLineBaseChange_tmul (value in the exterior algebra); then the proof of coe_adicDetBaseChangeEquiv_tmul
  is one line (the definition already uses detLineBaseChange).
* LinearAlgebra/ExteriorAlgebra/BaseChange/IotaMulti.lean (new 5th file, one lemma) could be merged into ExteriorAlgebra/BaseChange.lean.
* Adic/Adapted.lean: nonempty_adaptedFamily could use the private AdaptedFamily.ofSteps of Adic/Quotient.lean (move it there, public);
  Adic/Graded.lean could host adicGradedMap_surjective, ker_adicGradedMap_mkQ.
* DeterminantLine.lean / Adic/Basic.lean docstrings could mention the new files.
REVIEW FIX: applied 4 findings to Adic/{BaseChange,Quotient}.lean (fix.py); left: build, chk/lint
REVIEW FIX DONE: built, linted, axioms and interface examples rechecked (lint2, chk2)
