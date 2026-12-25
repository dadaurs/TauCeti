# P6b: finished (repair round done: SectionValue/closedPoint reuse, separation over any perfect ring)
File in the tree: TauCeti/AlgebraicGeometry/Frobenius/Perfect/PointModule/Ample.lean (built, linted, standard axioms only).
Check.lean here derives the two Stmts83 statements verbatim. Ample.lean here is an identical copy of the tree file; edit*.py, r2.py, r3.py, rev/ are obsolete.
Placed next to the other pointModuleFunctor files, not in LineBundle/Perfection: Y is an arbitrary scheme, no perfection occurs.

DEFERRED (edits to existing files)
* Frobenius/Perfect/PointModule/Sections.lean: `toPointModuleSections` / `eval_toPointModuleSections` (section of the module
  of points given by a global section, for Y not nec. perfect) are private. If they become public, delete the private
  `exists_section_eval_eq` of Ample.lean.
