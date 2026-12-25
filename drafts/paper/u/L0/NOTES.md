# L0 notes
Design: TypeLE is dropped; `TauCeti.Majorizes ν μ` (Algebra/Order/BigOperators/Majorization.lean) is the same relation (reuse rubric).
File 1: TauCeti/Algebra/Order/BigOperators/Majorization/SumMin.lean (criterion majorizes_iff_forall_sum_min_le, antisymm on antitone, finiteness). Draft SumMin.lean here.
File 2: WG/TypeUnion.lean. Draft TypeUnion.lean here.
STATUS: both files are in the tree, built, no warnings, axioms ok. Only docs polish left.
DEFERRED (edits to existing files): move `WittLattice` to WG/Perfect.lean; move `Majorizes.eq_of_antitone` to Majorization.lean;
state `HasQuotientTypeLE` with `Majorizes` in Lattice/QuotientType.lean.
REPAIR ROUND (referee findings on Q3/generality/docs): done. TypeUnion.lean now has closedness of Gr_S for every S, descent along jointly injective
families (no Finite), field-extension lemma for any Fintype index and universes, and the kernel lemma for any commutative ring (common field extension).
