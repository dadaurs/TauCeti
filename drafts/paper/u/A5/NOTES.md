# A5: done
File TauCeti/LinearAlgebra/FiniteDimensional/Pencil.lean, builds, axioms propext/choice/Quot.sound. Check.lean derives the old Stmts83 statement.
Q3 counterexamples: hC: lines in P^3 meeting three skew lines (a = 1) are a ruling of a quadric, no pencil inside; hFF', hF'F: V = K², F = 0 or
F' = 0 (H, x resp. the strict inclusion do not exist); hF: s:t = 1:0 is F itself; hF': V = K², C = ⟨e1⟩, F = ⟨e1⟩, F' = ⟨e2⟩, a = 1: H = 0, y ∉ F.
DEFERRED: `Submodule.finrank_baseChange : finrank L (P.baseChange L) = finrank K P` over fields would belong in LinearAlgebra/Dimension/BaseChange.lean;
the two-step proof (toBaseChange.toLinearEquiv, Module.finrank_baseChange) is inlined here, in Lie/BaseChange/Subalgebra.lean and HarderNarasimhan.lean.
Repair round 1: one-more-dimension block factored into finrank_baseChange_sup_span_singleton_inf_eq_add_one; docstrings: only the inductive step is claimed, finrank caveat added.
