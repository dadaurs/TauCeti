import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import TauCeti.Algebra.Order.BigOperators.Majorization.SumMin
open TauCeti AffineGrassmannian
#lint only simpNF unusedArguments docBlame docBlameThm in TauCeti
example {n} (S : Set (Fin n → ℕ)) : lowerTypes S = {ν | Antitone ν ∧ ∃ μ ∈ S, Majorizes ν μ} := by ext; simp
