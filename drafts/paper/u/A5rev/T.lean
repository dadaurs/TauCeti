import TauCeti.LinearAlgebra.FiniteDimensional.Pencil
import Mathlib
#print axioms Submodule.exists_pencil_le_finrank_inf_baseChange
set_option pp.universes true in
#check @Submodule.exists_pencil_le_finrank_inf_baseChange
example (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (P : Submodule K V) (L : Type*) [DivisionRing L] [Algebra K L] : Module.finrank L (P.baseChange L) = Module.finrank K P := by exact?
open Submodule in
example (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (H D : Submodule K V) (L : Type*) [DivisionRing L] [Algebra K L] (w : TensorProduct K L V) : Module.finrank K ↥(H ⊓ D) ≤ Module.finrank L ↥((H.baseChange L ⊔ L ∙ w) ⊓ D.baseChange L) := by
  rw [← Module.finrank_baseChange (R := L), (toBaseChange.toLinearEquiv L (H ⊓ D)).finrank_eq, baseChange_inf_of_flat]
  by_cases h : FiniteDimensional L ↥((H.baseChange L ⊔ L ∙ w) ⊓ D.baseChange L)
  · exact finrank_mono (inf_le_inf_right _ le_sup_left)
  · sorry
#lint in TauCeti.LinearAlgebra.FiniteDimensional.Pencil
