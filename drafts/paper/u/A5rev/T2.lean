import TauCeti.LinearAlgebra.FiniteDimensional.Pencil
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.Dimension.Submodule
import Mathlib
open Submodule Module
open scoped TensorProduct
variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (P : Submodule K V) (L : Type*) [DivisionRing L] [Algebra K L]
example [FiniteDimensional K P] : FiniteDimensional L (P.baseChange L) := inferInstance
example [FiniteDimensional K P] : FiniteDimensional L (P.baseChange L) := by exact?
theorem fr : finrank L (P.baseChange L) = finrank K P := by
  rw [← (toBaseChange.toLinearEquiv L P).finrank_eq, Module.finrank_baseChange]
example {A D : Submodule K V} {x z : V}
    (hz : z ∈ A ⊔ K ∙ x) (hzA : z ∉ A) (hzD : z ∈ D) :
    (A ⊔ K ∙ x) ⊓ D = (A ⊓ D) ⊔ K ∙ z := by exact?
