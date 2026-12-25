import TauCeti.RingTheory.WittVector.DeterminantLine.Existence
import TauCeti.LinearAlgebra.TensorProduct.Tower
open TensorProduct
theorem X {A B C M : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C] [AddCommGroup M]
    [Module A M] {N N' L : Submodule A M}
    (h : N.baseChange C ⊓ N'.baseChange C = L.baseChange C) :
    (N.baseChange B).baseChange C ⊓ (N'.baseChange B).baseChange C =
      (L.baseChange B).baseChange C := by
  have hε := (AlgebraTensorModule.cancelBaseChange A B C C M).injective
  apply Submodule.map_injective_of_injective hε
  simpa [Submodule.map_inf _ hε] using h
