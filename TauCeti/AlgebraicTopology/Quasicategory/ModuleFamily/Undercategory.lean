/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Coproduct
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Coproduct
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfInitial
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckUndercategory

/-!
# Commutative algebras in modules are algebras under `A`

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory `C` with fibrewise geometric
realizations which are preserved by the tensor product, and let `A` be a commutative algebra in `C`.
We prove that the forgetful functor `CAlg(Mod_A(C)) ⟶ CAlg(C)` lifts to an equivalence
`CAlg(Mod_A(C)) ≃ CAlg(C)_{A/}`.

The proof compares monads over `CAlg(C)`. Both forgetful functors satisfy the Barr–Beck condition.
The free algebra in `Mod_A(C)` on `B` has underlying algebra `A ⊗ B`, which is the coproduct of `A`
and `B`, and this is the value on `B` of the left adjoint of `CAlg(C)_{A/} ⟶ CAlg(C)`.

## Main results

* `SSet.modulesOver.exists_isCategoricalEquivalence_comma`.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.4.1.7.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TauCeti
  SSet.InfinityOperad

namespace SSet.modulesOver

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)
  [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)

/-- **Commutative algebras in `Mod_A(C)` are commutative algebras under `A`.** The forgetful functor
`CAlg(Mod_A(C)) ⟶ CAlg(C)` factors through a categorical equivalence onto the undercategory of `A`.
-/
theorem exists_isCategoricalEquivalence_comma [(algebraFunctors (π A)).Quasicategory]
    [(algebraFunctors q).Quasicategory] :
    ∃ V : algebraFunctors (π A) ⟶
        comma (𝟙 (algebraFunctors q)) ((toAlgebraFunctors q).app _ A),
      V ≫ comma.π _ _ = algebraForget A hq ∧ QCat.IsCategoricalEquivalence
        (X := ⟨algebraFunctors (π A), inferInstance⟩) (Y := ⟨comma _ _, inferInstance⟩)
        (ObjectProperty.homMk V) := by
  obtain ⟨F, ⟨a⟩⟩ := exists_adjunction_algebraForget A hq
  obtain ⟨L, ⟨b⟩⟩ := algebraPairs.exists_adjunction_diagonal q
  exact comma.exists_isCategoricalEquivalence_of_isBarrBeck (algebraForget A hq)
    (isBarrBeck_algebraForget A hq) a (isInitialVertex_selfAlgebra A hq)
    (algebraForget_selfAlgebra A hq) b (exists_isUniversalArrow_diagonal A hq)

end SSet.modulesOver
