/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.TwistedArrow
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.FiberwiseEquivalence

/-!
# Adjunctions and the functor of maps

Let `F : C ⟶ D` be a functor of small quasicategories with right adjoint `G`. We show that the
functors `Map_D(F -, -)` and `Map_C(-, G -)` from `Cᵒᵖ ⊗ D` to spaces are equivalent.

## Main results

* `CategoryTheory.Bicategory.Adjunction.equivalentFunctors_homFunctor`

## References

* J. Lurie, *Higher Topos Theory*, Section 5.2.2.
-/

public section

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

open SSet SSet.QCat SSet.smallSpaces

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{w + 1}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  [Small.{w} (Σ n : ℕ, C.obj _⦋n⦌)] [Small.{w} (Σ n : ℕ, D.obj _⦋n⦌)]

private lemma isPullback_homFunctorIso {A X : SSet.{w + 1}} [Quasicategory A]
    [Small.{w} (Σ n : ℕ, A _⦋n⦌)] (f : X ⟶ A.op ⊗ A) :
    IsPullback (totalMap f (homFunctor A) rfl ≫ (homFunctorIso A).inv)
      (fibration (f ≫ homFunctor A)).proj (twistedArrow.proj A) f := by
  have h : IsPullback (homFunctorIso A).inv (fibration (homFunctor A)).proj (twistedArrow.proj A)
      (𝟙 _) := .of_horiz_isIso ⟨by simp [← homFunctorIso_hom_proj]⟩
  simpa using (isPullback_totalMap f (homFunctor A) rfl).paste_horiz h

include adj in
/-- For an adjunction `F ⊣ G` between small quasicategories, the functors `Map_D(F -, -)` and
`Map_C(-, G -)` from `Cᵒᵖ ⊗ D` to spaces are equivalent. -/
theorem equivalentFunctors_homFunctor :
    EquivalentFunctors ((opFunctor.map F.hom ⊗ₘ 𝟙 D.obj) ≫ homFunctor D.obj)
      ((𝟙 C.obj.op ⊗ₘ G.hom) ≫ homFunctor C.obj) := by
  obtain ⟨θ, hθ, h⟩ := adj.exists_fiberwise_twistedArrow
    (isPullback_homFunctorIso (𝟙 C.obj.op ⊗ₘ G.hom))
    (isPullback_homFunctorIso (opFunctor.map F.hom ⊗ₘ 𝟙 D.obj))
  exact equivalentFunctors_of_fiber θ hθ h

end CategoryTheory.Bicategory.Adjunction
