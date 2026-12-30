/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Descent
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableDuality
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FamilyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictFamily

/-!
# Strict families of presentable symmetric monoidal `∞`-categories

Let `K` be a simplicial set. Every functor `Φ` from `K` to the `∞`-category of commutative algebras
in presentable quasicategories is represented by a strict family of symmetric monoidal
quasicategories, that is, by a functor from the product of finite pointed sets and the category of
simplices of `K` to simplicial sets, which satisfies the Segal condition for each simplex. The
maps of simplices that preserve last vertices act by equivalences.

## Main definitions and results

* `SSet.PresentableFamily κ K`: strict families of `κ`-presentable symmetric monoidal
  quasicategories over the simplices of `K`.
* `SSet.PresentableFamily.IsClassifiedBy`: the functors to commutative algebras which classify them.
* `SSet.PresentableFamily.exists_isClassifiedBy`: every functor classifies a family.
* `SSet.PresentableFamily.exists_isEndFunctor`: the endomorphism algebras of the units form a
  functor on the undercategories of `K`.

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators

/-- A strict family of `κ`-presentable symmetric monoidal quasicategories over the category of
simplices of `K`, in which the maps of simplices that preserve last vertices act by equivalences. -/
structure PresentableFamily (κ : Cardinal.{w}) (K : SSet.{w + 1}) where
  /-- The strict diagram. -/
  functor : FinPointed.{w + 1} × SimplexIndex K ⥤ SSet.{w + 1}
  /-- The values are quasicategories. -/
  quasicategory (l) : Quasicategory (functor.obj l)
  /-- The members are symmetric monoidal. -/
  isSegalDiagram (t) : IsSegalDiagram (monoidFamily.member functor t)
  /-- The underlying quasicategories are `κ`-presentable. -/
  presentable (t) : PresentableTensor.objects.{w, w + 1} κ (functor.obj (.mk 1, t))
  /-- The tensor products and the transition functors preserve small colimits. -/
  isMultilinearFamily : IsMultilinearFamily smallShape.{w, w + 1} functor
  /-- The maps of simplices that preserve last vertices act by equivalences. -/
  isCategoricalEquivalence_transition {t t' : SimplexIndex K} (g : t ⟶ t') :
    TauCeti.SimplexCategory.preservesTop g.down.unop.hom.unop →
      IsCategoricalEquivalence (X := ⟨functor.obj (.mk 1, t), inferInstance⟩)
        (Y := ⟨functor.obj (.mk 1, t'), inferInstance⟩)
          (ObjectProperty.homMk (monoidFamily.transition functor g))

namespace PresentableFamily

attribute [local instance] uliftCategory

attribute [instance] quasicategory

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} (S : PresentableFamily κ K)

/-- A functor from `K` to the commutative algebras in presentable quasicategories *classifies* the
strict family `S` if its restriction to the category of simplices of `K` is associated with `S`. -/
@[expose]
def IsClassifiedBy (Φ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (projection
    (toFinPointed smallShape.{w, w + 1} (PresentableTensor.objects.{w, w + 1} κ)))) : Prop :=
  S.isMultilinearFamily.IsAssociated S.presentable (SimplexIndex.ofULift K)
    (SimplexIndex.lastVertex _ ≫ Φ)

/-- **Unstraightening.** Every functor to the commutative algebras in presentable quasicategories
classifies a strict family. -/
theorem exists_isClassifiedBy (Φ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (projection
    (toFinPointed smallShape.{w, w + 1} (PresentableTensor.objects.{w, w + 1} κ)))) :
    ∃ S : PresentableFamily κ K, S.IsClassifiedBy Φ := by
  have h₀ (X : SSet.{w + 1}) (hX : PresentableTensor.objects.{w, w + 1} κ X) :
      ∃ a, X.IsInitialVertex a := by
    obtain ⟨_, hX⟩ := hX
    have := hX.2
    exact HasColimitsOfSize.exists_isInitialVertex.{w}
  let e := SimplexIndex.ofULiftEquivalence K
  have : Small.{w + 1} (SimplexIndex (uliftFunctor.{w + 2}.obj K)) :=
    small_of_surjective (f := fun x : ULift.{w + 2} (SimplexIndex K) ↦ e.inverse.obj x)
      fun x ↦ ⟨e.functor.obj x, rfl⟩
  have : LocallySmall.{w + 1} (SimplexIndex (uliftFunctor.{w + 2}.obj K)) :=
    locallySmall_of_faithful e.functor
  obtain ⟨S, _, hS, hP, hS', h⟩ := IsMultilinearFamily.exists_family_isAssociated
    (fun {X Y f} hf ⟨h, hY⟩ ↦
      have := (cardinalPresentableObjects.isPresentable hY : IsPresentable.{w, w + 1} Y.obj)
      ⟨X.property, (hf.isCardinalAccessible_iff κ).2 hY.1,
        ((hf.isPresentable_iff.{w, w + 1}).2 this).toHasColimitsOfSize⟩) h₀ e
    (SimplexIndex.lastVertex _ ≫ Φ)
  refine ⟨⟨S, inferInstance, hS', hP, hS, fun {t t'} g hg ↦ ?_⟩, h⟩
  exact h.isCategoricalEquivalence_transition (fun t ↦ h₀ _ (hP t)) (fun t ↦ hS' t)
    (i := e.inverse.obj (.up t)) (j := e.inverse.obj (.up t'))
    (e.inverse.map (ULift.upFunctor.map g))
      (SimplexIndex.isEquivalence_map_lastVertex_comp _ Φ _ hg)

/-- **Endomorphism algebras as a functor on the undercategory of a member.** -/
theorem exists_isEndFunctor (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) (c : K _⦋0⦌)
    (u : (S.functor.obj (.mk 0, SimplexIndex.vertex c)) _⦋0⦌) :
    ∃ R, IsEndFunctor S.functor c u R :=
  SSet.exists_isEndFunctor hκ hκ' S.isSegalDiagram S.presentable
    S.isMultilinearFamily.preservesColimitsOfShapes S.isCategoricalEquivalence_transition c u

end PresentableFamily

end SSet

end
