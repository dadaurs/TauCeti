/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Cone
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SimplexCone

/-!
# Endomorphism algebras as a functor on an undercategory

Let `K` be a simplicial set and let `S` be a strict family of presentable symmetric monoidal
quasicategories over the simplices of `K`, such that the maps of simplices which preserve last
vertices act by equivalences. For a vertex `c` of `K`, the endomorphism algebras of the units of the
members under `S(-, c)` form a functor from the coslice `K_{c/}` to the commutative algebras of
`S(-, c)`.

## Main definitions and results

* `SSet.IsEndFunctor S c u R`: the functor `R` on `K_{c/}` is given by the endomorphism algebras.
* `SSet.exists_isEndFunctor`: such functors exist.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w u

open CategoryTheory Limits Simplicial Opposite TauCeti Functor.weightedNerve

open scoped Prod

namespace SSet

open InfinityOperad

/-- A functor `R` from the coslice `K_{c/}` to the commutative algebras of `S(-, c)` is an
*endomorphism functor* of the family `S` if its restriction to the simplices of `K_{c/}` is
equivalent to an endomorphism functor of the family of symmetric monoidal functors
`S(-, c) ⟶ S(-, c ⋆ σ)` at the units. Here `u` is an object of `S(⟨0⟩, c)`. -/
@[expose]
def IsEndFunctor {K : SSet.{u}} (S : FinPointed.{u} × SimplexIndex K ⥤ SSet.{u}) (c : K _⦋0⦌)
    (u : (S.obj (.mk 0, SimplexIndex.vertex c)) _⦋0⦌)
    [∀ n, Quasicategory ((monoidFamily.member S (SimplexIndex.vertex c)).obj n)]
    (R : (cosliceModel K c : SSet.{u}) ⟶
      commAlgebras (π (monoidFamily.member S (SimplexIndex.vertex c)))) : Prop :=
  ∃ R' : nerve (SimplexIndex (cosliceModel K c : SSet.{u})) ⟶
      commAlgebras (π (monoidFamily.member S (SimplexIndex.vertex c))),
    IsEndAlgebra (coneMap S (SimplexIndex.coneVertex c)) (coneUnit S (SimplexIndex.coneVertex c) u)
      (coneUnit_map S (SimplexIndex.coneVertex c) u) R' ∧
    EquivalentFunctors (SimplexIndex.lastVertex _ ≫ R) R'

/-- **Endomorphism algebras as a functor.** -/
theorem exists_isEndFunctor {K : SSet.{w + 1}}
    {S : FinPointed.{w + 1} × SimplexIndex K ⥤ SSet.{w + 1}} [∀ l, Quasicategory (S.obj l)]
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : ∀ i, IsSegalDiagram (monoidFamily.member S i))
    (hP : ∀ i, PresentableTensor.objects.{w, w + 1} κ (S.obj (.mk 1, i)))
    (hf : ∀ {i i' : SimplexIndex K} (g : i ⟶ i'),
      PreservesColimitsOfShapes smallShape.{w, w + 1} (monoidFamily.transition S g))
    (hi : ∀ {i i' : SimplexIndex K} (g : i ⟶ i'),
      TauCeti.SimplexCategory.preservesTop g.down.unop.hom.unop →
        QCat.IsCategoricalEquivalence (X := ⟨S.obj (.mk 1, i), inferInstance⟩)
          (Y := ⟨S.obj (.mk 1, i'), inferInstance⟩)
            (ObjectProperty.homMk (monoidFamily.transition S g)))
    (c : K _⦋0⦌) (u : (S.obj (.mk 0, SimplexIndex.vertex c)) _⦋0⦌) :
    ∃ R, IsEndFunctor S c u R := by
  obtain ⟨R', hR'⟩ := exists_isEndAlgebra_cone hκ hκ' hS hP hf (SimplexIndex.coneVertex c) u
  have := (hS (SimplexIndex.vertex c)).symmetricMonoidal_π
  obtain ⟨R, hR⟩ := SimplexIndex.exists_equivalentFunctors_lastVertex_comp _ R' fun g hg ↦
    hR'.isEquivalence_map _ _ _ (hS _) g (hi ((SimplexIndex.cone c).map g)
      (SimplexIndex.preservesTop_cone_map c g hg))
  exact ⟨R, R', hR', hR⟩

end SSet

end
