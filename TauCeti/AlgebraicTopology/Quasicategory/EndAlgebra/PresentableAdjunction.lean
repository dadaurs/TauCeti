/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.EndFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.FilteredColimits
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ModuleAdjunction
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UndercategoryPresentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# The functor `A ↦ Mod_A(C)` as a morphism of `Pr^L_κ`

Let `C` be a `κ`-presentably symmetric monoidal quasicategory in the universe `w + 2`. We show that
its quasicategory of commutative algebras is `κ`-presentable, and that the fully faithful left
adjoint `A ↦ Mod_A(C)` of the functor `End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)` preserves small
colimits and `κ`-compact objects.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.cardinalPresentableObjects_commAlgebras`
* `SSet.UniversalPresentableFamily.EndFunctor.exists_adjunction_preservesCompactObjects`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w

open CategoryTheory Simplicial Opposite TauCeti SSet.InfinityOperad

namespace SSet

open Functor.weightedNerve

variable {κ : Cardinal.{w}} {X : SSet.{w + 2}} {q : X ⟶ nerve FinPointed.{w + 2}}

/-- The commutative algebras of a `κ`-presentably symmetric monoidal quasicategory form a
`κ`-presentable quasicategory. -/
theorem IsCardinalPresentablyMonoidal.cardinalPresentableObjects_commAlgebras (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) (hq : IsCardinalPresentablyMonoidal.{w, w + 2} κ q)
    [h : (commAlgebras q : SSet).Quasicategory] :
    cardinalPresentableObjects.{w, w + 2} κ ⟨commAlgebras q, h⟩ := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨S⟩ := nonempty_universalPresentableFamily hκ hκ'
  obtain ⟨E⟩ := S.nonempty_endFunctor hq
  obtain ⟨_, _⟩ := S.isPresentable_commAlgebras_member E.vertex
  let Y : QCat.{w + 2} := ⟨uliftFunctor.{w + 2}.obj
    (commAlgebras (π (S.member E.vertex)) : SSet), inferInstance⟩
  have h₁ : IsCardinalAccessible Y.obj κ := isCardinalAccessible_uliftFunctor_obj.{w, w + 2, w + 1}
  have h₂ : HasColimitsOfSize.{w, w + 2} Y.obj :=
    hasColimitsOfSize_uliftFunctor_obj.{w, w + 2, w + 1}
  have h₃ : cardinalPresentableObjects.{w, w + 2} κ Y := ⟨h₁, h₂⟩
  have := h₃.isPresentable
  have hE := E.isCategoricalEquivalence_algebraComparison
  have := hE.isPresentable.{w, w + 2}
  exact ⟨hE.isCardinalAccessible κ, inferInstance⟩

/-- **The functor `A ↦ Mod_A(C)` as a morphism of `Pr^L_κ`.** The functor
`End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)` has a fully faithful left adjoint that preserves small
colimits and `κ`-compact objects. -/
theorem UniversalPresentableFamily.EndFunctor.exists_adjunction_preservesCompactObjects
    {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ} {S : UniversalPresentableFamily hκ hκ'}
    (E : S.EndFunctor q) (hq : IsCardinalPresentablyMonoidal.{w, w + 2} κ q)
    [(commAlgebras q : SSet).Quasicategory]
    [(commAlgebras (modulesOver.π (S.algebra E.vertex)) : SSet).Quasicategory] :
    ∃ L : (⟨commAlgebras q, inferInstance⟩ : QCat.{w + 2}) ⟶
        ⟨commAlgebras (modulesOver.π (S.algebra E.vertex)), inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk E.functor)) ∧
        IsFullyFaithful L.hom ∧ QCat.preservesColimitsAndCompactObjects.{w} κ L := by
  obtain ⟨L, ⟨adj⟩, hL, -⟩ := E.exists_adjunction hq
  have hC := hq.cardinalPresentableObjects_commAlgebras hκ hκ'
  have hM := ((RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ').modulesOver hκ'
    (S.algebra E.vertex)).cardinalPresentableObjects_commAlgebras hκ hκ'
  have := hC.isPresentable
  have := hM.isPresentable
  have := hM.1
  have := hM.isPresentable.toIsAccessible.isLocallySmall
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 2}
    (commAlgebras (modulesOver.π (S.algebra E.vertex)) : SSet) κ
  have : PreservesCardinalFilteredColimits (ObjectProperty.homMk E.functor :
      (⟨commAlgebras (modulesOver.π (S.algebra E.vertex)), inferInstance⟩ : QCat.{w + 2}) ⟶
        ⟨commAlgebras q, inferInstance⟩).hom κ := E.preservesCardinalFilteredColimits_functor hq
  exact ⟨L, ⟨adj⟩, hL, (QCat.preservesSmallColimits_iff_isLeftAdjoint.{w, w + 2} L).2 (.mk adj),
    fun x _ ↦ adj.isCardinalCompact_obj x κ⟩

end SSet

end
