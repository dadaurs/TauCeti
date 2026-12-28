/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Weak
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Span
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.Stable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Stable.Opposite
import TauCeti.AlgebraicTopology.Quasicategory.Stable.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence

/-!
# Stable quasicategories with small colimits

We consider the class of locally small stable quasicategories with small colimits. It is invariant
under equivalences of quasicategories. If `D` belongs to the class and `K` is an essentially small
simplicial set with a class `W` of small cones, then the functors `K.op ⟶ D` which take the
opposites of the cones in `W` to colimit cocones form a quasicategory which belongs to the class.

## Main definitions

* `SSet.cocompleteStable`: the class of locally small stable quasicategories with small colimits.

## Main results

* `SSet.cocompleteStable_iff_of_isCategoricalEquivalence`
* `SSet.cocompleteStable_functors_ofCones`

## References

* J. Lurie, *Higher Algebra*, Proposition 1.1.3.1 and §4.8.2.
-/

public section

universe w

open CategoryTheory MonoidalClosed MorphismProperty Opposite Simplicial

namespace SSet

open QCat ColimitSketch

/-- The class of locally small stable quasicategories with small colimits. -/
@[expose]
def cocompleteStable : ObjectProperty QCat.{w + 1} := fun D ↦
  D.obj.IsStable ∧ HasColimitsOfSize.{w, w + 1} D.obj ∧ IsLocallySmall.{w} D.obj

/-- The source of an equivalence to a locally small quasicategory is locally small. -/
lemma QCat.IsCategoricalEquivalence.isLocallySmall {X Y : QCat.{w + 1}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) [IsLocallySmall.{w} Y.obj] : IsLocallySmall.{w} X.obj where
  hasSmallSpaceModel a b := by
    have := hf.isWeakHomotopyEquivalence_rightMappingSpace_map a b
    exact (TauCeti.hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
      (rightMappingSpace.map a b f.hom)).2 (IsLocallySmall.hasSmallSpaceModel _ _)

/-- The class of locally small stable quasicategories with small colimits is invariant under
equivalences. -/
theorem cocompleteStable_iff_of_isCategoricalEquivalence ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D')
    (hf : IsCategoricalEquivalence f) : cocompleteStable.{w} D ↔ cocompleteStable.{w} D' := by
  obtain ⟨P, p, q, hp, hq⟩ := hf.exists_rlp_span
  obtain ⟨e, -⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  have hg : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  refine and_congr hf.isStable_iff (and_congr ?_ ⟨fun _ ↦ hg.isLocallySmall,
    fun _ ↦ hf.isLocallySmall⟩)
  exact (hasColimitsOfSize_iff_of_rlp.{w, w + 1} hp).symm.trans
    (hasColimitsOfSize_iff_of_rlp.{w, w + 1} hq)

variable {K A : SSet.{w + 1}} {k : K ⟶ A} {W : ConeClass K}

/-- **Functors with values in a stable quasicategory with small colimits.** Let `K` be a simplicial
set with a categorical equivalence to a small quasicategory, and `W` a class of small cones in `K`.
If `D` is a locally small stable quasicategory with small colimits, then so is the quasicategory of
functors `K.op ⟶ D` which take the opposites of the cones in `W` to colimit cocones. -/
theorem cocompleteStable_functors_ofCones [A.Quasicategory] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
    (hk : IsWeakCategoricalEquivalence k)
    (hW : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
    {D : QCat.{w + 1}} (hD : cocompleteStable.{w} D) :
    cocompleteStable.{w} ⟨(ofCones W).functors D.obj, inferInstance⟩ := by
  obtain ⟨_, _, _⟩ := hD
  refine ⟨?_, (hasColimitsOfShapes_smallShape_iff).1 (hasColimitsOfShapes_functors
    (X := ofCones W) (hasColimitsOfShapes_smallShape_iff.2 ‹_›)), ?_⟩
  · have h : ((ofCones W).functors D.obj : SSet).op.IsStable :=
      (isStable_iff_of_rlp (rlp_of_isIso _ (functorsOfConesIso D.obj hW).hom)).2 inferInstance
    exact (isStable_iff_of_rlp (X := ((ofCones W).functors D.obj : SSet).op.op)
      (Y := (ofCones W).functors D.obj) (rlp_of_isIso _
      (opFunctorCompOpFunctorIso.app ((ofCones W).functors D.obj : SSet)).hom)).1 inferInstance
  · have : Small.{w} (Σ n : ℕ, A.op _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n : ℕ, A _⦋n⦌))
    have := isLocallySmall_ihom.{w, w + 1} A.op D.obj
    obtain ⟨e, -⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 (hk.op D.obj)
    have hg : IsCategoricalEquivalence e.inv :=
      (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
    have : IsLocallySmall.{w} ((ihom K.op).obj D.obj) := hg.isLocallySmall
    exact isLocallySmall_fullEnhancedSubcategory (X := (ihom K.op).obj D.obj) _

end SSet
