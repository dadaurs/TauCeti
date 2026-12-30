/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeFullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.NerveCoreflection
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Linear
import TauCeti.CategoryTheory.Category.Pointed.MarkedDecomposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction

/-!
# Free modules over varying algebras

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. The functor which forgets the action
of an algebra on a module, from the family of modules to the family of pairs of an algebra and an
object, has a left adjoint relative to the family of algebras, the free module functor. We deduce
that a map of algebras `A ⟶ A'` has coCartesian lifts starting at the free `A`-modules.

## Main definitions

* `SSet.moduleFamily.forgetAction`: the functor `(A, M) ↦ (A, M)` forgetting the action.
* `SSet.moduleFamily.toAlgebra`: the functor `(A, M) ↦ A`.
* `SSet.moduleFamily.freeAdjunction`: the relative adjunction.

## Main results

* `SSet.moduleFamily.isIso_zigzag_freeAdjunction`: the second triangle is an equivalence, so that
  `freeAdjunction` defines adjunctions.
* `SSet.moduleFamily.exists_isCoCartesian_toAlgebra_free`: coCartesian lifts at free modules.

## References

* J. Lurie, *Higher Algebra*, §§3.3.3, 3.4.1 and 7.3.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed

namespace SSet.moduleFamily

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The functor forgetting the action of the algebra. -/
noncomputable abbrev forgetAction :
    moduleFamily q (𝟭 MarkedFinPointed.{u}) ⟶ moduleFamily q linear :=
  markedFamily.restr q (f' := moduleShape linear) (nerveMap linear) (moduleShape_comp linear (𝟭 _))
    fun _ h ↦ h

/-- The projection of the family of modules to the family of algebras. -/
noncomputable abbrev toAlgebra :
    moduleFamily q (𝟭 MarkedFinPointed.{u}) ⟶ moduleFamily q (nullShape ⋙ linear) :=
  markedFamily.restr q (f' := moduleShape (nullShape ⋙ linear)) (nerveMap (nullShape ⋙ linear))
    (moduleShape_comp (nullShape ⋙ linear) (𝟭 _)) fun _ h ↦ h

section

variable [InnerFibration q]

instance : InnerFibration (toAlgebra q) :=
  markedFamily.innerFibration_restr (nerveMap (nullShape ⋙ linear))
    (moduleShape_comp (nullShape ⋙ linear) (𝟭 _)) _

instance : InnerFibration (forgetAction q) :=
  markedFamily.innerFibration_restr (nerveMap linear) (moduleShape_comp linear (𝟭 _)) _

end

lemma forgetAction_restr : forgetAction q ≫ restr q nullShape linear = toAlgebra q :=
  markedFamily.restr_restr _ _ rfl _ _ _ _ _ _

/-- The coreflection given by the functor forgetting the marked point is constant on the sets
marked at the basepoint. -/
lemma isConstantOn_linearAdjunction :
    linearAdjunction.{u}.nerveCoreflection.IsConstantOn (nerveMap nullShape) :=
  linearAdjunction.isConstantOn_nerveCoreflection nullShape nullShape_comp_linear_comp_unmark
    linearAdjunction_unit_app_nullShape linearAdjunction_counit_app_nullShape

variable {q}

/-- The free functor on families of functors without marked edges. -/
private noncomputable def freeAdjunctionAux (c : UnitalCleavage q) : RelativeAdjunction
    (ihomFamily.restr q (nerveMap nullShape) (moduleShape_comp nullShape linear.{u}))
    (ihomFamily.restr q (nerveMap (nullShape ⋙ linear))
      (moduleShape_comp (nullShape ⋙ linear) (𝟭 MarkedFinPointed.{u}))) :=
  linearAdjunction.nerveCoreflection.relativeAdjunction c (moduleShape (𝟭 _))
    isConstantOn_linearAdjunction

private lemma freeAdjunctionAux_left (c : UnitalCleavage q) : (freeAdjunctionAux c).left =
    linearAdjunction.nerveCoreflection.freeFunctor c (moduleShape (𝟭 _)) :=
  Coreflection.relativeAdjunction_left _ _ _ _

private lemma freeAdjunctionAux_right (c : UnitalCleavage q) : (freeAdjunctionAux c).right =
    ihomFamily.restr q (nerveMap linear) (moduleShape_comp linear.{u} (𝟭 _)) :=
  Coreflection.relativeAdjunction_right _ _ _ _

private lemma preservesMarked_left [CoCartesianFibration q] (c : UnitalCleavage q)
    {G : (ihomFamily q (moduleShape linear.{u})) _⦋0⦌}
    (h : ihomFamily.PreservesMarked (inertEdges linear) G) :
    ihomFamily.PreservesMarked (inertEdges (𝟭 _)) ((freeAdjunctionAux c).left.app _ G) := by
  rw [freeAdjunctionAux_left]
  refine linearAdjunction.nerveCoreflection.preservesMarked_freeFunctor c _ (fun e he ↦ ?_) h
  rw [Adjunction.nerveCoreflection_right]
  exact (isInert_linear_map_iff _).2 he

private lemma preservesMarked_right (c : UnitalCleavage q)
    {M : (ihomFamily q (moduleShape (𝟭 MarkedFinPointed.{u}))) _⦋0⦌}
    (h : ihomFamily.PreservesMarked (inertEdges (𝟭 _)) M) :
    ihomFamily.PreservesMarked (inertEdges linear) ((freeAdjunctionAux c).right.app _ M) := by
  rw [freeAdjunctionAux_right]
  exact h.restr _ fun _ h ↦ h

variable [CoCartesianFibration q]

/-- **Free modules.** The functor which forgets the action of the algebra has a left adjoint
relative to the family of algebras. -/
noncomputable def freeAdjunction (c : UnitalCleavage q) :
    RelativeAdjunction (restr q nullShape linear.{u}) (toAlgebra q) :=
  (freeAdjunctionAux c).restrict
      (R := ihomFamily.PreservesMarked (inertEdges (nullShape ⋙ linear)))
      (fun _ h ↦ h.restr _ fun _ h ↦ h) (fun _ h ↦ h.restr _ fun _ h ↦ h)
      (fun _ h ↦ preservesMarked_left c h) (fun _ h ↦ preservesMarked_right c h)

lemma freeAdjunction_right (c : UnitalCleavage q) :
    (freeAdjunction c).right = forgetAction q := by
  rw [← cancel_mono (markedFamily.ι q _ _), markedFamily.restr_ι, freeAdjunction,
    RelativeAdjunction.restrict_right_ι, freeAdjunctionAux_right]
  exact fun _ h ↦ h

/-- The free functor on families of functors which preserve marked edges is the restriction of the
free functor on all families of functors. -/
lemma freeAdjunction_left_ι (c : UnitalCleavage q) :
    (freeAdjunction c).left ≫ markedFamily.ι q _ _ = markedFamily.ι q _ _ ≫
      linearAdjunction.nerveCoreflection.freeFunctor c (moduleShape (𝟭 _)) := by
  rw [freeAdjunction, RelativeAdjunction.restrict_left_ι, freeAdjunctionAux_left]
  rfl

/-- The counit of the free functor on families of functors which preserve marked edges. -/
lemma freeAdjunction_counit_component_edge (c : UnitalCleavage q)
    (M : (moduleFamily q (𝟭 MarkedFinPointed.{u})) _⦋0⦌) : (markedFamily.ι q _ _).app _
      ((freeAdjunction c).counit.component M).edge =
        ((linearAdjunction.nerveCoreflection.freeCounit c (moduleShape (𝟭 _))).component
          ((markedFamily.ι q _ _).app _ M)).edge :=
  (RelativeAdjunction.restrict_counit_component_edge _ _ _ _ _ M).trans
    (Coreflection.relativeAdjunction_counit_component_edge _ _ _ _ _)

theorem isIso_zigzag_freeAdjunction (c : UnitalCleavage q)
    (G : (moduleFamily q linear.{u}) _⦋0⦌) : IsIso ((freeAdjunction c).zigzag G) :=
  RelativeAdjunction.isIso_zigzag_restrict _ _ _ _ _
    (linearAdjunction.nerveCoreflection.isIso_zigzag_relativeAdjunction c (moduleShape (𝟭 _))
      isConstantOn_linearAdjunction) G

end SSet.moduleFamily

namespace SSet.moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- **CoCartesian lifts at free modules.** For a free module `M` over an algebra `A`, every map of
algebras `A ⟶ A'` has a coCartesian lift starting at `M`. -/
theorem exists_isCoCartesian_toAlgebra_free [SymmetricMonoidal q] (c : UnitalCleavage q)
    (G : (moduleFamily q linear.{u}) _⦋0⦌) {A' : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌}
    (e : Edge ((toAlgebra q).app _ ((freeAdjunction c).left.app _ G)) A') :
    ∃ (M' : (moduleFamily q (𝟭 MarkedFinPointed.{u})) _⦋0⦌)
      (φ : Edge ((freeAdjunction c).left.app _ G) M'),
      φ.IsCoCartesian (toAlgebra q) ∧ (φ.map (toAlgebra q)).edge = e.edge := by
  have h := (freeAdjunction c).left_comp
  obtain ⟨G', φ, hφ, hφe⟩ := exists_edge_restr_nullShape_eq q (G := G) (A' := A')
    (Edge.mk e.edge (e.src_eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h _) G))
      e.tgt_eq)
  refine ⟨_, φ.map (freeAdjunction c).left, (freeAdjunction c).isCoCartesian_map
    (isIso_zigzag_freeAdjunction c) (isCoCartesian_restr_nullShape q φ hφ), ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) φ.edge).trans hφe

end SSet.moduleFamily
