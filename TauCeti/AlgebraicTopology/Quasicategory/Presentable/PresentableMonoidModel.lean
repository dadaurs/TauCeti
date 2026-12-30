/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableOperators
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidalAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.UniverseBound
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULiftDescent
import TauCeti.AlgebraicTopology.Quasicategory.SmallDiagram

/-!
# Strict models of presentably symmetric monoidal quasicategories

Let `κ` be a regular cardinal in a universe `w` and let `q : C^⊗ ⟶ N(Fin_*)` be a `κ`-presentably
symmetric monoidal quasicategory, in any universe. We show that `C` has a strict model in the
universe `w + 1`: a functor from finite pointed sets to quasicategories whose universe lift is
equivalent to `⟨n⟩ ↦ C^n`. Its underlying quasicategory is `κ`-presentable and its multiplication
preserves small colimits in each variable. So it has an associated commutative algebra in the
quasicategory of `κ`-presentable quasicategories and functors of several variables that preserve
small colimits in each variable.

## Main definitions

* `SSet.PresentableMonoidModel κ q`
* `SSet.PresentableMonoidModel.IsAssociatedAlgebra`

## Main results

* `SSet.IsCardinalPresentablyMonoidal.nonempty_presentableMonoidModel`
* `SSet.PresentableMonoidModel.exists_isAssociatedAlgebra`

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and Proposition 4.8.1.15.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w v

open CategoryTheory MonoidalCategory Simplicial Opposite TauCeti SSet.SymmetricMonoidal
  SSet.InfinityOperad

namespace SSet

open HomotopyCategory QCat MultilinearOperators SimplicialNerve

variable {X : SSet.{max (w + 1) v}} (κ : Cardinal.{w}) (q : X ⟶ nerve FinPointed.{max (w + 1) v})

/-- A strict model of a `κ`-presentably symmetric monoidal quasicategory `C`: a functor from finite
pointed sets to quasicategories in the universe `w + 1` whose universe lift is equivalent to the
strict model `⟨n⟩ ↦ C^n`. -/
structure PresentableMonoidModel where
  /-- The functor. -/
  diagram : FinPointed.{w + 1} ⥤ SSet.{w + 1}
  /-- Its values are quasicategories. -/
  quasicategory (n) : Quasicategory (diagram.obj n)
  /-- The comparison with the strict model. -/
  comparison : uliftMonoid.{w + 1, max (w + 1) v} diagram ⟶ strictModel q
  /-- The comparison map is an equivalence. -/
  isCategoricalEquivalence (hq : IsCardinalPresentablyMonoidal κ q) (n) :
    have := hq.innerFibration
    IsCategoricalEquivalence
      (X := ⟨(uliftMonoid.{w + 1, max (w + 1) v} diagram).obj n, inferInstance⟩)
      (Y := ⟨(strictModel q).obj n, inferInstance⟩) (ObjectProperty.homMk (comparison.app n))

variable {κ q}

/-- Strict models exist. -/
theorem IsCardinalPresentablyMonoidal.nonempty_presentableMonoidModel
    (hq : IsCardinalPresentablyMonoidal κ q) : Nonempty (PresentableMonoidModel κ q) := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hq.innerFibration
  let M := strictModel q
  have he (n) := strictModel.isCategoricalEquivalence_eval q n
  let C : SSet.{max (w + 1) v} := fiber q (FinPointed.mk 1).vertex
  have : IsCardinalAccessible C κ := hq.isCardinalAccessible
  have : HasColimitsOfSize.{w, max (w + 1) v} C := hq.hasColimitsOfSize
  have : HasCardinalSmallColimits C κ := .of_hasColimitsOfSize.{w, max (w + 1) v} _ _
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have : IsLocallySmall.{w + 1} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    IsLocallySmall.mono.{w, w + 1} C
  have := SymmetricMonoidal.isLocallySmall.{w + 1, max (w + 1) v} q
  have : EssentiallySmall.{w + 1} C.HomotopyCategory :=
    IsCardinalAccessible.essentiallySmall_homotopyCategory.{w, v} C κ
  have hM : EssentiallySmall.{w + 1} (M.obj (.mk 1)).HomotopyCategory := by
    have : (mapHomotopyCategory (strictModel.eval q (.mk 1))).IsEquivalence :=
      (he (.mk 1)).isEquivalence_mapHomotopyCategory
    exact (essentiallySmall_congr
      (mapHomotopyCategory (strictModel.eval q (.mk 1))).asEquivalence).2 ‹_›
  have h₁ (n) : IsLocallySmall.{w + 1} (M.obj n) := by
    have := IsLocallySmall.fiber.{w + 1} q n.vertex
    exact (he n).isLocallySmall
  have h₂ (n) : EssentiallySmall.{w + 1} (M.obj n).HomotopyCategory :=
    IsSegalDiagram.essentiallySmall
      (strictModel.isCategoricalEquivalence_segal _ hq.symmetricMonoidal.isSegal) n
  obtain ⟨L, hL, α, hα⟩ := exists_small_diagram.{w + 1, max (w + 1) v, max (w + 1) v} M
  exact ⟨{
    diagram := FinPointed.changeUniverse ⋙ L
    quasicategory n := (quasicategory_uliftFunctor_obj_iff _).1 (hL _)
    comparison := { app n := α.app n, naturality _ _ f := α.naturality f }
    isCategoricalEquivalence _ n := hα n }⟩

namespace PresentableMonoidModel

variable (hq : IsCardinalPresentablyMonoidal κ q) (L : PresentableMonoidModel κ q)

instance (n) : Quasicategory (L.diagram.obj n) := L.quasicategory n

include hq

/-- The powers of the model are products. -/
theorem isSegalDiagram : IsSegalDiagram L.diagram := by
  have := hq.innerFibration
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  exact (isSegalDiagram_uliftMonoid_iff.{w + 1, max (w + 1) v} _).1
    (IsSegalDiagram.of_natTrans L.comparison (L.isCategoricalEquivalence hq)
      (strictModel.isCategoricalEquivalence_segal _ hq.symmetricMonoidal.isSegal))

/-- The underlying quasicategory of the model is `κ`-presentable. -/
theorem presentable : PresentableTensor.objects.{w, w + 1} κ (L.diagram.obj (.mk 1)) := by
  have := hq.innerFibration
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have h₁ := L.isCategoricalEquivalence hq (.mk 1)
  have h₂ := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  have h := h₁.comp h₂
  have h' : cardinalPresentableObjects.{w, max (w + 1) v} κ
      ⟨(uliftMonoid.{w + 1, max (w + 1) v} L.diagram).obj (.mk 1), inferInstance⟩ :=
    have : IsPresentable.{w, max (w + 1) v} (fiber q (FinPointed.mk 1).vertex : SSet) :=
      hq.cardinalPresentableObjects_fiber.isPresentable
    ⟨(h.isCardinalAccessible_iff κ).2 hq.isCardinalAccessible,
      ((h.isPresentable_iff.{w, max (w + 1) v}).2 this).toHasColimitsOfSize⟩
  exact ⟨inferInstance,
    (isCardinalAccessible_uliftFunctor_obj_iff.{w, max (w + 1) v, w + 1}).1 h'.1,
    (hasColimitsOfSize_uliftFunctor_obj_iff.{w, max (w + 1) v, w + 1}).1 h'.2⟩

/-- Multiplication by an object of the model preserves small colimits. -/
theorem preservesProductColimits :
    PreservesProductColimits smallShape.{w, w + 1} L.diagram := by
  have := hq.innerFibration
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  refine (preservesProductColimits_uliftMonoid_iff_of_forall.{w + 1, max (w + 1) v} _ fun f ↦ ?_).1
    (hq.preservesTensorColimits.preservesProductColimits.of_natTrans
      L.comparison (L.isCategoricalEquivalence hq))
  rw [preservesColimitsOfShapes_smallShape_iff, preservesColimitsOfShapes_smallShape_iff]
  exact preservesColimitsOfSize_uliftFunctor_map_iff.{w, max (w + 1) v, w + 1} f

/-- The operations of the model preserve small colimits in each variable. -/
theorem isMultilinearMonoid : IsMultilinearMonoid smallShape.{w, w + 1} L.diagram :=
  (L.preservesProductColimits hq).isMultilinearMonoid (L.isSegalDiagram hq)

omit hq in
/-- A commutative algebra object `R` in `κ`-presentable quasicategories and functors of several
variables preserving small colimits is *associated* with the `κ`-presentably symmetric monoidal
quasicategory `C` if `R⟨n⟩` corepresents the multilinear functors out of `C^n`, coherently in `n`.
Here `C^n` is replaced by the strict model. -/
@[expose]
def IsAssociatedAlgebra (R : (commAlgebras (projection (toFinPointed smallShape.{w, w + 1}
    (PresentableTensor.objects.{w, w + 1} κ))) : SSet) _⦋0⦌) : Prop :=
  (L.isMultilinearMonoid hq).IsAssociatedAlgebra (L.presentable hq) R

/-- **Presentably symmetric monoidal quasicategories are commutative algebras.** -/
theorem exists_isAssociatedAlgebra : ∃ R, L.IsAssociatedAlgebra hq R := by
  obtain ⟨_, h⟩ := L.presentable hq
  have := h.2
  obtain ⟨a, ha⟩ := HasColimitsOfSize.exists_isInitialVertex.{w} (C := L.diagram.obj (.mk 1))
  obtain ⟨R, -, -, -, -, hR⟩ := (L.isMultilinearMonoid hq).exists_commAlgebra (L.presentable hq) ha
    (L.isSegalDiagram hq)
  exact ⟨R, hR⟩

end PresentableMonoidModel

end SSet

end
