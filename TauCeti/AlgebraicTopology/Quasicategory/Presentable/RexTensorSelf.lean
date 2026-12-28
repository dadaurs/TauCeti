/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexAccessible
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorClosed
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactPartULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# `Pr^L_κ` is a commutative algebra object of `Pr^L_κ`

Let `κ` be an uncountable regular cardinal. The quasicategory `PrLCardinal κ` of `κ`-presentable
quasicategories is itself `κ`-presentable, one universe higher, so it is an object of the
quasicategory `PrLCardinal κ` for that universe. We show that it is a commutative algebra object
there, for the symmetric monoidal structure given by the tensor product.

Under Gabriel–Ulmer duality `C ↦ C^κ` the statement concerns the `κ`-compact objects of `RexCardinal
κ`. The unit is `κ`-compact, tensor products of `κ`-compact objects are `κ`-compact, and the tensor
product preserves `κ`-small colimits in each variable. So the `κ`-compact objects form a symmetric
monoidal quasicategory in which the tensor product preserves `κ`-small colimits in each variable,
and such a quasicategory is a commutative algebra object of `RexTensor κ`.

## Main definitions

* `SSet.RexTensor.prLUnderlying`: the functor `C ↦ C^κ` from `PrLCardinal κ` to the underlying
  quasicategory of `RexTensor κ`. It is a categorical equivalence
  (`SSet.RexTensor.isCategoricalEquivalence_prLUnderlying`), and through it `RexTensor κ` is the
  symmetric monoidal structure on `PrLCardinal κ`.
* `SSet.RexTensor.compactProj`: the symmetric monoidal quasicategory of `κ`-compact objects.

## Main results

* `SSet.RexTensor.preservesTensorColimits_compact`: the tensor product of `κ`-compact objects
  preserves `κ`-small colimits in each variable.
* `SSet.RexTensor.exists_commAlgebra_prLCardinal`: the commutative algebra object, with its
  operations.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w v

open CategoryTheory Opposite Simplicial TauCeti SimplicialCategory SimplicialNerve
  SSet.InfinityOperad SSet.SymmetricMonoidal

namespace SSet

open HomotopyCategory QCat IsMultilinearMonoid

variable {κ : Cardinal.{w}}

namespace RexTensor

/-- The functor `C ↦ C^κ` from `PrLCardinal κ` to the underlying quasicategory of the symmetric
monoidal quasicategory `RexTensor κ`. -/
@[expose]
noncomputable def prLUnderlying (κ : Cardinal.{w}) :
    PrLCardinal.{w, max (w + 1) v} κ ⟶
      (fiber (proj.{w, max (w + 1) v} κ) (FinPointed.mk 1).vertex : SSet) :=
  compactObjectsFunctor.{w, max (w + 1) v} κ ≫ (underlyingIso.{w, max (w + 1) v} κ).hom

/-- `PrLCardinal κ` is equivalent to the underlying quasicategory of the symmetric monoidal
quasicategory `RexTensor κ`. -/
theorem isCategoricalEquivalence_prLUnderlying (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    IsCategoricalEquivalence (X := ⟨PrLCardinal.{w, max (w + 1) v} κ, inferInstance⟩)
      (Y := ⟨fiber (proj.{w, max (w + 1) v} κ) (FinPointed.mk 1).vertex, inferInstance⟩)
      (ObjectProperty.homMk (prLUnderlying.{w, v} κ)) := by
  let U := underlyingIso.{w, max (w + 1) v} κ
  let F : (⟨RexCardinal.{w, max (w + 1) v} κ, inferInstance⟩ : QCat) ⟶
    ⟨fiber (proj.{w, max (w + 1) v} κ) (FinPointed.mk 1).vertex, inferInstance⟩ :=
      ObjectProperty.homMk U.hom
  have : IsIso F := ⟨ObjectProperty.homMk U.inv, ObjectProperty.hom_ext _ U.hom_inv_id,
    ObjectProperty.hom_ext _ U.inv_hom_id⟩
  exact (isCategoricalEquivalence_compactObjectsFunctor_max.{w, v} hκ hκ').comp
    (IsCategoricalEquivalence.of_isIso F)

/-- The symmetric monoidal quasicategory of `κ`-compact objects of `RexTensor κ`. -/
noncomputable abbrev compactProj (κ : Cardinal.{w}) :
    (fullSubcategory (proj.{w, w + 1} κ) fun x ↦ IsCardinalCompact x κ : SSet.{w + 2}) ⟶
      nerve FinPointed.{w + 2} :=
  (fullSubcategory (proj.{w, w + 1} κ) fun x ↦ IsCardinalCompact x κ).ι ≫ proj.{w, w + 1} κ

private lemma cardinalPresentableObjects_fiber (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    cardinalPresentableObjects.{w, w + 2} κ
      ⟨fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex, inferInstance⟩ :=
  have h := isCategoricalEquivalence_prLUnderlying.{w, 0} hκ hκ'
  have h' := cardinalPresentableObjects_prLCardinal hκ hκ'
  ⟨(h.isCardinalAccessible_iff κ).1 h'.1,
    ((h.isPresentable_iff.{w, w + 2}).1 h'.isPresentable).toHasColimitsOfSize⟩

private lemma preservesColimitsOfShapes_ι_of_eq {ι : Type*} {K : ι → SSet.{v}} {X : SSet.{v}}
    {S T : X.Subcomplex} (h : S = T) (hS : PreservesColimitsOfShapes K S.ι) :
    PreservesColimitsOfShapes K T.ι := h ▸ hS

/-- The tensor product of `κ`-compact objects preserves `κ`-small colimits in each variable. -/
theorem preservesTensorColimits_compact (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    PreservesTensorColimits (shape.{w, w + 2} κ) (compactProj κ) := by
  obtain ⟨_, _⟩ := cardinalPresentableObjects_fiber hκ hκ'
  have : HasCardinalSmallColimits
      (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet) κ :=
    .of_hasColimitsOfSize.{w, w + 2} _ _
  have : CoCartesianFibration (proj.{w, w + 1} κ) :=
    (symmetricMonoidal.{w, w + 1} hκ').toCoCartesianFibration
  have hK := ((isCardinalShapeFamily_shape.{w, w + 2} κ).preservesColimitsOfShapes_iff _).2
    (IsCardinalAccessible.preservesCardinalSmallColimits_compactObjects_ι
      (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet) κ)
  exact (preservesTensorColimits hκ hκ').fullSubcategory
    (isClosedUnderEquivalences_isCardinalCompact _ κ) (isTensorClosed_isCardinalCompact hκ hκ')
    (preservesColimitsOfShapes_ι_of_eq (compactObjects_eq _ _) hK)

private lemma exists_isCategoricalEquivalence_compactPart_prLCardinal (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) :
    ∃ f : (⟨fiber (compactProj κ) (FinPointed.mk 1).vertex, inferInstance⟩ : QCat) ⟶
      compactPart ⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩ κ, IsCategoricalEquivalence f := by
  obtain ⟨e, -⟩ := (isCategoricalEquivalence_prLUnderlying.{w, 0} hκ hκ').compactObjects κ
  let i := fiberFullSubcategoryIso (proj.{w, w + 1} κ) (fun x ↦ IsCardinalCompact x κ)
    (isClosedUnderEquivalences_isCardinalCompact _ κ) ≪≫
      Subcomplex.eqToIso (compactObjects_eq _ _).symm
  let F : (⟨fiber (compactProj κ) (FinPointed.mk 1).vertex, inferInstance⟩ : QCat) ⟶
    compactPart ⟨fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex, inferInstance⟩ κ :=
      ObjectProperty.homMk i.hom
  have : IsIso F := ⟨ObjectProperty.homMk i.inv, ObjectProperty.hom_ext _ i.hom_inv_id,
    ObjectProperty.hom_ext _ i.inv_hom_id⟩
  exact ⟨_, (IsCategoricalEquivalence.of_isIso F).comp
    ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩)⟩

/-- **`Pr^L_κ` is a commutative algebra object of `Pr^L_κ`.** For an uncountable regular cardinal
`κ`, there is a commutative algebra object `R` of the symmetric monoidal quasicategory `RexTensor κ`
whose underlying object is the image of `PrLCardinal κ` under the equivalence
`SSet.RexTensor.prLUnderlying`.

The operations of `R` are those of the tensor product of `κ`-presentable quasicategories: the strict
model `M` of the symmetric monoidal quasicategory of `κ`-compact objects is a functor with
`M⟨n⟩ ≃ M⟨1⟩ⁿ`, and the operation of `R` given by a map `β` of finite pointed sets is represented by
`M β`. For the maps `⟨0⟩ ⟶ ⟨1⟩` and `⟨2⟩ ⟶ ⟨1⟩` these are the unit and the tensor product. -/
theorem exists_commAlgebra_prLCardinal (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    ∃ (hM : objects.{w, w + 2} κ ((strictModel (compactProj κ)).obj (.mk 1)))
      (R : (commAlgebras (proj.{w, w + 2} κ) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{w + 3}, Edge
        ((vertexEquiv _).symm
          (constantSequence (shape.{w, w + 2} κ) (strictModel (compactProj κ)) hM (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ n.vertex)),
      Nonempty (mk ((commAlgebras.forget (proj.{w, w + 2} κ)).app _ R) ≅
        mk ((prLUnderlying.{w, w + 2} κ).app _
          (CatInftyΔ.vertex _ _ _ (cardinalPresentableObjects_prLCardinal hκ hκ')))) ∧
      (∀ n, (e n).IsEquivalence) ∧
      ∀ ⦃m n : FinPointed.{w + 3}⦄ (β : m ⟶ n)
        (g : constantSequence (shape.{w, w + 2} κ) (strictModel (compactProj κ)) hM (.mk m.len) ⟶
          constantSequence (shape.{w, w + 2} κ) (strictModel (compactProj κ)) hM (.mk n.len)),
        Represents hM (.mk β.toFun β.map_zero) g →
          homMk (e m) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
            homMk (edgeMk g) ≫ homMk (e n) := by
  have hsm := symmetricMonoidal_compact hκ hκ'
  have : CoCartesianFibration (compactProj κ) := hsm.toCoCartesianFibration
  obtain ⟨f, hf⟩ := exists_isCategoricalEquivalence_compactPart_prLCardinal hκ hκ'
  have h' := (cardinalPresentableObjects_prLCardinal hκ hκ').isRexObject_compactPart
  have hC := IsRexObject.of_isCategoricalEquivalence hf h'
  obtain ⟨hM, R, e, hi, h₁, h₂⟩ := exists_commAlgebra.{w + 2, w} hκ' (compactProj κ) hsm.isSegal hC
    (preservesTensorColimits_compact hκ hκ')
  refine ⟨hM, R, e, ?_, h₁, h₂⟩
  obtain ⟨i⟩ := hi
  refine ⟨i ≪≫ ?_⟩
  have h : (prLUnderlying.{w, w + 2} κ).app _
      (CatInftyΔ.vertex _ _ _ (cardinalPresentableObjects_prLCardinal hκ hκ')) =
        (underlyingIso.{w, w + 2} κ).hom.app _ (CatInftyΔ.vertex _ _ _ h') :=
    congrArg ((underlyingIso.{w, w + 2} κ).hom.app _)
      (compactObjectsFunctor_app_vertex.{w, w + 2} κ _)
  rw [h]
  exact (nonempty_iso_mk_iff.2 ⟨_, (isEquivalence_edgeEquiv_rexCardinal hf hC h').map
    (underlyingIso.{w, w + 2} κ).hom⟩).some

end RexTensor

end SSet
