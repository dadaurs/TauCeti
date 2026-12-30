/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorColimits
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexULift
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.SmallDiagram

/-!
# Presentably symmetric monoidal quasicategories as commutative algebras

Let `κ` be an uncountable cardinal and let `q : C^⊗ ⟶ N(Fin_*)` be a `κ`-presentably symmetric
monoidal quasicategory. Its `κ`-compact objects form an essentially small symmetric monoidal
quasicategory whose tensor product preserves `κ`-small colimits in each variable, and hence give a
commutative algebra object of `Pr^L_κ`, in the form of a commutative algebra object of
`RexTensor κ`. The quasicategory `C` may live in any universe: we replace the diagram
`⟨n⟩ ↦ (C^κ)^n` by a small model.

## Main definitions

* `SSet.compactOperators κ q`: the symmetric monoidal quasicategory of `κ`-compact objects.
* `SSet.SmallCompactMonoid κ q`: a small model of the functor `⟨n⟩ ↦ (C^κ)^n` from finite pointed
  sets to quasicategories.
* `SSet.SmallCompactMonoid.IsAssociatedAlgebra`: the commutative algebra object associated with `q`.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.nonempty_smallCompactMonoid`
* `SSet.SmallCompactMonoid.exists_isAssociatedAlgebra`

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and Proposition 4.8.1.10.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory Simplicial Opposite TauCeti SSet.SymmetricMonoidal
  SSet.InfinityOperad

namespace TauCeti.FinPointed

instance : Small.{w} FinPointed.{u} :=
  small_of_injective (f := fun n : FinPointed.{u} ↦ n.len) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h

instance : LocallySmall.{w} FinPointed.{u} :=
  ⟨fun _ _ ↦ small_of_injective (f := fun f ↦ f.toFun) fun _ _ h ↦ hom_ext (congrFun h)⟩

end TauCeti.FinPointed

namespace SSet

open HomotopyCategory QCat

/-- The powers `M⟨n⟩ ≃ M⟨1⟩ⁿ` of an essentially small quasicategory are essentially small. -/
lemma IsSegalDiagram.essentiallySmall {M : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (M.obj n)] (hM : IsSegalDiagram M)
    [EssentiallySmall.{w} (M.obj (.mk 1)).HomotopyCategory] (n : FinPointed.{u})
    [IsLocallySmall.{w} (M.obj n)] : EssentiallySmall.{w} (M.obj n).HomotopyCategory := by
  have := IsLocallySmall.locallySmall_homotopyCategory.{w} (M.obj n)
  obtain ⟨S, _, hS⟩ := exists_small_representatives.{w} (M.obj (.mk 1))
  obtain ⟨r, hr, -⟩ := (hM n).exists_equivalentFunctors
  let P : SSet.{u} := piObj fun _ : Fin n.len ↦ M.obj (.mk 1)
  let z (s : Fin n.len → S) : P _⦋0⦌ := fun i ↦ (s i).val
  refine (essentiallySmall_iff _).2 ⟨small_of_surjective
    (f := fun s : Fin n.len → S ↦ toSkeleton (mk (r.app _ (z s)))) fun X ↦ ?_, inferInstance⟩
  obtain ⟨X, rfl⟩ := Quotient.mk_surjective X
  induction X with | mk x => ?_
  let σ : M.obj n ⟶ P := piObj.lift fun i ↦ M.map (FinPointed.ρ i)
  choose y hy e he using fun i ↦ hS (σ.app _ x i)
  let ε : Edge (X := P) (σ.app _ x) (z fun i ↦ ⟨y i, hy i⟩) :=
    .mk (fun i ↦ (e i).edge) (funext fun i ↦ (e i).src_eq) (funext fun i ↦ (e i).tgt_eq)
  have hi (i) : (Edge.mk' (ε.edge i)).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (show (e i).edge = (Edge.mk' (ε.edge i)).edge from rfl)).1
      (he i)
  have hε : ε.IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' ε.edge)
    (Edge.mk'_edge _)).1 (piObj.isEquivalence_of_forall ε.edge hi)
  refine ⟨fun i ↦ ⟨y i, hy i⟩, toSkeleton_eq_toSkeleton_iff.2 ⟨?_⟩⟩
  exact (nonempty_iso_mk_iff.2 ⟨_, hε.map r⟩).some.symm ≪≫
    (EquivalentFunctors.nonempty_iso_app hr x).some

variable {X : SSet.{max (w + 1) v}} (κ : Cardinal.{w}) (q : X ⟶ nerve FinPointed.{max (w + 1) v})

/-- The symmetric monoidal quasicategory of `κ`-compact objects. -/
noncomputable abbrev compactOperators :
    (fullSubcategory q fun x ↦ IsCardinalCompact x κ : SSet) ⟶ nerve FinPointed.{max (w + 1) v} :=
  (fullSubcategory q fun x ↦ IsCardinalCompact x κ).ι ≫ q

namespace IsCardinalPresentablyMonoidal

variable {κ q} (hq : IsCardinalPresentablyMonoidal κ q)
include hq

lemma innerFibration : InnerFibration q :=
  have := hq.symmetricMonoidal
  SymmetricMonoidal.toCoCartesianFibration.toInnerFibration

/-- The `κ`-compact objects form a symmetric monoidal quasicategory. -/
theorem symmetricMonoidal_compactOperators : SymmetricMonoidal (compactOperators κ q) := by
  have := hq.symmetricMonoidal
  exact hq.isTensorClosed.symmetricMonoidal

lemma innerFibration_compactOperators : InnerFibration (compactOperators κ q) :=
  have := hq.symmetricMonoidal_compactOperators
  SymmetricMonoidal.toCoCartesianFibration.toInnerFibration

lemma isRegular : κ.IsRegular := by
  have := hq.innerFibration
  have := hq.isCardinalAccessible
  exact IsCardinalAccessible.isRegular (fiber q (FinPointed.mk 1).vertex : SSet)

lemma cardinalPresentableObjects_fiber :
    have := hq.innerFibration
    cardinalPresentableObjects.{w, max (w + 1) v} κ
      ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ :=
  ⟨hq.isCardinalAccessible, hq.hasColimitsOfSize⟩

/-- The underlying quasicategory of the symmetric monoidal quasicategory of `κ`-compact objects. -/
theorem isRexObject_compactOperators :
    have := hq.innerFibration_compactOperators
    IsRexObject κ ⟨fiber (compactOperators κ q) (FinPointed.mk 1).vertex, inferInstance⟩ := by
  have := hq.innerFibration
  have := hq.innerFibration_compactOperators
  let i := fiberFullSubcategoryIso q (fun x ↦ IsCardinalCompact x κ)
    isClosedUnderEquivalences_isCardinalCompact' ≪≫ Subcomplex.eqToIso (compactObjects_eq _ _).symm
  let F : (⟨fiber (compactOperators κ q) (FinPointed.mk 1).vertex, inferInstance⟩ : QCat) ⟶
    compactPart ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ κ := ObjectProperty.homMk i.hom
  have : IsIso F := ⟨ObjectProperty.homMk i.inv, ObjectProperty.hom_ext _ i.hom_inv_id,
    ObjectProperty.hom_ext _ i.inv_hom_id⟩
  exact .of_isCategoricalEquivalence (IsCategoricalEquivalence.of_isIso F)
    hq.cardinalPresentableObjects_fiber.isRexObject_compactPart

/-- The tensor product of `κ`-compact objects preserves `κ`-small colimits in each variable. -/
theorem preservesTensorColimits_compactOperators :
    PreservesTensorColimits (RexTensor.shape.{w, max (w + 1) v} κ) (compactOperators κ q) := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hq.innerFibration
  let C : SSet.{max (w + 1) v} := fiber q (FinPointed.mk 1).vertex
  have : HasColimitsOfSize.{w, max (w + 1) v} C := hq.hasColimitsOfSize
  have : IsCardinalAccessible C κ := hq.isCardinalAccessible
  have : HasCardinalSmallColimits C κ := .of_hasColimitsOfSize.{w, max (w + 1) v} _ _
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, max (w + 1) v} κ
  have hq' := hq.preservesTensorColimits.of_smallShape hK
  refine hq'.fullSubcategory isClosedUnderEquivalences_isCardinalCompact' hq.isTensorClosed ?_
  have h := hK.preservesColimitsOfShapes
    (IsCardinalAccessible.preservesCardinalSmallColimits_compactObjects_ι C κ)
  rw [compactObjects_eq] at h
  exact h

lemma quasicategory_strictModel (n) :
    Quasicategory ((strictModel (compactOperators κ q)).obj n) := by
  have := hq.innerFibration_compactOperators
  infer_instance

end IsCardinalPresentablyMonoidal

/-- A small model of the homotopy commutative monoid of `κ`-compact objects of a `κ`-presentably
symmetric monoidal quasicategory: a functor from finite pointed sets to quasicategories in the
universe `w` whose universe lift is equivalent to the strict model `⟨n⟩ ↦ (C^κ)^n`. -/
structure SmallCompactMonoid where
  /-- The functor. -/
  diagram : FinPointed.{w} ⥤ SSet.{w}
  /-- Its values are quasicategories. -/
  quasicategory (n) : Quasicategory (diagram.obj n)
  /-- The comparison with the `κ`-compact objects. -/
  comparison : uliftMonoid.{w, max (w + 1) v} diagram ⟶ strictModel (compactOperators κ q)
  /-- The comparison map is an equivalence. -/
  isCategoricalEquivalence (hq : IsCardinalPresentablyMonoidal κ q) (n) :
    have := hq.quasicategory_strictModel
    IsCategoricalEquivalence
      (X := ⟨(uliftMonoid.{w, max (w + 1) v} diagram).obj n, inferInstance⟩)
      (Y := ⟨(strictModel (compactOperators κ q)).obj n, inferInstance⟩)
        (ObjectProperty.homMk (comparison.app n))

variable {κ q}

/-- Small models exist. -/
theorem IsCardinalPresentablyMonoidal.nonempty_smallCompactMonoid
    (hq : IsCardinalPresentablyMonoidal κ q) : Nonempty (SmallCompactMonoid κ q) := by
  have := hq.symmetricMonoidal_compactOperators
  have : CoCartesianFibration (compactOperators κ q) :=
    hq.symmetricMonoidal_compactOperators.toCoCartesianFibration
  have := hq.innerFibration_compactOperators
  let M := strictModel (compactOperators κ q)
  have he (n) := strictModel.isCategoricalEquivalence_eval (compactOperators κ q) n
  have hC := hq.isRexObject_compactOperators
  have := hC.isLocallySmall
  have := SymmetricMonoidal.isLocallySmall.{w, max (w + 1) v} (compactOperators κ q)
  have hM : IsRexObject κ ⟨M.obj (.mk 1), inferInstance⟩ :=
    .of_isCategoricalEquivalence (he (.mk 1)) hC
  have := hM.essentiallySmall
  have h₁ (n) : IsLocallySmall.{w} (M.obj n) := by
    have := IsLocallySmall.fiber.{w} (compactOperators κ q) n.vertex
    exact (he n).isLocallySmall
  have h₂ (n) : EssentiallySmall.{w} (M.obj n).HomotopyCategory :=
    IsSegalDiagram.essentiallySmall (strictModel.isCategoricalEquivalence_segal _
      hq.symmetricMonoidal_compactOperators.isSegal) n
  obtain ⟨L, hL, α, hα⟩ := exists_small_diagram.{w, max (w + 1) v, max (w + 1) v} M
  exact ⟨{
    diagram := FinPointed.changeUniverse ⋙ L
    quasicategory n := (quasicategory_uliftFunctor_obj_iff _).1 (hL _)
    comparison := { app n := α.app n, naturality _ _ f := α.naturality f }
    isCategoricalEquivalence _ n := hα n }⟩

namespace SmallCompactMonoid

variable (hq : IsCardinalPresentablyMonoidal κ q) (L : SmallCompactMonoid κ q)

instance (n) : Quasicategory (L.diagram.obj n) := L.quasicategory n

include hq

/-- The powers of the small model are products. -/
theorem isSegalDiagram : IsSegalDiagram L.diagram := by
  have := hq.quasicategory_strictModel
  have := hq.symmetricMonoidal_compactOperators
  have : CoCartesianFibration (compactOperators κ q) := SymmetricMonoidal.toCoCartesianFibration
  exact (isSegalDiagram_uliftMonoid_iff.{w, max (w + 1) v} _).1
    (IsSegalDiagram.of_natTrans L.comparison (L.isCategoricalEquivalence hq)
      (strictModel.isCategoricalEquivalence_segal _
        hq.symmetricMonoidal_compactOperators.isSegal))

variable (hκ' : Cardinal.aleph0 < κ)
include hκ'

/-- The small model of `C^κ` has `κ`-small colimits and split idempotents. -/
theorem isRexObject : IsRexObject κ ⟨L.diagram.obj (.mk 1), inferInstance⟩ := by
  have := hq.quasicategory_strictModel
  have := hq.symmetricMonoidal_compactOperators
  have : CoCartesianFibration (compactOperators κ q) := SymmetricMonoidal.toCoCartesianFibration
  exact .of_ulift.{w, max (w + 1) v} hκ' (.of_isCategoricalEquivalence
    (L.isCategoricalEquivalence hq (.mk 1)) (.of_isCategoricalEquivalence
      (strictModel.isCategoricalEquivalence_eval _ (.mk 1)) hq.isRexObject_compactOperators))

/-- Multiplication by an object of the small model preserves `κ`-small colimits. -/
theorem preservesProductColimits :
    PreservesProductColimits (RexTensor.shape.{w, w} κ) L.diagram := by
  have := hq.quasicategory_strictModel
  have := hq.symmetricMonoidal_compactOperators
  have : CoCartesianFibration (compactOperators κ q) := SymmetricMonoidal.toCoCartesianFibration
  have := (L.isRexObject hq hκ').hasCardinalSmallColimits
  exact (preservesProductColimits_uliftMonoid_iff.{w, max (w + 1) v} _).1
    (hq.preservesTensorColimits_compactOperators.preservesProductColimits.of_natTrans
      L.comparison (L.isCategoricalEquivalence hq))

theorem isMultilinearMonoid :
    IsMultilinearMonoid (RexTensor.shape.{w, u} κ) (uliftMonoid.{w, u} L.diagram) := by
  have := (L.isRexObject hq hκ').hasCardinalSmallColimits
  exact ((preservesProductColimits_uliftMonoid_iff.{w, u} _).2
    (L.preservesProductColimits hq hκ')).isMultilinearMonoid
      ((isSegalDiagram_uliftMonoid_iff.{w, u} _).2 (L.isSegalDiagram hq))

lemma isRexObject_uliftMonoid : IsRexObject κ
    ⟨(uliftMonoid.{w, u} L.diagram).obj (.mk 1), inferInstance⟩ :=
  (L.isRexObject hq hκ').ulift.{w, u} hκ'

omit hq hκ' in
/-- A commutative algebra object `R` of `RexTensor κ`, in any universe, is *associated* with the
`κ`-presentably symmetric monoidal quasicategory `q` if `R⟨n⟩` corepresents the multilinear functors
out of `(C^κ)^n`, coherently in `n`. Here `(C^κ)^n` is replaced by its small model. -/
@[expose]
def IsAssociatedAlgebra
    (R : (commAlgebras (RexTensor.proj.{w, u} κ) : SSet) _⦋0⦌) : Prop :=
  (L.isMultilinearMonoid.{w, v, u} hq hκ').IsAssociatedAlgebra (P := RexTensor.objects.{w, u} κ)
    ⟨inferInstance, L.isRexObject_uliftMonoid.{w, v, u} hq hκ'⟩ R

/-- **Presentably symmetric monoidal quasicategories are commutative algebras.** A `κ`-presentably
symmetric monoidal quasicategory `C` has an associated commutative algebra object of `RexTensor κ`,
in any universe. The underlying object of the algebra is the small model of `C^κ`. -/
theorem exists_isAssociatedAlgebra :
    ∃ R : (commAlgebras (RexTensor.proj.{w, u} κ) : SSet) _⦋0⦌,
      L.IsAssociatedAlgebra.{w, v, u} hq hκ' R ∧
      Nonempty (HomotopyCategory.mk ((commAlgebras.forget (RexTensor.proj.{w, u} κ)).app _ R) ≅
        HomotopyCategory.mk ((RexTensor.underlyingIso.{w, u} κ).hom.app _
          ((SimplicialNerve.vertexEquiv _).symm (rexMk _
            (L.isRexObject_uliftMonoid.{w, v, u} hq hκ'))))) := by
  obtain ⟨R, -, hR, -, -, hR'⟩ := RexTensor.exists_commAlgebra_of_functor.{u, w} hκ'
    ((isSegalDiagram_uliftMonoid_iff.{w, u} _).2 (L.isSegalDiagram hq))
      (L.isRexObject_uliftMonoid.{w, v, u} hq hκ') (L.isMultilinearMonoid.{w, v, u} hq hκ')
        ⟨inferInstance, L.isRexObject_uliftMonoid.{w, v, u} hq hκ'⟩
  exact ⟨R, hR', hR⟩

end SmallCompactMonoid

end SSet
