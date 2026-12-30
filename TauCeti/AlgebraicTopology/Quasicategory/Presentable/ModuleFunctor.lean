/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorSubfamily
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ModuleBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidalAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorDescent
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardMap
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorColimits

/-!
# The functor which sends a commutative algebra to its quasicategory of modules

Let `κ` be an uncountable regular cardinal and let `C` be a `κ`-presentably symmetric monoidal
quasicategory. For a commutative algebra `A` of `C`, the symmetric monoidal quasicategory
`Mod_A(C)^⊗` is `κ`-presentably symmetric monoidal, so that its `κ`-compact objects form a
commutative algebra in the symmetric monoidal quasicategory `Rex_κ ≃ Pr^L_κ`. We show that this
commutative algebra is functorial in `A`: the `κ`-compact modules over all commutative algebras form
a family of symmetric monoidal quasicategories over `CAlg(C)`, whose transition functors are given
by base change and preserve `κ`-small colimits. By straightening, this family is classified by a
functor `CAlg(C) ⟶ CAlg(Pr^L_κ)`.

## Main definitions

* `SSet.modules.proj q`: the family of the symmetric monoidal quasicategories of modules.
* `SSet.compactModules κ q`: the family of the `κ`-compact modules.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.isTensorFamily_compactModules`
* `SSet.IsCardinalPresentablyMonoidal.exists_isClassifiedBy_compactModules`: the functor
  `A ↦ Mod_A(C)` with values in the commutative algebras of `Pr^L_κ`.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.8.5.11 and Corollary 4.8.5.21.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.InfinityOperad SSet.SymmetricMonoidal

namespace SSet

section

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The family of the symmetric monoidal quasicategories of modules, over the product of `N(Fin_*)`
and the quasicategory of commutative algebras. -/
noncomputable def modules.proj : modules q ⟶ nerve FinPointed.{u} ⊗ (commAlgebras q : SSet) :=
  modules.π q ≫ (β_ _ _).hom

variable {q} in
/-- The members of the family of the quasicategories of modules. -/
lemma modulesOver.isPullback_proj (A : (commAlgebras q : SSet) _⦋0⦌) :
    IsPullback (modulesOver.ι A) (modulesOver.π A) (modules.proj q)
      (CartesianMonoidalCategory.lift (𝟙 _) (const A)) := by
  have h : IsPullback (CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})))
      (𝟙 _) (β_ (commAlgebras q : SSet) (nerve FinPointed.{u})).hom
        (CartesianMonoidalCategory.lift (𝟙 _) (const A)) :=
    .of_vert_isIso ⟨by rw [lift_braiding_hom, Category.id_comp]⟩
  have h' := (modulesOver.isPullback_ι A).paste_vert h
  rwa [Category.comp_id] at h'

private lemma modules.isPullback_id : IsPullback (𝟙 (modules q)) (modules.proj q) (modules.π q)
    (β_ (commAlgebras q : SSet) (nerve FinPointed.{u})).inv :=
  .of_horiz_isIso ⟨by rw [modules.proj, Category.id_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]⟩

end

section

variable {X : SSet.{max (w + 1) v}} (κ : Cardinal.{w})
  (q : X ⟶ nerve FinPointed.{max (w + 1) v})

/-- The family of the `κ`-compact modules over all commutative algebras. -/
noncomputable def compactModules : (modules q).Subcomplex :=
  fullSubfamily (fun A ↦ modulesOver.ι A) (fun A ↦ modulesOver.π A)
    fun _ x ↦ IsCardinalCompact x κ

/-- The family of the symmetric monoidal quasicategories of `κ`-compact modules. -/
noncomputable def compactModules.proj :
    (compactModules κ q : SSet) ⟶ nerve FinPointed.{max (w + 1) v} ⊗ (commAlgebras q : SSet) :=
  (compactModules κ q).ι ≫ modules.proj q

variable {κ q}

namespace IsCardinalPresentablyMonoidal

variable (hq : IsCardinalPresentablyMonoidal κ q)
include hq

theorem coCartesianFibration_modules : CoCartesianFibration (modules.proj q) := by
  have := hq.symmetricMonoidal
  have : HasColimitsOfSize.{w, max (w + 1) v} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    hq.hasColimitsOfSize
  have := modules.coCartesianFibration_π
    (hq.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, max (w + 1) v})
  exact .of_isPullback (modules.isPullback_id q)

private lemma preservesColimitsOfShapes_transport_of_eq
    {x y : ((commAlgebras q : SSet) ⊗ nerve FinPointed.{max (w + 1) v} : SSet) _⦋0⦌}
    {A B : (commAlgebras q : SSet) _⦋0⦌} {e : Edge x y}
    (T : CoCartesianTransport (modules.π q) e)
    (hx : x = modules.vertexOver A (FinPointed.mk 1).vertex)
    (hy : y = modules.vertexOver B (FinPointed.mk 1).vertex)
    (he : (snd _ _ : (commAlgebras q : SSet) ⊗ nerve FinPointed.{max (w + 1) v} ⟶ _).app _
      e.edge = (Edge.id (FinPointed.mk 1).vertex).edge) :
    PreservesColimitsOfShapes smallShape.{w, max (w + 1) v} T.functor := by
  subst hx hy
  exact hq.preservesColimitsOfShapes_transport T he

/-- Transport of modules in the direction of `CAlg(C)` preserves small colimits. -/
private lemma preservesColimitsOfShapes_transport_proj
    {x y : (nerve FinPointed.{max (w + 1) v} ⊗ (commAlgebras q : SSet) : SSet) _⦋0⦌}
    {A B : (commAlgebras q : SSet) _⦋0⦌} (hx : x = ((FinPointed.mk 1).vertex, A))
    (hy : y = ((FinPointed.mk 1).vertex, B)) (e : Edge x y)
    (he : (fst _ _ : nerve FinPointed.{max (w + 1) v} ⊗ (commAlgebras q : SSet) ⟶ _).app _
      e.edge = (Edge.id (FinPointed.mk 1).vertex).edge)
    (F : CoCartesianTransport (modules.proj q) e) :
    PreservesColimitsOfShapes smallShape.{w, max (w + 1) v} F.functor := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration (modules.proj q) := hq.coCartesianFibration_modules
  obtain ⟨T⟩ : Nonempty (CoCartesianTransport (modules.π q)
      (e.map (β_ (commAlgebras q : SSet) (nerve FinPointed.{max (w + 1) v})).inv)) := by
    have := modules.coCartesianFibration_π (q := q) (by
      have : HasColimitsOfSize.{w, max (w + 1) v} (fiber q (FinPointed.mk 1).vertex : SSet) :=
        hq.hasColimitsOfSize
      exact hq.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, max (w + 1) v})
    exact CoCartesianFibration.exists_transport _ _
  have hT := hq.preservesColimitsOfShapes_transport_of_eq T
    ((congrArg _ hx).trans (modules.vertexOver_eq A _).symm)
    ((congrArg _ hy).trans (modules.vertexOver_eq B _).symm) he
  have h := F.isCoCartesianPushforward (𝟙 _)
  have h' := (T.baseChange (modules.isPullback_id q)).isCoCartesianPushforward (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h h'
  refine ((h.equivalentFunctors h').preservesColimitsOfShapes_iff _).2 fun i φ hφ ↦ ?_
  rw [CoCartesianTransport.baseChange_functor, ← Category.assoc, ← Category.assoc,
    isColimitCocone_comp_iff_of_isIso]
  exact hT i _ ((isColimitCocone_comp_iff_of_isIso φ _).2 hφ)

/-- Transport of modules in the direction of `CAlg(C)` preserves compact objects. -/
private lemma isCardinalCompact_of_isCoCartesian (hκ' : Cardinal.aleph0 < κ)
    {A B : (commAlgebras q : SSet) _⦋0⦌}
    (y : (fiber (modulesOver.π A) (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (y' : (fiber (modulesOver.π B) (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (g : Edge ((modulesOver.ι A).app _ y.val) ((modulesOver.ι B).app _ y'.val))
    (hg : g.IsCoCartesian (modules.proj q))
    (he : (fst _ _ : nerve FinPointed.{max (w + 1) v} ⊗ (commAlgebras q : SSet) ⟶ _).app _
      (g.map (modules.proj q)).edge = (Edge.id (FinPointed.mk 1).vertex).edge)
    (hy : IsCardinalCompact y κ) : IsCardinalCompact y' κ := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration (modules.proj q) := hq.coCartesianFibration_modules
  have : HasColimitsOfSize.{w, max (w + 1) v} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    hq.hasColimitsOfSize
  have := modules.coCartesianFibration_π
    (hq.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, max (w + 1) v})
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hc.toInnerFibration
  have (C : (commAlgebras q : SSet) _⦋0⦌) : InnerFibration (modulesOver.π C) :=
    (hq.modulesOver hκ' C).innerFibration
  have : (commAlgebras q : SSet).Quasicategory := inferInstance
  let x₁ := (modules.fiberIsoOver A _).hom.app _ y
  let x₂ := (modules.fiberIsoOver B _).hom.app _ y'
  let g' : Edge x₁.val x₂.val :=
    .mk g.edge (g.src_eq.trans (modules.fiberIsoOver_hom_app_coe y).symm)
      (g.tgt_eq.trans (modules.fiberIsoOver_hom_app_coe y').symm)
  have hg' : g'.IsCoCartesian (modules.π q) :=
    ((Edge.isCoCartesian_iff_map_of_isPullback (modules.isPullback_id q) g).1 hg).of_edge_eq rfl
  let e : Edge (modules.vertexOver A (FinPointed.mk 1).vertex)
      (modules.vertexOver B (FinPointed.mk 1).vertex) :=
    .mk (g'.map (modules.π q)).edge ((g'.map _).src_eq.trans (fiber.app_coe_obj₀ _ x₁))
      ((g'.map _).tgt_eq.trans (fiber.app_coe_obj₀ _ x₂))
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport (modules.π q) e
  obtain ⟨f, hf, hfe, -⟩ := T.exists_isCoCartesian x₁
  obtain ⟨a, ha, -⟩ := hf.exists_isEquivalence hg' ((Edge.map_edge _ _).symm.trans hfe).symm
  have h := hq.isCardinalCompact_transport T he hκ' hy
  have h' := (ha.map (modules.fiberIsoOver B _).inv).isCardinalCompact_iff.1 h
  exact (congrArg (IsCardinalCompact · κ) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (modules.fiberIsoOver B _).hom_inv_id (op ⦋0⦌)) y')).mp h'

lemma preservesColimitsOfShapes_compact_ι :
    PreservesColimitsOfShapes (RexTensor.shape.{w, max (w + 1) v} κ)
      ((fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory
        fun x ↦ IsCardinalCompact x κ).ι := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  let C : SSet.{max (w + 1) v} := fiber q (FinPointed.mk 1).vertex
  have : HasColimitsOfSize.{w, max (w + 1) v} C := hq.hasColimitsOfSize
  have : IsCardinalAccessible C κ := hq.isCardinalAccessible
  have : HasCardinalSmallColimits C κ := .of_hasColimitsOfSize.{w, max (w + 1) v} _ _
  have h := (RexTensor.isCardinalShapeFamily_shape.{w, max (w + 1) v} κ).preservesColimitsOfShapes
    (IsCardinalAccessible.preservesCardinalSmallColimits_compactObjects_ι C κ)
  rw [compactObjects_eq] at h
  exact h

/-- **The family of the compact modules.** -/
theorem isTensorFamily_compactModules (hκ' : Cardinal.aleph0 < κ) :
    IsTensorFamily (RexTensor.shape.{w, max (w + 1) v} κ) (compactModules.proj κ q) := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : (nerve FinPointed.{max (w + 1) v}).Quasicategory := inferInstance
  have : CoCartesianFibration (modules.proj q) := hq.coCartesianFibration_modules
  have hs (A : (commAlgebras q : SSet) _⦋0⦌) := hq.modulesOver hκ' A
  have (A : (commAlgebras q : SSet) _⦋0⦌) : CoCartesianFibration (modulesOver.π A) :=
    .of_isPullback (modulesOver.isPullback_proj A)
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, max (w + 1) v} κ
  refine fullSubfamily.isTensorFamily _ (fun A ↦ modulesOver.isPullback_proj A)
    (fun A ↦ (hs A).isTensorClosed)
    (fun A B y y' g hg he hy ↦ hq.isCardinalCompact_of_isCoCartesian hκ' y y' g hg he hy)
    (fun A ↦ isClosedUnderEquivalences_isCardinalCompact')
    (fun A ↦ (hs A).preservesColimitsOfShapes_compact_ι) (fun A ↦ (hs A).symmetricMonoidal)
    (fun A ↦ (hs A).preservesTensorColimits.of_smallShape hK) fun {x y} e he F ↦ ?_
  have hx : x.1 = (FinPointed.mk 1).vertex := by
    refine (congrArg Prod.fst e.src_eq).symm.trans ?_
    exact (congrArg (SimplicialObject.δ (nerve FinPointed.{max (w + 1) v}) 1) he).trans
      (Edge.id _).src_eq
  have hy : y.1 = (FinPointed.mk 1).vertex := by
    refine (congrArg Prod.fst e.tgt_eq).symm.trans ?_
    exact (congrArg (SimplicialObject.δ (nerve FinPointed.{max (w + 1) v}) 0) he).trans
      (Edge.id _).tgt_eq
  have h := hq.preservesColimitsOfShapes_transport_proj (A := x.2) (B := y.2)
    (Prod.ext hx rfl) (Prod.ext hy rfl) e he F
  have := (preservesColimitsOfShapes_smallShape_iff _).1 h
  exact hK.preservesColimitsOfShapes
    (PreservesCardinalSmallColimits.of_preservesColimitsOfSize.{w, max (w + 1) v} _ κ)

/-- The underlying quasicategories of the family of the compact modules. -/
theorem isRexObject_compactModules (hκ' : Cardinal.aleph0 < κ)
    (A : (commAlgebras q : SSet) _⦋0⦌) :
    have := (hq.isTensorFamily_compactModules hκ').coCartesianFibration
    IsRexObject κ ⟨fiber (compactModules.proj κ q) ((FinPointed.mk 1).vertex, A),
      inferInstance⟩ := by
  have := (hq.isTensorFamily_compactModules hκ').coCartesianFibration
  have hA := hq.modulesOver hκ' A
  have := hA.innerFibration_compactOperators
  obtain ⟨b, -, sq⟩ := fullSubfamily.exists_isPullback
    (fun (A : (commAlgebras q : SSet) _⦋0⦌) x ↦ IsCardinalCompact x κ)
    (fun A ↦ modulesOver.isPullback_proj A) A
  let i := fiber.isoOfIsPullbackOfEq sq (lift_id_const_app_zero A (FinPointed.mk 1).vertex)
  let F : (⟨fiber (compactModules.proj κ q) ((FinPointed.mk 1).vertex, A), inferInstance⟩ :
      QCat.{max (w + 1) v}) ⟶
        ⟨fiber (compactOperators κ (modulesOver.π A)) (FinPointed.mk 1).vertex, inferInstance⟩ :=
    ObjectProperty.homMk i.inv
  have : IsIso F := ⟨ObjectProperty.homMk i.hom, ObjectProperty.hom_ext _ i.inv_hom_id,
    ObjectProperty.hom_ext _ i.hom_inv_id⟩
  exact .of_isCategoricalEquivalence (.of_isIso F) hA.isRexObject_compactOperators

/-- **The functor `A ↦ Mod_A(C)`.** Let `κ` be an uncountable cardinal and let `C` be a
`κ`-presentably symmetric monoidal quasicategory. There is a functor from the quasicategory of
commutative algebras in `C` to the quasicategory of commutative algebras in `Rex_κ ≃ Pr^L_κ` which
classifies the family of the symmetric monoidal quasicategories of `κ`-compact modules. -/
theorem exists_isClassifiedBy_compactModules (hκ' : Cardinal.aleph0 < κ) :
    have := hq.innerFibration
    have hF := hq.isTensorFamily_compactModules hκ'
    have := hF.coCartesianFibration
    ∃ Ψ, hF.IsClassifiedBy (hq.isRexObject_compactModules hκ') Ψ := by
  have := hq.innerFibration
  have hF := hq.isTensorFamily_compactModules hκ'
  have := hF.coCartesianFibration
  exact hF.exists_isClassifiedBy _ hκ'

end IsCardinalPresentablyMonoidal

end

end SSet
