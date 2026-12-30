/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeTensor
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Tensor
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.DegenerateTransport
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardMap
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationTransport
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonadicTensor
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Fibration
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Monad.ColimitPreservation

/-!
# Base change of modules along maps of algebras

Let `C` be a symmetric monoidal quasicategory whose tensor product preserves realizations in each
variable. The base change functor `Mod_A(C) ⟶ Mod_{A'}(C)` along a map `A ⟶ A'` of commutative
algebras is given by coCartesian transport in the family of all modules. We show that it sends the
free `A`-module on an object to the free `A'`-module on this object, and that it preserves the
colimits which the tensor product of `C` preserves in each variable.

## Main results

* `SSet.moduleFamily.equivalentFunctors_free_transport`: base change preserves free modules.
* `SSet.moduleFamily.preservesColimitsOfShapes_transport`: base change preserves colimits.
* `SSet.modules.exists_adjunction_transport`, `SSet.modules.preservesColimitsOfShapes_transport`:
  the same statements for the family of the symmetric monoidal quasicategories of modules.

## References

* J. Lurie, *Higher Algebra*, §4.5.3.
-/

public section

universe w' u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad SSet.QCat

namespace SSet.moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]
  {A A' : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌} {e : Edge A A'}
  (T : CoCartesianTransport (toAlgebra q) e)
  (hA : (π q (nullShape ⋙ linear.{u})).app _ A = (FinPointed.mk 1).vertex)
  (hA' : (π q (nullShape ⋙ linear.{u})).app _ A' = (FinPointed.mk 1).vertex)
  (he : (π q (nullShape ⋙ linear.{u})).app _ e.edge = (Edge.id (FinPointed.mk 1).vertex).edge)

include he in
/-- **Base change of free modules.** -/
theorem equivalentFunctors_free_transport (c : UnitalCleavage q)
    {F : (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ fiber (toAlgebra q) A}
    (hF : EquivalentFunctors (evalFiber q A (moduleShape_modVertex_eq hA) ≫ F) (freeFiber A c))
    {F' : (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ fiber (toAlgebra q) A'}
    (hF' : EquivalentFunctors (evalFiber q A' (moduleShape_modVertex_eq hA') ≫ F')
      (freeFiber A' c)) : EquivalentFunctors (F ≫ T.functor) F' := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have := coCartesianFibration_restr_nullShape q
  obtain ⟨S⟩ := CoCartesianFibration.exists_transport (restr q nullShape linear.{u}) e
  have hS := S.isCoCartesianPushforward (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at hS
  let ev := evalFiber q A (moduleShape_modVertex_eq hA)
  let ev' := evalFiber q A' (moduleShape_modVertex_eq hA')
  -- The transport of objects without action.
  have h₁ : EquivalentFunctors (S.functor ≫ ev') ev := by
    have h := hS.map (p' := q) (i := evalMod q) (j := π q (nullShape ⋙ linear.{u}))
      (e' := Edge.id (FinPointed.mk 1).vertex) (g' := S.functor ≫ ev')
      ((evalMod_comp q).trans ((markedFamily.restr_ι_assoc _ _ _ _).trans
        (congrArg _ (ihomFamily.restr_π _ _))).symm) (fun _ _ _ h ↦ isCoCartesian_map_evalMod q h)
      he (by rw [Category.assoc, evalFiber_ι])
    refine h.equivalentFunctors ?_
    have h' := (CoCartesianTransport.id q (FinPointed.mk 1).vertex).isCoCartesianPushforward ev
    rw [evalFiber_ι] at h'
    exact (congrArg (IsCoCartesianPushforward q _ _) (Category.comp_id ev)).mp h'
  -- The transport of free modules.
  have h₂ : EquivalentFunctors (freeFiber A c ≫ T.functor) (S.functor ≫ freeFiber A' c) := by
    refine (T.isCoCartesianPushforward (freeFiber A c)).equivalentFunctors ?_
    have h := hS.map (p' := toAlgebra q) (i := (freeAdjunction c).left) (j := 𝟙 _) (e' := e)
      (g' := S.functor ≫ freeFiber A' c)
      ((freeAdjunction c).left_comp.trans (Category.comp_id _).symm)
      (fun _ _ _ h ↦ (freeAdjunction c).isCoCartesian_map (isIso_zigzag_freeAdjunction c) h) rfl
      (by rw [Category.assoc, freeFiber_ι])
    rwa [← freeFiber_ι] at h
  obtain ⟨l, -, hl⟩ :=
    (isCategoricalEquivalence_evalFiber q (moduleShape_modVertex_eq hA)).exists_equivalentFunctors
  have h₃ : EquivalentFunctors (ev ≫ F ≫ T.functor) (ev ≫ F') := by
    have a := (hF.comp_right T.functor).trans (h₂.trans (hF'.symm.comp_left S.functor))
    rw [Category.assoc, ← Category.assoc S.functor] at a
    exact a.trans (h₁.comp_right F')
  have key (g : (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ fiber (toAlgebra q) A') :
      EquivalentFunctors (l ≫ ev ≫ g) g := by
    rw [← Category.assoc]
    exact (hl.comp_right g).trans (.of_eq (Category.id_comp g))
  exact (key _).symm.trans ((h₃.comp_left l).trans (key _))

include hA hA' he in
/-- **Base change preserves colimits.** -/
theorem preservesColimitsOfShapes_transport
    (hr : PreservesTensorColimits (fun _ : PUnit.{1} ↦ simplicialShape.{u}) q)
    (hrC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u})
      (fiber q (FinPointed.mk 1).vertex : SSet))
    {ι : Type w'} {K : ι → SSet.{u}}
    (hC : HasColimitsOfShapes K (fiber q (FinPointed.mk 1).vertex : SSet))
    (hK : PreservesTensorColimits K q) : PreservesColimitsOfShapes K T.functor := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hq := hr.hasFiberwiseRealizations hrC
  have := coCartesianFibration_toAlgebra hq
  have hT : HasFiberwiseRealizations (toAlgebra q) :=
    markedFamily.hasFiberwiseColimits_restr hq _ _ _
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  obtain ⟨F, ⟨adj⟩, hF⟩ := exists_adjunction_underlying A (moduleShape_modVertex_eq hA) c
  obtain ⟨F', ⟨adj'⟩, hF'⟩ := exists_adjunction_underlying A' (moduleShape_modVertex_eq hA') c
  have hB := isBarrBeck_underlying A (moduleShape_modVertex_eq hA) hq
  have hM {ι : Type w'} {K : ι → SSet.{u}} (hK : PreservesTensorColimits K q) :=
    preservesColimitsOfShapes_underlying hA hK c hF
  have hD : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u})
      (fiber (toAlgebra q) A : SSet) := fun _ d ↦ by
    obtain ⟨ψ, hd, hψ, hψr⟩ := hasFiberwiseColimits_iff.1 hT _ (d ≫ (fiber _ _).ι)
      (by rw [Category.assoc, fiber.ι_comp, comp_const])
    refine ⟨fiber.lift ψ _ _ hψr, ?_, isColimitCocone_of_comp_fiber_ι
      (by rwa [fiber.lift_ι])⟩
    rw [← cancel_mono (fiber _ _).ι, Category.assoc, fiber.lift_ι, hd]
  have hFT := equivalentFunctors_free_transport T hA hA' he c hF hF'
  intro i φ hφ
  let T' : fiberModules q A ⟶ fiberModules q A' := ObjectProperty.homMk T.functor
  refine adj.isColimitCocone_comp_of_isBarrBeck hB.isEquivalence_of_map hD
    (adj.preservesColimitsOfShapes_of_isBarrBeck hB hrC
      (preservesColimitsOfShapes_underlying hA hr c hF)) T'
    (fun _ ψ hψ ↦ hT.isColimitCocone_comp_transport T hψ)
    (adj.preservesColimitsOfShapes_of_isBarrBeck hB hC (hM hK) i) (hM hK i)
    ((hFT.preservesColimitsOfShapes_iff K).2 (adj'.preservesColimitsOfShapes_left K) i) hφ

end SSet.moduleFamily

namespace SSet.modules

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]
  {A B : (commAlgebras q : SSet) _⦋0⦌}

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) innerFibration : InnerFibration q :=
  SymmetricMonoidal.toCoCartesianFibration.toInnerFibration

/-- The vertex `(A, n)`, in the form which appears in the fibres of `Mod_A(C)^⊗`. -/
abbrev vertexOver (A : (commAlgebras q : SSet) _⦋0⦌) (n : (nerve FinPointed.{u}) _⦋0⦌) :
    ((commAlgebras q : SSet) ⊗ nerve FinPointed.{u} : SSet) _⦋0⦌ :=
  (CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u}))).app _ n

omit [SymmetricMonoidal q] in
lemma vertexOver_eq (A : (commAlgebras q : SSet) _⦋0⦌) (n : (nerve FinPointed.{u}) _⦋0⦌) :
    vertexOver A n = (A, n) :=
  Prod.ext (congrArg Prod.snd (lift_id_const_app_zero A n)) rfl

omit [SymmetricMonoidal q] in
private lemma app_algebraFamily {n : ℕ}
    (z : ((commAlgebras q : SSet) ⊗ nerve FinPointed.{u} : SSet) _⦋n⦌) :
    (moduleFamily.π q (nullShape ⋙ linear.{u})).app _ ((algebraFamily q).app _ z) =
      (snd _ _ : (commAlgebras q : SSet) ⊗ nerve FinPointed.{u} ⟶ _).app _ z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (algebraFamilyOf_π q _) (op ⦋n⦌)) z

/-- The fibre of the family of all modules over `(A, n)` is the fibre of `Mod_A(C)^⊗` over `n`. -/
noncomputable def fiberIsoOver (A : (commAlgebras q : SSet) _⦋0⦌)
    (n : (nerve FinPointed.{u}) _⦋0⦌) :
    (fiber (modulesOver.π A) n : SSet) ≅ fiber (π q) (vertexOver A n) :=
  fiber.isoOfIsPullback (modulesOver.isPullback_ι A) n

omit [SymmetricMonoidal q] in
@[reassoc]
lemma fiberIsoOver_hom_ι (n : (nerve FinPointed.{u}) _⦋0⦌) :
    (fiberIsoOver A n).hom ≫ (fiber (π q) (vertexOver A n)).ι =
      (fiber (modulesOver.π A) n).ι ≫ modulesOver.ι A :=
  fiber.isoOfIsPullback_hom_ι _ _

omit [SymmetricMonoidal q] in
lemma fiberIsoOver_hom_app_coe {n : (nerve FinPointed.{u}) _⦋0⦌}
    (z : (fiber (modulesOver.π A) n : SSet) _⦋0⦌) :
    ((fiberIsoOver A n).hom.app _ z).val = (modulesOver.ι A).app _ z.val :=
  congrArg (fun f ↦ f.app (op ⦋0⦌) z) (fiberIsoOver_hom_ι (A := A) n)

omit [SymmetricMonoidal q] in
private lemma fiberIsoOver_hom_comp (n : (nerve FinPointed.{u}) _⦋0⦌) :
    (fiberIsoOver A n).hom ≫ (fiber.isoOfIsPullback (isPullback q) (vertexOver A n)).hom =
      (modulesOver.fiberIso A n).hom := by
  rw [← cancel_mono (fiber _ _).ι]
  refine (Category.assoc _ _ _).trans (.trans ?_ (modulesOver.fiberIso_hom_ι A n).symm)
  rw [fiber.isoOfIsPullback_hom_ι, fiberIsoOver_hom_ι_assoc]

variable {e : Edge (X := (commAlgebras q : SSet) ⊗ nerve FinPointed.{u})
    (vertexOver A (FinPointed.mk 1).vertex) (vertexOver B (FinPointed.mk 1).vertex)}
  (T : CoCartesianTransport (π q) e)
  (he : (snd _ _ : (commAlgebras q : SSet) ⊗ nerve FinPointed.{u} ⟶ _).app _ e.edge =
    (Edge.id (FinPointed.mk 1).vertex).edge)

private lemma isCategoricalEquivalence_isoOfIsPullback (hq : HasFiberwiseRealizations q) (b) :
    have := coCartesianFibration_π hq
    IsCategoricalEquivalence (X := ⟨fiber (π q) b, inferInstance⟩) (Y := fiberModules q _)
      (ObjectProperty.homMk (fiber.isoOfIsPullback (isPullback q) b).hom) := by
  have := coCartesianFibration_π hq
  let i := fiber.isoOfIsPullback (isPullback q) b
  let j : (⟨fiber (π q) b, inferInstance⟩ : QCat.{u}) ⟶ fiberModules q _ :=
    ObjectProperty.homMk i.hom
  have : IsIso j := ⟨ObjectProperty.homMk i.inv, ObjectProperty.hom_ext _ i.hom_inv_id,
    ObjectProperty.hom_ext _ i.inv_hom_id⟩
  exact .of_isIso j

variable (A) in
private lemma exists_free_fiberIso (c : UnitalCleavage q)
    [Quasicategory (fiber (modulesOver.π A) (FinPointed.mk 1).vertex : SSet)] :
    ∃ F : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{u}) ⟶
        ⟨fiber (modulesOver.π A) (FinPointed.mk 1).vertex, inferInstance⟩,
      Nonempty (Bicategory.Adjunction F (ObjectProperty.homMk (modulesOver.forget A))) ∧
      EquivalentFunctors (evalFiber q _ (moduleShape_modVertex_eq (app_algebraFamily _)) ≫
        F.hom ≫ (modulesOver.fiberIso A _).hom) (freeFiber _ c) := by
  let n : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
  let D : QCat.{u} := ⟨fiber (modulesOver.π A) n, inferInstance⟩
  let i := modulesOver.fiberIso A n
  let j : D ⟶ fiberModules q ((modulesOver.base A).app _ n) := ObjectProperty.homMk i.hom
  have hj : IsIso j := ⟨ObjectProperty.homMk i.inv, ObjectProperty.hom_ext _ i.hom_inv_id,
    ObjectProperty.hom_ext _ i.inv_hom_id⟩
  obtain ⟨F, ⟨adj⟩, hF⟩ := exists_adjunction_underlying _ (modulesOver.moduleShape_base A n) c
  obtain ⟨L, ⟨aL⟩, hL⟩ := exists_adjoint_inverse (IsCategoricalEquivalence.of_isIso j)
  have hL₁ : EquivalentFunctors i.inv L.hom := by
    have h := hL.comp_left i.inv
    rw [Category.comp_id] at h
    refine h.symm.trans (.of_eq ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.hom) i.inv_hom_id).trans
      (Category.id_comp _))
  have hL₂ : EquivalentFunctors (L.hom ≫ i.hom) (𝟙 _) :=
    (hL₁.symm.comp_right i.hom).trans (.of_eq i.inv_hom_id)
  refine ⟨F ≫ L, ⟨?_⟩, .trans ?_ hF⟩
  · have hf : (ObjectProperty.homMk (modulesOver.forget A) : D ⟶ ⟨fiber q n, inferInstance⟩) =
        j ≫ ObjectProperty.homMk (underlying q _ (modulesOver.moduleShape_base A n)) :=
      ObjectProperty.hom_ext _ (modulesOver.forget_eq A)
    exact cast (congrArg _ hf.symm) (adj.comp aL)
  have h := (hL₂.comp_left F.hom).comp_left
    (evalFiber q _ (modulesOver.moduleShape_base A n))
  rw [Category.comp_id] at h
  exact .trans (.of_eq (congrArg (_ ≫ ·) (Category.assoc _ _ _))) h

private lemma exists_transport (hq : HasFiberwiseRealizations q) :
    ∃ T' : CoCartesianTransport (toAlgebra q) (e.map (algebraFamily q)),
      EquivalentFunctors (T.functor ≫ (fiber.isoOfIsPullback (isPullback q) _).hom)
        ((fiber.isoOfIsPullback (isPullback q) _).hom ≫ T'.functor) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_toAlgebra hq
  obtain ⟨T'⟩ := CoCartesianFibration.exists_transport (toAlgebra q) (e.map (algebraFamily q))
  refine ⟨T', ?_⟩
  rw [← CoCartesianTransport.baseChange_functor_hom]
  have h := T.isCoCartesianPushforward (𝟙 _)
  have h' := (T'.baseChange (isPullback q)).isCoCartesianPushforward (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h h'
  have := coCartesianFibration_π hq
  exact (h.equivalentFunctors h').comp_right _

include he in
/-- **Base change preserves colimits.** -/
theorem preservesColimitsOfShapes_transport
    (hr : PreservesTensorColimits (fun _ : PUnit.{1} ↦ simplicialShape.{u}) q)
    (hrC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u})
      (fiber q (FinPointed.mk 1).vertex : SSet))
    {ι : Type w'} {K : ι → SSet.{u}}
    (hC : HasColimitsOfShapes K (fiber q (FinPointed.mk 1).vertex : SSet))
    (hK : PreservesTensorColimits K q) : PreservesColimitsOfShapes K T.functor := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hq := hr.hasFiberwiseRealizations hrC
  have := coCartesianFibration_π hq
  obtain ⟨T', hT'⟩ := exists_transport T hq
  have h := moduleFamily.preservesColimitsOfShapes_transport T' (app_algebraFamily _)
    (app_algebraFamily _) (by
      rw [Edge.map_edge]
      exact (app_algebraFamily e.edge).trans he) hr hrC hC hK
  refine .of_comp_right (Y := ⟨fiber (π q) _, inferInstance⟩) (Z := fiberModules q _)
    (isCategoricalEquivalence_isoOfIsPullback hq _) ((hT'.preservesColimitsOfShapes_iff K).2 ?_)
  exact fun i φ hφ ↦ (congrArg IsColimitCocone (Category.assoc _ _ _)).mp
    (h i _ ((isCategoricalEquivalence_isoOfIsPullback hq _).preservesColimitsOfShapes K i φ hφ))

include he in
/-- **Base change of free modules.** -/
theorem exists_adjunction_transport (hq : HasFiberwiseRealizations q)
    [Quasicategory (fiber (modulesOver.π A) (FinPointed.mk 1).vertex : SSet)]
    [Quasicategory (fiber (modulesOver.π B) (FinPointed.mk 1).vertex : SSet)] :
    ∃ (F : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{u}) ⟶
        ⟨fiber (modulesOver.π A) (FinPointed.mk 1).vertex, inferInstance⟩)
      (F' : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{u}) ⟶
        ⟨fiber (modulesOver.π B) (FinPointed.mk 1).vertex, inferInstance⟩),
      Nonempty (Bicategory.Adjunction F (ObjectProperty.homMk (modulesOver.forget A))) ∧
      Nonempty (Bicategory.Adjunction F' (ObjectProperty.homMk (modulesOver.forget B))) ∧
      EquivalentFunctors (F.hom ≫ (fiberIsoOver A _).hom ≫ T.functor)
        (F'.hom ≫ (fiberIsoOver B _).hom) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_π hq
  obtain ⟨T', hT'⟩ := exists_transport T hq
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  obtain ⟨F, hF, hFc⟩ := exists_free_fiberIso A c
  obtain ⟨F', hF', hFc'⟩ := exists_free_fiberIso B c
  refine ⟨F, F', hF, hF', ?_⟩
  have h := equivalentFunctors_free_transport T' (app_algebraFamily _)
    (app_algebraFamily _) (by
      rw [Edge.map_edge]
      exact (app_algebraFamily e.edge).trans he) c hFc hFc'
  let j := (fiber.isoOfIsPullback (isPullback q) (vertexOver B (FinPointed.mk 1).vertex))
  have h' : EquivalentFunctors ((F.hom ≫ (fiberIsoOver A _).hom ≫ T.functor) ≫ j.hom)
      ((F'.hom ≫ (fiberIsoOver B _).hom) ≫ j.hom) := by
    rw [Category.assoc, Category.assoc, Category.assoc, fiberIsoOver_hom_comp]
    refine .trans ?_ h
    refine ((hT'.comp_left (fiberIsoOver A _).hom).comp_left F.hom).trans (.of_eq ?_)
    rw [Category.assoc, ← fiberIsoOver_hom_comp, Category.assoc]
  have h'' := h'.comp_right j.inv
  rwa [Category.assoc, Category.assoc _ j.hom, j.hom_inv_id, Category.comp_id,
    Category.comp_id] at h''

end SSet.modules
