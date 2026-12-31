/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.ClassifyingMap
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.UnderlyingDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.UnderlyingFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFreeMaps
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorEvaluation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableTensorInclusion
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PreservingMorphisms
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorColimits
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection

/-!
# The compact objects of a strict family of presentable quasicategories

Let `S` be a strict family of `κ`-presentable symmetric monoidal quasicategories over a simplicial
set `K`, whose tensor products and transition functors preserve `κ`-compact objects. The
`κ`-compact objects of the members form a strict diagram of essentially small quasicategories with
`κ`-small colimits, indexed by the simplices of `K`. We show that this diagram is the composite of
the classifying map of `S` with the functor which sends a commutative algebra to its underlying
quasicategory.

## Main definitions

* `SSet.PresentableFamily.compactDiagram`: the strict diagram of the compact objects.

## Main results

* `SSet.PresentableFamily.IsClassifiedBy.equivalentFunctors_compactDiagram`: it is the composite of
  the classifying map with evaluation at `⟨1⟩`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet.PresentableFamily

open QCat MultilinearOperators TauCeti.SSet

attribute [local instance] uliftCategory

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} {S : PresentableFamily κ K}

/-- The underlying quasicategory of a member of the family. -/
abbrev member (S : PresentableFamily κ K) (t : SimplexIndex K) : QCat.{w + 1} :=
  ⟨S.functor.obj (.mk 1, t), inferInstance⟩

/-- The transition functors of the family. -/
abbrev transition (S : PresentableFamily κ K) {t t' : SimplexIndex K} (f : t ⟶ t') :
    S.member t ⟶ S.member t' :=
  ObjectProperty.homMk (monoidFamily.transition S.functor f)

lemma cardinalPresentableObjects_member (t : SimplexIndex K) :
    cardinalPresentableObjects.{w, w + 1} κ (S.member t) :=
  (S.presentable t).choose_spec

lemma monoidFamily_proj_mk_one (S : PresentableFamily κ K) (t : SimplexIndex K) (i : Fin 1) :
    (monoidFamily S.functor).proj (.mk 1, t) i = 𝟙 _ := by
  have h : FinPointed.ρ (n := .mk.{w + 1} 1) i = 𝟙 _ := by
    rw [Subsingleton.elim i 0]
    refine FinPointed.hom_ext fun j ↦ ?_
    rw [FinPointed.ρ_toFun]
    fin_cases j <;> rfl
  exact (congrArg (fun g ↦ S.functor.map (g ×ₘ 𝟙 t)) h).trans (S.functor.map_id _)

lemma PreservesCompactObjects.preservesCompactObjects_transition (hS : S.PreservesCompactObjects)
    {t t' : SimplexIndex K} (f : t ⟶ t') :
    QCat.PreservesCompactObjects (S.transition f) κ := by
  intro x hx
  have := hS (l := (.mk 1, t)) (l' := (.mk 1, t')) (𝟙 _ ×ₘ f) x
    (fun i ↦ (congrArg (fun g ↦ IsCardinalCompact (g.app (op ⦋0⦌) x) κ)
      (S.monoidFamily_proj_mk_one t i)).mpr hx) (0 : Fin 1)
  exact (congrArg (fun g ↦ IsCardinalCompact ((S.functor.map (𝟙 (.mk 1) ×ₘ f) ≫ g).app (op ⦋0⦌) x)
    κ) (S.monoidFamily_proj_mk_one t' 0)).mp this

lemma PreservesCompactObjects.preservesCardinalSmallColimits (hS : S.PreservesCompactObjects)
    {t t' : SimplexIndex K} (f : t ⟶ t') :
    preservesCardinalSmallColimits.{w} κ (compactPartMap (S.transition f)
      (hS.preservesCompactObjects_transition f)) := by
  have := (S.cardinalPresentableObjects_member t).1
  have := (S.cardinalPresentableObjects_member t).2
  have := (S.cardinalPresentableObjects_member t').1
  have := (S.cardinalPresentableObjects_member t').2
  have h : PreservesColimitsOfSize.{w, w + 1} (S.transition f).hom :=
    (preservesColimitsOfShapes_smallShape_iff _).1
      (S.isMultilinearFamily.preservesColimitsOfShapes f)
  have := PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, w + 1}
    (S.transition f).hom κ
  exact (preservesColimitsAndCompactObjects_iff.{w, w + 1} _ _ (compactPartMap_ι _ _)).1
    ⟨(preservesSmallColimits_iff.{w, w + 1} _).2 h, hS.preservesCompactObjects_transition f⟩

/-- **The strict diagram of the `κ`-compact objects** of the members of a family. -/
@[expose]
noncomputable def compactDiagram (hS : S.PreservesCompactObjects) :
    SimplexIndex K ⥤ RexSimplicial.{w, w + 1} κ where
  obj t := rexMk (compactPart (S.member t) κ)
    (S.cardinalPresentableObjects_member t).isRexObject_compactPart
  map f := CatInftyΔ.homMk _ _ _ _ (compactPartMap (S.transition f)
    (hS.preservesCompactObjects_transition f)) (hS.preservesCardinalSmallColimits f)
  map_id t := by
    refine ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
      (ObjectProperty.hom_ext _ (InducedCategory.hom_ext ?_)))
    refine congrArg (·.hom) (compactPart_hom_ext (f := compactPartMap (S.transition (𝟙 t))
      (hS.preservesCompactObjects_transition (𝟙 t))) (g := 𝟙 _) ?_)
    refine (compactPartMap_ι _ _).trans (.trans ?_ (Category.id_comp _).symm)
    exact ObjectProperty.hom_ext _ (congrArg (_ ≫ ·) (S.functor.map_id _))
  map_comp {t t' t''} f g := by
    refine ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
      (ObjectProperty.hom_ext _ (InducedCategory.hom_ext ?_)))
    refine congrArg (·.hom) (compactPart_hom_ext (f := compactPartMap (S.transition (f ≫ g))
      (hS.preservesCompactObjects_transition (f ≫ g))) (g := compactPartMap (S.transition f)
      (hS.preservesCompactObjects_transition f) ≫ compactPartMap (S.transition g)
      (hS.preservesCompactObjects_transition g)) ?_)
    have h : S.transition (f ≫ g) = S.transition f ≫ S.transition g :=
      ObjectProperty.hom_ext _ ((congrArg S.functor.map (Prod.ext rfl rfl)).trans
        (S.functor.map_comp (𝟙 (FinPointed.mk 1) ×ₘ f) (𝟙 _ ×ₘ g)))
    refine (compactPartMap_ι _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine .trans ?_ (Category.assoc _ _ _).symm
    refine .trans ?_ (congrArg (_ ≫ ·) (compactPartMap_ι _ _)).symm
    refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ _) (compactPartMap_ι _ _).symm

variable {T : Type (w + 2)} [SmallCategory T] 

private lemma PreservesCompactObjects.preserving_underlyingMap (hS : S.PreservesCompactObjects)
    {t t' : SimplexIndex K} (f : t ⟶ t') :
    (PresentableTensor.compactRestriction.{w, w + 1} κ).preserving
      (IsMultilinearFamily.underlyingMap S.isMultilinearFamily S.presentable f) := by
  refine (PresentableTensor.preserving_iff_forall_isCardinalCompact _).2 fun j y hy ↦ ?_
  have h := IsMultilinearFamily.ihomObj₀Equiv_underlyingMap S.isMultilinearFamily S.presentable f j
  refine (congrArg (fun g ↦ IsCardinalCompact (g.app (op ⦋0⦌) y) κ) h).mpr ?_
  exact hS.preservesCompactObjects_transition f _ (hy ⟨j, rfl⟩)

/-- The strict diagram of the underlying quasicategories, with functors which preserve
`κ`-compact objects. -/
private noncomputable def preservingDiagram (hS : S.PreservesCompactObjects)
    (E : T ⥤ ULift.{w + 2} (SimplexIndex K)) :
    T ⥤ WideSubcategory (PresentableTensor.compactRestriction.{w, w + 1} κ).preserving where
  obj t := ⟨IsMultilinearFamily.underlyingObj S.presentable (E.obj t).down⟩
  map f := ⟨IsMultilinearFamily.underlyingMap S.isMultilinearFamily S.presentable (E.map f),
    hS.preserving_underlyingMap (E.map f)⟩
  map_id t := WideSubcategory.hom_ext _
    ((IsMultilinearFamily.underlying S.isMultilinearFamily S.presentable E).map_id t)
  map_comp f g := WideSubcategory.hom_ext _
    ((IsMultilinearFamily.underlying S.isMultilinearFamily S.presentable E).map_comp f g)

private lemma preservingDiagram_comp_ι (hS : S.PreservesCompactObjects)
    (E : T ⥤ ULift.{w + 2} (SimplexIndex K)) :
    nerveToSimplicialNerve (preservingDiagram hS E) ≫ PresentableTensor.ι κ =
      nerveToSimplicialNerve
        (IsMultilinearFamily.underlying S.isMultilinearFamily S.presentable E) := by
  refine (nerveToSimplicialNerve_comp_simplicialNerveMap _ _).trans (congrArg _ ?_)
  exact CategoryTheory.Functor.hext (fun j ↦ rfl) fun i j f ↦ heq_of_eq ((Equiv.symm_apply_eq _).2
    (WideSubcategory.eHomEquiv_ι ((preservingDiagram hS E).map f)))

private lemma preservingDiagram_comp_toRexTensor (hS : S.PreservesCompactObjects)
    (E : T ⥤ ULift.{w + 2} (SimplexIndex K)) :
    nerveToSimplicialNerve (preservingDiagram hS E) ≫ PresentableTensor.toRexTensor κ =
      nerveToSimplicialNerve (E ⋙ ULift.downFunctor ⋙ compactDiagram hS) ≫
        simplicialNerveMap (RexTensor.singleFunctor κ) := by
  refine (nerveToSimplicialNerve_comp_simplicialNerveMap _ _).trans
    (.trans (congrArg _ ?_) (nerveToSimplicialNerve_comp_simplicialNerveMap _ _).symm)
  refine CategoryTheory.Functor.hext (fun j ↦ rfl) fun i j f ↦ heq_of_eq ?_
  let A := (preservingDiagram hS E).obj i
  let B := (preservingDiagram hS E).obj j
  let F := RexTensor.singleFunctor κ
  let g : i ⟶ j := f
  let h := (compactDiagram hS).map (E.map g)
  refine (eHomEquiv SSet (C := MultilinearOperators (RexTensor.shape.{w, w + 1} κ)
    (RexTensor.objects.{w, w + 1} κ))).injective ?_
  refine (eHomEquiv_underlyingFunctor_map (PresentableTensor.compactRestriction κ).restriction
    ((preservingDiagram hS E).map g)).trans (.trans ?_ (eHomEquiv_underlyingFunctor_map F h).symm)
  refine (SSet.unitHomEquiv _).injective ?_
  let x := SSet.unitHomEquiv _ (eHomEquiv SSet ((preservingDiagram hS E).map g))
  let z := SSet.unitHomEquiv _ (eHomEquiv SSet h)
  have hx : x.val = IsMultilinearFamily.underlyingMap S.isMultilinearFamily S.presentable
      (E.map g) := by
    refine Eq.trans ?_ (homEquiv'_apply _)
    exact congrArg (SSet.unitHomEquiv _)
      (WideSubcategory.eHomEquiv_ι ((preservingDiagram hS E).map g))
  have hz : z.val.val = (ihomObj₀Equiv _ _).symm (compactPartMap (S.transition (E.map g))
      (hS.preservesCompactObjects_transition (E.map g))).hom := by
    refine Eq.trans ?_ (homEquiv'_eq _)
    exact congrArg (SSet.unitHomEquiv _) (CatInftyΔ.eHomEquiv_homMk_toSSet_map _ _ _ _ _ _)
  have hx' := (OperatorRestriction.mem_mappingSubcomplex_iff _ _ _ x.val).1 x.property
  have key (x' : (MultilinearOperators.mapping A.obj B.obj) _⦋0⦌) (hx'' : x.val = x') :
      ∃ hx₁, (PresentableTensor.compactRestriction κ).restrictSimplex x.val hx' =
        (PresentableTensor.compactRestriction κ).restrictSimplex x' hx₁ := by
    subst hx''
    exact ⟨hx', rfl⟩
  obtain ⟨hx₁, h₁⟩ := key _ hx
  refine h₁.trans ?_
  refine MultilinearOperators.mapping_ext (X := F.obj ((compactDiagram hS).obj (E.obj i).down))
    (Y := F.obj ((compactDiagram hS).obj (E.obj j).down)) (α := 𝟙 _) fun l ↦ ?_
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext y
  refine .trans (Subtype.ext ?_) (congrArg (fun q : ((ihom _).obj _) _⦋0⦌ ↦
    (show Functor.HomObj _ _ _ from q).app c a (y ⟨l, rfl⟩)) hz).symm
  refine .trans ?_ (congrArg Subtype.val (ihomObj₀Equiv_symm_app _ _ _)).symm
  refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (·.hom) (compactPartMap_ι (S.transition (E.map g))
      (hS.preservesCompactObjects_transition (E.map g)))) c) (y ⟨l, rfl⟩)).symm
  exact ihomObj₀Equiv_symm_app (piObj.proj (fun _ : FinPointed.Hom.Over (𝟙 (.mk.{w + 1} 1)) l ↦
    S.functor.obj (.mk 1, (E.obj i).down)) ⟨l, rfl⟩ ≫ monoidFamily.transition S.functor (E.map g))
      a (fun j ↦ (y j).val)

variable {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}

/-- **The compact objects of the members.** The composite of the classifying map of a family with
the functor to underlying quasicategories is given, on the category of simplices, by the strict
diagram of the `κ`-compact objects of the members. -/
theorem IsClassifiedBy.equivalentFunctors_compactDiagram (hS : S.PreservesCompactObjects)
    {Ψ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)}
    (h : S.IsClassifiedBy (Ψ ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ'))) :
    EquivalentFunctors
      (SimplexIndex.lastVertex _ ≫ Ψ ≫ (commAlgebrasIso _).hom ≫ algebraFunctors.forget _)
      (nerveToSimplicialNerve (SimplexIndex.ofULift K ⋙ ULift.downFunctor ⋙ compactDiagram hS) ≫
        (RexTensor.underlyingIso.{w, w + 1} κ).hom) := by
  have := RexTensor.symmetricMonoidal.{w, w + 1} hκ'
  have : CoCartesianFibration (RexTensor.proj.{w, w + 1} κ) :=
    SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨s, hs, hs'⟩ := PresentableTensor.exists_quasiInverse_hom_eq hκ hκ'
  have h₁ := IsMultilinearFamily.IsAssociated.equivalentFunctors_underlying
    S.exists_isInitialVertex S.isSegalDiagram h
  rw [← Category.assoc, toDiagram_comp_map, hs, ← preservingDiagram_comp_ι hS] at h₁
  have h₂ := (PresentableTensor.equivalentFunctors_of_comp_ι hκ hκ' (D := (nerveMap.{w + 2, w + 2}
    (CategoryTheory.Prod.sectR (FinPointed.mk.{w + 2} 1) _) ≫
      commAlgebras.toDiagram (SimplexIndex.lastVertex _ ≫ Ψ)) ≫ s) h₁).comp_right
        (PresentableTensor.toRexTensor κ)
  rw [preservingDiagram_comp_toRexTensor, RexTensor.simplicialNerveMap_singleFunctor] at h₂
  refine .of_comp_fiber_ι edge_eq_id_of_isEquivalence_mk_one ?_
  have h₃ := (hs'.comp_left
    (nerveMap.{w + 2, w + 2} (CategoryTheory.Prod.sectR (FinPointed.mk.{w + 2} 1) _) ≫
    commAlgebras.toDiagram (SimplexIndex.lastVertex _ ≫ Ψ))).symm.trans h₂
  rw [nerveMap_sectR_toDiagram] at h₃
  exact h₃

end SSet.PresentableFamily

end
