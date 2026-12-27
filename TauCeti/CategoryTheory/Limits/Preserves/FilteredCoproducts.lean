/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Functors that preserve finite coproducts and filtered colimits preserve coproducts

A coproduct is the filtered colimit of its finite subcoproducts. Hence a functor that preserves
finite coproducts and the colimits indexed by the finite subsets of `J` preserves the coproducts
indexed by `J`.
-/

public section

namespace CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D] {J : Type*} [HasFiniteCoproducts C]
  [HasColimitsOfShape (Finset (Discrete J)) C]

open CoproductsFromFiniteFiltered

/-- A functor that preserves finite coproducts and the colimits indexed by the finite subsets of `J`
preserves the coproducts indexed by `J`. -/
theorem preservesColimitsOfShape_discrete_of_finset (F : C ⥤ D) [PreservesFiniteCoproducts F]
    [PreservesColimitsOfShape (Finset (Discrete J)) F] :
    PreservesColimitsOfShape (Discrete J) F := by
  refine preservesColimitsOfShape_discrete_of_hasCoproduct F fun X _ ↦ ?_
  let hc := isColimitOfPreserves F (isColimitFiniteSubproductsCocone X)
  -- The image of a finite subcoproduct is a coproduct.
  let hS (S : Finset (Discrete J)) := isColimitCofanMkObjOfIsColimit F _ _
    (coproductIsCoproduct fun s : S ↦ X s.val.as)
  have hι (S : Finset (Discrete J)) (s : S) : F.map (Sigma.ι (fun s : S ↦ X s.val.as) s) ≫
      (F.mapCocone (finiteSubcoproductsCocone X)).ι.app S = F.map (Sigma.ι X s.val.as) := by
    exact (F.map_comp _ _).symm.trans (congrArg F.map (Sigma.ι_comp_desc _ _))
  -- A cofan over the image of `X` gives a cocone over the images of the finite subcoproducts.
  let d (t : Cofan fun j ↦ F.obj (X j)) (S : Finset (Discrete J)) :
      F.obj (∐ fun s : S ↦ X s.val.as) ⟶ t.pt :=
    Cofan.IsColimit.desc (hS S) fun s ↦ t.inj s.val.as
  have hd (t : Cofan fun j ↦ F.obj (X j)) (S : Finset (Discrete J)) (s : S) :
      F.map (Sigma.ι (fun s : S ↦ X s.val.as) s) ≫ d t S = t.inj s.val.as :=
    Cofan.IsColimit.fac (hS S) _ s
  let c (t : Cofan fun j ↦ F.obj (X j)) :
      Cocone (liftToFinsetObj (Discrete.functor X) ⋙ F) :=
    { pt := t.pt
      ι := { app S := d t S
             naturality S T f := Cofan.IsColimit.hom_ext (hS S) _ _ fun s ↦ by
               have h : F.map (Sigma.ι (fun s : S ↦ X s.val.as) s) ≫
                   F.map ((liftToFinsetObj (Discrete.functor X)).map f) =
                     F.map (Sigma.ι (fun s : T ↦ X s.val.as) ⟨s.val, leOfHom f s.property⟩) :=
                 (F.map_comp _ _).symm.trans (congrArg F.map (Sigma.ι_comp_desc _ _))
               refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d t T) h).trans
                 ((hd t T _).trans ?_))
               exact ((congrArg _ (Category.comp_id _)).trans (hd t S s)).symm } }
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
    ((isColimitMapCoconeCofanMkEquiv F _ _).symm (Cofan.IsColimit.mk _ (fun t ↦ hc.desc (c t))
      (fun t j ↦ ?_) fun t m hm ↦ hc.hom_ext fun S ↦ Cofan.IsColimit.hom_ext (hS S) _ _ fun s ↦ ?_))
  · refine Eq.trans ?_ (hd t {⟨j⟩} ⟨⟨j⟩, by simp⟩)
    refine Eq.trans ?_ (congrArg _ (hc.fac (c t) {⟨j⟩}))
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hc.desc (c t))
      (hι {⟨j⟩} ⟨⟨j⟩, by simp⟩))).symm
  · have h := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (hι S s))
    rw [hc.fac]
    exact h.trans ((hm s.val.as).trans (hd t S s).symm)

end CategoryTheory.Limits
