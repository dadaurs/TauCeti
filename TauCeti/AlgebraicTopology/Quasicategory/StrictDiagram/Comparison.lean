/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.SectionModel
public import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Comparison of diagrams with their strict models

Let `M` be a simplicial copresheaf on `C` with values in quasicategories, let `s : N(I) ⟶ N(C)` be a
homotopy coherent diagram, and let `E : I ⥤ L` be a functor. The strict model of `s` assigns to `l`
the sections over the undercategory of `l` of coherent points of `M`. Let `S` be a diagram of
simplicial sets on `L`. A section over `s` of the coherent points of the copresheaves
`X ↦ Fun(S l, M X)^≃`, natural in `l`, is the same as a natural transformation from `S` to the
strict model. We construct this natural transformation and determine its values at the objects of
`I`.

We also show that the sections form a set of the size of the mapping simplicial sets if the index
category does.

## Main definitions

* `CategoryTheory.CopresheafDiagram.ConeSection.toSectionModel`: the natural transformation.

## Main results

* `CategoryTheory.SimplicialCopresheaf.CoherentSections.small`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet SimplicialNerve

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M : SimplicialCopresheaf C}
  [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] {I : Type (max u v)} [SmallCategory I]
  {L : Type u} [Category.{v} L] {E : I ⥤ L} {s : nerve I ⟶ SimplicialNerve C}

namespace SimplicialCopresheaf.CoherentSections

private lemma small_nerve_structuredArrow [Small.{v} I] [LocallySmall.{v} I] (l : L)
    (n : SimplexCategoryᵒᵖ) : Small.{v} ((nerve (StructuredArrow l E)).obj n) :=
  inferInstanceAs (Small.{v} (Fin (n.unop.len + 1) ⥤ StructuredArrow l E))

/-- The sections over undercategories form small sets. -/
theorem small [Small.{v} I] [LocallySmall.{v} I] (K : SSet.{v}) (l : L) :
    Small.{v} (CoherentSections M E s K l) := by
  have := small_nerve_structuredArrow (E := E) l
  refine small_of_injective (β := ∀ (n : SimplexCategoryᵒᵖ)
    (x : (nerve (StructuredArrow l E)).obj n), CoherentPoint (M.cotensor K) (n := n.unop.len)
      (s.app n ((nerveMap (StructuredArrow.proj l E)).app n x)))
    (f := fun a n x ↦ pointOf (a.hom.app n x) _
      (ConcreteCategory.congr_hom (NatTrans.congr_app a.hom_π n) x)) fun a b h ↦ ?_
  refine CoherentSections.ext (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ?_))
  refine (mk_pointOf _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app a.hom_π n) x)).symm.trans
    (.trans ?_ (mk_pointOf _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app b.hom_π n) x)))
  exact congrArg (Sigma.mk _) (congrFun (congrFun h n) x)

end SimplicialCopresheaf.CoherentSections

namespace CopresheafDiagram.ConeSection

open SimplicialCopresheaf

variable [∀ K l, Small.{v} (CoherentSections M E s K l)] {S : L ⥤ SSet.{v}}
  (t : (cotensorDiagram M S).ConeSection E s)

/-- The value at `l` of a section of coherent points of the diagram of copresheaves of a strict
diagram. -/
@[expose, simps]
def sections (l : L) : CoherentSections M E s (S.obj l) l where
  hom := t.app l
  hom_π := t.app_π l

/-- **The comparison with the strict model.** -/
noncomputable def toSectionModel : S ⟶ sectionModel M E s where
  app l := sectionModel.ofSections (t.sections l)
  naturality l l' f := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine (sectionModel.simplexEquiv k).injective ?_
    refine (sectionModel.simplexEquiv_ofSections_app (t.sections l') _).trans (.trans ?_
      ((sectionModel.simplexEquiv_map_app f _).trans (congrArg (CoherentSections.map f)
        (sectionModel.simplexEquiv_ofSections_app (t.sections l) x))).symm)
    ext1
    have h := t.naturality f
    refine .trans ?_ ((congrArg (· ≫ (M.cotensorMap (ofSimplex x)).pointsMap) h).symm.trans
      (Category.assoc _ _ _))
    refine .trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (t.app l' ≫ ·) ?_
    refine .trans (congrArg (fun k ↦ (M.cotensorMap k).pointsMap) ?_)
      (cotensorMap_comp_pointsMap _ _).symm
    exact (SSet.yonedaEquiv_symm_comp x (S.map f)).symm)

lemma toSectionModel_app_comp_eval {l : L} {i : I} (f : l ⟶ E.obj i) :
    t.toSectionModel.app l ≫ sectionModel.eval f = (t.sections l).eval f :=
  sectionModel.ofSections_comp_eval _ _

end CopresheafDiagram.ConeSection

end CategoryTheory
