/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SliceIso
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Comma

/-!
# Left Kan extensions out of nerves of categories

Let `C` be a category, `P` a class of objects of `C`, and `Φ : nerve C ⟶ D` a map to a quasicategory
which is a left Kan extension of its restriction to the full subcategory on `P`. A functor
`F : W ⥤ Over x` is a cocone in `C` with vertex `x`. Suppose that for every arrow `y : a ⟶ x` with
`a` in `P` the category of factorizations of `y` through the cocone, that is the category
`StructuredArrow (Over.mk y) F`, has a weakly contractible nerve. Then `Φ` sends the cocone to a
colimit cocone (`SSet.isColimit_map_overCocone`), if the image of the diagram has a colimit.

## Main definitions

* `CategoryTheory.nerve.overCocone F`: the cocone of a functor `F : W ⥤ Over x`, as a vertex of the
  coslice under the map of nerves given by the diagram.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe v u

namespace CategoryTheory.nerve

open SSet

variable {C W : Type (max u v)} [Category.{v} C] [Category.{v} W] {x : C}

/-- The cocone with vertex `x` in the nerve of `C` given by a functor `W ⥤ Over x`. -/
noncomputable def overCocone (F : W ⥤ Over x) :
    (coslice (nerveMap (F ⋙ Over.forget x))) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨joinWithTerminal W ≫ nerveMap (extendOver F), by
    rw [inl_joinWithTerminal_assoc]
    rfl⟩

lemma objEquiv_overCocone_coe (F : W ⥤ Over x) :
    (coslice.objEquiv (overCocone F)).val = joinWithTerminal W ≫ nerveMap (extendOver F) := by
  rw [overCocone, Equiv.apply_symm_apply]

lemma inr_objEquiv_overCocone (F : W ⥤ Over x) :
    join.inr _ _ ≫ (coslice.objEquiv (overCocone F)).val = const (nerveEquiv.symm x) := by
  rw [objEquiv_overCocone_coe, ← join_map_overCone, join.inr_map_assoc, Category.id_comp,
    inr_overCone]

end CategoryTheory.nerve

namespace SSet

open CategoryTheory.nerve

/-- The comma simplicial sets of a map followed by an isomorphism. -/
noncomputable def comma.isoOfIsIso {K X Y : SSet.{u}} (f : K ⟶ X) (e : X ⟶ Y) [IsIso e]
    (y : X _⦋0⦌) : comma f y ≅ comma (f ≫ e) (e.app _ y) :=
  have w : coslice.map (𝟙 _) e (by rw [Category.id_comp, const_comp]) ≫
      coslice.π (const (e.app _ y)) = coslice.π (const y : Δ[0] ⟶ X) ≫ e := coslice.map_π _ _ _
  ((comma.isPullback f y).flip.paste_horiz (IsPullback.of_horiz_isIso ⟨w⟩)).flip.isoIsPullback _ _
    (comma.isPullback _ _)

variable {C W : Type (max u v)} [Category.{v} C] [Category.{v} W] {x : C}

/-- A left Kan extension from a full subcategory of the nerve of a category sends a cocone
`F : W ⥤ Over x` to a colimit cocone, if the factorizations through the cocone of every arrow to `x`
from an object of the subcategory form a category with a weakly contractible nerve. -/
theorem isColimit_map_overCocone {D : SSet.{max u v}} [Quasicategory D] (P : C → Prop)
    {Φ : nerve C ⟶ D}
    (hΦ : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone
      ((nerve C).fullEnhancedSubcategory fun c ↦ P (nerveEquiv c)).ι b Φ))
    (F : W ⥤ Over x)
    (hF : ∀ y : Over x, P y.left → IsWeaklyContractible (nerve (StructuredArrow y F)))
    (hp : ∃ c, coslice.IsColimit (nerveMap (F ⋙ Over.forget x) ≫ Φ) c) :
    coslice.IsColimit (nerveMap (F ⋙ Over.forget x) ≫ Φ)
      ((coslice.map (𝟙 _) Φ (Category.id_comp _)).app _ (overCocone F)) := by
  refine coslice.isColimit_map_of_isLeftKanExtension _
    (fun n ↦ hasLiftingProperty_fullEnhancedSubcategory_ι _ _ fun y ↦
      ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩)
    hΦ (inr_objEquiv_overCocone F) (fun y hy ↦ ?_) hp
  have hs : slice.homEquiv.symm ⟨(coslice.objEquiv (overCocone F)).val,
      inr_objEquiv_overCocone F⟩ = nerveMap F ≫ (sliceIso x).hom := by
    rw [nerveMap_comp_sliceIso_hom]
    exact congrArg slice.homEquiv.symm (Subtype.ext (objEquiv_overCocone_coe F))
  rw [hs]
  obtain ⟨z, rfl⟩ : ∃ z : (nerve (Over x)) _⦋0⦌, (sliceIso x).hom.app _ z = y :=
    ⟨(sliceIso x).inv.app _ y, ConcreteCategory.congr_hom
      (NatTrans.congr_app (sliceIso x).inv_hom_id _) y⟩
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  have hz : P z.left := by
    obtain ⟨c, hc⟩ := hy
    have h : (nerveMap (Over.forget x)).app (op ⦋0⦌) (nerveEquiv.symm z) = c.val :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (sliceIso_hom_comp_π x) (op ⦋0⦌)) _).symm.trans hc.symm
    have h' : P (nerveEquiv c.val) := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 c.property
    exact (congrArg (fun a ↦ P (nerveEquiv a)) h).mpr h'
  have := hF z hz
  have := IsWeaklyContractible.of_iso (F.nerveCommaIso z)
  exact IsWeaklyContractible.of_iso (comma.isoOfIsIso (nerveMap F) (sliceIso x).hom _)

end SSet
