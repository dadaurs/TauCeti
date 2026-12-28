/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful

/-!
# Diagrams in a full subcategory

Postcomposition with the inclusion of a full subcategory identifies diagrams
in the subcategory with a full subcategory of the diagram category. This
comparison applies to all simplicial indexing shapes.
-/

public section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed

universe u

namespace SSet

variable (K : SSet.{u}) {X : SSet.{u}} (P : X _⦋0⦌ → Prop)

/-- A simplex of the diagram category factors through the full subcategory
if each of its vertices does. -/
theorem range_ihom_map_fullEnhancedSubcategory_ι :
    Subcomplex.range ((ihom K).map (X.fullEnhancedSubcategory P).ι) =
      ((ihom K).obj X).fullEnhancedSubcategory
        (fun v ↦ v ∈ Set.range
          (((ihom K).map (X.fullEnhancedSubcategory P).ι).app (Opposite.op ⦋0⦌))) := by
  apply le_antisymm
  · exact (range_le_fullEnhancedSubcategory_iff _ _).2 fun f ↦ ⟨f, rfl⟩
  rintro ⟨⟨n⟩⟩ a ha
  rw [mem_fullEnhancedSubcategory_obj_iff] at ha
  have h : Subcomplex.range (ihomObjEquiv K X a) ≤ X.fullEnhancedSubcategory P := by
    apply (range_le_fullEnhancedSubcategory_iff _ _).2
    rintro ⟨k, v⟩
    let i := stdSimplex.objEquiv v
    obtain ⟨f, hf⟩ := ha i
    have e := congrArg (ihomObjEquiv K X) hf
    rw [ihomObjEquiv_ihom_map_app, ihomObjEquiv_map] at e
    have hv : (SSet.stdSimplex.map i).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = v := by
      rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]
    have he := congrArg (fun g : K ⊗ Δ[0] ⟶ X ↦
      g.app _ (k, stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) e
    dsimp only at he
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, Monoidal.whiskerLeft_app,
      SSet.whiskerLeft_app_apply, hv] at he
    rw [← he]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (Subtype.property _)
  refine ⟨(ihomObjEquiv K _).symm (Subcomplex.lift _ h), (ihomObjEquiv K X).injective ?_⟩
  rw [ihomObjEquiv_ihom_map_app, Equiv.apply_symm_apply, Subcomplex.lift_ι]

/-- Identify diagrams in a full subcategory with the full subcategory of
diagrams that factor through its inclusion. -/
noncomputable def ihomFullEnhancedSubcategoryIso :
    (ihom K).obj (X.fullEnhancedSubcategory P) ≅
      (((ihom K).obj X).fullEnhancedSubcategory (fun v ↦ v ∈ Set.range
        (((ihom K).map (X.fullEnhancedSubcategory P).ι).app (Opposite.op ⦋0⦌))) : SSet) :=
  asIso (Subcomplex.toRange ((ihom K).map (X.fullEnhancedSubcategory P).ι)) ≪≫
    Subcomplex.eqToIso (range_ihom_map_fullEnhancedSubcategory_ι K P)

@[reassoc (attr := simp)]
lemma ihomFullEnhancedSubcategoryIso_hom_ι :
    (ihomFullEnhancedSubcategoryIso K P).hom ≫ (fullEnhancedSubcategory _ _).ι =
      (ihom K).map (X.fullEnhancedSubcategory P).ι := (rfl)

/-- Diagrams landing in a full subcategory form a full subcategory. -/
instance IsFullyFaithful.ihom_map_fullEnhancedSubcategory_ι :
    IsFullyFaithful ((ihom K).map (X.fullEnhancedSubcategory P).ι) := by
  rw [← ihomFullEnhancedSubcategoryIso_hom_ι]
  infer_instance

end SSet
