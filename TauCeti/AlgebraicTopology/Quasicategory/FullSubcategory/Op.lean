/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory

/-!
# Opposites of full subcategories

An isomorphism of simplicial sets which matches two predicates on vertices restricts to an
isomorphism of the full enhanced subcategories they define
(`SSet.fullEnhancedSubcategory.isoOfIso`). The opposite of the full enhanced subcategory of `X` on
`P` is the full enhanced subcategory of `Xᵒᵖ` on the same vertices
(`SSet.fullEnhancedSubcategory.opIso`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.11.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet.fullEnhancedSubcategory

variable {X Y : SSet.{u}} (P : X _⦋0⦌ → Prop) (Q : Y _⦋0⦌ → Prop)

section isoOfIso

variable {P Q} (e : X ≅ Y) (h : ∀ x, P x ↔ Q (e.hom.app _ x))

/-- An isomorphism matching the predicates `P` and `Q` on vertices restricts to an isomorphism of
full enhanced subcategories. -/
noncomputable def isoOfIso :
    (X.fullEnhancedSubcategory P : SSet) ≅ Y.fullEnhancedSubcategory Q where
  hom := map e.hom fun x ↦ (h x).1
  inv := map e.inv fun y hy ↦ (h _).2 (by simpa using hy)
  hom_inv_id := by
    rw [← cancel_mono (X.fullEnhancedSubcategory P).ι, Category.assoc, map_ι, map_ι_assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (Y.fullEnhancedSubcategory Q).ι, Category.assoc, map_ι, map_ι_assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)]
lemma isoOfIso_hom_ι :
    (isoOfIso e h).hom ≫ (Y.fullEnhancedSubcategory Q).ι =
      (X.fullEnhancedSubcategory P).ι ≫ e.hom :=
  map_ι _ _

end isoOfIso

/-- The comparison from the opposite of a full enhanced subcategory. -/
private noncomputable def opHom :
    (X.fullEnhancedSubcategory P : SSet).op ⟶
      X.op.fullEnhancedSubcategory fun x ↦ P (opObjEquiv x) :=
  Subcomplex.lift (opFunctor.map (X.fullEnhancedSubcategory P).ι)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
      (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (opObjEquiv x).property)

private lemma opHom_ι :
    opHom P ≫ Subcomplex.ι _ = opFunctor.map (X.fullEnhancedSubcategory P).ι :=
  Subcomplex.lift_ι _ _

private instance isIso_opHom : IsIso (opHom P) := by
  have : Mono (opHom P) := by
    have : Mono (opHom P ≫ Subcomplex.ι _) := by rw [opHom_ι]; infer_instance
    exact mono_of_mono _ (Subcomplex.ι _)
  have : Epi (opHom P) := by
    rw [NatTrans.epi_iff_epi_app]
    rintro ⟨n⟩
    rw [epi_iff_surjective]
    rintro ⟨x, hx⟩
    refine ⟨opObjEquiv.symm ⟨opObjEquiv x,
      (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_⟩, Subtype.ext rfl⟩
    have h := (mem_fullEnhancedSubcategory_obj_iff _ _).1 hx (SimplexCategory.rev.map v)
    simpa [op_map] using h
  exact isIso_of_mono_of_epi _

/-- The opposite of the full enhanced subcategory on `P` is the full enhanced subcategory of the
opposite on the same vertices. -/
noncomputable def opIso :
    (X.fullEnhancedSubcategory P : SSet).op ≅
      X.op.fullEnhancedSubcategory fun x ↦ P (opObjEquiv x) :=
  asIso (opHom P)

@[reassoc (attr := simp)]
lemma opIso_hom_ι :
    (opIso P).hom ≫ Subcomplex.ι _ = opFunctor.map (X.fullEnhancedSubcategory P).ι :=
  opHom_ι P

end SSet.fullEnhancedSubcategory
