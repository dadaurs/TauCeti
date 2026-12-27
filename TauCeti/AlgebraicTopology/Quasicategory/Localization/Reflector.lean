/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.LocalEquivalence
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport

/-!
# The reflector onto the quasicategory of local objects

Given a localization admitting a right adjoint, compose the localization
with the equivalence onto local objects. Its right adjoint is the actual
inclusion of the full subquasicategory.
-/

public section

open CategoryTheory SSet Simplicial

universe u

namespace CategoryTheory.Bicategory.Adjunction

open SSet.QCat

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)

/-- The inclusion of local objects agrees up to natural isomorphism with
the restricted localization followed by its right adjoint. -/
noncomputable def localInclIso :
    localIncl (C := C) W ≅ (localIncl W ≫ F) ≫ G := by
  let i : locals (C := C) W ⟶ C := localIncl W
  have hi := (adj.isIso_whiskerLeft_unit_iff h i).2 (fun x ↦
    (mem_localObjects_obj_zero_iff _).1 x.property)
  exact (ρ_ i).symm ≪≫ @asIso _ _ _ _ _ hi ≪≫ (α_ i F G).symm

/-- The restricted right adjoint is left adjoint to the restricted localization
since the two are mutually inverse equivalences. -/
noncomputable def localLiftAdjunction :
    Bicategory.Adjunction (adj.localLift h) (localIncl W ≫ F) := by
  let e := adj.localEquivalence h
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  rw [← adj.localEquivalence_inv h, ← adj.localEquivalence_hom h]
  exact e'.adj

/-- The reflector is left adjoint to the full subquasicategory inclusion. -/
noncomputable def localAdjunction :
    Bicategory.Adjunction (F ≫ adj.localLift h) (localIncl W) :=
  (adj.comp (adj.localLiftAdjunction h)).ofIsoRight (adj.localInclIso h).symm

/-- The reflector corestricts the idempotent endofunctor to the local objects. -/
@[simp]
theorem localReflector_localIncl : (F ≫ adj.localLift h) ≫ localIncl W = F ≫ G := by
  have he : (F ≫ adj.localLift h) ≫ localIncl W = F ≫ adj.localLift h ≫ localIncl W := by
    ext1
    rfl
  rw [he, adj.localLift_localIncl h]

end CategoryTheory.Bicategory.Adjunction
