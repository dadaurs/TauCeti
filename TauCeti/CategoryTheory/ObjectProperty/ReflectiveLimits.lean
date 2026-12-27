/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Reflective subcategories are closed under limits

A property of objects that is stable under retracts, and for which the inclusion of the
corresponding full subcategory has a left adjoint, is closed under all limits that exist in the
ambient category (`CategoryTheory.ObjectProperty.isClosedUnderLimitsOfShape_of_isRightAdjoint_ι`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty

/-- A property of objects that is stable under retracts and defines a reflective subcategory is
closed under limits. -/
theorem isClosedUnderLimitsOfShape_of_isRightAdjoint_ι {C : Type*} [Category* C]
    (P : ObjectProperty C) [P.IsStableUnderRetracts] [P.ι.IsRightAdjoint] (J : Type*)
    [Category* J] :
    P.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro Z ⟨h⟩
    let adj := Adjunction.ofIsRightAdjoint P.ι
    let G := P.ι.leftAdjoint
    -- The legs of the limit cone factor through the reflection of `Z`, so `Z` is a retract of it.
    let q (j : J) : G.obj Z ⟶ ⟨h.diag.obj j, h.prop_diag_obj j⟩ :=
      (adj.homEquiv _ _).symm (h.π.app j)
    have hq (j : J) : adj.unit.app Z ≫ (q j).hom = h.π.app j :=
      (adj.homEquiv_unit (f := q j)).symm.trans (Equiv.apply_symm_apply _ _)
    have hq' {j k : J} (a : j ⟶ k) : (q j).hom ≫ h.diag.map a = (q k).hom := by
      let b : (⟨h.diag.obj j, h.prop_diag_obj j⟩ : P.FullSubcategory) ⟶
          ⟨h.diag.obj k, h.prop_diag_obj k⟩ := ObjectProperty.homMk (h.diag.map a)
      have hb : q j ≫ b = q k := (adj.homEquiv _ _).injective <| by
        rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simpa [b] using (h.π.naturality a).symm
      exact congrArg (·.hom) hb
    let c : Cone h.diag :=
      { pt := (G.obj Z).obj
        π := { app j := (q j).hom
               naturality _ _ a := by simpa using (hq' a).symm } }
    refine P.prop_of_retract
      { i := adj.unit.app Z
        r := h.isLimit.lift c
        retract := h.isLimit.hom_ext fun j ↦ ?_ } (G.obj Z).property
    rw [Category.assoc, h.isLimit.fac]
    simpa using hq j

end CategoryTheory.ObjectProperty
