/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# Changing coefficients in the alternating coface complex

An additive functor commutes with passing to alternating cochains. This applies
in particular to extension of scalars, without a flatness assumption.
-/

public noncomputable section

open CategoryTheory
open scoped Simplicial

namespace AlgebraicTopology

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

/-- The cochain analogue of `alternatingFaceMapComplexCompMapHomologicalComplexIso`. -/
@[expose, simps!]
def alternatingCofaceMapComplexCompMapHomologicalComplexIso :
    alternatingCofaceMapComplex C ⋙ F.mapHomologicalComplex _ ≅
      (CosimplicialObject.whiskering C D).obj F ⋙ alternatingCofaceMapComplex D :=
  NatIso.ofComponents (fun X ↦ HomologicalComplex.Hom.isoOfComponents
    (fun _ ↦ Iso.refl _) (by
      intro i j hij
      obtain rfl : i + 1 = j := hij
      change 𝟙 _ ≫ ((alternatingCofaceMapComplex _).obj (X ⋙ F)).d i (i + 1) =
        F.map (((alternatingCofaceMapComplex _).obj X).d i (i + 1)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      erw [AlternatingCofaceMapComplex.obj_d_eq, AlternatingCofaceMapComplex.obj_d_eq,
        F.map_sum]
      apply Finset.sum_congr rfl
      intro k _
      erw [F.map_zsmul]
      rfl)) (by
        intro X Y f
        ext i
        exact (Category.comp_id (F.map (f.app ⦋i⦌))).trans (Category.id_comp _).symm)

/-- Applying an additive functor before or after forming alternating cochains
gives equal functors. -/
theorem map_alternatingCofaceMapComplex :
    alternatingCofaceMapComplex C ⋙ F.mapHomologicalComplex _ =
      (CosimplicialObject.whiskering C D).obj F ⋙ alternatingCofaceMapComplex D :=
  Functor.ext_of_iso (alternatingCofaceMapComplexCompMapHomologicalComplexIso F) (fun X ↦
    HomologicalComplex.ext_of_iso
      ((alternatingCofaceMapComplexCompMapHomologicalComplexIso F).app X) (fun _ ↦ rfl))

end AlgebraicTopology
