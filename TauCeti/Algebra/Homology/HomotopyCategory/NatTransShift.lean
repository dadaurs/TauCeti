/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import TauCeti.CategoryTheory.Shift.CommShift.Basic

/-!
# Natural transformations of functors on homotopy categories commute with the shifts

A natural transformation `α : F ⟶ G` of additive functors induces a natural transformation
`F.mapHomotopyCategory (.up ℤ) ⟶ G.mapHomotopyCategory (.up ℤ)`, Mathlib's
`CategoryTheory.NatTrans.mapHomotopyCategory`. This file shows that it commutes with the shifts
(`CategoryTheory.NatTrans.mapHomotopyCategory_commShift`), as does the transformation which `α`
induces on cochain complexes. The transformations of derived functors induced by `α` inherit this
property.
-/

public section

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The transformation of functors on homotopy categories induced by a natural transformation of
additive functors commutes with the shifts. -/
instance mapHomotopyCategory_commShift (α : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory α (.up ℤ)) ℤ := by
  have h : Functor.whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
      (NatTrans.mapHomotopyCategory α (.up ℤ)) =
        (F.mapHomotopyCategoryFactors (.up ℤ)).hom ≫
          Functor.whiskerRight (NatTrans.mapHomologicalComplex α (.up ℤ))
            (HomotopyCategory.quotient D (.up ℤ)) ≫
          (G.mapHomotopyCategoryFactors (.up ℤ)).inv := by
    ext K
    -- the isomorphisms `mapHomotopyCategoryFactors` are identities on every complex
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have : NatTrans.CommShift (Functor.whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
      (NatTrans.mapHomotopyCategory α (.up ℤ))) ℤ := by
    rw [h]
    infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft (HomotopyCategory.quotient C (.up ℤ))

end CategoryTheory.NatTrans
