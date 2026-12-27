/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.CategoryTheory.NatTrans.IsoLocus

import TauCeti.Algebra.Homology.DerivedCategory.CoproductFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Telescope

/-!
# Inverting an endomorphism of an exact functor on the derived category

Let `H` be an exact endofunctor of an abelian category with K-injective resolutions that preserves
countable coproducts. Suppose that `H` has a counit `ε : H ⟶ 𝟭` and a comultiplication
`Δ : H ⟶ H ⋙ H` that satisfy the two counit laws, and let `δ : H ⟶ H` be a transformation compatible
with `Δ` on both sides. These structures pass to the derived functor of `H`. Hence the inclusion of
the complexes on which the derived transformation of `δ` is invertible has a left adjoint, by
`TauCeti.isRightAdjoint_ι_isoLocus`.
-/

public section

open CategoryTheory Limits Functor

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [HasKInjectiveResolutions C]
  [HasColimitsOfShape (Discrete ℕ) C] {H : C ⥤ C} [H.Additive] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H] [PreservesColimitsOfShape (Discrete ℕ) H]
  {δ : H ⟶ H} {ε : H ⟶ 𝟭 C} {Δ : H ⟶ H ⋙ H}

/-- Let `H` be an exact endofunctor that preserves countable coproducts, with a counit `ε` and a
comultiplication `Δ`, and let `δ` be an endomorphism of `H` compatible with `Δ` on both sides. Then
the inclusion of the complexes on which the derived transformation of `δ` is invertible has a left
adjoint. -/
theorem isRightAdjoint_ι_isoLocus_mapDerivedCategory
    (h₁ : ∀ X, Δ.app X ≫ ε.app (H.obj X) = 𝟙 _) (h₂ : ∀ X, Δ.app X ≫ H.map (ε.app X) = 𝟙 _)
    (h₃ : ∀ X, Δ.app X ≫ δ.app (H.obj X) = δ.app X ≫ Δ.app X)
    (h₄ : ∀ X, Δ.app X ≫ H.map (δ.app X) = δ.app X ≫ Δ.app X) :
    (NatTrans.isoLocus (NatTrans.mapDerivedCategory δ)).ι.IsRightAdjoint := by
  let ε' := NatTrans.mapDerivedCategory ε ≫ (mapDerivedCategoryIdIso C).hom
  let Δ' := NatTrans.mapDerivedCategory Δ ≫ (mapDerivedCategoryCompIso H H).inv
  -- The four laws hold for the transformations of the derived functor.
  have e₁ : Δ' ≫ whiskerLeft H.mapDerivedCategory ε' ≫ (rightUnitor _).hom = 𝟙 _ := by
    rw [Category.assoc, ← mapDerivedCategoryCompIso_right_unitality ε _ rfl,
      Iso.inv_hom_id_assoc, ← NatTrans.mapDerivedCategory_comp, ← NatTrans.mapDerivedCategory_id]
    congr 1
    ext X
    simpa using h₁ X
  have e₂ : Δ' ≫ whiskerRight ε' H.mapDerivedCategory ≫ (leftUnitor _).hom = 𝟙 _ := by
    rw [Category.assoc, ← mapDerivedCategoryCompIso_left_unitality ε _ rfl,
      Iso.inv_hom_id_assoc, ← NatTrans.mapDerivedCategory_comp, ← NatTrans.mapDerivedCategory_id]
    congr 1
    ext X
    simpa using h₂ X
  have e₃ : Δ' ≫ whiskerLeft H.mapDerivedCategory (NatTrans.mapDerivedCategory δ) =
      NatTrans.mapDerivedCategory δ ≫ Δ' := by
    rw [← cancel_mono (mapDerivedCategoryCompIso H H).hom, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, ← mapDerivedCategoryCompIso_hom_comp_whiskerLeft,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, ← NatTrans.mapDerivedCategory_comp,
      ← NatTrans.mapDerivedCategory_comp]
    congr 1
    ext X
    simpa using h₃ X
  have e₄ : Δ' ≫ whiskerRight (NatTrans.mapDerivedCategory δ) H.mapDerivedCategory =
      NatTrans.mapDerivedCategory δ ≫ Δ' := by
    rw [← cancel_mono (mapDerivedCategoryCompIso H H).hom, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, ← mapDerivedCategoryCompIso_hom_comp_whiskerRight,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, ← NatTrans.mapDerivedCategory_comp,
      ← NatTrans.mapDerivedCategory_comp]
    congr 1
    ext X
    simpa using h₄ X
  exact isRightAdjoint_ι_isoLocus (ε := ε') (Δ := Δ')
    (fun X ↦ by simpa using NatTrans.congr_app e₁ X)
    (fun X ↦ by simpa using NatTrans.congr_app e₂ X)
    (fun X ↦ by simpa using NatTrans.congr_app e₃ X)
    (fun X ↦ by simpa using NatTrans.congr_app e₄ X)

end TauCeti
