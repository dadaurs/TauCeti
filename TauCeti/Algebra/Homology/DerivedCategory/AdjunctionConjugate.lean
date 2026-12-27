/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Conjugate transformations of exact functors on derived categories

Let `F ⊣ G` and `F' ⊣ G'` be adjunctions of exact functors between abelian categories, and let
`α : F' ⟶ F` and `β : G ⟶ G'` be conjugate transformations. Then the transformations of functors on
unbounded derived categories induced by `α` and `β` are conjugate for the derived adjunctions
(`CategoryTheory.Adjunction.conjugateEquiv_mapDerivedCategory`).

Consequently the transformation induced by `β` is invertible at `Z` if and only if composition with
the transformation induced by `α` is bijective on the morphisms to `Z`
(`CategoryTheory.Adjunction.isIso_mapDerivedCategory_conjugateEquiv_app_iff`).
-/

public section

open CategoryTheory Limits Functor DerivedCategory

namespace CategoryTheory

/-- Let `F ⊣ G` and `F' ⊣ G'` be adjunctions. The conjugate `G ⟶ G'` of a transformation
`α : F' ⟶ F` is invertible at `Z` if and only if composition with `α` is bijective on the morphisms
to `Z`. -/
lemma isIso_conjugateEquiv_app_iff {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D}
    {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G') (α : F' ⟶ F) (Z : D) :
    IsIso ((conjugateEquiv adj adj' α).app Z) ↔
      ∀ V, Function.Bijective fun g : F.obj V ⟶ Z ↦ α.app V ≫ g := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun V ↦ ?_
  have h : (fun g : F.obj V ⟶ Z ↦ α.app V ≫ g) =
      (adj'.homEquiv V Z).symm ∘ (fun x ↦ x ≫ (conjugateEquiv adj adj' α).app Z) ∘
        adj.homEquiv V Z := by
    ext g
    simp [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

end CategoryTheory

namespace CategoryTheory.Adjunction

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {F F' : C ⥤ D} {G G' : D ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  (adj : F ⊣ G) (adj' : F' ⊣ G') (α : F' ⟶ F)

/-- Let `F ⊣ G` and `F' ⊣ G'` be adjunctions of exact functors. The transformations of derived
functors induced by conjugate transformations `F' ⟶ F` and `G ⟶ G'` are conjugate. -/
theorem conjugateEquiv_mapDerivedCategory :
    conjugateEquiv adj.mapDerivedCategory adj'.mapDerivedCategory (NatTrans.mapDerivedCategory α) =
      NatTrans.mapDerivedCategory (conjugateEquiv adj adj' α) := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso D (.up ℤ)) fun K ↦ ?_
  apply (adj'.mapDerivedCategory.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  refine (conjugateEquiv_counit adj.mapDerivedCategory adj'.mapDerivedCategory _ _).trans ?_
  rw [← cancel_epi (F'.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app K))]
  have h : (NatTrans.mapHomologicalComplex α (.up ℤ)).app
        ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (adj.mapHomologicalComplex (.up ℤ)).counit.app K =
      (F'.mapHomologicalComplex (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (conjugateEquiv adj adj' α) (.up ℤ)).app K) ≫
          (adj'.mapHomologicalComplex (.up ℤ)).counit.app K := by
    ext i
    simp
  have h₁ := (NatTrans.mapDerivedCategory α).naturality (G.mapDerivedCategoryFactors.inv.app K)
  have h₂ := F'.mapDerivedCategoryFactors.hom.naturality_assoc
    ((NatTrans.mapHomologicalComplex (conjugateEquiv adj adj' α) (.up ℤ)).app K)
      (Q.map ((adj'.mapHomologicalComplex (.up ℤ)).counit.app K))
  dsimp only [Functor.comp_map] at h₂
  rw [mapDerivedCategory_counit_app_Q_obj, mapDerivedCategory_counit_app_Q_obj, reassoc_of% h₁,
    NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj]
  have h₃ := congrArg Q.map h
  simp only [Q.map_comp] at h₃
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_map_assoc,
    Iso.inv_hom_id_app_assoc, h₂, h₃]

/-- Let `F ⊣ G` and `F' ⊣ G'` be adjunctions of exact functors, and let `α : F' ⟶ F`. On derived
categories the conjugate `G ⟶ G'` of `α` is invertible at `Z` if and only if composition with `α` is
bijective on the morphisms to `Z`. -/
theorem isIso_mapDerivedCategory_conjugateEquiv_app_iff (Z : DerivedCategory D) :
    IsIso ((NatTrans.mapDerivedCategory (conjugateEquiv adj adj' α)).app Z) ↔
      ∀ V, Function.Bijective fun g : F.mapDerivedCategory.obj V ⟶ Z ↦
        (NatTrans.mapDerivedCategory α).app V ≫ g := by
  rw [← conjugateEquiv_mapDerivedCategory, isIso_conjugateEquiv_app_iff]

end CategoryTheory.Adjunction
