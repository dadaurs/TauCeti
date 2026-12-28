/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogNaturalityTwist

/-!
# Transport of semilinear maps through twisted representatives

This identifies the derived twist of a semilinear map with the map
computed on a different pair of representatives. It suffices to
intertwine the representative changes on cochains.
-/

public noncomputable section

namespace DerivedCategory

open CategoryTheory

universe u w z

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  (α : R →+* R) (β : S →+* S) (e : σ.comp α = β.comp σ)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{z} (ModuleCat.{u} S)]
  {C C' : CochainComplex (ModuleCat.{u} R) ℤ} {D D' : CochainComplex (ModuleCat.{u} S) ℤ}
  {X : DerivedCategory (ModuleCat.{u} R)} {Y : DerivedCategory (ModuleCat.{u} S)}

local notation "res" f:max => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars f) (ComplexShape.up ℤ)
local notation "U" f:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars f)
local notation "P" f:max => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars f)

@[reassoc]
theorem semilinearMapQ_twist_transport (c : X ≅ Q.obj C) (d : Y ≅ Q.obj D)
    (u : C' ≅ (res α).obj C) (v : D' ≅ (res β).obj D)
    (φ : C ⟶ (res σ).obj D) (ψ : C' ⟶ (res σ).obj D')
    (h : u.inv ≫ ψ =
      (res α).map φ ≫ (restrictionTwistIso σ α β e).hom.app D ≫ (res σ).map v.inv) :
    (U α).map (c.hom ≫ semilinearMapQ σ φ ≫ (U σ).map d.inv) ≫
      (derivedRestrictionTwistIso σ α β e).hom.app Y ≫
      (U σ).map ((U β).map d.hom ≫ (P β).hom.app D ≫ Q.map v.inv) =
    (U α).map c.hom ≫ (P α).hom.app C ≫ Q.map u.inv ≫ semilinearMapQ σ ψ := by
  have ht := semilinearMapQ_naturality σ
    ((res α).map φ ≫ (restrictionTwistIso σ α β e).hom.app D) ψ u.inv v.inv
    (by rw [Category.assoc, h])
  have hd : (U α).map ((U σ).map d.hom) ≫
      (derivedRestrictionTwistIso σ α β e).hom.app (Q.obj D) =
    (derivedRestrictionTwistIso σ α β e).hom.app Y ≫ (U σ).map ((U β).map d.hom) :=
    (derivedRestrictionTwistIso σ α β e).hom.naturality d.hom
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((derivedRestrictionTwistIso σ α β e).hom.app Y), ← hd,
    Category.assoc ((U α).map ((U σ).map d.hom)),
    ← Functor.map_comp_assoc (U α) ((U σ).map d.inv), Iso.inv_hom_id_map,
    CategoryTheory.Functor.map_id, Category.id_comp, semilinearMapQ_twist_assoc,
    ← Functor.map_comp_assoc (U σ) ((P β).inv.app D), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, ht]

end DerivedCategory
