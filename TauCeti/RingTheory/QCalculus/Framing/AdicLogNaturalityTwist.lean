/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogNaturalityDerived

/-!
# Restriction of scalars through commuting endomorphisms

Given a coefficient homomorphism intertwining two endomorphisms,
the corresponding twists of modules commute with coefficient restriction.
The induced isomorphism on derived categories carries an explicit
semilinear chain map to the same map on the twisted representatives.
-/

public noncomputable section

namespace DerivedCategory

open CategoryTheory Localization

universe u w z

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  (α : R →+* R) (β : S →+* S) (e : σ.comp α = β.comp σ)

local notation "res" f:max => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars f) (ComplexShape.up ℤ)

/-- Interchange coefficient restriction and twisting on cochain complexes. -/
def restrictionTwistIso (e : σ.comp α = β.comp σ) :
    (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex _ ⋙ res α ≅ res β ⋙ res σ :=
  NatIso.ofComponents (fun C ↦ HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ModuleCat.restrictScalarsComp'App α σ _ rfl (C.X i)).symm ≪≫
      ModuleCat.restrictScalarsComp'App σ β _ e (C.X i))
    (by intros; rfl)) (by intros; rfl)

theorem restrictionTwistIso_hom_apply (C : CochainComplex (ModuleCat.{u} S) ℤ)
    (i : ℤ) (x : C.X i) :
    (((restrictionTwistIso σ α β e).hom.app C).f i) x = x := by rfl

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{z} (ModuleCat.{u} S)]

local notation "U" f:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars f)
local notation "P" f:max => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars f)

/-- The canonical isomorphism interchanging restriction and twisting in the derived category. -/
def derivedRestrictionTwistIso (e : σ.comp α = β.comp σ) : U σ ⋙ U α ≅ U β ⋙ U σ :=
  liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ))
    (res σ ⋙ res α ⋙ Q) (res β ⋙ res σ ⋙ Q) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictionTwistIso σ α β e) Q ≪≫ Functor.associator _ _ _)

theorem derivedRestrictionTwistIso_hom_app_Q_obj (D : CochainComplex (ModuleCat.{u} S) ℤ) :
    (derivedRestrictionTwistIso σ α β e).hom.app (Q.obj D) =
      (U α).map ((P σ).hom.app D) ≫ (P α).hom.app ((res σ).obj D) ≫
        Q.map ((restrictionTwistIso σ α β e).hom.app D) ≫
        (P σ).inv.app ((res β).obj D) ≫ (U σ).map ((P β).inv.app D) :=
  (liftNatTrans_app ..).trans (by simp [Lifting.iso])

@[reassoc]
theorem semilinearMapQ_twist
    {C : CochainComplex (ModuleCat.{u} R) ℤ} {D : CochainComplex (ModuleCat.{u} S) ℤ}
    (φ : C ⟶ (res σ).obj D) :
    (U α).map (semilinearMapQ σ φ) ≫ (derivedRestrictionTwistIso σ α β e).hom.app (Q.obj D) =
      (P α).hom.app C ≫ semilinearMapQ σ
        ((res α).map φ ≫ (restrictionTwistIso σ α β e).hom.app D) ≫
        (U σ).map ((P β).inv.app D) := by
  simp only [derivedRestrictionTwistIso_hom_app_Q_obj, semilinearMapQ_eq, Functor.map_comp,
    Category.assoc]
  rw [← Functor.map_comp_assoc (U α) ((P σ).inv.app D), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc]

end DerivedCategory
