/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ReductionDiagram

/-!
# Composition of changes of base for reduced algebra diagrams

Maps of diagrams over ring homomorphisms compose using the comparison
between restriction along the composite and successive restrictions. Taking
quotients commutes with that composition and preserves identity maps.
-/

public noncomputable section

open CategoryTheory

namespace CommAlgCat

universe v

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {C : Type*} [Category* C] {X : C ⥤ CommAlgCat.{v} R} {Y : C ⥤ CommAlgCat.{v} S}
  {Z : C ⥤ CommAlgCat.{v} T} (φ : R →+* S) (ψ : S →+* T)
  (a : X ⟶ Y ⋙ restrictScalars φ) (b : Y ⟶ Z ⋙ restrictScalars ψ)

/-- Identity map viewed over the identity homomorphism of the base ring. -/
@[expose] def idAlong (X : C ⥤ CommAlgCat.{v} R) : X ⟶ X ⋙ restrictScalars (RingHom.id R) :=
  Functor.whiskerLeft X (RingHom.commAlgCatRestrictScalarsId _ rfl).inv

theorem idAlong_apply (i : C) (x : X.obj i) : ((idAlong X).app i).hom x = x :=
  RingHom.commAlgCatRestrictScalarsId_inv_app_hom_apply _ _ _ _

/-- Compose maps of diagrams lying over two composable ring homomorphisms. -/
@[expose] def compAlong (a : X ⟶ Y ⋙ restrictScalars φ) (b : Y ⟶ Z ⋙ restrictScalars ψ) :
    X ⟶ Z ⋙ restrictScalars (ψ.comp φ) :=
  a ≫ Functor.whiskerRight b (restrictScalars φ) ≫
    Functor.whiskerLeft Z (RingHom.commAlgCatRestrictScalarsComp φ ψ _ rfl).inv

theorem compAlong_apply (i : C) (x : X.obj i) :
    ((compAlong φ ψ a b).app i).hom x = (b.app i).hom ((a.app i).hom x) :=
  RingHom.commAlgCatRestrictScalarsComp_inv_app_hom_apply φ ψ _ rfl _ _

variable {I : Ideal R} {J : Ideal S} {K : Ideal T}
  (h : I.map φ ≤ J) (k : J.map ψ ≤ K)

include h k in
theorem map_le_comp : I.map (ψ.comp φ) ≤ K :=
  (Ideal.map_map φ ψ).ge.trans ((Ideal.map_mono h).trans k)

/-- The canonical identity is preserved by reduction. -/
theorem reductionAlong_id (I : Ideal R) :
    reductionAlong (RingHom.id R) (idAlong X) (Ideal.map_id I).le =
      idAlong (X ⋙ reduction I) := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R (X.obj i))) x
  rw [reductionAlong_mk, idAlong_apply]
  exact (idAlong_apply (X := X ⋙ reduction I) i _).symm

/-- A map on the quotients is determined by its values on representatives. -/
theorem reductionAlong_unique (d : X ⋙ reduction I ⟶ (Y ⋙ reduction J) ⋙ restrictScalars φ)
    (hd : ∀ i (x : X.obj i), (d.app i).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((a.app i).hom x)) :
    reductionAlong φ a h = d := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R (X.obj i))) x
  exact (reductionAlong_mk φ a h i x).trans (hd i x).symm

/-- Reducing along a composite equals composing the reduced maps. -/
theorem reductionAlong_comp :
    reductionAlong (ψ.comp φ) (compAlong φ ψ a b) (map_le_comp φ ψ h k) =
      compAlong φ ψ (reductionAlong φ a h) (reductionAlong ψ b k) := by
  apply reductionAlong_unique
  intro i x
  refine (compAlong_apply φ ψ (reductionAlong φ a h) (reductionAlong ψ b k) i _).trans ?_
  rw [reductionAlong_mk, compAlong_apply]
  exact reductionAlong_mk ψ b k i ((a.app i).hom x)

end CommAlgCat
