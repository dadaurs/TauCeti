/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction

/-!
# Adjunctions on nerves of ordinary categories

For nerves of ordinary categories, the homotopy category comparison is fully
faithful on the relevant hom-categories. This lifts an ordinary adjunction to
the bicategory of quasicategories. It applies to insertion adjunctions for
inverse towers of small categories.
-/

@[expose] public section

universe u

open CategoryTheory SSet SSet.QCat

namespace SSet.QCat

variable {X Y : QCat.{u}} {F : X ⟶ Y} {G : Y ⟶ X}
  (hX : ∀ A : SSet.{u}, (ihomHoFunctor A X.obj).FullyFaithful)
  (hY : ∀ A : SSet.{u}, (ihomHoFunctor A Y.obj).FullyFaithful)

/-- Lift a specified adjunction of homotopy categories when the exponential comparisons
into both targets are fully faithful. This hypothesis holds for nerves of small categories. -/
noncomputable def adjunctionOfHomotopyCategory
    (adj : mapHomotopyCategory F.hom ⊣ mapHomotopyCategory G.hom) :
    Bicategory.Adjunction F G := by
  let P := homotopyCategoryPseudofunctor.toPseudofunctor
  let a : Bicategory.Adjunction (P.map F) (P.map G) := adj.toCat
  have := (fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor (X := X) (Y := Y)
    (hY X.obj)).faithful
  have := (fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor (X := Y) (Y := X)
    (hX Y.obj)).faithful
  let u := fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor (X := X) (Y := X)
    (hX X.obj)
  let v := fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor (X := Y) (Y := Y)
    (hY Y.obj)
  exact P.adjunctionOfMap (f := F) (g := G)
    (u.preimage ((P.mapId X).hom ≫ a.unit ≫ (P.mapComp F G).inv))
    (v.preimage ((P.mapComp G F).hom ≫ a.counit ≫ (P.mapId Y).inv))
    a (u.map_preimage _) (v.map_preimage _)

/-- Mapping the lifted adjunction recovers the specified unit and counit in `Cat`. -/
@[simp]
lemma mapAdjunction_adjunctionOfHomotopyCategory
    (adj : mapHomotopyCategory F.hom ⊣ mapHomotopyCategory G.hom) :
    homotopyCategoryPseudofunctor.toPseudofunctor.mapAdjunction
      (adjunctionOfHomotopyCategory (F := F) (G := G) hX hY adj) = adj.toCat := by
  have := (fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor (X := X) (Y := Y)
    (hY X.obj)).faithful
  have := (fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor (X := Y) (Y := X)
    (hX Y.obj)).faithful
  unfold adjunctionOfHomotopyCategory
  exact homotopyCategoryPseudofunctor.toPseudofunctor.mapAdjunction_adjunctionOfMap _ _ _ _ _

end SSet.QCat

namespace CategoryTheory

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {F : C ⥤ D} {G : D ⥤ C}

/-- Conjugating by the canonical equivalences with the homotopy categories of the nerves
recovers the functor on homotopy categories. -/
noncomputable def Functor.nerveHomotopyCategoryIso (F : C ⥤ D) :
    (nerveHomotopyCategoryEquiv C).functor ⋙ F ⋙ (nerveHomotopyCategoryEquiv D).inverse ≅
      mapHomotopyCategory (nerveMap F) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (eqToIso (mapHomotopyCategory_nerveMap_comp_nerveHomotopyCategoryEquiv_functor F).symm) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (nerveHomotopyCategoryEquiv D).unitIso.symm ≪≫
    Functor.rightUnitor _

/-- The adjunction of the homotopy categories of the nerves induced by an ordinary adjunction. -/
noncomputable def Adjunction.nerveHomotopyCategory (adj : F ⊣ G) :
    mapHomotopyCategory (nerveMap F) ⊣ mapHomotopyCategory (nerveMap G) :=
  (((nerveHomotopyCategoryEquiv C).toAdjunction.comp
    (adj.comp (nerveHomotopyCategoryEquiv D).symm.toAdjunction)).ofNatIsoLeft
      F.nerveHomotopyCategoryIso).ofNatIsoRight G.nerveHomotopyCategoryIso

/-- The nerve takes an ordinary adjunction to an adjunction of quasicategories. -/
noncomputable def Adjunction.nerveMap (adj : F ⊣ G) :
    Bicategory.Adjunction
      (ObjectProperty.homMk (nerveMap F) :
        (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩)
      (ObjectProperty.homMk (nerveMap G)) :=
  adjunctionOfHomotopyCategory
    (fun K ↦ .ofFullyFaithful (ihomHoFunctor K (nerve C)))
    (fun K ↦ .ofFullyFaithful (ihomHoFunctor K (nerve D))) adj.nerveHomotopyCategory

end CategoryTheory
