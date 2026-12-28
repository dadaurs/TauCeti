/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.OfMono

/-!
# Families of functors in mapping spaces of `Cat∞`

The mapping space from `X` to `Y` in a subcategory of the simplicial presentation of `Cat∞` is a
simplicial subset of `Fun(X, Y)`, by the monomorphism `SSet.CatInftyΔ.toSSet`. A map
`T ⟶ Fun(X, Y)` factors through it when the vertices of `T` go to functors in the subcategory and
the edges of `T` go to equivalences.

## Main results

* `SSet.CatInftyΔ.exists_comp_toSSet_map_eq`: the factorization criterion.
* `SSet.CatInftyΔ.property_toSSet_map_app` and `SSet.CatInftyΔ.isEquivalence_toSSet_map_app`: the
  converse.
-/

public section

open CategoryTheory MonoidalCategory SimplicialCategory SimplicialNerve MonoidalClosed Simplicial
  SSet.QCat

universe u

namespace SSet.CatInftyΔ

/-- Precomposition is compatible with a simplicial functor `Φ`, for a morphism `f` with
image `g`. -/
lemma eHomWhiskerRight_comp_map {C D : Type*} [Category.{u} C] [Category.{u} D]
    [SimplicialCategory.{u} C] [SimplicialCategory.{u} D] (Φ : EnrichedFunctor SSet.{u} C D)
    {A B : C} (f : A ⟶ B) (g : Φ.obj A ⟶ Φ.obj B)
    (h : eHomEquiv SSet f ≫ Φ.map A B = eHomEquiv SSet g) (Z : C) :
    eHomWhiskerRight SSet f Z ≫ Φ.map A Z = Φ.map B Z ≫ eHomWhiskerRight SSet g (Φ.obj Z) := by
  simp only [eHomWhiskerRight, Category.assoc, Φ.map_comp, ← h, comp_whiskerRight,
    leftUnitor_inv_naturality_assoc, tensorHom_def']
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc]

variable (P : ObjectProperty QCat.{u}) (W : FunctorProperty.{u}) [W.IsMultiplicative]
  {X Y : QCat.{u}} (hX : P X) (hY : P Y)

/-- The morphism of the restricted simplicial category given by a functor satisfying `W`. -/
@[expose]
noncomputable def homMk (F : X ⟶ Y) (hF : W F) : objMk P W X hX ⟶ objMk P W Y hY :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (InducedCategory.homMk F.hom), hF⟩

/-- The vertex of the mapping space given by a functor is the functor in `Fun(X, Y)`. -/
@[reassoc]
lemma eHomEquiv_homMk_toSSet_map (F : X ⟶ Y) (hF : W F) :
    eHomEquiv SSet (homMk P W hX hY F hF) ≫ (toSSet P W).map (objMk P W X hX) (objMk P W Y hY) =
      eHomEquiv SSet F := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((ihom X.obj).obj Y.obj).core.ι)
    (WideSubcategory.eHomEquiv_ι (homMk P W hX hY F hF).hom)).trans ?_)
  exact CoreEnriched.eHomEquiv_ι _

/-- Precomposition with a functor on mapping spaces is the restriction of precomposition on
quasicategories of functors. -/
@[reassoc]
lemma eHomWhiskerRight_homMk_toSSet_map (F : X ⟶ Y) (hF : W F) (Z : subcategory P W) :
    eHomWhiskerRight SSet (homMk P W hX hY F hF) Z ≫ (toSSet P W).map (objMk P W X hX) Z =
      (toSSet P W).map (objMk P W Y hY) Z ≫ (pre F.hom).app ((toSSet P W).obj Z) := by
  refine .trans ?_ (congrArg (_ ≫ ·) (eHomWhiskerRight_eq F.hom ((toSSet P W).obj Z)))
  exact eHomWhiskerRight_comp_map (toSSet P W) (homMk P W hX hY F hF) F.hom
    (eHomEquiv_homMk_toSSet_map P W hX hY F hF) Z

/-- The vertices of a mapping space of a subcategory of `Cat∞` are functors in the subcategory. -/
lemma property_toSSet_map_app (x : (sHom (objMk P W X hX) (objMk P W Y hY)) _⦋0⦌) :
    W ((homEquiv' X Y).symm (((toSSet P W).map (objMk P W X hX) (objMk P W Y hY)).app _ x)) := by
  have h := (range_le_functorsOfProperty_iff W ((sHomIso P W hX hY).hom ≫
    (functorsOfProperty W X Y : SSet).core.ι ≫ (functorsOfProperty W X Y).ι)).1 (by
      rintro _ _ ⟨y, rfl⟩
      exact ((sHomIso P W hX hY).hom.app _ y).val.property) x
  rwa [sHomIso_hom_ι_ι] at h

/-- The edges of a mapping space of a subcategory of `Cat∞` are equivalences of functors. -/
lemma isEquivalence_toSSet_map_app (x : (sHom (objMk P W X hX) (objMk P W Y hY)) _⦋1⦌) :
    (Edge.mk' (((toSSet P W).map (objMk P W X hX) (objMk P W Y hY)).app _ x)).IsEquivalence := by
  have h := (range_le_core_iff (forget.map _ _ : sHom (ofQCat X) (ofQCat Y) ⟶ _)).1 ?_
    (((inclusion (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat)).map
      (objMk P W X hX) (objMk P W Y hY)).app _ x)
  · exact h
  · rintro _ _ ⟨y, rfl⟩
    exact y.property

/-- A map to a quasicategory of functors factors through the mapping space of a subcategory of
`Cat∞` if it sends vertices to functors in the subcategory and edges to equivalences. -/
theorem exists_comp_toSSet_map_eq {T : SSet.{u}} (f : T ⟶ (ihom X.obj).obj Y.obj)
    (hW : ∀ x : T _⦋0⦌, W ((homEquiv' X Y).symm (f.app _ x)))
    (hf : ∀ x : T _⦋1⦌, (Edge.mk' (f.app _ x)).IsEquivalence) :
    ∃ g : T ⟶ sHom (objMk P W X hX) (objMk P W Y hY),
      g ≫ (toSSet P W).map (objMk P W X hX) (objMk P W Y hY) = f := by
  let g₁ : T ⟶ (functorsOfProperty W X Y : SSet) :=
    Subcomplex.lift f ((range_le_functorsOfProperty_iff W f).2 hW)
  have hg₁ : g₁ ≫ (functorsOfProperty W X Y).ι = f := Subcomplex.lift_ι _ _
  have hg₂ : Subcomplex.range g₁ ≤ (functorsOfProperty W X Y : SSet).core := by
    rw [range_le_core_iff]
    intro x
    have := Edge.isEquivalence_map_iff_of_isFullyFaithful (functorsOfProperty W X Y).ι
      (Edge.mk' (g₁.app _ x))
    exact this.1 ((Edge.isEquivalence_iff_of_edge_eq (by simp [← hg₁])).1 (hf x))
  refine ⟨Subcomplex.lift g₁ hg₂ ≫ (sHomIso P W hX hY).inv, ?_⟩
  refine (congrArg (_ ≫ ·) (sHomIso_hom_ι_ι P W hX hY).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans
    ((Subcomplex.lift_ι_assoc _ _ _).trans hg₁))

end SSet.CatInftyΔ
