/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence

/-!
# Equivalences detected on homotopy categories

A functor between quasicategories that induces an equivalence of homotopy categories need not be an
equivalence. For a functor between presentable quasicategories that preserves small colimits, this
is true, since the unit and the counit of its adjunction can be tested on homotopy categories.

As an application, let `p : N ⟶ E` be a map to a presentable quasicategory that is surjective on
vertices and on the edges between given vertices. A colimit-preserving endofunctor `R` of `E` with
`p ≫ R ≃ p` is an equivalence.

## Main results

* `SSet.QCat.isCategoricalEquivalence_of_mapHomotopyCategory`.
* `SSet.QCat.isCategoricalEquivalence_of_equivalentFunctors_comp`.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

/-- Equivalent functors induce isomorphic functors of homotopy categories. -/
lemma EquivalentFunctors.nonempty_iso_mapHomotopyCategory {X Y : QCat.{u}} {f g : X ⟶ Y}
    (h : EquivalentFunctors f.hom g.hom) :
    Nonempty (mapHomotopyCategory f.hom ≅ mapHomotopyCategory g.hom) := by
  have hf (f : X ⟶ Y) : (ihomHoFunctor X.obj Y.obj).obj (mk ((ihomObj₀Equiv _ _).symm f.hom)) =
      mapHomotopyCategory f.hom := by
    rw [← QCat.homEquiv_eq_mk, ← QCat.homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj,
      QCat.homotopyCategoryFunctor_obj]
  exact ⟨eqToIso (hf f).symm ≪≫ (ihomHoFunctor _ _).mapIso h.some ≪≫ eqToIso (hf g)⟩

namespace QCat

/-- **Equivalences of presentable quasicategories are detected on homotopy categories**, for
functors that preserve small colimits. -/
theorem isCategoricalEquivalence_of_mapHomotopyCategory {C D : QCat.{max w u}}
    [IsPresentable.{w, u} C.obj] [IsLocallySmall.{w} D.obj] (F : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} F.hom] [(mapHomotopyCategory F.hom).IsEquivalence] :
    IsCategoricalEquivalence F := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_preservesColimitsOfSize.{w, u} F
  have h : IsIso adj.unit := adj.isIso_unit_iff.2
    (CategoryTheory.Adjunction.unit_isIso_of_L_fully_faithful adj.mapHomotopyCategory)
  refine (isCategoricalEquivalence_iff F).2 ⟨
    adj.isWeakHomotopyEquivalence_map_left_of_isIso_unit h,
    (essSurj_mapHomotopyCategory_iff F.hom).1 inferInstance⟩

private lemma isEquivalence_of_comp_iso {A B : Type*} [Category* A] [Category* B] (P : A ⥤ B)
    [P.Full] (hP : Function.Surjective P.obj) (R : B ⥤ B) (β : P ⋙ R ≅ P) : R.IsEquivalence where
  faithful :=
    { map_injective {x y} f g h := by
        obtain ⟨a, rfl⟩ := hP x
        obtain ⟨b, rfl⟩ := hP y
        obtain ⟨f, rfl⟩ := P.map_surjective f
        obtain ⟨g, rfl⟩ := P.map_surjective g
        have hf := β.hom.naturality f
        have hg := β.hom.naturality g
        rw [Functor.comp_map, h] at hf
        exact (cancel_epi (β.hom.app a)).1 (hf.symm.trans hg) }
  full :=
    { map_surjective {x y} h := by
        obtain ⟨a, rfl⟩ := hP x
        obtain ⟨b, rfl⟩ := hP y
        obtain ⟨g, hg⟩ := P.map_surjective (β.inv.app a ≫ h ≫ β.hom.app b)
        refine ⟨P.map g, (cancel_mono (β.hom.app b)).1 ?_⟩
        refine (β.hom.naturality g).trans ?_
        rw [hg, Iso.hom_inv_id_app_assoc] }
  essSurj :=
    { mem_essImage x := by
        obtain ⟨a, rfl⟩ := hP x
        exact ⟨P.obj a, ⟨β.app a⟩⟩ }

/-- A colimit-preserving endofunctor of a presentable quasicategory `E` is an equivalence if it
becomes equivalent to the identity after restriction along a map `p : N ⟶ E` that is surjective on
vertices and edges. -/
theorem isCategoricalEquivalence_of_equivalentFunctors_comp {E : QCat.{max w u}}
    [IsPresentable.{w, u} E.obj] {N : QCat.{max w u}} (p : N ⟶ E)
    (hp : Function.Surjective (p.hom.app (.op ⦋0⦌)))
    (hp' : ∀ {a b : N.obj _⦋0⦌} (e : Edge (p.hom.app _ a) (p.hom.app _ b)),
      ∃ e' : Edge a b, e'.map p.hom = e)
    (R : E ⟶ E) [PreservesColimitsOfSize.{w, u} R.hom]
    (h : EquivalentFunctors (p.hom ≫ R.hom) p.hom) :
    IsCategoricalEquivalence R := by
  have := IsAccessible.isLocallySmall.{w} E.obj
  obtain ⟨β⟩ := EquivalentFunctors.nonempty_iso_mapHomotopyCategory (f := p ≫ R) h
  have : (mapHomotopyCategory p.hom).Full :=
    { map_surjective {x y} f := by
        induction x with | mk a => ?_
        induction y with | mk b => ?_
        obtain ⟨e, rfl⟩ := homMk_surjective f
        obtain ⟨e', rfl⟩ := hp' e
        exact ⟨homMk e', rfl⟩ }
  have := isEquivalence_of_comp_iso (mapHomotopyCategory p.hom) (fun x ↦ by
    induction x with | mk x => ?_
    obtain ⟨a, rfl⟩ := hp x
    exact ⟨mk a, rfl⟩) _
      (eqToIso (mapHomotopyCategory_comp p.hom R.hom).symm ≪≫ β)
  exact isCategoricalEquivalence_of_mapHomotopyCategory.{w, u} R

end QCat

end SSet
