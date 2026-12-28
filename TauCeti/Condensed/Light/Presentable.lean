/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Weak
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.Condensed.Light.Spectra
import Mathlib.CategoryTheory.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ConePreservation

/-!
# Presentability of light condensed objects, and sheafification

Let `C` be a presentable quasicategory. We show that the quasicategory `Cond(C)` of light condensed
objects of `C` is presentable, and that its inclusion in the quasicategory of all functors from the
opposite of the category of light profinite sets to `C` has a left adjoint, the *sheafification*.
In particular light condensed anima and light condensed spectra form presentable quasicategories.

The category of light profinite sets is essentially small. The cones which define light condensed
objects are given by finite disjoint unions and by hypercovers, so up to isomorphism their shapes
are the finite sets and the simplex category. Hence `SSet.conePreserving.isPresentable` applies.

## Main definitions and results

* `LightProfinite.condensedObjects.isPresentable`: `Cond(C)` is presentable if `C` is presentable.
* `LightProfinite.condensedObjects.sheafification`: the sheafification functor, and
  `LightProfinite.condensedObjects.sheafificationAdjunction`: its adjunction with the inclusion.
* `LightProfinite.condensedAnima.isPresentable` and
  `LightProfinite.condensedSpectra.isPresentable`: light condensed anima and light condensed spectra
  form presentable quasicategories.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
* J. Lurie, *Higher Topos Theory*, Propositions 5.5.4.15 and 6.2.2.7.
-/

public section

universe u

open CategoryTheory Limits MonoidalClosed Simplicial Opposite SSet

namespace LightProfinite

/-- The inclusion of a small category in its universe lift. -/
private abbrev shapeUp (J : Type) [SmallCategory J] : J ⥤ Shape.{u} J :=
  (ULiftHomULiftCategory.equiv.{u, u + 1} J).functor

/-- An isomorphism of small categories induces an isomorphism of the nerves of their universe
lifts. -/
private noncomputable def nerveShapeIso {J J' : Type} [SmallCategory J] [SmallCategory J']
    (F : J ⥤ J') (G : J' ⥤ J) (h : F ⋙ G = 𝟭 J) (h' : G ⋙ F = 𝟭 J') :
    nerve (Shape.{u} J) ≅ nerve (Shape.{u} J') where
  hom := nerveMap (shapeDown J ⋙ F ⋙ shapeUp J')
  inv := nerveMap (shapeDown J' ⋙ G ⋙ shapeUp J)
  hom_inv_id := congrArg (fun H : J ⥤ J ↦ nerveMap (shapeDown.{u} J ⋙ H ⋙ shapeUp J)) h
  inv_hom_id := congrArg (fun H : J' ⥤ J' ↦ nerveMap (shapeDown.{u} J' ⋙ H ⋙ shapeUp J')) h'

/-- The shapes of the cones which define light condensed objects, up to isomorphism: the finite sets
and the simplex category. -/
private noncomputable def coverShape (i : Option ℕ) : SSet.{u + 1} :=
  i.elim (nerve (Shape.{u} SimplexCategory)) fun n ↦ nerve (Shape.{u} (Discrete (Fin n)))

private instance (i : Option ℕ) : (coverShape.{u} i).Quasicategory := by
  cases i <;> exact inferInstanceAs (Quasicategory (nerve _))

private instance (i : Option ℕ) : Small.{u} (Σ n : ℕ, (coverShape.{u} i) _⦋n⦌) := by
  cases i with
  | none =>
    have : Small.{0} (Σ n : ℕ, (nerve (Shape.{u} SimplexCategory)) _⦋n⦌) := inferInstance
    exact small_lift.{_, u, 0} (Σ n : ℕ, (nerve (Shape.{u} SimplexCategory)) _⦋n⦌)
  | some m =>
    have : Small.{0} (Σ n : ℕ, (nerve (Shape.{u} (Discrete (Fin m)))) _⦋n⦌) := inferInstance
    exact small_lift.{_, u, 0} (Σ n : ℕ, (nerve (Shape.{u} (Discrete (Fin m)))) _⦋n⦌)

private lemma exists_iso_coverShape ⦃T : SSet.{u + 1}⦄ (q : T ⟶ nerve LightProfinite.{u}ᵒᵖ)
    (e : (slice q) _⦋0⦌) (he : e ∈ coverCones q) : ∃ i, Nonempty (T ≅ coverShape.{u} i) := by
  obtain ⟨c, hc⟩ | ⟨X, hX⟩ := he
  · rename_i I _ S
    let t := Finite.equivFin I
    refine ⟨some (Nat.card I), ⟨nerveShapeIso (Discrete.functor fun i ↦ ⟨t i⟩)
      (Discrete.functor fun i ↦ ⟨t.symm i⟩) ?_ ?_⟩⟩
    · exact CategoryTheory.Functor.ext (fun i ↦ by simp) fun _ _ _ ↦ Subsingleton.elim _ _
    · exact CategoryTheory.Functor.ext (fun i ↦ by simp) fun _ _ _ ↦ Subsingleton.elim _ _
  · exact ⟨none, ⟨Iso.refl _⟩⟩

/-- A small model of the opposite of the category of light profinite sets, with its objects and
morphisms lifted to the universe of the nerve. -/
private abbrev SmallSite : Type (u + 1) :=
  AsSmall.{u + 1} (SmallModel.{u} LightProfinite.{u}ᵒᵖ)

/-- The equivalence of the small model with the opposite of the category of light profinite sets,
whose morphisms are lifted to the universe of the nerve. -/
private noncomputable def smallSiteEquivalence :
    SmallSite.{u} ≌ ULiftHom.{u + 1} LightProfinite.{u}ᵒᵖ :=
  AsSmall.equiv.symm.trans
    ((equivSmallModel.{u} LightProfinite.{u}ᵒᵖ).symm.trans ULiftHom.equiv)

private instance : Small.{u} (Σ n : ℕ, (nerve SmallSite.{u}) _⦋n⦌) := by
  have (n : ℕ) : Small.{u} ((nerve SmallSite.{u}) _⦋n⦌) :=
    small_of_injective (β := ComposableArrows (SmallModel.{u} LightProfinite.{u}ᵒᵖ) n)
      (f := fun s ↦ s ⋙ AsSmall.down) fun s t h ↦ congrArg (· ⋙ AsSmall.up) h
  infer_instance

/-- Lifting the morphisms of a category to a larger universe does not change its nerve. -/
private noncomputable def nerveLiftIso :
    nerve (ULiftHom.{u + 1} LightProfinite.{u}ᵒᵖ) ≅ nerve LightProfinite.{u}ᵒᵖ where
  hom := { app n := ↾fun s ↦ s ⋙ ULiftHom.down }
  inv := { app n := ↾fun s ↦ s ⋙ ULiftHom.up }
  hom_inv_id := rfl
  inv_hom_id := rfl

private lemma exists_smallSite :
    ∃ r : (⟨nerve SmallSite.{u}, inferInstance⟩ : QCat.{u + 1}) ⟶
      ⟨nerve LightProfinite.{u}ᵒᵖ, inferInstance⟩, QCat.IsCategoricalEquivalence r := by
  let i : (⟨nerve (ULiftHom.{u + 1} LightProfinite.{u}ᵒᵖ), inferInstance⟩ : QCat.{u + 1}) ≅
      ⟨nerve LightProfinite.{u}ᵒᵖ, inferInstance⟩ := ObjectProperty.isoMk _ nerveLiftIso
  exact ⟨_, ((QCat.isCategoricalEquivalence_homMk_nerveMap_iff
    smallSiteEquivalence.{u}.functor).2 inferInstance).comp (.of_isIso i.hom)⟩

/-- The nerve of the opposite of the category of light profinite sets is equivalent to a small
quasicategory. -/
theorem exists_small_isWeakCategoricalEquivalence :
    ∃ (A : SSet.{u + 1}) (_ : A.Quasicategory) (_ : Small.{u} (Σ n : ℕ, A _⦋n⦌))
      (k : nerve LightProfinite.{u}ᵒᵖ ⟶ A), IsWeakCategoricalEquivalence k := by
  obtain ⟨r, hr⟩ := exists_smallSite.{u}
  obtain ⟨e, -⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 hr
  have h : QCat.IsCategoricalEquivalence e.inv :=
    (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  exact ⟨nerve SmallSite.{u}, inferInstance, inferInstance, e.inv.hom,
    h.isWeakCategoricalEquivalence⟩

/-- The shapes of the cones which define light condensed objects are small quasicategories, and form
a countable set up to isomorphism. -/
theorem exists_shapes_coverCones :
    ∃ (J : Option ℕ → SSet.{u + 1}) (_ : ∀ i, (J i).Quasicategory)
      (_ : ∀ i, Small.{u} (Σ n : ℕ, (J i) _⦋n⦌)),
      ∀ ⦃T : SSet.{u + 1}⦄ (q : T ⟶ nerve LightProfinite.{u}ᵒᵖ), ∀ e ∈ coverCones q,
        ∃ i, Nonempty (T ≅ J i) :=
  ⟨coverShape, inferInstance, inferInstance, exists_iso_coverShape⟩

namespace condensedObjects

section

variable (C : SSet.{u + 1}) [C.Quasicategory] [SSet.IsPresentable.{u, u + 1} C]

/-- **The quasicategory of light condensed objects of a presentable quasicategory is
presentable.** -/
instance isPresentable : SSet.IsPresentable.{u, u + 1} (condensedObjects C : SSet) :=
  conePreserving.isPresentable (K := ⟨nerve LightProfinite.{u}ᵒᵖ, inferInstance⟩)
    (W := coverCones) exists_smallSite.choose_spec
    coverShape.{u} exists_iso_coverShape C

/-- The functors from the opposite of the category of light profinite sets to a presentable
quasicategory form a presentable quasicategory. -/
instance isPresentable_presheaves :
    SSet.IsPresentable.{u, u + 1} ((ihom (nerve LightProfinite.{u}ᵒᵖ)).obj C) :=
  isPresentable_ihom_of_isCategoricalEquivalence
    (K := ⟨nerve LightProfinite.{u}ᵒᵖ, inferInstance⟩)
    exists_smallSite.choose_spec C

/-- The inclusion of the light condensed objects in all functors is accessible. -/
theorem isAccessibleFunctor_ι : IsAccessibleFunctor.{u} (condensedObjects C).ι :=
  conePreserving.isAccessibleFunctor_ι (K := ⟨nerve LightProfinite.{u}ᵒᵖ, inferInstance⟩)
    (W := coverCones) exists_smallSite.choose_spec
    coverShape.{u} exists_iso_coverShape C

private theorem exists_adjunction :
    ∃ (L : (⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj C, inferInstance⟩ : QCat.{u + 1}) ⟶
        ⟨condensedObjects C, inferInstance⟩)
      (_ : Bicategory.Adjunction L (ObjectProperty.homMk (condensedObjects C).ι)),
      (condensedObjects C).ι ≫ L.hom = 𝟙 _ :=
  conePreserving.exists_adjunction (K := ⟨nerve LightProfinite.{u}ᵒᵖ, inferInstance⟩)
    (W := coverCones) exists_smallSite.choose_spec
    coverShape.{u} exists_iso_coverShape C

/-- **Sheafification**: the functor which sends a functor from the opposite of the category of light
profinite sets to a presentable quasicategory `C` to the associated light condensed object. -/
noncomputable def sheafification :
    (⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj C, inferInstance⟩ : QCat.{u + 1}) ⟶
      ⟨condensedObjects C, inferInstance⟩ :=
  (exists_adjunction C).choose

/-- Sheafification is left adjoint to the inclusion of the light condensed objects. -/
noncomputable def sheafificationAdjunction :
    Bicategory.Adjunction (sheafification C) (ObjectProperty.homMk (condensedObjects C).ι) :=
  (exists_adjunction C).choose_spec.choose

/-- Sheafification is the identity on light condensed objects. -/
@[reassoc (attr := simp)]
theorem ι_sheafification : (condensedObjects C).ι ≫ (sheafification C).hom = 𝟙 _ :=
  (exists_adjunction C).choose_spec.choose_spec

end

end condensedObjects

/-- **Light condensed anima form a presentable quasicategory.** -/
instance condensedAnima.isPresentable : SSet.IsPresentable.{u, u + 1} condensedAnima.{u} :=
  condensedObjects.isPresentable _

/-- **Light condensed spectra form a presentable quasicategory.** -/
instance condensedSpectra.isPresentable : SSet.IsPresentable.{u, u + 1} condensedSpectra.{u} :=
  condensedObjects.isPresentable _

end LightProfinite
