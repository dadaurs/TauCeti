/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Colimits
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Product
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.PrecompositionQCat
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.InternalHom

/-!
# Weak categorical equivalences of simplicial sets

A map `f : A ⟶ B` of simplicial sets is a weak categorical equivalence if precomposition with `f`
is a categorical equivalence `Fun(B, Q) ⟶ Fun(A, Q)` for every quasicategory `Q`. In terms of
localizations, this says that `f` is a localization at the empty set of edges. These are the weak
equivalences of the Joyal model structure, but no model structure is used here.

Weak categorical equivalences satisfy the two out of three property, and they are stable under
products with a fixed simplicial set. Those that are monomorphisms are moreover stable under
pushouts and under pushout products with monomorphisms, and maps to a quasicategory extend along
them.

## Main declarations

* `SSet.weakCategoricalEquivalences`: the class of weak categorical equivalences.
* `SSet.weakCategoricalEquivalences_iff`: detection on homotopy categories of diagrams.
* `SSet.weakCategoricalEquivalences.unionProd_ι`: pushout products of a monic weak categorical
  equivalence with monomorphisms.
* `SSet.weakCategoricalEquivalences.exists_extension`: extension of maps to quasicategories.
* `SSet.weakCategoricalEquivalences.hasLiftingProperty_pre`: monic weak categorical equivalences
  lift against restriction of diagrams along a monomorphism. Conversely, this lifting property
  implies that a map is a weak categorical equivalence, by
  `SSet.weakCategoricalEquivalences.of_hasLiftingProperty_pre`.

## References

* A. Joyal, *The theory of quasi-categories and its applications*, Section 2.
* J. Lurie, *Higher Topos Theory*, Section 2.2.5.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

universe u

namespace SSet

/-- The class of weak categorical equivalences: maps `A ⟶ B` along which restriction of diagrams
`Fun(B, Q) ⟶ Fun(A, Q)` is a categorical equivalence for every quasicategory `Q`. -/
def weakCategoricalEquivalences : MorphismProperty SSet.{u} := fun _ _ f ↦ IsLocalization f ∅

lemma weakCategoricalEquivalences_iff_isLocalization {A B : SSet.{u}} (f : A ⟶ B) :
    weakCategoricalEquivalences f ↔ IsLocalization f ∅ := Iff.rfl

/-- Weak categorical equivalences are detected by the homotopy categories of diagrams. -/
lemma weakCategoricalEquivalences_iff {A B : SSet.{u}} (f : A ⟶ B) :
    weakCategoricalEquivalences f ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence :=
  isLocalization_empty_iff_isEquivalence_hoFunctor_map_pre f

namespace weakCategoricalEquivalences

private lemma toFunctor_map_pre_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (Q : SSet.{u}) :
    (hoFunctor.map ((pre (f ≫ g)).app Q)).toFunctor =
      (hoFunctor.map ((pre g).app Q)).toFunctor ⋙ (hoFunctor.map ((pre f).app Q)).toFunctor := by
  rw [pre_map, NatTrans.comp_app, Functor.map_comp, Cat.Hom.comp_toFunctor]

instance : weakCategoricalEquivalences.{u}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    rw [weakCategoricalEquivalences_iff] at *
    intro Q _
    rw [toFunctor_map_pre_comp]
    have := hf Q
    have := hg Q
    infer_instance
  of_postcomp f g hg hfg := by
    rw [weakCategoricalEquivalences_iff] at *
    intro Q _
    have h := hfg Q
    rw [toFunctor_map_pre_comp] at h
    have := hg Q
    exact Functor.isEquivalence_of_comp_left (hoFunctor.map ((pre g).app Q)).toFunctor _
  of_precomp f g hf hfg := by
    rw [weakCategoricalEquivalences_iff] at *
    intro Q _
    exact (isEquivalence_hoFunctor_map_pre_comp_iff f g Q (hf Q)).mp (hfg Q)

lemma of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] : weakCategoricalEquivalences f :=
  (weakCategoricalEquivalences_iff f).mpr fun Q _ ↦ isEquivalence_hoFunctor_map_pre_of_isIso f Q

instance : weakCategoricalEquivalences.{u}.ContainsIdentities := ⟨fun _ ↦ of_isIso _⟩

instance : weakCategoricalEquivalences.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ of_isIso f

/-- Categorical equivalences of quasicategories are weak categorical equivalences. -/
lemma of_isCategoricalEquivalence {A B : QCat.{u}} {f : A ⟶ B}
    (hf : QCat.IsCategoricalEquivalence f) : weakCategoricalEquivalences f.hom :=
  (weakCategoricalEquivalences_iff _).mpr fun Q _ ↦
    (hf.pre_app Q).isEquivalence_mapHomotopyCategory

variable {A B : SSet.{u}} {f : A ⟶ B}

lemma whiskerLeft (hf : weakCategoricalEquivalences f) (K : SSet.{u}) :
    weakCategoricalEquivalences (K ◁ f) := by
  simpa using! IsLocalization.whiskerLeft hf K

lemma whiskerRight (hf : weakCategoricalEquivalences f) (K : SSet.{u}) :
    weakCategoricalEquivalences (f ▷ K) := by
  simpa using! IsLocalization.whiskerRight hf K

/-- Pushouts of a monic weak categorical equivalence are weak categorical equivalences. -/
lemma of_isPushout {C D : SSet.{u}} {g : A ⟶ C} {g' : B ⟶ D} {f' : C ⟶ D}
    (sq : IsPushout f g g' f') [Mono f] (hf : weakCategoricalEquivalences f) :
    weakCategoricalEquivalences f' := by
  have h := IsLocalization.of_isPushout (IsPushout.id_horiz g) sq (f₀ := 𝟙 A) (f₁ := f)
    (f₂ := 𝟙 C) (f := f') (by simp) sq.w.symm (by simp) (of_isIso _) hf (of_isIso _)
  simpa using! h

instance : (MorphismProperty.monomorphisms SSet.{u} ⊓
    weakCategoricalEquivalences).IsStableUnderCobaseChange where
  of_isPushout sq h := ⟨MorphismProperty.of_isPushout sq h.1,
    have : Mono _ := h.1
    of_isPushout sq.flip h.2⟩

/-- The inclusion `L × A ∪ T × B ⟶ L × B` for a monic weak categorical equivalence `A ⟶ B` and a
subcomplex `T` of `L`. -/
lemma unionProd_ι (hf : weakCategoricalEquivalences f) [Mono f] {L : SSet.{u}}
    (T : L.Subcomplex) :
    weakCategoricalEquivalences (T.unionProd (Subcomplex.range f)).ι := by
  have hr : weakCategoricalEquivalences (Subcomplex.range f).ι := by
    refine weakCategoricalEquivalences.of_precomp (Subcomplex.toRange f) _ (of_isIso _) ?_
    rwa [Subcomplex.toRange_ι]
  have : Mono ((T : SSet) ◁ (Subcomplex.range f).ι) := (tensorLeft (T : SSet)).map_mono _
  have h := of_isPushout (Subcomplex.unionProd.isPushout T (Subcomplex.range f)).flip
    (hr.whiskerLeft _)
  refine weakCategoricalEquivalences.of_precomp _ _ h ?_
  rw [Subcomplex.unionProd.ι₁_ι]
  exact hr.whiskerLeft L

/-- Maps to a quasicategory extend along a monic weak categorical equivalence. -/
theorem exists_extension (hf : weakCategoricalEquivalences f) [Mono f] {Q : SSet.{u}}
    [Q.Quasicategory] (g : A ⟶ Q) : ∃ h : B ⟶ Q, f ≫ h = g :=
  (IsLocalization.exists_extension_iff hf g).mpr (by simp)

/-- Monic weak categorical equivalences lift against the restriction `Fun(L, Q) ⟶ Fun(K, Q)` of
diagrams in a quasicategory along a monomorphism `K ⟶ L`. -/
theorem hasLiftingProperty_pre (hf : weakCategoricalEquivalences f) [Mono f] {K L : SSet.{u}}
    (j : K ⟶ L) [Mono j] (Q : SSet.{u}) [Q.Quasicategory] :
    HasLiftingProperty f ((pre j).app Q) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_of_exists_extension_unionProd_range j
    (Subcomplex.range f) (inv (Subcomplex.toRange f) ≫ a) b
    (by rw [Category.assoc, sq.w, IsIso.inv_comp_eq, ← Category.assoc, Subcomplex.toRange_ι])
    fun g _ _ ↦ (hf.unionProd_ι _).exists_extension g
  refine ⟨⟨⟨l, ?_, h₂⟩⟩⟩
  rw [← Subcomplex.toRange_ι f, Category.assoc, h₁, IsIso.hom_inv_id_assoc]

/-- A map which lifts against the restrictions `Fun(L, Q) ⟶ Fun(K, Q)` for all monomorphisms
`K ⟶ L` and all quasicategories `Q` is a weak categorical equivalence. -/
theorem of_hasLiftingProperty_pre
    (h : ∀ {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (Q : SSet.{u}) [Q.Quasicategory],
      HasLiftingProperty f ((pre j).app Q)) : weakCategoricalEquivalences f := by
  rw [weakCategoricalEquivalences_iff]
  intro Q _
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp ((pre f).app Q) := by
    intro K L j (_ : Mono j)
    refine ⟨fun {a b} sq ↦ ?_⟩
    have := h j Q
    have sq' : CommSq (ihomSwapEquiv _ _ _ b) f ((pre j).app Q) (ihomSwapEquiv _ _ _ a) :=
      ⟨by rw [← ihomSwapEquiv_comp, ← sq.w, ihomSwapEquiv_comp_pre_app]⟩
    refine ⟨⟨⟨(ihomSwapEquiv _ _ _).symm sq'.lift, ?_, ?_⟩⟩⟩
    · apply (ihomSwapEquiv _ _ _).injective
      rw [ihomSwapEquiv_comp, Equiv.apply_symm_apply, sq'.fac_right]
    · apply (ihomSwapEquiv _ _ _).injective
      rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, sq'.fac_left]
  exact (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨(ihom B).obj Q, inferInstance⟩) (Y := ⟨(ihom A).obj Q, inferInstance⟩)
    (p := ObjectProperty.homMk ((pre f).app Q)) hp).isEquivalence_mapHomotopyCategory

/-- A trivial fibration is a weak categorical equivalence. -/
lemma of_rlp_monomorphisms (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) :
    weakCategoricalEquivalences f := by
  have := isSplitEpi_of_rlp_monomorphisms hf
  refine (weakCategoricalEquivalences_iff f).mpr
    (isEquivalence_hoFunctor_map_pre_of_exists_extension f fun T _ v ↦ ⟨section_ f ≫ v, ?_, ?_⟩)
  · obtain ⟨e⟩ := HomotopyCategory.nonempty_iso_mk_ihom_of_rlp_monomorphisms hf
      (a := f ≫ section_ f) (b := 𝟙 A) (by simp)
    have h (k : A ⟶ A) : (mapHomotopyCategory ((ihom A).map v)).obj
        (HomotopyCategory.mk ((ihomObj₀Equiv A A).symm k)) =
          HomotopyCategory.mk ((ihomObj₀Equiv A T).symm (k ≫ v)) := by
      change HomotopyCategory.mk (((ihom A).map v).app _ ((ihomObj₀Equiv A A).symm k)) = _
      congr 1
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, yonedaEquiv_symm_ihomObj₀Equiv_symm,
        yonedaEquiv_symm_ihomObj₀Equiv_symm, ← curry_natural_right, Category.assoc]
    exact ⟨eqToIso (by rw [h, Category.assoc]) ≪≫
      (mapHomotopyCategory ((ihom A).map v)).mapIso e ≪≫
        eqToIso (by rw [h, Category.id_comp])⟩
  · intro U _ t g h
    exact ⟨eqToIso (by rw [Category.assoc, h, IsSplitEpi.id_assoc])⟩

end weakCategoricalEquivalences

end SSet
