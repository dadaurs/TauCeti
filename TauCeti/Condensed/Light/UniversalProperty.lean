/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumPresentation
public import TauCeti.Condensed.Light.Presentable
public import TauCeti.Condensed.Light.Spectra
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.ConePresentation

/-!
# The universal property of light condensed spectra

We show that the quasicategory `Cond(Sp)` of light condensed spectra is the free stable
quasicategory with small colimits on the category of light profinite sets, subject to the relations
that finite disjoint unions are coproducts and that the cocones of light profinite hypercovers are
colimit cocones. More precisely, there is a functor `S ↦ 𝕊[S]` from light profinite sets to
`Cond(Sp)` such that restriction along it is an equivalence from the functors `Cond(Sp) ⟶ D` which
preserve small colimits to the functors from light profinite sets to `D` which satisfy these
relations, for all locally small stable quasicategories `D` with small colimits.

The functor `S ↦ 𝕊[S]` is the composite of sheafification with a functor to all functors from
the opposite of the category of light profinite sets to spectra, the free presheaves of spectra. The
universal property of the latter includes that of all localizations given by classes of cones.

## Main definitions

* `LightProfinite.freePresheaf`: the free presheaves of spectra on light profinite sets.
* `LightProfinite.condensedSpectra.free`: the functor `S ↦ 𝕊[S]`.

## Main results

* `LightProfinite.isUniversal_freePresheaf_comp`: the universal property of localizations.
* `LightProfinite.condensedSpectra.isUniversal_free`: the universal property of `Cond(Sp)`.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
* J. Lurie, *Higher Algebra*, Corollary 1.4.4.5 and §4.8.2.
-/

public section

universe u

open CategoryTheory MonoidalClosed Opposite Simplicial SSet ColimitSketch

namespace LightProfinite

private lemma exists_freePresheaf :
    ∃ m : (nerve LightProfinite.{u}ᵒᵖ).op ⟶ (ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u},
      ∀ (W : ConeClass (nerve LightProfinite.{u}ᵒᵖ))
      (_ : ∀ ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ), (W q).Nonempty →
        Small.{u} (Σ n : ℕ, J _⦋n⦌))
      (Z : QCat.{u + 1}) (_ : cocompleteStable.{u} Z)
      (L : (⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}, inferInstance⟩ :
        QCat.{u + 1}) ⟶ Z)
      (G : Z ⟶ (⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}, inferInstance⟩ :
        QCat.{u + 1}))
      (_ : Bicategory.Adjunction L G) [IsFullyFaithful G.hom],
      (∀ F : ((ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}) _⦋0⦌,
        PreservesCones W (ihomObj₀Equiv _ _ F) ↔
          (mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk F)) →
      IsUniversal (X := ofCones.{u} W) cocompleteStable.{u} (m ≫ L.hom) := by
  obtain ⟨A, _, _, k, hk⟩ := exists_small_isWeakCategoricalEquivalence.{u}
  exact spectra.exists_forall_isUniversal hk

/-- The functor which sends a light profinite set `S` to the free presheaf of spectra on `S`. -/
noncomputable def freePresheaf :
    (nerve LightProfinite.{u}ᵒᵖ).op ⟶ (ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u} :=
  exists_freePresheaf.{u}.choose

/-- **Localizations of presheaves of spectra.** Let `W` be a class of small cones in the opposite of
the category of light profinite sets, and let `L ⊣ G` be a reflection of the presheaves of spectra
whose local objects are the presheaves which take the cones in `W` to limit cones. Then the
composite of the free presheaves and `L` is universal among the functors from light profinite sets
to locally small stable quasicategories with small colimits which take the opposites of the
cones in `W` to colimit cocones. -/
theorem isUniversal_freePresheaf_comp {W : ConeClass (nerve LightProfinite.{u}ᵒᵖ)}
    (hW : ∀ ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ), (W q).Nonempty →
      Small.{u} (Σ n : ℕ, J _⦋n⦌))
    {Z : QCat.{u + 1}} (hZ : cocompleteStable.{u} Z)
    {L : (⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}, inferInstance⟩ :
      QCat.{u + 1}) ⟶ Z}
    {G : Z ⟶ (⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}, inferInstance⟩ :
      QCat.{u + 1})}
    (adj : Bicategory.Adjunction L G) [IsFullyFaithful G.hom]
    (hG : ∀ F : ((ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}) _⦋0⦌,
      PreservesCones W (ihomObj₀Equiv _ _ F) ↔
        (mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk F)) :
    IsUniversal (X := ofCones.{u} W) cocompleteStable.{u} (freePresheaf.{u} ≫ L.hom) :=
  exists_freePresheaf.{u}.choose_spec W hW Z hZ L G adj hG

namespace condensedSpectra

/-- The cones which define light condensed objects have small shapes. -/
lemma small_of_nonempty_coverCones ⦃T : SSet.{u + 1}⦄ (q : T ⟶ nerve LightProfinite.{u}ᵒᵖ)
    (h : (coverCones q).Nonempty) : Small.{u} (Σ n : ℕ, T _⦋n⦌) := by
  obtain ⟨J, _, _, hJ⟩ := exists_shapes_coverCones.{u}
  obtain ⟨e, he⟩ := h
  obtain ⟨i, ⟨t⟩⟩ := hJ q e he
  exact small_map (Equiv.sigmaCongrRight fun n ↦ (t.app (op ⦋n⦌)).toEquiv)

/-- Light condensed spectra form a locally small stable quasicategory with small colimits. -/
theorem cocompleteStable_condensedSpectra :
    cocompleteStable.{u} ⟨condensedSpectra.{u}, inferInstance⟩ :=
  ⟨isStable, inferInstance, IsAccessible.isLocallySmall.{u} _⟩

/-- The functor `S ↦ 𝕊[S]` from light profinite sets to light condensed spectra. -/
@[expose]
noncomputable def free : (nerve LightProfinite.{u}ᵒᵖ).op ⟶ condensedSpectra.{u} :=
  freePresheaf ≫ (condensedObjects.sheafification spectra.{u}).hom

/-- **The universal property of light condensed spectra.** The functor `S ↦ 𝕊[S]` is universal among
the functors to locally small stable quasicategories with small colimits that take finite disjoint
unions to coproducts and light profinite hypercovers to colimit cocones. -/
theorem isUniversal_free :
    IsUniversal (X := ofCones.{u} coverCones.{u}) cocompleteStable.{u} free.{u} :=
  let G : (⟨condensedSpectra.{u}, inferInstance⟩ : QCat.{u + 1}) ⟶
    ⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}, inferInstance⟩ :=
      ObjectProperty.homMk (condensedObjects spectra.{u}).ι
  have : IsFullyFaithful G.hom :=
    inferInstanceAs (IsFullyFaithful (fullEnhancedSubcategory _ _).ι)
  isUniversal_freePresheaf_comp (G := G) small_of_nonempty_coverCones
    cocompleteStable_condensedSpectra
    (condensedObjects.sheafificationAdjunction spectra.{u}) fun F ↦
      (conePreserving.mem_essImage_ι_iff F).symm

end condensedSpectra

end LightProfinite
