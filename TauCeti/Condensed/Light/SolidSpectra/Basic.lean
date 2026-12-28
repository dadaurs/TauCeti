/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.SolidSpectra.Square
public import TauCeti.Condensed.Light.UniversalProperty
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Nested
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ConePreservationSmall
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.ConePresentation
import TauCeti.AlgebraicTopology.Quasicategory.Stable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumCones
import TauCeti.AlgebraicTopology.Quasicategory.Stable.TrivialFibration

/-!
# Solid spectra

Let `C = ℕ ∪ {∞}` be the convergent sequence with its shift `σ`. A light condensed spectrum `M` is
*solid* if the map `1 - σ*` is invertible on null sequences in `M`, that is, on the fibre of
`M(C × T) ⟶ M(T)` at `∞` for every light profinite set `T`. We define solid spectra by the condition
that `M` takes the solid squares of `LightProfinite.IsSolidSquare` to pullback squares. The two
conditions are equivalent, see `TauCeti.Condensed.Light.SolidSpectra.NullSequences`.

We show that solid spectra form a stable presentable quasicategory `Solid`, that its inclusion in
the quasicategory `Cond(Sp)` of light condensed spectra preserves limits, and that it has a left
adjoint, the solidification `M ↦ M^■`. The composite `S ↦ 𝕊■[S]` of the functor `S ↦ 𝕊[S]` with
solidification has a universal property: `Solid` is the free stable quasicategory with small
colimits on light profinite sets, subject to the relations that finite disjoint unions are
coproducts, that hypercovers are colimit cocones, and that solid squares are pushout squares.

## Main definitions

* `LightProfinite.condensedSpectra.IsSolid M`: solidity of a light condensed spectrum.
* `LightProfinite.solidSpectra`: the quasicategory of solid spectra.
* `LightProfinite.solidSpectra.solidification`: the left adjoint of the inclusion.
* `LightProfinite.solidSpectra.free`: the functor `S ↦ 𝕊■[S]`.

## Main results

* `LightProfinite.solidSpectra.isStable`, `LightProfinite.solidSpectra.isPresentable`.
* `LightProfinite.solidSpectra.preservesLimits_ι`: limits of solid spectra are formed in light
  condensed spectra.
* `LightProfinite.solidSpectra.isUniversal_free`: the universal property.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 5 and 6.
* J. Lurie, *Higher Topos Theory*, Proposition 5.5.4.15.
-/

public section

universe u

open CategoryTheory Limits MonoidalClosed Opposite Simplicial SSet ColimitSketch

namespace LightProfinite

/-- A light condensed spectrum is **solid** if it takes solid squares to pullback squares. -/
def condensedSpectra.IsSolid (M : (condensedSpectra.{u} : SSet) _⦋0⦌) : Prop :=
  PreservesCones solidCones.{u} (ihomObj₀Equiv _ _ M.val)

lemma condensedSpectra.isSolid_iff (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    IsSolid M ↔ PreservesCones solidCones.{u} (ihomObj₀Equiv _ _ M.val) := Iff.rfl

/-- The quasicategory of **solid spectra**, a full subcategory of the quasicategory of light
condensed spectra. -/
@[expose]
noncomputable def solidSpectra : (condensedSpectra.{u} : SSet).Subcomplex :=
  fullEnhancedSubcategory _ condensedSpectra.IsSolid

/-- The class of the cones given by finite disjoint unions, by hypercovers or by solid squares. -/
@[expose]
def solidCoverCones : ConeClass (nerve LightProfinite.{u}ᵒᵖ) := coverCones ⊔ solidCones

namespace solidSpectra

open condensedSpectra

/-- The vertices of `LightProfinite.solidSpectra` are the solid spectra. -/
lemma mem_iff (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    M ∈ solidSpectra.{u}.obj _ ↔ IsSolid M :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

instance : Quasicategory (solidSpectra.{u} : SSet) :=
  inferInstanceAs (Quasicategory (fullEnhancedSubcategory _ _ : SSet))

instance : IsFullyFaithful solidSpectra.{u}.ι :=
  inferInstanceAs (IsFullyFaithful (fullEnhancedSubcategory _ _).ι)

/-- Solid spectra as presheaves of spectra which preserve cones. -/
private lemma nonempty_iso_conePreserving :
    Nonempty ((solidSpectra.{u} : SSet) ≅ conePreserving solidCoverCones spectra.{u}) := by
  have h : solidSpectra.{u} = fullEnhancedSubcategory (condensedSpectra.{u} : SSet)
      fun M ↦ PreservesCones solidCoverCones (ihomObj₀Equiv _ _ M.val) :=
    congrArg (fullEnhancedSubcategory _) (funext fun M ↦ propext
      ((preservesCones_sup_iff _ _ _).trans
        (and_iff_right ((conePreserving.mem_iff _).1 M.property))).symm)
  exact ⟨Subcomplex.eqToIso h ≪≫ fullEnhancedSubcategory.nestedIso fun F hF ↦
    ((preservesCones_sup_iff coverCones solidCones _).1 hF).1⟩

/-- **Solid spectra form a stable quasicategory.** -/
instance isStable : (solidSpectra.{u} : SSet).IsStable :=
  (isStable_iff_of_rlp (MorphismProperty.rlp_of_isIso _ nonempty_iso_conePreserving.some.hom)).2
    conePreserving.isStable

private lemma isSmallLocalClass : IsSmallLocalClass.{u} IsSolid.{u} := by
  obtain ⟨A, _, _, k, hk⟩ := exists_small_isWeakCategoricalEquivalence.{u}
  exact (conePreserving.isSmallLocalClass_of_isWeakCategoricalEquivalence hk spectra.{u}
    (W := solidCones) (ι := PUnit.{u + 1}) (fun _ ↦ Λ[2, 2]) fun T q e he ↦ by
      obtain ⟨_⟩ := he
      exact ⟨⟨⟩, ⟨Iso.refl _⟩⟩).comap (condensedObjects.sheafificationAdjunction spectra.{u})

/-- **Solid spectra form a presentable quasicategory.** -/
instance isPresentable : SSet.IsPresentable.{u, u + 1} (solidSpectra.{u} : SSet) :=
  isSmallLocalClass.isPresentable (C := ⟨condensedSpectra.{u}, inferInstance⟩)

/-- The inclusion of solid spectra in light condensed spectra is accessible. -/
theorem isAccessibleFunctor_ι : IsAccessibleFunctor.{u} solidSpectra.{u}.ι :=
  isSmallLocalClass.isAccessibleFunctor_ι (C := ⟨condensedSpectra.{u}, inferInstance⟩)

private theorem exists_adjunction :
    ∃ (L : (⟨condensedSpectra.{u}, inferInstance⟩ : QCat.{u + 1}) ⟶
        ⟨solidSpectra.{u}, inferInstance⟩)
      (_ : Bicategory.Adjunction L (ObjectProperty.homMk solidSpectra.{u}.ι)),
      solidSpectra.{u}.ι ≫ L.hom = 𝟙 _ :=
  isSmallLocalClass.exists_adjunction (C := ⟨condensedSpectra.{u}, inferInstance⟩)

/-- **Solidification**: the functor `M ↦ M^■` from light condensed spectra to solid spectra. -/
noncomputable def solidification : (⟨condensedSpectra.{u}, inferInstance⟩ : QCat.{u + 1}) ⟶
    ⟨solidSpectra.{u}, inferInstance⟩ :=
  exists_adjunction.choose

/-- Solidification is left adjoint to the inclusion of solid spectra. -/
noncomputable def solidificationAdjunction :
    Bicategory.Adjunction solidification.{u} (ObjectProperty.homMk solidSpectra.{u}.ι) :=
  exists_adjunction.choose_spec.choose

/-- **Limits of solid spectra** are formed in light condensed spectra: the inclusion preserves small
limits. -/
theorem preservesLimits_ι : PreservesLimitsOfSize.{u, u + 1} solidSpectra.{u}.ι :=
  solidificationAdjunction.{u}.rightAdjoint_preservesLimits

/-- Solidification is the identity on solid spectra. -/
@[reassoc (attr := simp)]
theorem ι_solidification : solidSpectra.{u}.ι ≫ solidification.{u}.hom = 𝟙 _ :=
  exists_adjunction.choose_spec.choose_spec

/-- Solid spectra form a locally small stable quasicategory with small colimits. -/
theorem cocompleteStable_solidSpectra :
    cocompleteStable.{u} ⟨solidSpectra.{u}, inferInstance⟩ :=
  ⟨isStable, inferInstance, IsAccessible.isLocallySmall.{u} _⟩

/-- The functor `S ↦ 𝕊■[S]` from light profinite sets to solid spectra: the solidification of
`𝕊[S]`. -/
@[expose]
noncomputable def free : (nerve LightProfinite.{u}ᵒᵖ).op ⟶ solidSpectra.{u} :=
  condensedSpectra.free ≫ solidification.{u}.hom

/-- The cones which define solid spectra have small shapes. -/
lemma small_of_nonempty_solidCoverCones ⦃T : SSet.{u + 1}⦄ (q : T ⟶ nerve LightProfinite.{u}ᵒᵖ)
    (h : (solidCoverCones q).Nonempty) : Small.{u} (Σ n : ℕ, T _⦋n⦌) := by
  obtain ⟨e, he | he⟩ := h
  · exact small_of_nonempty_coverCones q ⟨e, he⟩
  · obtain ⟨_⟩ := he
    exact small_lift.{_, u, 0} _

/-- **The universal property of solid spectra.** The functor `S ↦ 𝕊■[S]` is universal among
the functors to locally small stable quasicategories with small colimits that take finite disjoint
unions to coproducts, light profinite hypercovers to colimit cocones and solid squares to pushout
squares. -/
theorem isUniversal_free :
    IsUniversal (X := ofCones.{u} solidCoverCones.{u}) cocompleteStable.{u} free.{u} := by
  let i : (⟨solidSpectra.{u}, inferInstance⟩ : QCat.{u + 1}) ⟶
    ⟨condensedSpectra.{u}, inferInstance⟩ := ObjectProperty.homMk solidSpectra.{u}.ι
  let j : (⟨condensedSpectra.{u}, inferInstance⟩ : QCat.{u + 1}) ⟶
    ⟨(ihom (nerve LightProfinite.{u}ᵒᵖ)).obj spectra.{u}, inferInstance⟩ :=
      ObjectProperty.homMk (condensedObjects spectra.{u}).ι
  have : IsFullyFaithful j.hom := inferInstanceAs (IsFullyFaithful (fullEnhancedSubcategory _ _).ι)
  have : IsFullyFaithful i.hom := inferInstanceAs (IsFullyFaithful solidSpectra.{u}.ι)
  have : IsFullyFaithful (i ≫ j).hom := inferInstanceAs (IsFullyFaithful (i.hom ≫ j.hom))
  have h := isUniversal_freePresheaf_comp (G := i ≫ j) small_of_nonempty_solidCoverCones
    cocompleteStable_solidSpectra ((condensedObjects.sheafificationAdjunction spectra.{u}).comp
      solidificationAdjunction) fun F ↦ ?_
  · have e : freePresheaf.{u} ≫ (condensedObjects.sheafification spectra.{u} ≫
        solidification.{u}).hom = free.{u} := (Category.assoc _ _ _).symm
    exact (congrArg (IsUniversal (X := ofCones.{u} solidCoverCones.{u})
      cocompleteStable.{u}) e).mp h
  · refine (preservesCones_sup_iff _ _ _).trans ⟨fun h ↦ ?_, ?_⟩
    · exact ⟨.mk ⟨⟨F, (conePreserving.mem_iff _).2 h.1⟩, (mem_iff _).2 h.2⟩, ⟨Iso.refl _⟩⟩
    · rintro ⟨z, ⟨t⟩⟩
      obtain ⟨z, rfl⟩ := z.mk_surjective
      have t' : HomotopyCategory.mk z.val.val ≅ HomotopyCategory.mk F := t
      obtain ⟨a, ha⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨t'⟩
      exact ⟨.of_isEquivalence a ha ((conePreserving.mem_iff _).1 z.val.property),
        .of_isEquivalence a ha ((mem_iff _).1 z.property)⟩

end solidSpectra

end LightProfinite
