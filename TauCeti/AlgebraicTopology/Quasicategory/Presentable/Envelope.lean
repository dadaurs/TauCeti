/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Localization.CompactPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Localization.IndCompletion
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Compact
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable

/-!
# Presentable envelopes of essentially small quasicategories

Let `A` be an essentially small quasicategory and `κ` a regular cardinal. Then `A` has a fully
faithful functor to a `κ`-accessible quasicategory with small colimits which preserves those
`κ`-small colimits that exist in `A` and has `κ`-compact values
(`SSet.QCat.exists_presentableEnvelope`). No colimits in `A` are assumed to exist.

The envelope is the localization of the presheaves of spaces on a small model of `A` at the edges
between `κ`-compact presheaves which are seen as equivalences by all representable presheaves.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.6.2 and 5.5.7.10.
-/

public section

open CategoryTheory Opposite Simplicial

universe w

namespace SSet.QCat

open HomotopyCategory

variable {κ : Cardinal.{w}}

/-- The case of a quasicategory with a small set of simplices. -/
private theorem exists_presentableEnvelope_of_small (hκ : κ.IsRegular) (A : QCat.{w + 1})
    [Small.{w} (Σ n : ℕ, A.obj _⦋n⦌)] :
    ∃ (E : QCat.{w + 1}) (i : A ⟶ E), IsCardinalAccessible E.obj κ ∧
      HasColimitsOfSize.{w, w + 1} E.obj ∧ (∀ a, IsCardinalCompact (i.hom.app _ a) κ) ∧
      PreservesCardinalSmallColimits i.hom κ ∧
      ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b i.hom) := by
  let C : QCat.{w + 1} := ⟨presheaves A.obj, inferInstance⟩
  have : IsCardinalAccessible C.obj κ := presheaves.isCardinalAccessible A.obj hκ
  have : HasColimitsOfSize.{w, w + 1} C.obj := presheaves.hasColimitsOfSize A.obj
  let P (x : C.obj _⦋0⦌) : Prop := ∃ a, (yonedaEmbedding A.obj).app _ a = x
  have hP (x) (hx : P x) : IsCardinalCompact x κ := by
    obtain ⟨a, rfl⟩ := hx
    exact yonedaEmbedding.isCardinalCompact a κ
  let W := compactLocalEquivalences P κ
  have hW : HasCompactEndpoints W κ := hasCompactEndpoints_compactLocalEquivalences P κ
  obtain ⟨F, adj, hF⟩ := hW.exists_adjunction_localIncl
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have : PreservesCardinalFilteredColimits (localIncl W).hom κ :=
    hW.preservesCardinalFilteredColimits
  have : IsFullyFaithful (localIncl W).hom := inferInstanceAs (IsFullyFaithful (localObjects W).ι)
  have := adj.hasCardinalFilteredColimits_of_isFullyFaithful_right κ
  have hloc (a : A.obj _⦋0⦌) : IsLocalObject W ((yonedaEmbedding A.obj).app _ a) :=
    isLocalObject_compactLocalEquivalences κ ⟨a, rfl⟩
  let S : QCat.{w + 1} := ⟨C.obj.fullEnhancedSubcategory P, inferInstance⟩
  let g : A ⟶ S := ObjectProperty.homMk (Subcomplex.lift (yonedaEmbedding A.obj)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ⟨a, rfl⟩))
  have hι {X : SSet.{w + 1}} [X.Quasicategory] (Q : X _⦋0⦌ → Prop) (a b) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b (X.fullEnhancedSubcategory Q).ι) := by
    have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι Q a b
    infer_instance
  have hg : IsCategoricalEquivalence g := by
    refine (isCategoricalEquivalence_iff g).2 ⟨fun a b ↦ ?_, fun y ↦ ?_⟩
    · have := hι P (g.hom.app _ a) (g.hom.app _ b)
      have h := yonedaEmbedding.isWeakHomotopyEquivalence_map a b
      change IsWeakHomotopyEquivalence (rightMappingSpace.map a b
        (g.hom ≫ (C.obj.fullEnhancedSubcategory P).ι)) at h
      rw [rightMappingSpace.map_comp] at h
      exact .of_postcomp _ (rightMappingSpace.map (g.hom.app _ a) (g.hom.app _ b)
        (C.obj.fullEnhancedSubcategory P).ι)
    · obtain ⟨a, ha⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 y.property
      obtain rfl : g.hom.app _ a = y := Subtype.ext ha
      exact ⟨a, Edge.id _, Edge.isEquivalence_id _⟩
  let j : S ⟶ locals W := ObjectProperty.homMk (Subcomplex.homOfLE
    (fullEnhancedSubcategory_le_localObjects_compactLocalEquivalences P κ))
  have : PreservesCardinalSmallColimits j.hom κ :=
    preservesCardinalSmallColimits_homOfLE_compactLocalEquivalences hP
  have : PreservesCardinalSmallColimits g.hom κ := by
    obtain ⟨_, _, ⟨a⟩, _⟩ := hg.exists_mutual_adjunction
    refine ⟨fun K _ p q h c hc ↦ ?_⟩
    rw [Category.id_comp] at h
    subst h
    exact a.leftAdjoint_isColimit_map hc
  refine ⟨locals W, g ≫ j, adj.isCardinalAccessible_of_isFullyFaithful_right κ,
    hW.isPresentable_localObjects.toHasColimitsOfSize, fun a ↦ ?_,
    PreservesCardinalSmallColimits.comp g.hom j.hom, fun a b ↦ ?_⟩
  · have := yonedaEmbedding.isCardinalCompact a κ
    have h := adj.isCardinalCompact_obj ((yonedaEmbedding A.obj).app _ a) κ
    have hx : F.hom.app _ ((yonedaEmbedding A.obj).app _ a) = (g ≫ j).hom.app _ a :=
      congr(($hF).app _ (⟨(yonedaEmbedding A.obj).app _ a,
        (mem_localObjects_obj_zero_iff _).2 (hloc a)⟩ : (localObjects W : SSet) _⦋0⦌))
    rwa [hx] at h
  · have : IsWeakHomotopyEquivalence (rightMappingSpace.map ((g ≫ j).hom.app _ a)
        ((g ≫ j).hom.app _ b) (localObjects W).ι) := hι (IsLocalObject W) _ _
    have h := yonedaEmbedding.isWeakHomotopyEquivalence_map a b
    change IsWeakHomotopyEquivalence (rightMappingSpace.map a b
      ((g ≫ j).hom ≫ (localObjects W).ι)) at h
    rw [rightMappingSpace.map_comp] at h
    exact .of_postcomp _ (rightMappingSpace.map ((g ≫ j).hom.app _ a) ((g ≫ j).hom.app _ b)
      (localObjects W).ι)

/-- **Presentable envelopes.** An essentially small quasicategory `A` has a fully faithful functor
to a `κ`-accessible quasicategory with small colimits which has `κ`-compact values and preserves the
`κ`-small colimits that exist in `A`. -/
theorem exists_presentableEnvelope (hκ : κ.IsRegular) (A : QCat.{w + 1})
    [IsLocallySmall.{w} A.obj] [EssentiallySmall.{w} A.obj.HomotopyCategory] :
    ∃ (E : QCat.{w + 1}) (i : A ⟶ E), IsCardinalAccessible E.obj κ ∧
      HasColimitsOfSize.{w, w + 1} E.obj ∧ (∀ a, IsCardinalCompact (i.hom.app _ a) κ) ∧
      PreservesCardinalSmallColimits i.hom κ ∧
      ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b i.hom) := by
  obtain ⟨L, _, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, w + 1} A.obj
  obtain ⟨g, hg, _, ⟨a⟩⟩ := hf.exists_mutual_adjunction
  have : Small.{w} (Σ n : ℕ, (uliftFunctor.{w + 1}.obj L) _⦋n⦌) :=
    small_sigma_uliftFunctor.{w, w, w + 1} L
  obtain ⟨E, i, h₁, h₂, h₃, _, h₅⟩ := exists_presentableEnvelope_of_small hκ
    ⟨uliftFunctor.{w + 1}.obj L, inferInstance⟩
  have : PreservesCardinalSmallColimits g.hom κ := by
    refine ⟨fun K _ p q h c hc ↦ ?_⟩
    rw [Category.id_comp] at h
    subst h
    exact a.leftAdjoint_isColimit_map hc
  refine ⟨E, g ≫ i, h₁, h₂, fun x ↦ h₃ _, PreservesCardinalSmallColimits.comp g.hom i.hom,
    fun x y ↦ ?_⟩
  have := hg.isWeakHomotopyEquivalence_rightMappingSpace_map x y
  have := h₅ (g.hom.app _ x) (g.hom.app _ y)
  change IsWeakHomotopyEquivalence (rightMappingSpace.map x y (g.hom ≫ i.hom))
  rw [rightMappingSpace.map_comp]
  infer_instance

end SSet.QCat
