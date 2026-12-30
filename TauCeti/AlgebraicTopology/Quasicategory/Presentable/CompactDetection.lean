/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# Detection of equivalences on compact objects

A functor of `κ`-presentable quasicategories which preserves small colimits, and which restricts to
an equivalence of the full subcategories of `κ`-compact objects, is an equivalence.

## Main results

* `SSet.QCat.isCategoricalEquivalence_of_compactPart`

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.11 and 5.5.7.8.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet.QCat

variable {κ : Cardinal.{w}} {A B : QCat.{max w u}}

/-- **Equivalences of presentable quasicategories are detected on compact objects.** -/
theorem isCategoricalEquivalence_of_compactPart (hA : cardinalPresentableObjects.{w, u} κ A)
    (hB : cardinalPresentableObjects.{w, u} κ B) {k : A ⟶ B}
    (hk : PreservesColimitsOfSize.{w, u} k.hom) {k₀ : compactPart A κ ⟶ compactPart B κ}
    (h₀ : IsCategoricalEquivalence k₀)
    (h : k₀.hom ≫ (compactPartι B κ).hom = (compactPartι A κ).hom ≫ k.hom) :
    IsCategoricalEquivalence k := by
  have := hA.1
  have := hA.2
  have := hB.1
  have := hB.2
  have := IsCardinalAccessible.isLocallySmall (C := A.obj) (κ := κ)
  have := IsCardinalAccessible.isLocallySmall (C := B.obj) (κ := κ)
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular A.obj⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} A.obj κ
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} B.obj κ
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence k₀).1 h₀
  have he : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  have : PreservesCardinalSmallColimits e.inv.hom κ := he.preservesCardinalSmallColimits
  have hι : PreservesCardinalSmallColimits (compactPartι A κ).hom κ :=
    inferInstanceAs (PreservesCardinalSmallColimits (A.obj.compactObjects κ).ι κ)
  have : PreservesCardinalSmallColimits (e.inv.hom ≫ (compactPartι A κ).hom) κ :=
    PreservesCardinalSmallColimits.comp _ _
  obtain ⟨G, hG, hG'⟩ := exists_extension_of_compactPart (IsCategoricalEquivalence.id _)
    (e.inv.hom ≫ (compactPartι A κ).hom)
  have hG₁ : EquivalentFunctors ((compactPartι B κ).hom ≫ G) (e.inv.hom ≫ (compactPartι A κ).hom) :=
    hG'
  have hc₁ : EquivalentFunctors (e.hom.hom ≫ e.inv.hom) (𝟙 _) :=
    (EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_iso e.unit)).symm
  have hc₂ : EquivalentFunctors (e.inv.hom ≫ e.hom.hom) (𝟙 _) :=
    EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_iso e.counit)
  have := hk.preservesCardinalFilteredColimits k.hom κ
  have := hG.preservesCardinalFilteredColimits G κ
  have h₁ : EquivalentFunctors (k.hom ≫ G) (𝟙 _) := by
    refine equivalentFunctors_of_compactPart (IsCategoricalEquivalence.id _)
      (.trans (.of_eq ?_) ((hG₁.comp_left e.hom.hom).trans
        ((EquivalentFunctors.of_eq (Category.assoc _ _ _).symm).trans
          ((hc₁.comp_right _).trans (.of_eq ?_)))))
    · exact (congrArg (· ≫ G) h).symm
    · rfl
  have h₂ : EquivalentFunctors (G ≫ k.hom) (𝟙 _) := by
    refine equivalentFunctors_of_compactPart (IsCategoricalEquivalence.id _)
      (.trans (hG₁.comp_right k.hom) ((EquivalentFunctors.of_eq ?_).trans
          ((hc₂.comp_right (compactPartι B κ).hom).trans (.of_eq ?_))))
    · exact (Category.assoc _ _ _).trans ((congrArg (e.inv.hom ≫ ·) h.symm).trans
        (Category.assoc _ _ _).symm)
    · rfl
  obtain ⟨e₁, he₁⟩ := EquivalentFunctors.iff_exists_edge.1 h₁
  obtain ⟨e₂, he₂⟩ := EquivalentFunctors.iff_exists_edge.1 h₂
  exact isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk G) he₁ he₂

end SSet.QCat

end
