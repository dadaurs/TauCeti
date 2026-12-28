/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.GabrielUlmer
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.EdgeFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension

/-!
# The Ind functor on right exact quasicategories

Choose a coherent inverse to the functor taking compact objects. At each
vertex its value is a presentable Ind realization of the input.
-/

public section

open CategoryTheory Simplicial

universe w

namespace SSet

open QCat HomotopyCategory

variable {κ : Cardinal.{w}} (hκ : κ.IsRegular)

/-- Gabriel–Ulmer duality as a bicategorical equivalence. -/
noncomputable def gabrielUlmerEquivalence :
    Bicategory.Equivalence (⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩ : QCat)
      ⟨RexCardinal.{w, w + 1} κ, inferInstance⟩ :=
  ((isCategoricalEquivalence_iff_exists_equivalence _).1
    (isCategoricalEquivalence_compactObjectsFunctor hκ)).choose

lemma gabrielUlmerEquivalence_hom :
    (gabrielUlmerEquivalence hκ).hom.hom = compactObjectsFunctor.{w, w + 1} κ :=
  by
    have he := ((isCategoricalEquivalence_iff_exists_equivalence _).1
      (isCategoricalEquivalence_compactObjectsFunctor hκ)).choose_spec
    exact congr($(he).hom)

/-- The coherent Ind functor, on all simplices of the right exact quasicategory. -/
noncomputable def indFunctor :
    RexCardinal.{w, w + 1} κ ⟶ PrLCardinal.{w, w + 1} κ :=
  (gabrielUlmerEquivalence hκ).inv.hom

theorem equivalentFunctors_indFunctor_compactObjects :
    EquivalentFunctors (indFunctor hκ ≫ compactObjectsFunctor.{w, w + 1} κ) (𝟙 _) := by
  rw [← gabrielUlmerEquivalence_hom hκ]
  exact EquivalentFunctors.iff_exists_edge.2
    (exists_isEquivalence_of_iso (gabrielUlmerEquivalence hκ).counit)

theorem equivalentFunctors_compactObjects_indFunctor :
    EquivalentFunctors (compactObjectsFunctor.{w, w + 1} κ ≫ indFunctor hκ) (𝟙 _) := by
  rw [← gabrielUlmerEquivalence_hom hκ]
  exact EquivalentFunctors.iff_exists_edge.2
    (exists_isEquivalence_of_iso (gabrielUlmerEquivalence hκ).unit.symm)

/-- At a vertex representing A the Ind functor produces a presentable
category whose compact part is equivalent to A. -/
theorem exists_indFunctor_value {A : QCat.{w + 1}} (hA : IsRexObject κ A) :
    ∃ (C : QCat.{w + 1}) (hC : cardinalPresentableObjects.{w, w + 1} κ C),
      (indFunctor hκ).app _ (CatInftyΔ.vertex _ _ A hA) = CatInftyΔ.vertex _ _ C hC ∧
        Nonempty (Bicategory.Equivalence A (compactPart C κ)) := by
  let a := CatInftyΔ.vertex _ (preservesCardinalSmallColimits κ) A hA
  let E := CatInftyΔ.objEquiv (cardinalPresentableObjects.{w, w + 1} κ)
    (preservesColimitsAndCompactObjects κ)
  let z := (indFunctor hκ).app _ a
  obtain ⟨C, hC, hz⟩ : ∃ (C : QCat.{w + 1}) (hC : cardinalPresentableObjects.{w, w + 1} κ C),
      z = CatInftyΔ.vertex _ _ C hC :=
    ⟨(E z).val, (E z).property, (E.injective (CatInftyΔ.objEquiv_vertex _ _ _ _)).symm⟩
  refine ⟨C, hC, hz, ?_⟩
  have h := (equivalentFunctors_indFunctor_compactObjects hκ).symm.nonempty_iso_app a
  change Nonempty (mk a ≅ mk ((compactObjectsFunctor.{w, w + 1} κ).app _ z)) at h
  rw [hz, compactObjectsFunctor_app_vertex] at h
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 h
  have hf := (CatInftyΔ.prop_functor_map_ι_iff (fun _ _ f ↦ IsCategoricalEquivalence f)
    hA hC.isRexObject_compactPart e).1 (catInfty.isCategoricalEquivalence_functor (he.map _))
  obtain ⟨i, _⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  exact ⟨i⟩

/-- The value of the coherent Ind functor agrees with every realization, over
the specified category of generators. -/
theorem exists_indFunctor_model {A : QCat.{w + 1}} (hA : IsRexObject κ A)
    (I : IndModel κ A) :
    ∃ (J : IndModel κ A) (hJ : cardinalPresentableObjects.{w, w + 1} κ J.category),
      (indFunctor hκ).app _ (CatInftyΔ.vertex _ _ A hA) =
        CatInftyΔ.vertex _ _ J.category hJ ∧
      ∃ e : Bicategory.Equivalence I.category J.category,
        Nonempty (I.inclusion ≫ e.hom ≅ J.inclusion) := by
  obtain ⟨C, hC, hz, ⟨i⟩⟩ := exists_indFunctor_value hκ hA
  let J : IndModel κ A := ⟨C, hC.1, i⟩
  exact ⟨J, hC, hz, I.equivalence J, ⟨I.inclusionEquivalenceIso J⟩⟩

end SSet
