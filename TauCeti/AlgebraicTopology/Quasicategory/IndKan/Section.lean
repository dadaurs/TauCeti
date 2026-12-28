/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Lifts
public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Functor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density

/-!
# Functorial extension from the compact objects

Let `C` be a `κ`-accessible quasicategory and let `D` have `κ`-filtered colimits.
A coherent choice of left Kan extensions from `C^κ` gives an inverse of restriction,
strictly on one side. We construct this inverse on the entire functor quasicategory.
The space of choices is contractible even relative to a prescribed partial choice.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.3.5.11.
-/

public section

universe w u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet.IsCardinalAccessible

variable (C D : SSet.{u}) (κ : Cardinal.{w}) [Quasicategory C] [Quasicategory D]
  [IsCardinalAccessible C κ] [HasCardinalFilteredColimits D κ]

/-- The space of functorial choices of extensions from the compact objects. -/
theorem kanComplex_and_isWeaklyContractible_coherentSections_restrictCompactObjects :
    KanComplex (coherentSections (restrictCompactObjects C D κ) : SSet) ∧
      IsWeaklyContractible (coherentSections (restrictCompactObjects C D κ) : SSet) :=
  ihomOver.kanComplex_and_isWeaklyContractible_of_rlp_monomorphisms
    (rlp_restrictCompactObjects C D κ) (𝟙 _)

/-- A coherent choice of extensions on a subfamily extends to the whole family
with a contractible Kan complex of choices. -/
theorem kanComplex_and_isWeaklyContractible_extensions {K L : SSet.{u}}
    (f : K ⟶ (ihom (C.compactObjects κ : SSet)).obj D) (i : L ⟶ K) [Mono i]
    (a : {a : L ⟶ (cardinalFilteredColimitFunctors C D κ : SSet) //
      a ≫ restrictCompactObjects C D κ = i ≫ f}) :
    KanComplex (ihomOver.fixedRestriction i a : SSet) ∧
      IsWeaklyContractible (ihomOver.fixedRestriction i a : SSet) :=
  ihomOver.fixedRestriction.kanComplex_and_isWeaklyContractible_of_rlp_monomorphisms
    (rlp_restrictCompactObjects C D κ) f i a

private theorem rlp_pre :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((cardinalFilteredColimitFunctors C D κ).ι ≫ (pre (C.compactObjects κ).ι).app D) := by
  rw [← restrictCompactObjects_def]
  exact rlp_restrictCompactObjects C D κ

/-- The functor of left Kan extension from the compact objects, including its action
on arbitrary families of functors. -/
noncomputable def extendFromCompactObjects :
    (ihom (C.compactObjects κ : SSet)).obj D ⟶ (ihom C).obj D :=
  Subcomplex.extensionFunctor (rlp_pre C D κ) ≫ (cardinalFilteredColimitFunctors C D κ).ι

/-- The chosen extensions restrict strictly, including on all higher simplices. -/
@[reassoc (attr := simp)]
theorem extendFromCompactObjects_restrict :
    extendFromCompactObjects C D κ ≫ (pre (C.compactObjects κ).ι).app D = 𝟙 _ := by
  rw [extendFromCompactObjects, Category.assoc, Subcomplex.extensionFunctor_ι_pre]

/-- Left Kan extension from the compact objects is fully faithful. -/
instance isFullyFaithful_extendFromCompactObjects :
    IsFullyFaithful (extendFromCompactObjects C D κ) := by
  have : IsFullyFaithful (Subcomplex.extensionFunctor (rlp_pre C D κ)) :=
    (Subcomplex.isCategoricalEquivalence_extensionFunctor (rlp_pre C D κ)).isFullyFaithful
  have : IsFullyFaithful (cardinalFilteredColimitFunctors C D κ).ι := by
    rw [cardinalFilteredColimitFunctors_def]
    infer_instance
  rw [extendFromCompactObjects]
  infer_instance

variable {C D κ}

/-- The chosen extension of one functor, evaluated on the corresponding vertex. -/
noncomputable def extend (F : (C.compactObjects κ : SSet) ⟶ D) : C ⟶ D :=
  ihomObj₀Equiv C D ((extendFromCompactObjects C D κ).app _ ((ihomObj₀Equiv _ D).symm F))

/-- The chosen extension agrees with the original functor on the compact objects. -/
@[reassoc (attr := simp)]
theorem compactObjects_ι_extend (F : (C.compactObjects κ : SSet) ⟶ D) :
    (C.compactObjects κ).ι ≫ extend F = F := by
  have h := congr($(extendFromCompactObjects_restrict C D κ).app _ ((ihomObj₀Equiv _ D).symm F))
  rw [NatTrans.comp_app_apply] at h
  apply (ihomObj₀Equiv _ D).symm.injective
  rw [← pre_app_app_ihomObj₀Equiv_symm, extend, Equiv.symm_apply_apply]
  exact h

/-- The left Kan extension from compact objects preserves `κ`-filtered colimits. -/
instance preservesCardinalFilteredColimits_extend (F : (C.compactObjects κ : SSet) ⟶ D) :
    PreservesCardinalFilteredColimits (extend F) κ := by
  rw [← mem_cardinalFilteredColimitFunctors_iff, extend, Equiv.symm_apply_apply]
  exact ((Subcomplex.extensionFunctor (rlp_pre C D κ)).app _
    ((ihomObj₀Equiv _ D).symm F)).property

/-- The value of the chosen extension at a vertex is the colimit over compact objects
mapping to that vertex. -/
theorem isColimit_pointwiseCocone_extend (F : (C.compactObjects κ : SSet) ⟶ D) (x : C _⦋0⦌) :
    coslice.IsColimit _ (leftComma.pointwiseCocone (C.compactObjects κ).ι x (extend F)) :=
  isColimit_pointwiseCocone (extend F) x

/-- A natural transformation on compact objects extends between prescribed
`κ`-filtered-colimit-preserving functors. Equivalences extend to equivalences. -/
theorem exists_homotopy_precomp_compactObjects {F G : C ⟶ D}
    [PreservesCardinalFilteredColimits F κ] [PreservesCardinalFilteredColimits G κ]
    (α : Homotopy ((C.compactObjects κ).ι ≫ F) ((C.compactObjects κ).ι ≫ G)) :
    ∃ β : Homotopy F G, β.precomp (C.compactObjects κ).ι = α ∧
      (((ihomEdgeEquiv F G).symm β).IsEquivalence ↔
        ((ihomEdgeEquiv _ _).symm α).IsEquivalence) :=
  Subcomplex.exists_homotopy_precomp (rlp_pre C D κ)
    (mem_cardinalFilteredColimitFunctors_iff.2 inferInstance)
    (mem_cardinalFilteredColimitFunctors_iff.2 inferInstance) α

/-- Compute coherent extension at the vertex of a given functor on compact objects. -/
theorem extendFromCompactObjects_app (F : (C.compactObjects κ : SSet) ⟶ D) :
    (extendFromCompactObjects C D κ).app _ ((ihomObj₀Equiv _ D).symm F) =
      (ihomObj₀Equiv C D).symm (extend F) := by
  rw [extend, Equiv.symm_apply_apply]

end SSet.IsCardinalAccessible
