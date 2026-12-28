/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Natural
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Whiskering

/-!
# Coherent extension of functors along a restriction map

Suppose that restriction along `i : A ⟶ C` from a subquasicategory `S` of `Fun(C, D)`
to `Fun(A, D)` is a trivial fibration. This holds for pointwise Kan extensions along
a full inclusion when all the required limits or colimits exist. We construct a
functorial choice of extensions and prove that it is a categorical equivalence.
We also lift prescribed natural transformations between restrictions of objects of `S`.
-/

public section

universe u

open CategoryTheory MonoidalClosed MorphismProperty Simplicial

namespace SSet.Subcomplex

variable {A C D : SSet.{u}} {S : ((ihom C).obj D).Subcomplex} {i : A ⟶ C}
  (h : (monomorphisms SSet.{u}).rlp (S.ι ≫ (pre i).app D))

/-- A coherent choice of extensions in the specified subcategory of functors. -/
noncomputable def extensionFunctor : (ihom A).obj D ⟶ (S : SSet) :=
  have := isSplitEpi_of_rlp_monomorphisms h
  section_ (S.ι ≫ (pre i).app D)

/-- Coherent extension followed by restriction is strictly the identity. -/
@[reassoc (attr := simp)]
theorem extensionFunctor_ι_pre :
    extensionFunctor h ≫ S.ι ≫ (pre i).app D = 𝟙 _ := by
  have := isSplitEpi_of_rlp_monomorphisms h
  exact IsSplitEpi.id (S.ι ≫ (pre i).app D)

/-- Extension is inverse to restriction up to categorical equivalence. -/
theorem isCategoricalEquivalence_extensionFunctor [Quasicategory D] [Quasicategory (S : SSet)] :
    QCat.IsCategoricalEquivalence
      (X := ⟨(ihom A).obj D, inferInstance⟩) (Y := ⟨S, inferInstance⟩)
      (ObjectProperty.homMk (extensionFunctor h)) := by
  let X : QCat.{u} := ⟨(ihom A).obj D, inferInstance⟩
  let Y : QCat.{u} := ⟨S, inferInstance⟩
  let F : X ⟶ Y := ObjectProperty.homMk (extensionFunctor h)
  let G : Y ⟶ X := ObjectProperty.homMk (S.ι ≫ (pre i).app D)
  have hG : QCat.IsCategoricalEquivalence G := .of_rlp_monomorphisms h
  have e : F ≫ G = 𝟙 X := ObjectProperty.hom_ext _ (extensionFunctor_ι_pre h)
  exact hG.of_comp_right (f := F) (e.symm ▸ QCat.IsCategoricalEquivalence.id X)

/-- Evaluation of the extension functor on the vertex corresponding to a functor. -/
noncomputable def extendFunctor (F : A ⟶ D) : C ⟶ D :=
  ihomObj₀Equiv C D ((extensionFunctor h).app _ ((ihomObj₀Equiv A D).symm F)).val

/-- The chosen extension belongs to the prescribed subcategory. -/
theorem mem_extendFunctor (F : A ⟶ D) :
    (ihomObj₀Equiv C D).symm (extendFunctor h F) ∈ S.obj _ := by
  rw [extendFunctor, Equiv.symm_apply_apply]
  exact ((extensionFunctor h).app _ ((ihomObj₀Equiv A D).symm F)).property

/-- The chosen extension agrees with the original functor on its source. -/
@[reassoc (attr := simp)]
theorem comp_extendFunctor (F : A ⟶ D) : i ≫ extendFunctor h F = F := by
  have e := congr($(extensionFunctor_ι_pre h).app _ ((ihomObj₀Equiv A D).symm F))
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
  apply (ihomObj₀Equiv _ D).symm.injective
  rw [← pre_app_app_ihomObj₀Equiv_symm, extendFunctor, Equiv.symm_apply_apply]
  exact e

include h in
/-- A natural transformation on the restrictions extends strictly, with the given
functors as its ends. The extended transformation is an equivalence precisely when
the given one is. -/
theorem exists_homotopy_precomp [Quasicategory (S : SSet)] {F G : C ⟶ D}
    (hF : (ihomObj₀Equiv C D).symm F ∈ S.obj _)
    (hG : (ihomObj₀Equiv C D).symm G ∈ S.obj _)
    (α : Homotopy (i ≫ F) (i ≫ G)) :
    ∃ β : Homotopy F G, β.precomp i = α ∧
      (((ihomEdgeEquiv F G).symm β).IsEquivalence ↔
        ((ihomEdgeEquiv _ _).symm α).IsEquivalence) := by
  obtain ⟨e, he, h'⟩ := exists_edge_pre_app_of_rlp h hF hG ((ihomEdgeEquiv _ _).symm α)
  refine ⟨ihomEdgeEquiv _ _ e, ?_, by rw [Equiv.symm_apply_apply]; exact h'⟩
  apply (ihomEdgeEquiv _ _).symm.injective
  ext
  rw [Homotopy.precomp_edge, Equiv.symm_apply_apply]
  exact he

end SSet.Subcomplex
