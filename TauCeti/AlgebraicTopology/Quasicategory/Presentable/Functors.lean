/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.FunctorsOfProperty
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport

/-!
# The functor quasicategories for presentable quasicategories

We take the left class to consist of the functors preserving small colimits and the
right class to consist of accessible functors admitting a left adjoint. Both classes
are defined for arbitrary quasicategories before restricting the objects to the
presentable ones. Each is closed under natural equivalences and composition, and
each contains all categorical equivalences.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.5.3.1 and §5.5.2.
-/

public section

open CategoryTheory MonoidalClosed Simplicial SimplicialCategory Opposite

universe w u

namespace SSet

namespace QCat

/-- The morphism property defining the left functors of presentable quasicategories. -/
@[expose] def preservesSmallColimits : FunctorProperty.{u} :=
  fun A B F ↦ ∀ {K : SSet.{u}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    {p : K ⟶ A.obj} {q : K ⟶ B.obj} (h : 𝟙 K ≫ p ≫ F.hom = q) {c : (coslice p) _⦋0⦌},
    coslice.IsColimit p c → coslice.IsColimit q ((coslice.map (𝟙 K) F.hom h).app _ c)

/-- Testing on all small indexing shapes is equivalent to testing on universe lifts. -/
lemma preservesSmallColimits_iff {A B : QCat.{max w u}} (F : A ⟶ B) :
    preservesSmallColimits.{w} F ↔ PreservesColimitsOfSize.{w, u} F.hom := by
  constructor
  · intro hf
    refine ⟨fun K p q h c hc ↦ ?_⟩
    have : Small.{w} (Σ n : ℕ, uliftFunctor.{u}.obj K _⦋n⦌) := by
      change Small.{w} (Σ n : ℕ, ULift.{u} (K _⦋n⦌))
      infer_instance
    exact hf h hc
  · exact fun _ K _ p q h c hc ↦ PreservesColimitsOfSize.isColimit_map_of_small.{w, u} F.hom h hc

/-- The morphism property defining the right functors of presentable quasicategories. -/
@[expose] def accessibleRightAdjoints : FunctorProperty.{u} :=
  fun _ _ G ↦ IsAccessibleFunctor.{w} G.hom ∧ Bicategory.IsRightAdjoint G

instance : MorphismProperty.IsMultiplicative preservesSmallColimits.{w, u} where
  id_mem C K _ p q h c hc := by
    exact (coslice.isColimit_map_iff_of_isIso (𝟙 K) (𝟙 C.obj) h c).2 hc
  comp_mem F G hF hG K _ p q h c hc := by
    have h' : 𝟙 _ ≫ (p ≫ F.hom) ≫ G.hom = q := by simpa using h
    change coslice.IsColimit q ((coslice.map (𝟙 _) (F.hom ≫ G.hom) h).app _ c)
    have e : coslice.map (𝟙 _) (F.hom ≫ G.hom) h =
        coslice.map (𝟙 _) F.hom (Category.id_comp _) ≫ coslice.map (𝟙 _) G.hom h' := by
      rw [coslice.map_comp]
      simp
    rw [e, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact hG h' (hF (Category.id_comp _) hc)

instance : MorphismProperty.IsMultiplicative accessibleRightAdjoints.{w, u} where
  id_mem C := ⟨IsAccessibleFunctor.id, .mk (.id C)⟩
  comp_mem F G hF hG := by
    obtain ⟨hf, hf'⟩ := hF
    obtain ⟨hg, hg'⟩ := hG
    exact ⟨IsAccessibleFunctor.comp F.hom G.hom,
      .mk ((Bicategory.Adjunction.ofIsRightAdjoint G).comp
        (Bicategory.Adjunction.ofIsRightAdjoint F))⟩

variable {C D : QCat.{u}} {F G : C ⟶ D}

/-- A bicategorical isomorphism gives a pointwise equivalence of simplicial maps. -/
theorem exists_pointwiseEquivalence_of_iso (i : F ≅ G) :
    ∃ H : Homotopy F.hom G.hom, ∀ x, (H.component x).IsEquivalence := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso i
  refine ⟨ihomEdgeEquiv _ _ α, fun x ↦ ?_⟩
  rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff,
    Equiv.symm_apply_apply]
  exact hα.map _

/-- Isomorphic functors take isomorphic values. -/
theorem nonempty_iso_app (i : F ≅ G) (x : C.obj _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (F.hom.app _ x) ≅ HomotopyCategory.mk (G.hom.app _ x)) := by
  obtain ⟨H, hH⟩ := exists_pointwiseEquivalence_of_iso i
  exact HomotopyCategory.nonempty_iso_mk_iff.2 ⟨_, hH x⟩

theorem accessibleRightAdjoints_iff_of_iso (i : F ≅ G) :
    accessibleRightAdjoints.{w} F ↔ accessibleRightAdjoints.{w} G := by
  obtain ⟨H, hH⟩ := exists_pointwiseEquivalence_of_iso i
  exact and_congr (isAccessibleFunctor_iff_of_pointwiseEquivalence H hH)
    (Bicategory.isRightAdjoint_iff_of_iso i)

/-- The right class of functors is closed under natural equivalence. -/
theorem isClosedUnderEquivalences_accessibleRightAdjoints (C D : QCat.{u}) :
    IsClosedUnderEquivalences (X := (ihom C.obj).obj D.obj)
      (fun x ↦ accessibleRightAdjoints.{w} ((homEquiv' C D).symm x)) :=
  isClosedUnderEquivalences_of_iso _ fun i ↦ (accessibleRightAdjoints_iff_of_iso i).1

variable {A B : QCat.{max w u}} {L L' : A ⟶ B} {R : B ⟶ A}

theorem preservesSmallColimits_iff_of_iso (i : L ≅ L') :
    preservesSmallColimits.{w} L ↔ preservesSmallColimits.{w} L' := by
  obtain ⟨H, hH⟩ := exists_pointwiseEquivalence_of_iso i
  rw [preservesSmallColimits_iff.{w, u}, preservesSmallColimits_iff.{w, u}]
  exact preservesColimitsOfSize_iff_of_pointwiseEquivalence H hH

/-- The left class of functors is closed under natural equivalence. -/
theorem isClosedUnderEquivalences_preservesSmallColimits (A B : QCat.{max w u}) :
    IsClosedUnderEquivalences (X := (ihom A.obj).obj B.obj)
      (fun x ↦ preservesSmallColimits.{w} ((homEquiv' A B).symm x)) :=
  isClosedUnderEquivalences_of_iso _ fun i ↦ (preservesSmallColimits_iff_of_iso i).1

theorem preservesSmallColimits_of_adjunction (a : Bicategory.Adjunction L R) :
    preservesSmallColimits.{w} L :=
  (preservesSmallColimits_iff.{w, u} _).2 a.leftAdjoint_preservesColimits

theorem accessibleRightAdjoints_of_adjunction (a : Bicategory.Adjunction L R)
    [IsAccessibleFunctor.{w} R.hom] : accessibleRightAdjoints.{w} R :=
  ⟨inferInstance, .mk a⟩

theorem preservesLimits_of_accessibleRightAdjoints (h : accessibleRightAdjoints.{w} R) :
    PreservesLimitsOfSize.{w, u} R.hom := by
  obtain ⟨_, hr⟩ := h
  exact (Bicategory.Adjunction.ofIsRightAdjoint R).rightAdjoint_preservesLimits

theorem isAccessibleFunctor_of_preservesSmallColimits (h : preservesSmallColimits.{w} L) :
    IsAccessibleFunctor.{w} L.hom :=
  @PreservesColimitsOfSize.isAccessibleFunctor _ _ _ ((preservesSmallColimits_iff _).1 h)

/-- Every equivalence is both a left and a right functor. -/
theorem IsCategoricalEquivalence.preservesSmallColimits_and_accessibleRightAdjoints
    (h : IsCategoricalEquivalence L) :
    preservesSmallColimits.{w} L ∧ accessibleRightAdjoints.{w} L := by
  obtain ⟨_, _, ⟨a⟩, ⟨b⟩⟩ := h.exists_mutual_adjunction
  have hl : preservesSmallColimits.{w} L := preservesSmallColimits_of_adjunction.{w, u} a
  exact ⟨hl, isAccessibleFunctor_of_preservesSmallColimits hl, .mk b⟩

end QCat

open QCat

/-- The full functor quasicategory of small-colimit-preserving functors. -/
abbrev presentableLeftFunctors (A B : QCat.{u}) :
    ((ihom A.obj).obj B.obj).Subcomplex :=
  functorsOfProperty preservesSmallColimits.{w, u} A B

/-- The full functor quasicategory of accessible right adjoints. -/
abbrev presentableRightFunctors (A B : QCat.{u}) : ((ihom A.obj).obj B.obj).Subcomplex :=
  functorsOfProperty accessibleRightAdjoints.{w} A B

theorem mem_presentableLeftFunctors_iff {A B : QCat.{max w u}} (F : A ⟶ B) :
    (ihomObj₀Equiv A.obj B.obj).symm F.hom ∈
      (presentableLeftFunctors.{w} A B).obj (op ⦋0⦌) ↔
      PreservesColimitsOfSize.{w, u} F.hom :=
  (mem_functorsOfProperty_iff _ F).trans (preservesSmallColimits_iff F)

theorem mem_presentableRightFunctors_iff {A B : QCat.{u}} (F : A ⟶ B) :
    (ihomObj₀Equiv A.obj B.obj).symm F.hom ∈
      (presentableRightFunctors.{w} A B).obj (op ⦋0⦌) ↔
      IsAccessibleFunctor.{w} F.hom ∧ Bicategory.IsRightAdjoint F :=
  mem_functorsOfProperty_iff _ F

end SSet
