/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Comparison

/-!
# Comparison of two Barr–Beck functors

Let `U : D ⟶ C` and `W : E ⟶ C` be functors of quasicategories with left adjoints which satisfy the
Barr–Beck condition, and let `V : D ⟶ E` be a functor with `V ≫ W = U`. If `V` sends the free
objects of `D` to free objects of `E`, then `V` is an equivalence. This is Lurie's criterion for a
map of monadic functors to be an equivalence.

## Main results

* `SSet.QCat.isCategoricalEquivalence_of_isBarrBeck`

## References

* J. Lurie, *Higher Algebra*, Corollary 4.7.3.16.
-/

public section

universe u

open CategoryTheory Simplicial SSet.HomotopyCategory SSet.rightMappingSpace

namespace SSet.QCat

variable {C D E : QCat.{u}} {F : C ⟶ D} {L : C ⟶ E} {V : D ⟶ E} {W : E ⟶ C}

/-- **Comparison of monadic functors.** Let `V : D ⟶ E` be a functor over `C` such that `D ⟶ C` and
`E ⟶ C` have left adjoints and satisfy the Barr–Beck condition. If the unit `c ⟶ W (V (F c))` of the
first adjunction is universal for the second one, then `V` is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isBarrBeck (adj : Bicategory.Adjunction F (V ≫ W))
    (adj' : Bicategory.Adjunction L W) (hU : IsBarrBeck (V.hom ≫ W.hom)) (hW : IsBarrBeck W.hom)
    (h : ∀ c : C.obj _⦋0⦌, ∃ η : Edge c (W.hom.app _ (V.hom.app _ (F.hom.app _ c))),
      IsUniversalArrow (V ≫ W).hom (d := F.hom.app _ c) η ∧ IsUniversalArrow W.hom η) :
    IsCategoricalEquivalence V := by
  obtain ⟨T, K, -, hK, hfree, hK'⟩ := adj'.exists_coherentMonad_isCategoricalEquivalence_iff
  replace hK' := hK'.2 hW
  refine IsCategoricalEquivalence.of_comp_right hK' ?_
  refine (CoherentMonad.isCategoricalEquivalence_iff_isBarrBeck (V ≫ K) fun c ↦ ?_).2 ?_
  · obtain ⟨η, hη, hη'⟩ := h c
    obtain ⟨e, he⟩ := hfree c
    obtain ⟨u, hu⟩ : ∃ u : Edge c (W.hom.app _ (L.hom.app _ c)),
      homMk u = adj'.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) := homMk_surjective _
    obtain ⟨θ, hθ, -⟩ := adj'.exists_isEquivalence_of_isUniversalArrow hη' hu.symm
    obtain ⟨e', he'⟩ := homMk_surjective (homMk e ≫ homMk (θ.map K.hom))
    refine ⟨F.hom.app _ c, e', ?_, fun d ↦ ?_⟩
    · have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 he
      have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hθ.map K.hom)
      refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e').2 ?_
      exact he'.symm ▸ IsIso.comp_isIso
    · have h₁ := adj.isIso_mapClass_comp_precompClass_of_isUniversalArrow hη d
      have h₂ := adj'.isIso_mapClass_comp_precompClass_of_isUniversalArrow hη' (V.hom.app _ d)
      have h₃ : IsIso (mapClass (F.hom.app _ c) d V.hom) := by
        have h₄ : IsIso (mapClass (F.hom.app _ c) d V.hom ≫
            (mapClass (V.hom.app _ (F.hom.app _ c)) (V.hom.app _ d) W.hom ≫
              precompClass (W.hom.app _ (V.hom.app _ d)) (homMk η))) := by
          refine (congrArg (fun φ ↦ IsIso φ) ?_).mp h₁
          refine .trans ?_ (Category.assoc _ _ _)
          exact congrArg (· ≫ _) (mapClass_comp _ _ _ _)
        exact IsIso.of_isIso_comp_right _
          (mapClass (V.hom.app _ (F.hom.app _ c)) (V.hom.app _ d) W.hom ≫
            precompClass (W.hom.app _ (V.hom.app _ d)) (homMk η))
      rw [← isIso_mapClass_iff]
      refine (congrArg (fun φ ↦ IsIso φ) (mapClass_comp _ _ V.hom K.hom)).mpr ?_
      have h₅ : IsIso (mapClass (V.hom.app _ (F.hom.app _ c)) (V.hom.app _ d) K.hom) :=
        (isIso_mapClass_iff _ _ _).2 (hK'.isWeakHomotopyEquivalence_rightMappingSpace_map _ _)
      exact IsIso.comp_isIso
  · have : (V ≫ K).hom ≫ T.forget = V.hom ≫ W.hom := by rw [← hK]; rfl
    exact this ▸ hU

end SSet.QCat
