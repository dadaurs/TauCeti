/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalTransformation
import TauCeti.AlgebraicTopology.SimplicialSet.Coslice.ULift

/-!
# A criterion for fully faithful left adjoints

A functor `G : A ⟶ B` of quasicategories has a fully faithful left adjoint if and only if for each
object `b` of `B` the comma quasicategory `A ×_B B_{b/}` has an initial object `(a, η : b ⟶ G a)`
for which `η` is an equivalence. We prove the existence of the left adjoint, in a form that also
applies to the universe lifts of `A` and `B`. That `η` is an equivalence is expressed by saying that
it is an initial object of the undercategory `B_{b/}`.

## Main results

* `SSet.QCat.exists_adjunction_of_forall_isEquivalence_leg`
* `SSet.QCat.exists_adjunction_uliftFunctor_map`

## References

* J. Lurie, *Higher Topos Theory*, §5.2.4 and §5.2.7.
-/

public section

universe u v

open CategoryTheory Simplicial Opposite

namespace SSet

open HomotopyCategory

/-- A vertex of a comma quasicategory whose image in the undercategory is initial is an
equivalence. -/
private lemma comma.isEquivalence_leg {A B : SSet.{u}} [B.Quasicategory] {G : A ⟶ B} {b : B _⦋0⦌}
    {j : B ⟶ B} (hj : j = 𝟙 B) (h : G ≫ j = G) {z : (comma G b) _⦋0⦌}
    (hz : (comma j b).IsInitialVertex ((map G h).app _ z)) : (leg z).IsEquivalence := by
  subst hj
  have h₁ := isUniversalArrow_of_isInitialVertex hz
  refine (Edge.isEquivalence_iff_of_edge_eq (leg_map_edge G h z)).1 ?_
  generalize leg ((map G h).app _ z) = m at h₁ ⊢
  have h₂ {x y : B _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
      (mapHomotopyCategory (𝟙 B)).map φ = φ := by
    obtain ⟨f, rfl⟩ := homMk_surjective φ
    rfl
  obtain ⟨φ, hφ⟩ := (h₁ b).2 (𝟙 _)
  have h₃ : homMk m ≫ φ = 𝟙 _ := (congrArg (homMk m ≫ ·) (h₂ φ)).symm.trans hφ
  refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ⟨φ, h₃, (h₁ _).1 ?_⟩
  refine (congrArg (homMk m ≫ ·) (h₂ _)).trans (.trans ?_ (congrArg (homMk m ≫ ·) (h₂ _)).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homMk m) h₃).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))

namespace QCat

/-- **Existence of fully faithful left adjoints.** If for each vertex `b` of `B` the comma
quasicategory `A ×_B B_{b/}` has an initial vertex which is an equivalence `b ⟶ G a`, then `G` has a
fully faithful left adjoint. -/
theorem exists_adjunction_of_forall_isEquivalence_leg {A B : QCat.{u}} (G : A ⟶ B)
    (h : ∀ b, ∃ z, (comma G.hom b).IsInitialVertex z ∧ (comma.leg z).IsEquivalence) :
    ∃ L : B ⟶ A, Nonempty (Bicategory.Adjunction L G) ∧ IsFullyFaithful L.hom := by
  obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_of_forall_isInitialVertex G
    fun b ↦ (h b).imp fun _ hz ↦ hz.1
  refine ⟨L, ⟨adj⟩, adj.isFullyFaithful_left_iff_isIso_unit.2 (adj.isIso_unit_iff.2 ?_)⟩
  have (x : HomotopyCategory B.obj) : IsIso (adj.mapHomotopyCategory.unit.app x) := by
    obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨z, hz, hz'⟩ := h b
    obtain ⟨u, hu⟩ := homMk_surjective (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk b))
    obtain ⟨θ, hθ, hθ'⟩ := adj.exists_isEquivalence_of_isUniversalArrow
      (comma.isUniversalArrow_of_isInitialVertex hz) hu.symm
    have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hz'
    have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hθ.map G.hom)
    have h₃ : IsIso (homMk u ≫ homMk (θ.map G.hom)) := hθ' ▸ h₁
    have h₄ : IsIso (homMk u) := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₂ h₃
    exact hu ▸ h₄
  exact NatIso.isIso_of_isIso_app _

/-- **Fully faithful left adjoints of universe lifts.** Let `G : A ⟶ B` be a functor of
quasicategories such that for each vertex `b` of `B` the comma quasicategory `A ×_B B_{b/}` has an
initial vertex whose image in `B_{b/}` is initial. Then the universe lift of `G` has a fully
faithful left adjoint, and its value at `b` lies under each initial vertex of `A ×_B B_{b/}`. -/
theorem exists_adjunction_uliftFunctor_map {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (G : A ⟶ B) (h : ∀ b, ∃ z, (comma G b).IsInitialVertex z ∧
      (comma (𝟙 B) b).IsInitialVertex ((comma.map G (Category.comp_id G)).app _ z)) :
    ∃ L : (⟨uliftFunctor.{v}.obj B, inferInstance⟩ : QCat.{max u v}) ⟶
        ⟨uliftFunctor.{v}.obj A, inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (uliftFunctor.{v}.map G))) ∧
        IsFullyFaithful L.hom ∧ ∀ (b : B _⦋0⦌) (z : (comma G b) _⦋0⦌),
          (comma G b).IsInitialVertex z → Nonempty (
            HomotopyCategory.mk (L.hom.app _ (B.uliftFunctorObjEquiv.{v} _ b)) ≅
              HomotopyCategory.mk (A.uliftFunctorObjEquiv.{v} _ ((comma.π G b).app _ z))) := by
  have h₁ {b : B _⦋0⦌} {z : (comma G b) _⦋0⦌} (hz : (comma G b).IsInitialVertex z) :
      (comma (uliftFunctor.{v}.map G) (B.uliftFunctorObjEquiv.{v} _ b)).IsInitialVertex
        ((comma.uliftIso.{v} G b).hom.app _ (SSet.uliftFunctorObjEquiv.{v} _ _ z)) :=
    (isInitialVertex_iff_of_iso _ _).2 ((isInitialVertex_uliftFunctorObjEquiv_iff _).2 hz)
  obtain ⟨L, ⟨adj⟩, hL⟩ := exists_adjunction_of_forall_isEquivalence_leg
    (A := ⟨uliftFunctor.{v}.obj A, inferInstance⟩) (B := ⟨uliftFunctor.{v}.obj B, inferInstance⟩)
      (ObjectProperty.homMk (uliftFunctor.{v}.map G)) fun b ↦ by
    obtain ⟨b, rfl⟩ := (B.uliftFunctorObjEquiv.{v} _).surjective b
    obtain ⟨z, hz, hz'⟩ := h b
    refine ⟨_, h₁ hz, comma.isEquivalence_leg (j := uliftFunctor.{v}.map (𝟙 B))
      (uliftFunctor.{v}.map_id B) ((uliftFunctor.{v}.map_comp G (𝟙 B)).symm.trans
        (congrArg _ (Category.comp_id G))) ?_⟩
    have h₂ := comma.uliftFunctor_map_map_comp_uliftIso_hom.{v} (b := b) G (Category.comp_id G)
    have h₃ : (comma.map (uliftFunctor.{v}.map G) _).app _
        ((comma.uliftIso.{v} G b).hom.app _ ((comma G b).uliftFunctorObjEquiv.{v} _ z)) =
          (comma.uliftIso.{v} (𝟙 B) b).hom.app _ ((comma (𝟙 B) b).uliftFunctorObjEquiv.{v} _
            ((comma.map G (Category.comp_id G)).app _ z)) :=
      (congrArg (fun f ↦ f.app (op ⦋0⦌) ((comma G b).uliftFunctorObjEquiv.{v} _ z)) h₂).symm.trans
        (congrArg ((comma.uliftIso.{v} (𝟙 B) b).hom.app _)
          (uliftFunctor_map_uliftFunctorObjEquiv.{v} _ _ _))
    refine (congrArg (comma (uliftFunctor.{v}.map (𝟙 B)) _).IsInitialVertex h₃).mpr ?_
    exact (isInitialVertex_iff_of_iso _ _).2 ((isInitialVertex_uliftFunctorObjEquiv_iff _).2 hz')
  refine ⟨L, ⟨adj⟩, hL, fun b z hz ↦ ?_⟩
  obtain ⟨z₀, hz₀, h₀⟩ := adj.exists_isInitialVertex_comma (B.uliftFunctorObjEquiv.{v} _ b)
  have h₂ : (comma.π (uliftFunctor.{v}.map G) _).app _
      ((comma.uliftIso.{v} G b).hom.app _ (SSet.uliftFunctorObjEquiv.{v} _ _ z)) =
        A.uliftFunctorObjEquiv.{v} _ ((comma.π G b).app _ z) :=
    (congrArg (fun f ↦ f.app (op ⦋0⦌) ((comma G b).uliftFunctorObjEquiv.{v} _ z))
      (comma.uliftIso_hom_π.{v} (i := G) (b := b))).trans
        (uliftFunctor_map_uliftFunctorObjEquiv.{v} _ _ _)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h₀.symm) ≪≫
    (mapHomotopyCategory (comma.π (uliftFunctor.{v}.map G) _)).mapIso
      (hz₀.isInitialMk.uniqueUpToIso (h₁ hz).isInitialMk) ≪≫
        eqToIso (congrArg HomotopyCategory.mk h₂)⟩

end QCat

end SSet

end
