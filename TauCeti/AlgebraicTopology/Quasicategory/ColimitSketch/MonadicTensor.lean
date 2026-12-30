/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckResolution
import TauCeti.AlgebraicTopology.Quasicategory.Monad.ColimitPreservation
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Colimits

/-!
# Colimits and tensor products on a monadic quasicategory

Let `C` and `D` be the underlying quasicategories of two symmetric monoidal quasicategories, and let
`F ⊣ G` be an adjunction with `F : C ⟶ D` which satisfies the conditions of the Barr–Beck–Lurie
theorem and such that `F` commutes with tensor products. If the tensor product of `C` preserves
colimits of the shapes `K` in each variable, and so does the monad `F ≫ G`, then the tensor product
of `D` preserves these colimits in each variable, provided that it is compatible with realizations.

For the proof, the functor `F c ⊗ -` preserves colimits since `F c ⊗ F -` does, and every object of
`D` is a realization of objects of the form `F c`.

## Main results

* `CategoryTheory.Bicategory.Adjunction.preservesColimitsOfShapes_of_isBarrBeck`: the right adjoint
  preserves the colimits which the monad preserves.
* `CategoryTheory.Bicategory.Adjunction.preservesTensorColimits_of_isBarrBeck`: the criterion.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.7.3.14 and Corollary 4.2.3.5.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  TauCeti SSet SSet.QCat

namespace SSet

/-- Restrictions of a functor of two variables to equivalent objects are equivalent. -/
lemma equivalentFunctors_lift_const {C D W : SSet.{u}} [Quasicategory D]
    (t : C ⊗ W ⟶ D) {a a' : C _⦋0⦌} (e : Edge a a') (he : e.IsEquivalence) : EquivalentFunctors
      (CartesianMonoidalCategory.lift (const a) (𝟙 W) ≫ t)
      (CartesianMonoidalCategory.lift (const a') (𝟙 W) ≫ t) := by
  let T : C ⟶ (ihom W).obj D := curry ((β_ _ _).hom ≫ t)
  have hT (x : C _⦋0⦌) : ihomObj₀Equiv _ _ (T.app _ x) =
      CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ t := by
    rw [ihomObj₀Equiv_app, uncurry_curry, lift_braiding_hom_assoc]
  exact EquivalentFunctors.iff_exists_edge.2 ⟨(e.map T).ofEq
    (by rw [Equiv.eq_symm_apply, hT]) (by rw [Equiv.eq_symm_apply, hT]),
    (Edge.isEquivalence_ofEq_iff _ _).2 (he.map T)⟩

end SSet

namespace CategoryTheory.Bicategory.Adjunction

/-- Left adjoints preserve colimits. -/
theorem preservesColimitsOfShapes_left {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) {ι : Type w'} (K : ι → SSet.{u}) :
    PreservesColimitsOfShapes K F.hom := by
  intro i φ hφ
  let d : (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := (coslice.objEquiv).symm ⟨φ, rfl⟩
  have hd : (coslice.objEquiv d).val = φ := by rw [Equiv.apply_symm_apply]
  rw [← hd] at hφ ⊢
  exact (isColimitCocone_comp_iff d F.hom _).2
    (adj.leftAdjoint_isColimit_map ((isColimitCocone_iff d).1 hφ))

/-- The right adjoint of a monadic adjunction preserves the colimits which the monad preserves. -/
theorem preservesColimitsOfShapes_of_isBarrBeck {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) (hG : IsBarrBeck G.hom) {ι : Type w'} {K : ι → SSet.{u}}
    (hC : HasColimitsOfShapes K C.obj) (hT : PreservesColimitsOfShapes K (F.hom ≫ G.hom)) :
    PreservesColimitsOfShapes K G.hom := by
  intro i φ hφ
  obtain ⟨φ', h, h₁, h₂⟩ := adj.exists_isColimitCocone_of_isBarrBeck_of_forall hG (hT i)
    (join.inl _ _ ≫ φ) (hC i _)
  exact h₁.comp_of_comp hφ h h₂

variable {X Y : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {r : Y ⟶ nerve FinPointed.{u}}
  [SymmetricMonoidal q] [SymmetricMonoidal r]
  {F : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{u}) ⟶
    ⟨fiber r (FinPointed.mk 1).vertex, inferInstance⟩}
  {G : (⟨fiber r (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{u}) ⟶
    ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩}

/-- **Tensor products on a monadic quasicategory preserve colimits.** -/
theorem preservesTensorColimits_of_isBarrBeck (adj : Bicategory.Adjunction F G)
    (hG : IsBarrBeck G.hom) (hr : HasFiberwiseRealizations r)
    (hGr : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) G.hom)
    {t : (fiber q (FinPointed.mk 1).vertex : SSet) ⊗ (fiber q (FinPointed.mk 1).vertex : SSet) ⟶
      (fiber q (FinPointed.mk 1).vertex : SSet)} (ht : IsTensorFunctor q t)
    {t' : (fiber r (FinPointed.mk 1).vertex : SSet) ⊗ (fiber r (FinPointed.mk 1).vertex : SSet) ⟶
      (fiber r (FinPointed.mk 1).vertex : SSet)} (ht' : IsTensorFunctor r t')
    (hF : EquivalentFunctors (t ≫ F.hom) ((F.hom ⊗ₘ F.hom) ≫ t'))
    {ι : Type w'} {K : ι → SSet.{u}}
    (hC : HasColimitsOfShapes K (fiber q (FinPointed.mk 1).vertex : SSet))
    (hK : PreservesTensorColimits K q) (hT : PreservesColimitsOfShapes K (F.hom ≫ G.hom)) :
    PreservesTensorColimits K r := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : CoCartesianFibration r := SymmetricMonoidal.toCoCartesianFibration
  let C : SSet.{u} := fiber q (FinPointed.mk 1).vertex
  let D : SSet.{u} := fiber r (FinPointed.mk 1).vertex
  have : Quasicategory C := inferInstance
  have hDq : Quasicategory D := inferInstance
  have hD : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) D := fun _ d ↦ by
    obtain ⟨ψ, hd, hψ, hψr⟩ := hasFiberwiseColimits_iff.1 hr _ (d ≫ (fiber r _).ι)
      (by rw [Category.assoc, fiber.ι_comp, comp_const])
    refine ⟨fiber.lift ψ r _ hψr, ?_, isColimitCocone_of_comp_fiber_ι
      (by rwa [fiber.lift_ι])⟩
    rw [← cancel_mono (fiber r _).ι, Category.assoc, fiber.lift_ι, hd]
  have hG' := adj.preservesColimitsOfShapes_of_isBarrBeck hG hC hT
  have hFK : PreservesColimitsOfShapes K F.hom := adj.preservesColimitsOfShapes_left K
  -- The free objects.
  have free (c : C _⦋0⦌) : PreservesColimitsOfShapes K
      (CartesianMonoidalCategory.lift (const (F.hom.app _ c)) (𝟙 D) ≫ t') := by
    intro i φ hφ
    let T : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩ :=
      ObjectProperty.homMk (CartesianMonoidalCategory.lift (const (F.hom.app _ c)) (𝟙 D) ≫ t')
    have hTr : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) T.hom := by
      intro _ ψ hψ
      change IsColimitCocone (ψ ≫ _ ≫ t')
      rw [← Category.assoc]
      refine ht'.isColimitCocone_comp hr ?_ ?_
      · rw [Category.assoc, lift_fst, comp_const]
        exact simplicialShape.isColimitCocone_const _
      · rwa [Category.assoc, lift_snd, Category.comp_id]
    have hFT : EquivalentFunctors (F.hom ≫ T.hom)
        ((CartesianMonoidalCategory.lift (const c) (𝟙 C) ≫ t) ≫ F.hom) := by
      refine .trans (.of_eq ?_) (((hF.symm).comp_left
        (CartesianMonoidalCategory.lift (const c) (𝟙 C))).trans
          (.of_eq (Category.assoc _ _ _).symm))
      change F.hom ≫ _ ≫ t' = _
      rw [← Category.assoc, ← Category.assoc, comp_lift, lift_map, comp_const, const_comp,
        Category.comp_id, Category.id_comp]
    exact adj.isColimitCocone_comp_of_isBarrBeck hG.isEquivalence_of_map hD hGr T hTr (hG' i) (hT i)
      (((hFT.preservesColimitsOfShapes_iff K).2
        ((ht.preservesTensorColimits_iff.1 hK c).comp hFK)) i) hφ
  refine ht'.preservesTensorColimits_iff.2 fun a ↦ ?_
  obtain ⟨ψ, hψ, -, ⟨e, he⟩, hk⟩ := adj.exists_isColimitCocone_of_isBarrBeck hG a
  refine ht'.preservesColimitsOfShapes_of_realization hr hψ (fun k ↦ ?_) e he
  obtain ⟨n, e', he'⟩ := hk k
  exact ((equivalentFunctors_lift_const t' e' he').preservesColimitsOfShapes_iff K).1 (free _)

end CategoryTheory.Bicategory.Adjunction
