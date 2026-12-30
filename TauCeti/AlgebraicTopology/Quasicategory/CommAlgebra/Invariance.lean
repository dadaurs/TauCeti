/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModelEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.ModelHomotopy

/-!
# Commutative algebras in equivalent symmetric monoidal quasicategories

Levelwise equivalent diagrams of quasicategories have weighted nerves with equivalent
quasicategories of sections. In particular the commutative algebras in a symmetric monoidal
quasicategory, given by a coCartesian fibration `q`, are the commutative algebras in the weighted
nerve of any diagram levelwise equivalent to the strict model of `q`.

## Main results

* `SSet.LevelwiseEquivalent.exists_coCartesianFunctor`: weighted nerves.
* `SSet.commAlgebras.isCategoricalEquivalence_map`: commutative algebras.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 3.1.3.5 and 3.2.5.18.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite Functor TauCeti
  SSet.InfinityOperad

namespace SSet

section

variable {C : Type u} [SmallCategory C] {Φ Ψ : C ⥤ SSet.{u}}

/-- A levelwise equivalence of diagrams induces a fibrewise equivalence of the weighted nerves. -/
theorem IsLevelwiseEquivalence.isFiberwiseEquivalence [∀ b, Quasicategory (Φ.obj b)]
    [∀ b, Quasicategory (Ψ.obj b)] {θ : Φ ⟶ Ψ} (hθ : IsLevelwiseEquivalence θ) :
    (weightedNerve.mapCoCartesianFunctor θ).IsFiberwiseEquivalence := by
  intro s
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨_, _, hθ⟩ := hθ
  refine (QCat.IsCategoricalEquivalence.iff_of_comm_iso
    (X' := ⟨Φ.obj b, inferInstance⟩) (Y' := ⟨Ψ.obj b, inferInstance⟩)
    (f' := ObjectProperty.homMk (θ.app b)) (weightedNerve.fiberIso Φ b)
    (weightedNerve.fiberIso Ψ b) ?_).2 (hθ b)
  refine Eq.trans ?_ (weightedNerve.fiberIso_hom_naturality θ b)
  refine congrArg (· ≫ (weightedNerve.fiberIso Ψ b).hom) ?_
  simp only [ObjectProperty.homMk_hom, CoCartesianFunctor.fiberMap,
    weightedNerve.mapCoCartesianFunctor_hom]

/-- Two diagrams of quasicategories have equivalent weighted nerves. -/
private def Related (Φ Ψ : C ⥤ SSet.{u}) : Prop :=
  ((∀ b, Quasicategory (Φ.obj b)) ↔ ∀ b, Quasicategory (Ψ.obj b)) ∧
    ∀ (_ : ∀ b, Quasicategory (Φ.obj b)) (_ : ∀ b, Quasicategory (Ψ.obj b)),
      ∃ F : CoCartesianFunctor (weightedNerve.π Φ) (weightedNerve.π Ψ), F.IsFiberwiseEquivalence

private lemma LevelwiseEquivalent.related (h : LevelwiseEquivalent Φ Ψ) : Related Φ Ψ := by
  induction h with
  | rel _ _ h =>
    obtain ⟨θ, h₁, h₂, hθ⟩ := h
    exact ⟨iff_of_true h₁ h₂, fun _ _ ↦
      ⟨_, IsLevelwiseEquivalence.isFiberwiseEquivalence ⟨h₁, h₂, hθ⟩⟩⟩
  | refl _ => exact ⟨Iff.rfl, fun _ _ ↦ ⟨.id _, CoCartesianFunctor.isFiberwiseEquivalence_id⟩⟩
  | symm _ _ _ h =>
    refine ⟨h.1.symm, fun h₁ h₂ ↦ ?_⟩
    obtain ⟨_, hF⟩ := h.2 h₂ h₁
    exact hF.exists_inverse
  | trans _ _ _ _ _ h h' =>
    refine ⟨h.1.trans h'.1, fun h₁ h₂ ↦ ?_⟩
    have h₃ := h.1.1 h₁
    obtain ⟨F, hF⟩ := h.2 h₁ h₃
    obtain ⟨G, hG⟩ := h'.2 h₃ h₂
    exact ⟨F.comp G, hF.comp hG⟩

/-- **Weighted nerves of levelwise equivalent diagrams.** Levelwise equivalent diagrams of
quasicategories have weighted nerves which are equivalent over the base. -/
theorem LevelwiseEquivalent.exists_coCartesianFunctor (h : LevelwiseEquivalent Φ Ψ)
    [h₁ : ∀ b, Quasicategory (Φ.obj b)] [h₂ : ∀ b, Quasicategory (Ψ.obj b)] :
    ∃ F : CoCartesianFunctor (weightedNerve.π Φ) (weightedNerve.π Ψ), F.IsFiberwiseEquivalence :=
  h.related.2 h₁ h₂

/-- A coCartesian fibration `q` over the nerve of a category is equivalent to the weighted nerve of
any diagram which is levelwise equivalent to the strict model of `q`. -/
theorem LevelwiseEquivalent.exists_coCartesianFunctor_of_strictModel {X : SSet.{u}}
    {q : X ⟶ nerve C} [CoCartesianFibration q] [∀ b, Quasicategory (Φ.obj b)]
    (h : LevelwiseEquivalent Φ (strictModel q)) :
    ∃ F : CoCartesianFunctor (weightedNerve.π Φ) q, F.IsFiberwiseEquivalence := by
  obtain ⟨F, hF⟩ := strictModel.exists_coCartesianFunctor q
  obtain ⟨G, hG⟩ := hF.exists_inverse
  obtain ⟨H, hH⟩ := h.exists_coCartesianFunctor
  exact ⟨H.comp G, hH.comp hG⟩

end

section

variable {X Y : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {q' : Y ⟶ nerve FinPointed.{u}}

/-- A coCartesian functor over the nerve of finite pointed sets is a map of `∞`-operads. -/
@[expose, simps]
def CoCartesianFunctor.toHom (F : CoCartesianFunctor q q') : InfinityOperad.Hom q q' where
  hom := F.hom
  hom_comp := F.hom_comp
  isCoCartesian_map f hf _ := F.isCoCartesian_map f hf

/-- **Invariance of commutative algebras.** A symmetric monoidal equivalence induces a categorical
equivalence of the quasicategories of commutative algebras. -/
theorem commAlgebras.isCategoricalEquivalence_map [CoCartesianFibration q]
    [CoCartesianFibration q'] {F : CoCartesianFunctor q q'} (hF : F.IsFiberwiseEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨commAlgebras q, inferInstance⟩)
      (Y := ⟨commAlgebras q', inferInstance⟩)
      (ObjectProperty.homMk (functors.map (𝟙 _) F.toHom)) := by
  have h := F.isCategoricalEquivalence_mapMarkedFamily algebraShape algebraInertEdges hF
  have key : (commAlgebrasIso q).inv ≫ functors.map (𝟙 _) F.toHom =
      F.mapMarkedFamily algebraShape algebraInertEdges ≫ (commAlgebrasIso q').inv := by
    rw [← cancel_mono (commAlgebras q').ι]
    refine ihomOver.homEquiv.injective (Subtype.ext ?_)
    rw [Category.assoc, Category.assoc, commAlgebrasIso_inv, commAlgebrasIso_inv]
    refine (functors.homEquiv_comp_map_ι_coe _ _ _).trans ?_
    rw [homEquiv_ofAlgebraFunctors_ι, ihomOver.homEquiv_comp_coe, homEquiv_ofAlgebraFunctors_ι,
      ← MonoidalCategory.whiskerLeft_comp_assoc, CoCartesianFunctor.mapMarkedFamily_ι,
      MonoidalCategory.whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_postcomp_ev, Category.assoc,
      CoCartesianFunctor.toHom_hom]
  refine (QCat.IsCategoricalEquivalence.iff_of_comm_iso (commAlgebrasIso q) (commAlgebrasIso q')
    ?_).2 h
  have key' := ((Iso.inv_comp_eq _).1 key).trans (Category.assoc _ _ _).symm
  exact (Iso.eq_comp_inv _).1 key'

end

end SSet
