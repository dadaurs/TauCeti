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

* `SSet.LevelwiseEquivalent.nonempty_equivalence_markedFamily`: sections of weighted nerves.
* `SSet.commAlgebras.nonempty_equivalence_of_levelwiseEquivalent`: commutative algebras.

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

/-- A levelwise equivalence induces equivalences of the fibres of the weighted nerves. -/
theorem isCategoricalEquivalence_fiberMap_mapCoCartesianFunctor [∀ b, Quasicategory (Φ.obj b)]
    [∀ b, Quasicategory (Ψ.obj b)] {θ : Φ ⟶ Ψ} (hθ : IsLevelwiseEquivalence θ)
    (s : (nerve C) _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber (weightedNerve.π Φ) s, inferInstance⟩)
      (Y := ⟨fiber (weightedNerve.π Ψ) s, inferInstance⟩)
      (ObjectProperty.homMk ((weightedNerve.mapCoCartesianFunctor θ).fiberMap s)) := by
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

variable {K Z : SSet.{u}} (f : K ⊗ Z ⟶ nerve C) (M : Set (K _⦋1⦌)) [Z.Quasicategory]

private def SectionsEquivalent (Φ Ψ : C ⥤ SSet.{u}) : Prop :=
  ((∀ b, Quasicategory (Φ.obj b)) ↔ ∀ b, Quasicategory (Ψ.obj b)) ∧
    ∀ (_ : ∀ b, Quasicategory (Φ.obj b)) (_ : ∀ b, Quasicategory (Ψ.obj b)),
      Nonempty (Bicategory.Equivalence
        (⟨markedFamily (weightedNerve.π Φ) f M, inferInstance⟩ : QCat.{u})
        ⟨markedFamily (weightedNerve.π Ψ) f M, inferInstance⟩)

private lemma LevelwiseEquivalent.sectionsEquivalent (h : LevelwiseEquivalent Φ Ψ) :
    SectionsEquivalent f M Φ Ψ := by
  induction h with
  | rel _ _ h =>
    obtain ⟨θ, h₁, h₂, hθ⟩ := h
    refine ⟨iff_of_true h₁ h₂, fun _ _ ↦ ?_⟩
    obtain ⟨e, -⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1
      ((weightedNerve.mapCoCartesianFunctor θ).isCategoricalEquivalence_mapMarkedFamily f M
        (isCategoricalEquivalence_fiberMap_mapCoCartesianFunctor ⟨h₁, h₂, hθ⟩))
    exact ⟨e⟩
  | refl _ => exact ⟨Iff.rfl, fun _ _ ↦ ⟨.id _⟩⟩
  | symm _ _ _ h =>
    refine ⟨h.1.symm, fun h₁ h₂ ↦ ?_⟩
    obtain ⟨e⟩ := h.2 h₂ h₁
    exact ⟨e.symm⟩
  | trans _ _ _ _ _ h h' =>
    refine ⟨h.1.trans h'.1, fun h₁ h₂ ↦ ?_⟩
    obtain ⟨e⟩ := h.2 h₁ (h.1.1 h₁)
    obtain ⟨e'⟩ := h'.2 (h.1.1 h₁) h₂
    exact ⟨e.trans e'⟩

/-- **Sections of weighted nerves.** Levelwise equivalent diagrams of quasicategories have
equivalent quasicategories of sections of their weighted nerves. -/
theorem LevelwiseEquivalent.nonempty_equivalence_markedFamily (h : LevelwiseEquivalent Φ Ψ)
    [h₁ : ∀ b, Quasicategory (Φ.obj b)] [h₂ : ∀ b, Quasicategory (Ψ.obj b)] :
    Nonempty (Bicategory.Equivalence
      (⟨markedFamily (weightedNerve.π Φ) f M, inferInstance⟩ : QCat.{u})
      ⟨markedFamily (weightedNerve.π Ψ) f M, inferInstance⟩) :=
  (h.sectionsEquivalent f M).2 h₁ h₂

/-- The quasicategory of sections of a coCartesian fibration `q` is equivalent to that of the
weighted nerve of a diagram which is levelwise equivalent to the strict model of `q`. -/
theorem strictModel.nonempty_equivalence_markedFamily {X : SSet.{u}} (q : X ⟶ nerve C)
    [CoCartesianFibration q] [∀ b, Quasicategory (Φ.obj b)]
    (h : LevelwiseEquivalent Φ (strictModel q)) :
    Nonempty (Bicategory.Equivalence
      (⟨markedFamily (weightedNerve.π Φ) f M, inferInstance⟩ : QCat.{u})
      ⟨markedFamily q f M, inferInstance⟩) := by
  obtain ⟨F, hF⟩ := strictModel.exists_coCartesianFunctor q
  obtain ⟨e⟩ := h.nonempty_equivalence_markedFamily f M
  obtain ⟨e', -⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1
    (F.isCategoricalEquivalence_mapMarkedFamily f M hF)
  exact ⟨e.trans e'.symm⟩

end

/-- **Commutative algebras in a strict model.** Let `q` be a symmetric monoidal quasicategory, or
any coCartesian fibration over the nerve of finite pointed sets. The commutative algebras in `q` are
equivalent to those in the weighted nerve of a diagram which is levelwise equivalent to the strict
model of `q`. -/
theorem commAlgebras.nonempty_equivalence_of_levelwiseEquivalent {X : SSet.{u}}
    (q : X ⟶ nerve FinPointed.{u}) [CoCartesianFibration q] {Φ : FinPointed.{u} ⥤ SSet.{u}}
    [∀ b, Quasicategory (Φ.obj b)] (h : LevelwiseEquivalent Φ (strictModel q)) :
    Nonempty (Bicategory.Equivalence
      (⟨commAlgebras (weightedNerve.π Φ), inferInstance⟩ : QCat.{u})
      ⟨commAlgebras q, inferInstance⟩) := by
  obtain ⟨e⟩ := strictModel.nonempty_equivalence_markedFamily algebraShape algebraInertEdges q h
  have i {Y : SSet.{u}} (r : Y ⟶ nerve FinPointed.{u}) [InnerFibration r] :
      Nonempty (Bicategory.Equivalence (⟨commAlgebras r, inferInstance⟩ : QCat.{u})
        ⟨algebraFunctors r, inferInstance⟩) :=
    ((QCat.isCategoricalEquivalence_iff_exists_equivalence _).1
      (.of_isIso (ObjectProperty.isoMk Quasicategory
        (X := (⟨commAlgebras r, inferInstance⟩ : QCat.{u}))
        (Y := (⟨algebraFunctors r, inferInstance⟩ : QCat.{u})) (commAlgebrasIso r)).hom)).nonempty
  obtain ⟨e₁⟩ := i (weightedNerve.π Φ)
  obtain ⟨e₂⟩ := i q
  exact ⟨(e₁.trans e).trans e₂.symm⟩

end SSet
