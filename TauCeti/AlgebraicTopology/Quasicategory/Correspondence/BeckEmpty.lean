/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramAnima

/-!
# Diagram anima with empty boundary

Without prescribed boundary data the diagram anima is precisely the
maximal subgroupoid of the full subcategory cut out by the condition
on objects. We also allow an iterated full subcategory as a model.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

open Limits

namespace SSet.diagramAnima

variable {A X C B : SSet.{u}} [Quasicategory C] [Quasicategory B]
  (i : A ⟶ X) [Mono i] (a : A ⟶ C) (P : (X ⟶ C) → Prop)
  (hA : IsInitial A) (j : B ⟶ (ihom X).obj C) [Mono j]
  (hj : ∀ {K : SSet.{u}} (v : K ⟶ (ihom X).obj C),
    (∃ u : K ⟶ B, u ≫ j = v) ↔ ∀ k, P (ihomObj₀Equiv X C (v.app _ k)))

include hA hj in
/-- Any model for the full subcategory on the prescribed vertices has core
canonically isomorphic to the diagram anima. -/
theorem exists_coreIso :
    ∃ e : (B.core : SSet) ≅ diagramAnima i a P, e.hom ≫ ι i a P = B.core.ι ≫ j := by
  obtain ⟨f, hf⟩ := (exists_lift_iff i a P (B.core.ι ≫ j)).2
    ⟨range_le_core_of_kanComplex _, (range_le_fixedRestriction_iff _ _ _).2
      ((hA.ofStrict (fst A _)).hom_ext _ _), (hj _).1 ⟨_, rfl⟩⟩
  have h := (exists_lift_iff i a P (ι i a P)).1 ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨g, hg⟩ := (hj _).2 h.2.2
  let t := Subcomplex.lift g (range_le_core_of_kanComplex g)
  have ht : t ≫ B.core.ι ≫ j = ι i a P := by
    rw [← Category.assoc, Subcomplex.lift_ι, hg]
  refine ⟨⟨f, t, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono (B.core.ι ≫ j), Category.assoc, ht, hf, Category.id_comp]
  · rw [← cancel_mono (ι i a P), Category.assoc, hf, ht, Category.id_comp]

/-- The full subcategory of diagram objects satisfying the predicate. -/
noncomputable abbrev fullDiagrams : SSet.{u} :=
  ((ihom X).obj C).fullEnhancedSubcategory (fun v ↦ P (ihomObj₀Equiv X C v))

/-- The inclusion of diagrams satisfying the predicate. -/
noncomputable abbrev fullDiagramsι : fullDiagrams P ⟶ (ihom X).obj C :=
  (((ihom X).obj C).fullEnhancedSubcategory (fun v ↦ P (ihomObj₀Equiv X C v))).ι

omit [Quasicategory C] in
lemma fullDiagrams_iff {K : SSet.{u}} (v : K ⟶ (ihom X).obj C) :
    (∃ u : K ⟶ fullDiagrams P, u ≫ fullDiagramsι P = v) ↔
      ∀ k, P (ihomObj₀Equiv X C (v.app _ k)) := by
  rw [← range_le_fullEnhancedSubcategory_iff (fun b ↦ P (ihomObj₀Equiv X C b)) v]
  constructor
  · rintro ⟨u, rfl⟩
    exact (Subfunctor.range_comp_le u _).trans (Subfunctor.range_ι _).le
  · exact fun h ↦ ⟨Subcomplex.lift v h, rfl⟩

/-- Specialization to the full subcategory given directly by the predicate. -/
noncomputable def coreIsoOfIsInitial (hA : IsInitial A) :
    ((fullDiagrams P).core : SSet) ≅ diagramAnima i a P :=
  (exists_coreIso i a P hA (fullDiagramsι P) (fullDiagrams_iff P)).choose

@[reassoc]
lemma coreIsoOfIsInitial_hom_ι (hA : IsInitial A) :
    (coreIsoOfIsInitial i a P hA).hom ≫ ι i a P = (fullDiagrams P).core.ι ≫ fullDiagramsι P :=
  (exists_coreIso i a P hA (fullDiagramsι P) (fullDiagrams_iff P)).choose_spec

end SSet.diagramAnima
