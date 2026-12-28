/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckAnima

/-!
# The space of coherent Beck–Chevalley diagrams

The anima of Cartesian grids is equivalent to the anima of marked
diagrams in correspondences. For every simplicial parameter the
comparison reads the two endpoint projections in the grid coordinates
and the lower endpoint in the parameter.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

open Limits MonoidalClosed

namespace SSet.corr

variable {X Y K C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C]

namespace relative

variable {A : SSet.{u}} (W : Set ((twistedArrow.obj X) _⦋1⦌))

lemma twist_comparison (hE : IsGeometricSetup C E) [Quasicategory (corr C E)]
    (i : A ⟶ X) [Mono i] (a : A ⟶ corr C E) (f : K ⟶ target i a W) :
    twist (diagramAnima.homEquiv _ _ _ (f ≫ comparison i a W hE)).val =
      twistedArrow.obj X ◁ twistedArrowProjection.app K ≫
        (diagramAnima.homEquiv _ _ _ f).val := by
  rw [← homEquiv_apply hE, homEquiv_naturality, comparison, Equiv.apply_symm_apply,
    twistedArrowProjection.naturality, diagramAnima.homEquiv_comp]
  rfl

/-- Forget all object and marking conditions on a diagram of correspondences. -/
noncomputable abbrev markedι (C : SSet.{u}) (E : Set (C _⦋1⦌)) :
    ((markedDiagrams X C E W).core : SSet) ⟶ (ihom X).obj (corr C E) :=
  (markedDiagrams X C E W).core.ι ≫ diagramAnima.fullDiagramsι _

lemma twist_comparisonCore (hE : IsGeometricSetup C E)
    (f : K ⟶ (admissibleDiagrams X C E W).core) :
    twist (uncurry (f ≫ comparisonCore W hE ≫ markedι W C E)) =
      twistedArrow.obj X ◁ twistedArrowProjection.app K ≫
        uncurry (f ≫ (admissibleDiagrams X C E W).core.ι ≫ admissibleDiagramsι W C E) := by
  have := quasicategory hE
  let i := initial.to X
  let a := initial.to (corr C E)
  let P := fun g : X ⟶ corr C E ↦ Inverts W (toTwistedArrow g)
  have h := twist_comparison W hE i a (f ≫ (targetIso W C E).hom)
  unfold i a at h
  simp only [diagramAnima.homEquiv_apply, Category.assoc, targetIso_hom_ι] at h
  have hi : markedι W C E = (diagramAnima.coreIsoOfIsInitial i a P initialIsInitial).hom ≫
      diagramAnima.ι i a P := (diagramAnima.coreIsoOfIsInitial_hom_ι i a P initialIsInitial).symm
  unfold comparisonCore
  rw [hi, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact h

end relative

namespace IsGrid

/-- The transfer of Cartesian grids as a map on maximal subgroupoids. -/
noncomputable def animaTransfer (hE : IsGeometricSetup C E) (X Y : SSet.{u}) :
    ((diagrams X Y C E).core : SSet) ⟶
      (markedDiagrams (X ⊗ Y.op) C E (marked X Y)).core :=
  core.map (pullback X Y C E) ≫ relative.comparisonCore (marked X Y) hE

theorem isWeakHomotopyEquivalence_animaTransfer (hE : IsGeometricSetup C E) (X Y : SSet.{u}) :
    IsWeakHomotopyEquivalence (animaTransfer hE X Y) := by
  have h : IsWeakHomotopyEquivalence (core.map (pullback X Y C E)) :=
    (isCategoricalEquivalence_pullback hE X Y).isWeakHomotopyEquivalence_core_map
  have := relative.isWeakHomotopyEquivalence_comparisonCore (marked X Y) hE
  unfold animaTransfer
  infer_instance

/-- The inclusion of the space of grids into the functor category. -/
noncomputable abbrev animaι (X Y C : SSet.{u}) (E : Set (C _⦋1⦌)) :
    ((diagrams X Y C E).core : SSet) ⟶ (ihom (X ⊗ Y)).obj C :=
  (diagrams X Y C E).core.ι ≫ diagramAnima.fullDiagramsι (IsGrid E)

lemma twist_animaTransfer (hE : IsGeometricSetup C E)
    (f : K ⟶ (diagrams X Y C E).core) :
    relative.twist (uncurry (f ≫ animaTransfer hE X Y ≫ relative.markedι (marked X Y) C E)) =
      (projection X Y ⊗ₘ twistedArrowProjection.app K) ≫ uncurry (f ≫ animaι X Y C E) := by
  have h := relative.twist_comparisonCore (marked X Y) hE (f ≫ core.map (pullback X Y C E))
  have hι : pullback X Y C E ≫ admissibleDiagramsι (marked X Y) C E =
      diagramAnima.fullDiagramsι (IsGrid E) ≫ (pre (projection X Y)).app C := by
    unfold pullback admissibleDiagramsι
    rw [fullEnhancedSubcategory.map_ι_assoc, functorsInverting.precomp_ι]
  rw [Category.assoc, Category.assoc, core.map_ι_assoc, hι,
    ← Category.assoc _ _ ((pre (projection X Y)).app C),
    ← Category.assoc _ _ ((pre (projection X Y)).app C),
    uncurry_pre_app, ← tensorHom_def'_assoc] at h
  exact h

end IsGrid

end SSet.corr
