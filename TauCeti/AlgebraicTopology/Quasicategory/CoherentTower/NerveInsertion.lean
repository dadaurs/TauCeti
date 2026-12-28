/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.NerveAdjunction
public import TauCeti.CategoryTheory.TowerSection.InsertAt

/-!
# Fully faithful insertion in coherent towers of nerves

For an inverse sequence of small categories whose restriction functors have fully
faithful left adjoints, evaluation of the coherent section quasicategory at any level
has a fully faithful left adjoint. This verifies the quasicategorical insertion
property for the ordinary inputs of Scholze, *Geometry and Higher Category Theory*,
Remark 3.14 and Proposition 6.2.
-/

@[expose] public section

universe u

open CategoryTheory SSet

/-- A strict isomorphism of simplicial sets gives an adjunction in the bicategory
of quasicategories with its specified inverse as right adjoint. -/
noncomputable def SSet.QCat.adjunctionOfIso {X Y : SSet.{u}}
    [Quasicategory X] [Quasicategory Y] (e : X ≅ Y) :
    Bicategory.Adjunction
      (ObjectProperty.homMk e.hom : (⟨X, inferInstance⟩ : QCat.{u}) ⟶ ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk e.inv) := by
  let i : (⟨X, inferInstance⟩ : QCat.{u}) ≅ ⟨Y, inferInstance⟩ := ObjectProperty.isoMk _ e
  exact (Bicategory.Equivalence.mkOfAdjointifyCounit (f := i.hom) (g := i.inv)
    (eqToIso i.hom_inv_id.symm) (eqToIso i.inv_hom_id)).adj

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, SmallCategory (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]

/-- Insert at a given level and form the corresponding coherent section. -/
noncomputable def nerveInsertAt (k : ℕ) : nerve (C k) ⟶ (nerveDiagram R).sections :=
  nerveMap (insertAt adj k) ≫ nerveComparison R

instance (k : ℕ) : IsFullyFaithful (nerveInsertAt adj k) := by
  unfold nerveInsertAt
  infer_instance

@[reassoc (attr := simp)]
lemma nerveInsertAt_ev (k n : ℕ) :
    nerveInsertAt adj k ≫ (nerveDiagram R).ev n =
      nerveMap (insertAt adj k ⋙ evaluation R n) := by
  rw [nerveInsertAt, Category.assoc, nerveComparison_ev]
  rfl

/-- Insertion at any stage is left adjoint to evaluation in the bicategory of
quasicategories, with the coherent simplicial set of sections as target. -/
noncomputable def nerveInsertAtAdjunction (k : ℕ) :
    Bicategory.Adjunction
      (ObjectProperty.homMk (nerveInsertAt adj k) :
        (⟨nerve (C k), inferInstance⟩ : QCat.{u}) ⟶ ⟨(nerveDiagram R).sections, inferInstance⟩)
      (ObjectProperty.homMk ((nerveDiagram R).ev k)) := by
  refine ((insertAtAdjunction adj k).nerveMap.comp
    (QCat.adjunctionOfIso (nerveIso R))).ofEq rfl ?_
  exact ObjectProperty.hom_ext _ (nerveIso_inv_nerveMap_evaluation R k)

end CategoryTheory.TowerSection
