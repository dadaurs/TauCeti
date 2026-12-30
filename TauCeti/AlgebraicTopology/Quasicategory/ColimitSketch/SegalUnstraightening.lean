/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal

/-!
# The symmetric monoidal quasicategory of a strict Segal diagram

The unstraightening of a functor from finite pointed sets to quasicategories which satisfies the
Segal condition is a symmetric monoidal quasicategory.

## Main results

* `SSet.IsSegalDiagram.symmetricMonoidal_π`

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti Functor.weightedNerve

namespace SSet

/-- **A strict Segal diagram is a symmetric monoidal quasicategory.** -/
theorem IsSegalDiagram.symmetricMonoidal_π {V : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (V.obj n)] (hV : IsSegalDiagram V) : SymmetricMonoidal (π V) where
  isSegal := by
    refine (isSegal_iff_isCategoricalEquivalence_piFunctor
      fun n i ↦ transport V (FinPointed.ρ i)).2 fun n ↦ ?_
    let A : Fin n.len → SSet.{u} := fun _ ↦ V.obj (.mk 1)
    let F : Fin n.len → SSet.{u} := fun _ ↦ fiber (π V) (FinPointed.mk 1).vertex
    let j : (fiber (π V) (FinPointed.mk 1).vertex : SSet) ≅ V.obj (.mk 1) := fiberIso V (.mk 1)
    let hA : IsLimit (Fan.mk (piObj A) fun i ↦ (piObj.proj A i ≫ j.inv : piObj A ⟶ F i)) :=
      Fan.IsLimit.mk _ (fun s ↦ piObj.lift fun i ↦ s.proj i ≫ j.hom)
        (fun s i ↦ by
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (· ≫ j.inv) (piObj.lift_proj _ i)).trans ?_
          rw [Category.assoc, j.hom_inv_id, Category.comp_id])
        fun s m h ↦ piObj.hom_ext fun i ↦ by
          rw [piObj.lift_proj, ← h i]
          simp
    let c : piObj A ≅ ∏ᶜ F := hA.conePointUniqueUpToIso (limit.isLimit _)
    have hc (i) : c.hom ≫ Pi.π F i = piObj.proj A i ≫ j.inv :=
      hA.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
    have hT : CoCartesianTransport.piFunctor (fun i ↦ transport V (FinPointed.ρ i)) =
        (fiberIso V n).hom ≫ (piObj.lift fun i ↦ V.map (FinPointed.ρ i)) ≫ c.hom := by
      refine Pi.hom_ext _ _ fun i ↦ ?_
      refine (CoCartesianTransport.piFunctor_π
        (fun i ↦ transport V (FinPointed.ρ i)) i).trans ?_
      rw [Category.assoc, Category.assoc, transport_functor]
      refine congrArg _ ?_
      exact (congrArg ((piObj.lift fun i : Fin n.len ↦ V.map (FinPointed.ρ i)) ≫ ·) (hc i)).symm
    rw [hT]
    exact (@QCat.IsCategoricalEquivalence.of_isIso ⟨fiber (π V) n.vertex, inferInstance⟩
      ⟨V.obj n, inferInstance⟩ (ObjectProperty.homMk (fiberIso V n).hom)
        ⟨ObjectProperty.homMk (fiberIso V n).inv,
          ObjectProperty.hom_ext _ (fiberIso V n).hom_inv_id,
          ObjectProperty.hom_ext _ (fiberIso V n).inv_hom_id⟩).comp ((hV n).comp
      (@QCat.IsCategoricalEquivalence.of_isIso ⟨piObj A, inferInstance⟩ ⟨∏ᶜ F, inferInstance⟩
        (ObjectProperty.homMk c.hom) ⟨ObjectProperty.homMk c.inv,
          ObjectProperty.hom_ext _ c.hom_inv_id, ObjectProperty.hom_ext _ c.inv_hom_id⟩))

end SSet

end
