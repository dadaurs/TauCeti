/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Conservative

/-!
# Fibrewise equivalences and homotopies over the base

Let `F` and `G` be functors of coCartesian fibrations over `S`. If `F` is a fibrewise equivalence
and if there is a homotopy over `S` between `F` and `G` whose components are equivalences, then `G`
is a fibrewise equivalence.

## Main results

* `SSet.CoCartesianFunctor.exists_homotopy_fiberMap`
* `SSet.CoCartesianFunctor.IsFiberwiseEquivalence.of_homotopy`

## References

* J. Lurie, *Higher Topos Theory*, Section 3.3.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A map of quasicategories joined to a categorical equivalence by a homotopy whose components are
equivalences is a categorical equivalence. -/
lemma QCat.IsCategoricalEquivalence.of_homotopy {U V : QCat.{u}} {f g : U ⟶ V}
    (hf : IsCategoricalEquivalence f) (H : Homotopy f.hom g.hom)
    (hH : ∀ x, (H.component x).IsEquivalence) : IsCategoricalEquivalence g := by
  have := H.isIso_homotopyClass₂_iff_forall.2 hH
  exact hf.of_iso (asIso H.homotopyClass₂)

/-- Functors joined by a homotopy over the base whose components are equivalences induce functors
of the fibres joined by such a homotopy. -/
theorem CoCartesianFunctor.exists_homotopy_fiberMap [S.Quasicategory] [InnerFibration p]
    [InnerFibration q] {F G : CoCartesianFunctor p q}
    (H : Homotopy F.hom G.hom) (hH : H.h ≫ q = fst _ _ ≫ p)
    (hH' : ∀ x, (H.component x).IsEquivalence) (s : S _⦋0⦌) :
    ∃ K : Homotopy (F.fiberMap s) (G.fiberMap s), ∀ x, (K.component x).IsEquivalence := by
  have := quasicategory_of_innerFibration q
  let h : (fiber p s : SSet) ⊗ Δ[1] ⟶ (fiber q s : SSet) :=
    fiber.lift ((fiber p s).ι ▷ _ ≫ H.h) q s (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, fiber.ι_comp, comp_const])
  have hh : h ≫ (fiber q s).ι = (fiber p s).ι ▷ _ ≫ H.h := fiber.lift_ι _ _ _ _
  let K : Homotopy (F.fiberMap s) (G.fiberMap s) := .mk' h
    (by rw [← cancel_mono (fiber q s).ι, Category.assoc, hh, ι₀_comp_assoc, H.h₀, fiber.map_ι])
    (by rw [← cancel_mono (fiber q s).ι, Category.assoc, hh, ι₁_comp_assoc, H.h₁, fiber.map_ι])
  refine ⟨K, fun x ↦ ?_⟩
  have h₁ : ((K.component x).map (fiber q s).ι).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hH' ((fiber p s).ι.app _ x))
    rw [Homotopy.component_edge, Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      Category.assoc, Homotopy.mk'_h, hh, lift_whiskerRight_assoc, const_comp]
  exact (h₁.isCoCartesian q).isEquivalence_of_map_fiber_ι

/-- **Homotopy invariance of fibrewise equivalences.** -/
theorem CoCartesianFunctor.IsFiberwiseEquivalence.of_homotopy [S.Quasicategory] [InnerFibration p]
    [InnerFibration q] {F G : CoCartesianFunctor p q} (hF : F.IsFiberwiseEquivalence)
    (H : Homotopy F.hom G.hom) (hH : H.h ≫ q = fst _ _ ≫ p)
    (hH' : ∀ x, (H.component x).IsEquivalence) : G.IsFiberwiseEquivalence := fun s ↦ by
  obtain ⟨K, hK⟩ := exists_homotopy_fiberMap H hH hH' s
  exact (hF s).of_homotopy K hK

end SSet
