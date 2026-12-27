/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Continuous cohomology with a split coefficient module

An annihilator on the cohomology of one summand controls the failure of the
other inclusion to be surjective, in every degree. We give the actual preimage
of a scalar multiple using the splitting.
-/

public section

namespace TopRep

open CategoryTheory

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {A B X : TopRep.{max v w} R G}
  (u : A ⟶ B) (v : B ⟶ A) (s : B ⟶ X) (t : X ⟶ B)

local notation "H[" n "]" => continuousCohomologyFunctor R G n

/-- A split inclusion is still split on continuous cohomology. -/
theorem continuousCohomology_retract (h : ∀ x, v.hom (u.hom x) = x)
    (n : ℕ) (x : continuousCohomology n A) :
    ((H[n]).map v).hom (((H[n]).map u).hom x) = x := by
  have he : u ≫ v = 𝟙 A := by ext y; exact h y
  change ((H[n]).map u ≫ (H[n]).map v).hom x = x
  rw [← Functor.map_comp, he, CategoryTheory.Functor.map_id]
  rfl

/-- A projector whose complement has cohomology killed by a scalar acts as the
identity on all multiples by this scalar. -/
theorem continuousCohomology_retract_smul (h : ∀ y, u.hom (v.hom y) + t.hom (s.hom y) = y)
    (n : ℕ) {a : R} (ha : ∀ z : continuousCohomology n X, a • z = 0)
    (y : continuousCohomology n B) :
    ((H[n]).map u).hom (((H[n]).map v).hom (a • y)) = a • y := by
  have he : v ≫ u + s ≫ t = 𝟙 B := by ext b; exact h b
  have h' := congrArg (H[n]).map he
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id] at h'
  have hy := congrArg (fun f : (H[n]).obj B ⟶ (H[n]).obj B ↦ f.hom (a • y)) h'
  change ((H[n]).map u).hom (((H[n]).map v).hom (a • y)) +
    ((H[n]).map t).hom (((H[n]).map s).hom (a • y)) = a • y at hy
  rw [map_smul ((H[n]).map s).hom, ha, map_zero, add_zero] at hy
  exact hy

end TopRep
