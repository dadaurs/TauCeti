/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InfiniteCyclic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction

/-!
# Inflation across an infinite cyclic kernel with surjective difference

When translation by a generator minus the identity is surjective on the
coefficients, restriction to the cyclic kernel has vanishing cohomology in
positive degrees. Inflation computes the cohomology from the invariants.
-/

public section

namespace TauCeti.groupCohomology

open CategoryTheory Limits _root_.Rep Multiplicative _root_.groupCohomology

variable {k G Q : Type} [CommRing k] [Group G] [Group Q] {A : Rep k G}
  {π : G →* Q} (hπ : Function.Surjective π)
  {B : Rep k Q} {φ : res π B ⟶ A} (hφ : Function.Injective φ.hom)
  (hφA : LinearMap.range φ.hom.toLinearMap = Representation.invariants (A.ρ.comp π.ker.subtype))
  {ι : Multiplicative ℤ →* G} (hι : Function.Injective ι) (hιπ : ι.range = π.ker)
  (hD : Function.Surjective (A.ρ (ι (ofAdd 1)) - LinearMap.id : A.V →ₗ[k] A.V))

include hD in
theorem isZero_res_integer_of_surjective (n : ℕ) :
    IsZero (groupCohomology (res ι A) (n + 1)) := by
  have hg : ∀ x : Multiplicative ℤ, x ∈ Subgroup.zpowers (ofAdd (1 : ℤ)) := by
    intro x
    exact ⟨x.toAdd, by simp [← ofAdd_zsmul]⟩
  have hi : ¬IsOfFinOrder (ofAdd (1 : ℤ)) :=
    not_isOfFinOrder_of_isMulTorsionFree (by decide)
  cases n with
  | zero => exact (InfiniteCyclicGroup.isZero_groupCohomology_one_iff_surjective _ hg hi).mpr hD
  | succ n => exact InfiniteCyclicGroup.isZero_groupCohomology_add_two _ hg hi n

include hπ hφ hφA hι hιπ hD in
theorem isIso_inflation_of_surjective_difference (n : ℕ) :
    IsIso (map π φ (n + 1)) := by
  have hψ : Function.Bijective (Rep.Hom.hom (𝟙 (res ι A))) :=
    Function.bijective_id
  have hz := isZero_res_integer_of_surjective hD
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨map_succ_injective_of_extension hπ hφ hφA hι hιπ hψ n (fun i _ ↦ hz i), ?_⟩
  rw [← LinearMap.range_eq_top, range_map_succ_eq_ker_map_succ hπ hφ hφA hι hιπ hψ n
    (fun i _ ↦ hz i)]
  have := ModuleCat.isZero_iff_subsingleton.mp (hz n)
  exact LinearMap.ker_eq_top.mpr (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

end TauCeti.groupCohomology
