/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Almost
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedAlmostHomology

/-!
# Derived almost comparison for principal décalage

Bhatt–Morrow–Scholze, Lemma 8.11. A morphism of unbounded derived objects
with kernel and cokernel annihilated by I on all cohomology groups becomes
invertible after derived décalage at a regular element of I, provided that
the source cohomology and its reduction have no nonzero elements killed by I.
The ideal need not be idempotent.
-/

public section

open CategoryTheory Submodule

universe w u

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {f : R} (hf : IsRegular f) {X Y : DerivedCategory (ModuleCat.{u} R)} (g : X ⟶ Y)

local notation "H[" i "]" => homologyFunctor (ModuleCat R) i
local notation "E" => principalDecalage hf
local notation "π[" i "]" => homologyToPrincipalDecalage hf i

lemma injective_homologyMap_principalDecalage_iff (n : ℤ) :
    Function.Injective (H[n].map ((E).map g)) ↔
      ∀ x : H[n].obj X, f • H[n].map g x = 0 → f • x = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    rw [← homologyToPrincipalDecalage_apply_eq_zero_iff hf n]
    apply h
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply,
      homologyToPrincipalDecalage_apply_eq_zero_iff, hx]
  · intro h z hz
    obtain ⟨x, rfl⟩ := homologyToPrincipalDecalage_surjective hf n X z
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply,
      homologyToPrincipalDecalage_apply_eq_zero_iff] at hz
    exact (homologyToPrincipalDecalage_apply_eq_zero_iff hf n x).2 (h x hz)

lemma surjective_homologyMap_principalDecalage_iff (n : ℤ) :
    Function.Surjective (H[n].map ((E).map g)) ↔
      ∀ y : H[n].obj Y, ∃ x : H[n].obj X, f • H[n].map g x = f • y := by
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h (π[n].app Y y)
    obtain ⟨x, rfl⟩ := homologyToPrincipalDecalage_surjective hf n X z
    refine ⟨x, ?_⟩
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply, ← sub_eq_zero, ← map_sub,
      homologyToPrincipalDecalage_apply_eq_zero_iff, smul_sub, sub_eq_zero] at hz
    exact hz
  · intro h z
    obtain ⟨y, rfl⟩ := homologyToPrincipalDecalage_surjective hf n Y z
    obtain ⟨x, hx⟩ := h y
    refine ⟨π[n].app X x, ?_⟩
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply, ← sub_eq_zero, ← map_sub,
      homologyToPrincipalDecalage_apply_eq_zero_iff, smul_sub, sub_eq_zero]
    exact hx

/-- Derived principal décalage inverts exactly the morphisms bijective on f-multiples. -/
theorem isIso_principalDecalage_map_iff :
    IsIso ((E).map g) ↔ ∀ n : ℤ,
      (∀ x : H[n].obj X, f • H[n].map g x = 0 → f • x = 0) ∧
      (∀ y : H[n].obj Y, ∃ x : H[n].obj X, f • H[n].map g x = f • y) := by
  rw [DerivedCategory.isIso_iff]
  refine forall_congr' fun n ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective, Function.Bijective,
    injective_homologyMap_principalDecalage_iff, surjective_homologyMap_principalDecalage_iff]

/-- The almost-to-honest criterion for an arbitrary morphism in the derived category. -/
theorem isIso_principalDecalage_map_of_isTorsionBySet {I : Ideal R} (hI : f ∈ I)
    (hk : ∀ n, Module.IsTorsionBySet R (LinearMap.ker (H[n].map g).hom) I)
    (hc : ∀ n, Module.IsTorsionBySet R (H[n].obj Y ⧸ LinearMap.range (H[n].map g).hom) I)
    (hM : ∀ n, torsionBySet R (H[n].obj X) I = ⊥)
    (hQ : ∀ n, torsionBySet R (QuotSMulTop f (H[n].obj X)) I = ⊥) :
    IsIso ((E).map g) := by
  rw [isIso_principalDecalage_map_iff]
  intro n
  have hi := (H[n].map g).hom.injective_of_ker_isTorsionBySet (hk n) (hM n)
  refine ⟨fun x hx ↦ hi ?_, (H[n].map g).hom.exists_smul_eq_of_coker_isTorsionBySet
    hI hi (hc n) (hQ n)⟩
  rw [map_smul, map_zero]
  exact hx

end DerivedCategory
