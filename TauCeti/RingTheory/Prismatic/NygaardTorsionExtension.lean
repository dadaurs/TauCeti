/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTransportLowerBound

/-!
# Annihilators and completed base change

Modules supported on an infinitesimal thickening have the same
annihilation bound after extension. For two parameters, separate
bounds give a bound on their sum ideal.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal TensorProduct

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

/-- The extended ideal annihilates the ordinary extension of a module
annihilated by the original ideal. -/
theorem map_le_annihilator_extendScalars (f : A →+* B)
    (X : ModuleCat.{u} A) (hx : I ≤ Module.annihilator A X) :
    I.map f ≤ Module.annihilator B ((ModuleCat.extendScalars f).obj X) := by
  let _ := f.toAlgebra
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change f a ∈ Module.annihilator B (B ⊗[A] X)
  apply Module.mem_annihilator.mpr
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]
  | tmul b x =>
    change (algebraMap A B a) • (b ⊗ₜ[A] x) = 0
    rw [IsScalarTower.algebraMap_smul B a, ← TensorProduct.tmul_smul,
      Module.mem_annihilator.mp (hx ha) x, TensorProduct.tmul_zero]

/-- Passing from separate bounds to a bound on an ideal of definition. -/
theorem pow_le_annihilator_of_pair {a e : A} (hi : I ≤ span {a} ⊔ span {e})
    (X : ModuleCat.{u} A) (k : ℕ) (ha : ∀ x : X, a ^ k • x = 0)
    (he : ∀ x : X, e • x = 0) : I ^ (k + 1) ≤ Module.annihilator A X := by
  refine (Ideal.pow_right_mono hi _).trans (Ideal.sup_pow_add_le_pow_sup_pow.trans ?_)
  rw [Ideal.span_singleton_pow, pow_one]
  exact sup_le ((span_singleton_le_iff_mem _).mpr (Module.mem_annihilator.mpr ha))
    ((span_singleton_le_iff_mem _).mpr (Module.mem_annihilator.mpr he))

end TauCeti.Prismatic.Nygaard
