/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Additive generators of a pushout of commutative rings

A pushout `P` of commutative rings `A` and `B` over `R` is the tensor product `A ⊗[R] B`, so every
element of `P` is a sum of products of an element of `A` and an element of `B`. Mathlib's
`CommRingCat.closure_range_union_range_eq_top_of_isPushout` says that the images of `A` and `B`
generate `P` as a ring.

## Main results

* `CommRingCat.closure_range_mul_eq_top_of_isPushout`: a pushout of commutative rings is generated,
  as an additive group, by the products of elements of the two rings.
-/

public section

open CategoryTheory

universe u

namespace CommRingCat

/-- A pushout `P` of commutative rings `A` and `B` is generated, as an additive group, by the
products `a x * b y` with `x` in `A` and `y` in `B`. -/
theorem closure_range_mul_eq_top_of_isPushout {R A B P : CommRingCat.{u}} {f : R ⟶ A}
    {g : R ⟶ B} {a : A ⟶ P} {b : B ⟶ P} (h : IsPushout f g a b) :
    AddSubgroup.closure (Set.range fun x : A × B ↦ a x.1 * b x.2) = ⊤ := by
  refine eq_top_iff.mpr fun p _ ↦ ?_
  have hp : p ∈ Subring.closure (Set.range a ∪ Set.range b) :=
    (closure_range_union_range_eq_top_of_isPushout h).ge (Subring.mem_top p)
  refine AddSubgroup.closure_mono (fun x hx ↦ ?_) (Subring.mem_closure_iff.mp hp)
  -- a product of elements of the two images is a product of one element of each image
  rw [SetLike.mem_coe, Submonoid.closure_union, Submonoid.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := Submonoid.closure_le.mpr (le_refl (MonoidHom.mrange a.hom : Set P)) hy
  obtain ⟨z, rfl⟩ := Submonoid.closure_le.mpr (le_refl (MonoidHom.mrange b.hom : Set P)) hz
  exact ⟨(y, z), rfl⟩

end CommRingCat
