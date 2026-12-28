/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.Algebra.Category.LatticePair.Preadditive
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Finite biproducts of lattice pairs

The zero module with its zero lattice is a zero object. For `B` the total fraction ring
of `A`, the direct sum of two pairs has the direct sum of the underlying modules as
carrier. Under distribution of scalar extension over products its lattice is the product
of the two lattices. The ordinary coordinate inclusions and projections exhibit this
object as a biproduct, giving finite biproducts in particular for étale and de Rham pairs.
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u r v w

namespace TauCeti.LatticePair

variable {R : Type r} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B]

/-- A pair is zero if and only if its underlying module is trivial. -/
theorem isZero_iff (X : LatticePair.{u} R A B) : IsZero X ↔ Subsingleton X := by
  rw [IsZero.iff_id_eq_zero]
  refine ⟨fun h ↦ ?_, fun _ ↦ hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  have hz (x : X) : x = 0 := by
    simpa using congrArg (fun f : X ⟶ X ↦ f.hom x) h
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

instance : HasZeroObject (LatticePair.{u} R A B) where
  zero := by
    have := Submodule.IsFullLattice.of_subsingleton (A := B)
      (⊥ : Submodule A (B ⊗[R] PUnit.{u + 1}))
    exact ⟨of PUnit.{u + 1} ⊥, (isZero_iff _).mpr inferInstance⟩

variable [IsFractionRing A B] (X Y : LatticePair.{u} R A B)

/-- The direct sum pair on `X × Y` with the product of the two lattices transported along
the distributivity isomorphism for tensor products. -/
noncomputable abbrev directSum : LatticePair.{u} R A B :=
  let e := (prodRight R B B X Y).symm
  let L := X.lattice.prod Y.lattice
  haveI : L.IsFullLattice B := isFullLattice_iff.mpr
    ⟨Module.Finite.iff_fg.mpr ((Submodule.IsLattice.fg B X.lattice).prod
      (Submodule.IsLattice.fg B Y.lattice)), by
      rw [Submodule.prod_coe, Submodule.span_prod_eq B X.lattice.zero_mem Y.lattice.zero_mem,
        Submodule.IsFullLattice.span_eq_top, Submodule.IsFullLattice.span_eq_top,
        Submodule.prod_top]⟩
  haveI := Submodule.IsFullLattice.map L e
  haveI := Module.Free.of_equiv ((X.lattice.prodEquiv Y.lattice).symm.trans
    (Submodule.equivMapOfInjective (e.toLinearMap.restrictScalars A) e.injective L))
  of (X × Y) (L.map (e.toLinearMap.restrictScalars A))

/-- Membership in the direct sum lattice can be tested coordinatewise. -/
theorem mem_directSum_lattice_iff (x : B ⊗[R] (X × Y)) :
    x ∈ (directSum X Y).lattice ↔
      (LinearMap.fst R X Y).baseChange B x ∈ X.lattice ∧
      (LinearMap.snd R X Y).baseChange B x ∈ Y.lattice := by
  have h : (prodRight R B B X Y).toLinearMap =
      ((LinearMap.fst R X Y).baseChange B).prod ((LinearMap.snd R X Y).baseChange B) := by
    ext <;> simp
  change x ∈ (X.lattice.prod Y.lattice).map
    (((prodRight R B B X Y).symm.restrictScalars A).toLinearMap) ↔ _
  rw [Submodule.mem_map_equiv]
  change (prodRight R B B X Y).toLinearMap x ∈ X.lattice.prod Y.lattice ↔ _
  rw [h]
  exact Submodule.mem_prod

/-- The coordinate projections and inclusions for the direct sum of two lattice pairs. -/
@[expose]
noncomputable def binaryBicone : BinaryBicone X Y where
  pt := directSum X Y
  fst := ofHom (LinearMap.fst R X Y) fun _ hx ↦ ((mem_directSum_lattice_iff X Y _).mp hx).1
  snd := ofHom (LinearMap.snd R X Y) fun _ hx ↦ ((mem_directSum_lattice_iff X Y _).mp hx).2
  inl := ofHom (LinearMap.inl R X Y) fun _ hx ↦ by
    rw [mem_directSum_lattice_iff]
    simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hx]
  inr := ofHom (LinearMap.inr R X Y) fun _ hx ↦ by
    rw [mem_directSum_lattice_iff]
    simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hx]
  inl_fst := by ext; rfl
  inl_snd := by ext; rfl
  inr_fst := by ext; rfl
  inr_snd := by ext; rfl

/-- The concrete direct sum is both a product and a coproduct of lattice pairs. -/
noncomputable def binaryBiconeIsBilimit : (binaryBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    ext x
    change (x.1, (0 : Y)) + ((0 : X), x.2) = x
    simp
    rfl)

instance : HasBinaryBiproducts (LatticePair.{u} R A B) where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk
    ⟨binaryBicone X Y, binaryBiconeIsBilimit X Y⟩

instance : HasFiniteBiproducts (LatticePair.{u} R A B) :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := LatticePair.{u} R A B)
  HasFiniteBiproducts.of_hasFiniteProducts

end TauCeti.LatticePair
