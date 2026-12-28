/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Category.LatticePair.Basic

/-!
# Addition of morphisms of lattice pairs

A sum of morphisms of lattice pairs still respects the lattices. This makes the category
preadditive and its projections to modules over the two coefficient rings additive.
If the two algebra maps into `B` form a tower `R → A → B`, scalar multiplication preserves
the lattice condition as well. In particular the category of étale and de Rham lattice pairs
is linear over the p-adic integers.
-/

public section

open CategoryTheory

universe u r v w

namespace TauCeti.LatticePair

variable {R : Type r} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B] {X Y : LatticePair.{u} R A B}

instance : Zero (X ⟶ Y) :=
  ⟨ofHom 0 fun _ _ ↦ by simp⟩

instance : Add (X ⟶ Y) :=
  ⟨fun f g ↦ ofHom (f.hom + g.hom) fun _ hx ↦ by
    simpa using Y.lattice.add_mem (f.baseChange_mem_lattice hx) (g.baseChange_mem_lattice hx)⟩

instance : Neg (X ⟶ Y) :=
  ⟨fun f ↦ ofHom (-f.hom) fun _ hx ↦ by
    simpa only [LinearMap.baseChange_neg, LinearMap.neg_apply] using
      Y.lattice.neg_mem (f.baseChange_mem_lattice hx)⟩

instance : Sub (X ⟶ Y) :=
  ⟨fun f g ↦ ofHom (f.hom - g.hom) fun _ hx ↦ by
    simpa using Y.lattice.sub_mem (f.baseChange_mem_lattice hx) (g.baseChange_mem_lattice hx)⟩

instance : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f ↦ ofHom (n • f.hom) fun x hx ↦ by
    change LinearMap.baseChangeHom R B X Y (n • f.hom) x ∈ Y.lattice
    rw [map_nsmul, LinearMap.smul_apply]
    exact nsmul_mem (f.baseChange_mem_lattice hx) n⟩

instance : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f ↦ ofHom (n • f.hom) fun x hx ↦ by
    change LinearMap.baseChangeHom R B X Y (n • f.hom) x ∈ Y.lattice
    rw [map_zsmul, LinearMap.smul_apply]
    exact zsmul_mem (f.baseChange_mem_lattice hx) n⟩

@[simp]
theorem hom_zero : (0 : X ⟶ Y).hom = 0 := rfl

@[simp]
theorem hom_add (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

@[simp]
theorem hom_neg (f : X ⟶ Y) : (-f).hom = -f.hom := rfl

@[simp]
theorem hom_sub (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl

@[simp]
theorem hom_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl

@[simp]
theorem hom_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup _ hom_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Preadditive (LatticePair.{u} R A B) where
  add_comp _ _ _ _ _ _ := by ext; simp
  comp_add _ _ _ _ _ _ := by ext; simp

@[simp]
theorem latticeMap_zero : latticeMap (0 : X ⟶ Y) = 0 := by
  ext x
  simp

@[simp]
theorem latticeMap_add (f g : X ⟶ Y) : latticeMap (f + g) = latticeMap f + latticeMap g := by
  ext x
  simp

instance : (forget (R := R) (A := A) (B := B)).Additive where
  map_add := rfl

instance : (latticeFunctor (R := R) (A := A) (B := B)).Additive where
  map_add := ModuleCat.hom_ext (latticeMap_add _ _)

section Linear

variable [Algebra R A] [IsScalarTower R A B]

instance : SMul R (X ⟶ Y) :=
  ⟨fun a f ↦ ofHom (a • f.hom) fun _ hx ↦ by
    rw [LinearMap.baseChange_smul, LinearMap.smul_apply]
    exact Y.lattice.smul_of_tower_mem a (f.baseChange_mem_lattice hx)⟩

@[simp]
theorem hom_smul (a : R) (f : X ⟶ Y) : (a • f).hom = a • f.hom := rfl

instance : Module R (X ⟶ Y) :=
  Function.Injective.module R ⟨⟨fun f : X ⟶ Y ↦ f.hom, rfl⟩, fun _ _ ↦ rfl⟩ hom_injective
    (fun _ _ ↦ rfl)

instance : Linear R (LatticePair.{u} R A B) where
  smul_comp _ _ _ _ _ _ := by ext; simp
  comp_smul _ _ _ _ _ _ := by ext; simp

instance : (forget (R := R) (A := A) (B := B)).Linear R where
  map_smul _ _ := rfl

@[simp]
theorem latticeMap_smul (a : R) (f : X ⟶ Y) :
    latticeMap (a • f) = algebraMap R A a • latticeMap f := by
  ext x
  simp [algebraMap_smul]

open scoped ModuleCat.Algebra in
instance : (latticeFunctor (R := R) (A := A) (B := B)).Linear R where
  map_smul f c := ModuleCat.hom_ext (latticeMap_smul c f)

end Linear

end TauCeti.LatticePair
