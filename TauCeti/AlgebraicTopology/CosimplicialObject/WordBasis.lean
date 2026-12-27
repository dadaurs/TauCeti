/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RingHom.TensorBasis
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Bases of cosimplicial algebra extensions indexed by words

The cofaces insert a zero in the word indexing a basis element, and
the zero word indexes the unit. This condition is preserved by base
change. The formula for the comparison on pure tensors suffices and
there is no compatibility assumption on the codegeneracies of the basis.
-/

public noncomputable section

open CategoryTheory
open scoped Simplicial TensorProduct

namespace CategoryTheory.CosimplicialObject

universe u v

variable {k : Type u} [CommRing k] {X Y B D : CosimplicialObject (CommAlgCat.{v} k)}
  (f : X ⟶ Y)

/-- A basis relative to the action through the given map of algebras,
compatible with the unit and insertion of vertices. -/
structure WordBasis (S : Type*) [Zero S] where
  /-- The basis at each simplex. -/
  basis (n : ℕ) : @Module.Basis (Fin (n + 1) → S) (X.obj ⦋n⦌) (Y.obj ⦋n⦌) _ _
    (f.app ⦋n⦌).hom.toRingHom.toAlgebra.toModule
  /-- The unit is the zero word. -/
  zero (n : ℕ) : basis n 0 = 1
  /-- A coface inserts a zero at the missing vertex. -/
  coface (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1) → S) :
    (Y.δ i).hom (basis n a) = basis (n + 1) (i.insertNth 0 a)

namespace WordBasis

variable {f} {S : Type*} [Zero S] (b : WordBasis f S)
  (u : X ⟶ B) (v : Y ⟶ D) (g : B ⟶ D)
  (e : ∀ i, letI := (f.app i).hom.toRingHom.toAlgebra
            letI := (u.app i).hom.toRingHom.toAlgebra
            Y.obj i ⊗[X.obj i] B.obj i ≃+* D.obj i)
  (he : ∀ i, letI := (f.app i).hom.toRingHom.toAlgebra
             letI := (u.app i).hom.toRingHom.toAlgebra
             ∀ y z, e i (y ⊗ₜ[X.obj i] z) = (v.app i).hom y * (g.app i).hom z)

/-- Base change a word basis along a square which is a tensor product in each degree. -/
def baseChange : WordBasis g S where
  basis n := RingHom.tensorBasis (f.app ⦋n⦌).hom.toRingHom (u.app ⦋n⦌).hom.toRingHom
    (v.app ⦋n⦌).hom.toRingHom (g.app ⦋n⦌).hom.toRingHom (e ⦋n⦌) (he ⦋n⦌) (b.basis n)
  zero n := by
    rw [RingHom.tensorBasis_apply, b.zero, map_one]
  coface n i a := by
    rw [RingHom.tensorBasis_apply, RingHom.tensorBasis_apply]
    refine Eq.trans ?_ (congrArg (v.app ⦋n + 1⦌).hom (b.coface n i a))
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
      (v.naturality (SimplexCategory.δ i)).symm) _

@[simp] theorem baseChange_basis (n : ℕ) (a : Fin (n + 1) → S) :
    (b.baseChange u v g e he).basis n a = (v.app ⦋n⦌).hom (b.basis n a) :=
  RingHom.tensorBasis_apply _ _ _ _ _ _ _ _

end WordBasis

end CategoryTheory.CosimplicialObject
