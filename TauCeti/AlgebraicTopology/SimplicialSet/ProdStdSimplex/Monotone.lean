/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# Maps between products of simplices from monotone maps of their vertices

The product `Δ[n] ⊗ Δ[m]` is the nerve of the partial order `Fin (n + 1) × Fin (m + 1)`. So a
monotone map `Fin (n + 1) × Fin (m + 1) →o Fin (k + 1)` gives a map `Δ[n] ⊗ Δ[m] ⟶ Δ[k]`, and maps
to a simplex, or to a product of simplices, agree when they agree on the vertices of all simplices.

## Main definitions and results

* `SSet.prodStdSimplex.ofMonotone`: the map `Δ[n] ⊗ Δ[m] ⟶ Δ[k]` given by a monotone map.
* `SSet.stdSimplex.hom_ext_vertices`, `SSet.prodStdSimplex.hom_ext_vertices`: extensionality.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

/-- Maps to a standard simplex are equal when they agree on the vertices of all simplices. -/
lemma stdSimplex.hom_ext_vertices {X : SSet.{u}} {n : ℕ} {f g : X ⟶ Δ[n]}
    (h : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), f.app _ x i = g.app _ x i) : f = g := by
  refine NatTrans.ext (funext fun ⟨⟨l⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact stdSimplex.ext _ _ (h x)

namespace prodStdSimplex

/-- Maps to a product of two standard simplices are equal when they agree on the vertices of all
simplices. -/
lemma hom_ext_vertices {X : SSet.{u}} {n m : ℕ} {f g : X ⟶ Δ[n] ⊗ Δ[m]}
    (h₁ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).1 i = (g.app _ x).1 i)
    (h₂ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).2 i = (g.app _ x).2 i) : f = g :=
  CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.hom_ext_vertices h₁)
    (stdSimplex.hom_ext_vertices h₂)

/-- The map from a product of two standard simplices to a standard simplex given by a monotone map
on vertices. -/
@[expose] noncomputable def ofMonotone {n m k : ℕ} (f : Fin (n + 1) × Fin (m + 1) →o Fin (k + 1)) :
    (Δ[n] ⊗ Δ[m] : SSet.{u}) ⟶ Δ[k] :=
  (prodStdSimplex.isoNerve n m).hom ≫
    nerveMap (Monotone.functor
      (f := fun x : ULift.{u} (Fin (n + 1) × Fin (m + 1)) ↦ ULift.up (f x.down))
      fun _ _ h ↦ f.monotone h) ≫ (stdSimplex.isoNerve k).inv

/-- `SSet.prodStdSimplex.ofMonotone f` is given by `f` on the vertices of a simplex. -/
@[simp]
lemma ofMonotone_app_apply {n m k l : ℕ} (f : Fin (n + 1) × Fin (m + 1) →o Fin (k + 1))
    (x : (Δ[n] ⊗ Δ[m] : SSet.{u}) _⦋l⦌) (i : Fin (l + 1)) :
    (ofMonotone f).app _ x i = f (x.1 i, x.2 i) :=
  (rfl)

end prodStdSimplex

end SSet
