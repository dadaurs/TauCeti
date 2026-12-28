/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SixFunctors.Segal

/-!
# The tensor product of a three-functor formalism, and six-functor formalisms

Let `D` be a three-functor formalism on `(C, E)` and `x` an object of `C`. The Segal condition
identifies `D(x, x)` with `D(x) × D(x)`, and the tensor product of `D(x)` is the pullback
`D(x, x) ⟶ D(x)` along the diagonal `x ⟶ (x, x)`, the map of tuples over the fold map
`⟨2⟩ ⟶ ⟨1⟩`. For an object `N` of `D(x)`, the functor `- ⊗ N` is the composite of this pullback with
the functor `D(x) ⟶ D(x, x)` whose components are the identity and the constant functor at `N`
(`SSet.ThreeFunctorFormalism.IsTensorRight`). It is unique up to equivalence.

A *six-functor formalism* is a three-functor formalism for which the functors `- ⊗ N`, `f^*` and
`f_!` have right adjoints (`SSet.ThreeFunctorFormalism.IsSixFunctorFormalism`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definitions 3.1.1, 3.1.5
  and 3.2.1.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Simplicial TauCeti

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

namespace QCat

/-- The constant functor between quasicategories. -/
def constFunctor (Z : QCat.{u}) {W : QCat.{u}} (N : W.obj _⦋0⦌) : Z ⟶ W :=
  ObjectProperty.homMk (const N)

@[simp]
lemma comp_constFunctor {Z Z' W : QCat.{u}} (F : Z ⟶ Z') (N : W.obj _⦋0⦌) :
    F ≫ constFunctor Z' N = constFunctor Z N :=
  ObjectProperty.hom_ext _ (comp_const _ _)

@[simp]
lemma constFunctor_comp {Z W W' : QCat.{u}} (N : W.obj _⦋0⦌) (F : W ⟶ W') :
    constFunctor Z N ≫ F = constFunctor Z (F.hom.app _ N) :=
  ObjectProperty.hom_ext _ (const_comp _ _)

end QCat

namespace ThreeFunctorFormalism

variable {hE : IsGeometricSetup C E} (D : ThreeFunctorFormalism hE) (x : C _⦋0⦌)

/-- The quasicategory of sheaves on the constant pair `(x, x)`. It is equivalent to
`D(x) × D(x)`. -/
abbrev pairObj : QCat.{u} :=
  D.tupleObj ((tuple.diagonalAt C (ComposableArrows.mk₀ (op (FinPointed.mk 2)))).app _ x)

/-- The first projection `D(x, x) ⟶ D(x)`. -/
noncomputable abbrev pairFst : D.pairObj x ⟶ D.obj x :=
  D.tuplePullback (tuple.constantEdge x (FinPointed.ρ (n := .mk 2) 0))

/-- The second projection `D(x, x) ⟶ D(x)`. -/
noncomputable abbrev pairSnd : D.pairObj x ⟶ D.obj x :=
  D.tuplePullback (tuple.constantEdge x (FinPointed.ρ (n := .mk 2) 1))

/-- The **tensor product** `D(x, x) ⟶ D(x)`: the pullback along the diagonal `x ⟶ (x, x)`. -/
noncomputable def tensor : D.pairObj x ⟶ D.obj x :=
  D.tuplePullback (tuple.constantEdge x (FinPointed.fold (.mk 2)))

variable {x}

/-- The functor `T` is `- ⊗ N`: it is the composite of a functor `D(x) ⟶ D(x, x)` with the
components `id` and `N` and of the tensor product. -/
def IsTensorRight (N : (D.obj x).obj _⦋0⦌) (T : D.obj x ⟶ D.obj x) : Prop :=
  ∃ s : D.obj x ⟶ D.pairObj x, Nonempty (s ≫ D.pairFst x ≅ 𝟙 _) ∧
    Nonempty (s ≫ D.pairSnd x ≅ QCat.constFunctor _ N) ∧ Nonempty (s ≫ D.tensor x ≅ T)

/-- Functors to `D(x, x)` are determined by their components. -/
theorem nonempty_iso_of_pair {Z : QCat.{u}} {F G : Z ⟶ D.pairObj x}
    (h₁ : Nonempty (F ≫ D.pairFst x ≅ G ≫ D.pairFst x))
    (h₂ : Nonempty (F ≫ D.pairSnd x ≅ G ≫ D.pairSnd x)) : Nonempty (F ≅ G) :=
  D.nonempty_iso_of_entries (tuple.constantEntries x (.mk 2)) (Fin.forall_fin_two.2 ⟨h₁, h₂⟩)

theorem exists_isTensorRight (N : (D.obj x).obj _⦋0⦌) : ∃ T, D.IsTensorRight N T := by
  obtain ⟨s, hs⟩ := D.exists_of_entries (tuple.constantEntries x (.mk 2))
    (Z := D.obj x) (Fin.cons (𝟙 _) fun _ ↦ QCat.constFunctor _ N)
  exact ⟨_, s, hs 0, hs 1, ⟨Iso.refl _⟩⟩

variable {D} in
/-- The functor `- ⊗ N` is unique up to equivalence. -/
theorem IsTensorRight.nonempty_iso {N : (D.obj x).obj _⦋0⦌} {T T' : D.obj x ⟶ D.obj x}
    (h : D.IsTensorRight N T) (h' : D.IsTensorRight N T') : Nonempty (T ≅ T') := by
  obtain ⟨s, ⟨α₁⟩, ⟨α₂⟩, ⟨α⟩⟩ := h
  obtain ⟨s', ⟨β₁⟩, ⟨β₂⟩, ⟨β⟩⟩ := h'
  obtain ⟨θ⟩ := D.nonempty_iso_of_pair ⟨α₁ ≪≫ β₁.symm⟩ ⟨α₂ ≪≫ β₂.symm⟩
  exact ⟨α.symm ≪≫ Bicategory.whiskerRightIso θ _ ≪≫ β⟩

/-- A chosen functor `- ⊗ N`. -/
noncomputable def tensorRight (N : (D.obj x).obj _⦋0⦌) : D.obj x ⟶ D.obj x :=
  (D.exists_isTensorRight N).choose

lemma isTensorRight_tensorRight (N : (D.obj x).obj _⦋0⦌) : D.IsTensorRight N (D.tensorRight N) :=
  (D.exists_isTensorRight N).choose_spec

/-- A **six-functor formalism** is a three-functor formalism for which the functors `- ⊗ N`, `f^*`
and `f_!` have right adjoints. -/
structure IsSixFunctorFormalism : Prop where
  isLeftAdjoint_tensorRight {x : C _⦋0⦌} (N : (D.obj x).obj _⦋0⦌) :
    Bicategory.IsLeftAdjoint (D.tensorRight N)
  isLeftAdjoint_pullback {x y : C _⦋0⦌} (f : C.Edge x y) : Bicategory.IsLeftAdjoint (D.pullback f)
  isLeftAdjoint_exceptionalPushforward {x y : C _⦋0⦌} (f : C.Edge x y) (hf : f.edge ∈ E) :
    Bicategory.IsLeftAdjoint (D.exceptionalPushforward f hf)

end ThreeFunctorFormalism

end SSet
