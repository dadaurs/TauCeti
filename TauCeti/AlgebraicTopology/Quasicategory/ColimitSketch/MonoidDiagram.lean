/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearDiagram

/-!
# The diagram of multilinear functors of a commutative monoid

Let `M` be a functor from finite pointed sets to quasicategories. We think of `M` as a commutative
monoid up to coherent homotopy, with underlying quasicategory `A = M⟨1⟩`: the functors
`M⟨n⟩ ⟶ A ^ n` induced by the inert projections should be equivalences, and every map
`⟨n⟩ ⟶ ⟨1⟩` gives a functor `M⟨n⟩ ⟶ A` of several variables. We regard `M` as a diagram with
projections to powers of `A`, and we say that `M` is multilinear if the functors of several
variables preserve certain colimits in each variable.

## Main definitions

* `SSet.monoidDiagram M`: the diagram with the inert projections.
* `SSet.IsMultilinearMonoid K M`: the functors of several variables of `M` are multilinear.

## References

* J. Lurie, *Higher Algebra*, §2.4.2 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory TauCeti

namespace SSet

variable {ι : Type w'} (K : ι → SSet.{u}) (M : FinPointed.{u} ⥤ SSet.{u})

/-- The family of functors given by the inert projections at the elements of a fibre. -/
abbrev fiberProjections {m n : FinPointed.{u}} (α : m ⟶ n) (l : Fin n.len)
    (i : FinPointed.Hom.Over α l) : M.obj m ⟶ M.obj (.mk 1) :=
  M.map (FinPointed.ρ i.val)

/-- A functor from finite pointed sets, with the projections `M⟨n⟩ ⟶ M⟨1⟩` given by the inert
maps. -/
@[expose, simps]
def monoidDiagram : MultilinearDiagram FinPointed.{u} where
  index := 𝟭 _
  functor := M
  factor _ _ := M.obj (.mk 1)
  proj _ i := M.map (FinPointed.ρ i)

instance [∀ n, Quasicategory (M.obj n)] (n : FinPointed.{u}) (i) :
    Quasicategory ((monoidDiagram M).factor n i) :=
  inferInstanceAs (Quasicategory (M.obj (.mk 1)))

instance [∀ n, Quasicategory (M.obj n)] (n : FinPointed.{u}) :
    Quasicategory ((monoidDiagram M).functor.obj n) :=
  inferInstanceAs (Quasicategory (M.obj n))

/-- Every component of `M β : M⟨m⟩ ⟶ M⟨n⟩` is a functor of the corresponding components of `M⟨m⟩`
that preserves colimits of the shapes `K` in each variable. -/
@[expose]
def IsMultilinearMonoid : Prop :=
  (monoidDiagram M).IsMultilinear K

lemma isMultilinearMonoid_iff : IsMultilinearMonoid K M ↔
    ∀ ⦃m n : FinPointed.{u}⦄ (β : m ⟶ n) (j : Fin n.len),
      IsMultilinearOver K (fiberProjections M β j) (M.map β ≫ M.map (FinPointed.ρ j)) :=
  .rfl

namespace IsMultilinearMonoid

/-- The sequence `(A, …, A)` of length `n`. -/
abbrev constantSequence {P : SSet.{u} → Prop} (hA : P (M.obj (.mk 1))) (n : FinPointed.{u}) :
    MultilinearOperators K P :=
  MultilinearDiagram.sequence K (monoidDiagram M) (fun _ _ ↦ hA) n

end IsMultilinearMonoid

end SSet

end
