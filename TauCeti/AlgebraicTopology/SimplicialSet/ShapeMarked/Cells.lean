/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Generation

/-!
# Cells of simplicial sets with marked maps

The cells of the category of simplicial sets with marked maps are the simplices without marked maps
and the shapes with their universal marked map. Morphisms from a cell are simplices or labels.
Hence they commute with colimits, and a monomorphism induces an injective map on them.

## Main definitions

* `SSet.ShapeMarked.cells T`: the cells.

## Main results

* `SSet.ShapeMarked.cells.preservesColimitsOfSize`: morphisms from a cell commute with colimits.
* `SSet.ShapeMarked.cells.injective_of_isMono`: monomorphisms are injective on morphisms from
  a cell.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe w

namespace SSet.ShapeMarked

variable {ι : Type w} {T : ι → SSet.{w}}

variable (T) in
/-- The cells: the simplices without marked maps, and the shapes with their universal marked map. -/
inductive cells : ObjectProperty (ShapeMarked T)
  | stdSimplex (n : ℕ) : cells (unmarked T Δ[n])
  | shape (i : ι) : cells (single (𝟙 (T i)))

/-- Morphisms from a simplex without marked maps are simplices. -/
def coyonedaStdSimplexIso (n : ℕ) : coyoneda.obj (op (unmarked T Δ[n])) ≅
    Comma.snd _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op ⦋n⦌) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun f := SSet.yonedaEquiv f.right
      invFun x := unmarkedDesc (SSet.yonedaEquiv.symm x)
      left_inv _ := unmarked_hom_ext (Equiv.symm_apply_apply _ _)
      right_inv _ := Equiv.apply_symm_apply _ _ })
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ SSet.yonedaEquiv_comp _ _

/-- Morphisms from a shape with its universal marked map are labels. -/
def coyonedaShapeIso (i : ι) : coyoneda.obj (op (single (𝟙 (T i)))) ≅
    Comma.fst _ _ ⋙ (CategoryTheory.evaluation (Discrete ι) (Type w)).obj ⟨i⟩ :=
  NatIso.ofComponents (fun M ↦ Equiv.toIso
    { toFun f := f.left.app ⟨i⟩ (singleLabel _)
      invFun m := singleDesc (M.marked m) m (Category.id_comp _)
      left_inv f := single_hom_ext
        ((marked_single_comp f).symm.trans (Category.id_comp _)) (singleDesc_label _ _ _)
      right_inv _ := singleDesc_label _ _ _ })
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

namespace cells

variable {a : ShapeMarked T} (ha : cells T a)

include ha

/-- Morphisms from a cell commute with colimits. -/
theorem preservesColimitsOfSize : PreservesColimitsOfSize.{w, w} (coyoneda.obj (op a)) := by
  obtain ⟨n⟩ | ⟨i⟩ := ha
  · exact ⟨fun {J} _ ↦ preservesColimitsOfShape_of_natIso (coyonedaStdSimplexIso n).symm⟩
  · exact ⟨fun {J} _ ↦ preservesColimitsOfShape_of_natIso (coyonedaShapeIso i).symm⟩

/-- A monomorphism is injective on morphisms from a cell. -/
theorem injective_of_isMono {M N : ShapeMarked T} (f : M ⟶ N) (hf : IsMono f) :
    Function.Injective ((coyoneda.obj (op a)).map f) := by
  obtain ⟨n⟩ | ⟨i⟩ := ha
  · intro x y h
    have := hf.mono_right
    exact unmarked_hom_ext ((cancel_mono f.right).1 (congrArg (·.right) h))
  · intro x y h
    have := hf.mono_right
    exact single_hom_ext ((cancel_mono f.right).1 (congrArg (·.right) h))
      (hf.injective_label i (congrArg (fun g ↦ g.left.app ⟨i⟩ (singleLabel _)) h))

end cells

/-- There is only a small set of cells. -/
instance : ObjectProperty.Small.{w} (cells T) := by
  refine small_of_surjective (α := ULift.{w} ℕ ⊕ ι) (f := Sum.elim
    (fun n ↦ ⟨_, .stdSimplex n.down⟩) fun i ↦ ⟨_, .shape i⟩) ?_
  rintro ⟨_, ⟨n⟩ | ⟨i⟩⟩
  exacts [⟨.inl ⟨n⟩, rfl⟩, ⟨.inr i, rfl⟩]

end SSet.ShapeMarked
