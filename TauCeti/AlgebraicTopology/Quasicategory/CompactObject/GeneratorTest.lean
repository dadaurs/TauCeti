/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.IdempotentCompletion

/-!
# Testing preservation of compact objects on generators

A functor between quasicategories need only carry a compact generating
family into the compact objects. This test also passes to retracts of
functors, including retracts in the homotopy category of a functor space.
-/

public section

open CategoryTheory Simplicial MonoidalClosed

universe w u

namespace SSet

variable {C D : QCat.{u}} {κ : Cardinal.{w}} {S : Set (C.obj _⦋0⦌)}

/-- A test on compact generators suffices for preservation of compact objects.
There is no colimit preservation requirement on the functor. -/
theorem GeneratesUnderCardinalFilteredColimits.preservesCompactObjects_iff
    (h : GeneratesUnderCardinalFilteredColimits S κ)
    (hc : ∀ x ∈ S, IsCardinalCompact x κ) (F : C ⟶ D) :
    QCat.PreservesCompactObjects F κ ↔
      ∀ x ∈ S, IsCardinalCompact (F.hom.app _ x) κ := by
  rw [QCat.preservesCompactObjects_iff]
  refine ⟨fun hf x hx ↦ ?_, fun hf ↦ ?_⟩
  · exact hf x (hc x hx)
  · intro x hx
    obtain ⟨y, hy, ⟨r⟩⟩ := (h.isCardinalCompact_iff hc x).mp hx
    have := hf y hy
    exact IsCardinalCompact.of_retract (y := F.hom.app _ y) (r.map (mapHomotopyCategory F.hom))

namespace QCat.PreservesCompactObjects

variable {F G : C ⟶ D}

/-- Pointwise retracts of compact-preserving functors preserve compacts. -/
theorem of_pointwise_retract (hG : QCat.PreservesCompactObjects G κ)
    (r : ∀ x, Nonempty (Retract (HomotopyCategory.mk (F.hom.app _ x))
      (HomotopyCategory.mk (G.hom.app _ x)))) : QCat.PreservesCompactObjects F κ := by
  rw [QCat.preservesCompactObjects_iff] at hG ⊢
  intro x hx
  obtain ⟨i⟩ := r x
  have := hG x hx
  exact IsCardinalCompact.of_retract i

/-- Retract closure inside the homotopy category of the functor quasicategory. -/
theorem of_retract (hG : QCat.PreservesCompactObjects G κ)
    (r : Retract (HomotopyCategory.mk ((ihomObj₀Equiv C.obj D.obj).symm F.hom))
      (HomotopyCategory.mk ((ihomObj₀Equiv C.obj D.obj).symm G.hom))) :
    QCat.PreservesCompactObjects F κ := by
  apply hG.of_pointwise_retract
  intro x
  simpa only [mapHomotopyCategory_obj_mk, evalAt_app_ihomObj₀Equiv_symm] using
    (show Nonempty _ from ⟨r.map (mapHomotopyCategory (evalAt x D.obj))⟩)

end QCat.PreservesCompactObjects

end SSet
