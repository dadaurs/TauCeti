/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Inserter.Basic

/-!
# Splitting idempotents in an inserter

Given a splitting of the underlying idempotent, restrict the structure map to the
corresponding retract. This needs no preservation assumption on the two functors.
For modules with linearized Frobenius the resulting splitting is Frobenius compatible.
-/

public section

namespace CategoryTheory.Inserter

open Category

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {F G : C ⥤ D}

instance [IsIdempotentComplete C] : IsIdempotentComplete (Inserter F G) where
  idempotents_split X p hp := by
    obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (congrArg (fun f : X ⟶ X ↦ f.hom) hp)
    let Z : Inserter F G := { obj := Y, hom := F.map i ≫ X.hom ≫ G.map r }
    have hi : F.map i ≫ X.hom = Z.hom ≫ G.map i := by
      have hi' : i ≫ p.hom = i := by rw [← hri, ← assoc, hir, id_comp]
      change _ = (F.map i ≫ X.hom ≫ G.map r) ≫ G.map i
      rw [assoc, assoc, ← Functor.map_comp, hri, ← comm, ← Functor.map_comp_assoc, hi']
    have hr : F.map r ≫ Z.hom = X.hom ≫ G.map r := by
      have hr' : p.hom ≫ r = r := by rw [← hri, assoc, hir, comp_id]
      change F.map r ≫ F.map i ≫ X.hom ≫ G.map r = _
      rw [← Functor.map_comp_assoc, hri, comm_assoc, ← Functor.map_comp, hr']
    exact ⟨Z, ⟨i, hi⟩, ⟨r, hr⟩, hom_ext hir, hom_ext hri⟩

end CategoryTheory.Inserter
