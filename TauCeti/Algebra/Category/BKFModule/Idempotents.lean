/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Basic
public import TauCeti.CategoryTheory.Inserter.Idempotents
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.RingTheory.LocalRing.Module

/-!
# Splitting idempotents on finite free Breuil–Kisin–Fargues modules

Over a local base, a direct summand of a finite free module is finite flat and hence
free. Splitting the underlying idempotent in the inserter gives a linearized Frobenius
which is a retract of the original one and so is again an isomorphism.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.BKFModule

variable {A : Type u} [CommRing A] [IsLocalRing A] {φ : A →+* A} {L : Type u}
  [CommRing L] [Algebra A L] {ϖ : A}

instance : IsIdempotentComplete (isFree φ L ϖ).FullSubcategory where
  idempotents_split M p hp := by
    obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split M.obj.obj p.hom.hom
      (congrArg (fun f : M ⟶ M ↦ f.hom.hom) hp)
    have hsplit : r.hom.hom ∘ₗ i.hom.hom = LinearMap.id := by
      rw [← ModuleCat.hom_comp, ← Inserter.comp_hom, hir, Inserter.id_hom, ModuleCat.hom_id]
    have : Module.Free A M.obj.carrier := M.property
    have := Module.Finite.of_surjective r.hom.hom
      (LinearMap.surjective_of_comp_eq_id _ _ hsplit)
    have := Module.Flat.of_retract i.hom.hom r.hom.hom hsplit
    have : Module.Free A Y.obj := Module.free_of_flat_of_isLocalRing
    have e : Retract Y M.obj.obj := ⟨i, r, hir⟩
    have hφ : IsIso Y.hom := MorphismProperty.of_retract
      (P := MorphismProperty.isomorphisms _) ((Inserter.τ _ _).retractArrowApp e)
      M.obj.property.2.2
    let N : (isFree φ L ϖ).FullSubcategory :=
      ⟨⟨Y, Module.finitePresentation_of_projective A Y.obj,
        Module.free_of_isLocalizedModule (.powers ϖ)
          (LocalizedModule.mkLinearMap (.powers ϖ) Y.obj), hφ⟩,
        inferInstanceAs (Module.Free A Y.obj)⟩
    exact ⟨N, ObjectProperty.homMk (ObjectProperty.homMk i),
      ObjectProperty.homMk (ObjectProperty.homMk r),
      ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hir),
      ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hri)⟩

end TauCeti.BKFModule
