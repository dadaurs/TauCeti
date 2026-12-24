/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Sections of a sheaf on a disjoint covering

Let `f i : V i ⟶ U` be a covering family of monomorphisms on a site. Suppose that the family is
disjoint: an object with morphisms to `V i` and to `V j` over `U`, for `i ≠ j`, is covered by the
empty sieve. Then every family of sections of a sheaf over the `V i` is compatible, so that the
sections over `U` are the product of the sections over the `V i`
(`CategoryTheory.Sheaf.isLimitSectionsOfDisjoint`). An example is the covering of a disjoint union
of schemes by its members.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]

/-- Let `f i : V i ⟶ U` be a covering family of monomorphisms such that every object with morphisms
to `V i` and to `V j` over `U`, for `i ≠ j`, is covered by the empty sieve. Then the restriction
maps exhibit the sections of any sheaf over `U` as the product of its sections over the `V i`. -/
noncomputable def isLimitSectionsOfDisjoint (F : Sheaf J A) {ι : Type*} {U : C} {V : ι → C}
    (f : ∀ i, V i ⟶ U) [∀ i, Mono (f i)] (hf : Sieve.ofArrows V f ∈ J U)
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃W : C⦄ (a : W ⟶ V i) (b : W ⟶ V j),
      a ≫ f i = b ≫ f j → ⊥ ∈ J W) :
    IsLimit (Fan.mk (F.obj.obj (op U)) fun i ↦ F.obj.map (f i).op) :=
  have hs {B : A} (s : ∀ i, B ⟶ F.obj.obj (op (V i))) ⦃W : C⦄ ⦃i j : ι⦄ (a : W ⟶ V i)
      (b : W ⟶ V j) (e : a ≫ f i = b ≫ f j) : s i ≫ F.obj.map a.op = s j ≫ F.obj.map b.op := by
    obtain rfl | hij := eq_or_ne i j
    · rw [(cancel_mono (f i)).mp e]
    · exact (F.isTerminalOfBotCover W (hdisj hij a b e)).hom_ext _ _
  Fan.IsLimit.mk _ (fun s ↦ F.property.amalgamateOfArrows f hf s.proj (hs s.proj))
    (fun s i ↦ F.property.amalgamateOfArrows_map f hf s.proj (hs s.proj) i)
    fun s _ hm ↦ F.property.hom_ext_ofArrows f hf fun i ↦
      (hm i).trans (F.property.amalgamateOfArrows_map f hf s.proj (hs s.proj) i).symm

end CategoryTheory.Sheaf
