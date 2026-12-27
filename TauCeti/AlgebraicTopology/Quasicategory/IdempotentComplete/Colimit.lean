/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Basic
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Op
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small

/-!
# Quasicategories with small colimits are idempotent complete

A homotopy-coherent idempotent of a quasicategory `C` is a functor to `C` from the nerve of the
walking idempotent, and a splitting is an extension to the nerve of its Karoubi envelope. The
walking idempotent is a full subcategory of its Karoubi envelope and all the simplicial sets
involved are small, so a right Kan extension provides a splitting when `C` has small limits. By
duality a quasicategory with small colimits is idempotent complete.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.4.5.16.
-/

public section

open CategoryTheory Idempotents Simplicial

universe w v u

namespace CategoryTheory

/-- The nerve of a category with finitely many objects and finite sets of morphisms has finite sets
of simplices in each degree. -/
theorem finite_nerve_obj (C : Type u) [Category.{v} C] [Finite C] [∀ a b : C, Finite (a ⟶ b)]
    (n : ℕ) : Finite ((nerve C) _⦋n⦌) := by
  let φ (F : (nerve C) _⦋n⦌) (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) :
      Σ a b : C, a ⟶ b := ⟨F.obj p.val.1, F.obj p.val.2, F.map (homOfLE p.property)⟩
  have hmap {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'}
      (h : (⟨a, b, f⟩ : Σ a b : C, a ⟶ b) = ⟨a', b', g⟩) : f ≍ g := by
    cases h
    rfl
  refine Finite.of_injective φ fun F G h ↦ ?_
  have h' (i j : Fin (n + 1)) (hij : i ≤ j) := congrFun h ⟨(i, j), hij⟩
  exact Functor.hext (fun i ↦ congrArg Sigma.fst (h' i i le_rfl)) fun i j f ↦
    hmap (h' i j (leOfHom f))

end CategoryTheory

namespace SSet

open WalkingIdempotent

instance : Finite WalkingIdempotent.{u} :=
  have : Subsingleton WalkingIdempotent.{u} := ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
  inferInstance

instance (a b : WalkingIdempotent.{u}) : Finite (a ⟶ b) := by
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  refine Set.finite_univ_iff.1 ((Set.toFinite {𝟙 pt, idem}).subset fun f _ ↦ ?_)
  exact eq_id_or_eq_idem f

instance : Finite (Karoubi WalkingIdempotent.{u}) :=
  Finite.of_surjective splitObj exists_splitObj_eq

instance (a b : Karoubi WalkingIdempotent.{u}) : Finite (a ⟶ b) :=
  Finite.of_injective (fun f ↦ f.f) fun _ _ h ↦ Karoubi.hom_ext _ _ h

/-- A quasicategory with small limits is idempotent complete. -/
theorem isIdempotentComplete_of_hasLimitsOfSize (C : SSet.{max w u}) [Quasicategory C]
    [HasLimitsOfSize.{w, u} C] : IsIdempotentComplete C where
  exists_nerveMap_toKaroubi_comp_eq F := by
    let P : ObjectProperty (Karoubi WalkingIdempotent.{max w u}) := fun X ↦ X.p = 𝟙 X.X
    let r : P.FullSubcategory ⥤ WalkingIdempotent.{max w u} :=
      { obj X := X.obj.X
        map f := f.hom.f
        map_id X := X.property
        map_comp _ _ := rfl }
    have (n : ℕ) : Finite ((nerve (Karoubi WalkingIdempotent.{max w u})) _⦋n⦌) :=
      finite_nerve_obj _ n
    obtain ⟨G, hG, -⟩ := exists_strictRightKanExtension_of_small.{w, u}
      (P.nerveFullSubcategoryIso.inv ≫ nerveMap r ≫ F)
    refine ⟨G, ?_⟩
    have h : nerveMap (toKaroubi WalkingIdempotent.{max w u}) =
        nerveMap (P.lift (toKaroubi _) fun _ ↦ rfl) ≫ P.nerveFullSubcategoryIso.hom ≫
          Subcomplex.ι _ := by
      rw [ObjectProperty.nerveFullSubcategoryIso_hom_ι]
      rfl
    rw [h, Category.assoc, Category.assoc, hG, Iso.hom_inv_id_assoc, ← Category.assoc,
      ← Functor.nerveMap_comp]
    exact Category.id_comp F

/-- **A quasicategory with small colimits is idempotent complete.** -/
theorem isIdempotentComplete_of_hasColimitsOfSize (C : SSet.{max w u}) [Quasicategory C]
    [HasColimitsOfSize.{w, u} C] : IsIdempotentComplete C :=
  isIdempotentComplete_op_iff.1 (isIdempotentComplete_of_hasLimitsOfSize.{w, u} C.op)

end SSet
