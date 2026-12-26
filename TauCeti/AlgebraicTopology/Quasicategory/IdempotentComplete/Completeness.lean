/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Op
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
public import Mathlib.CategoryTheory.EssentiallySmall
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Completeness splits coherent idempotents

Every simplicial diagram on the nerve of a small category extends to the
nerve of its Karoubi envelope if the target has small limits. This uses
strict right Kan extension on the full subcategory of identity idempotents.
Applying it to the walking idempotent proves that complete quasicategories
are idempotent complete. The opposite argument covers cocomplete ones.
-/

public section

universe w u

open CategoryTheory Idempotents Simplicial

namespace CategoryTheory

/-- The nerve of a category with small objects and small homs has a small type of simplices. -/
theorem nerve.small_sigma_of_locallySmall (C : Type u) [Category.{u} C]
    [Small.{w} C] [LocallySmall.{w} C] : Small.{w} (Σ n : ℕ, (nerve C) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((nerve C) _⦋n⦌) :=
    inferInstanceAs (Small.{w} (Fin (n + 1) ⥤ C))
  infer_instance

namespace Idempotents.Karoubi

variable (C : Type u) [Category.{u} C]

/-- The Karoubi envelope of a small category has small nerve, including all degeneracies. -/
theorem small_sigma_nerve [Small.{w} C] [LocallySmall.{w} C] :
    Small.{w} (Σ n : ℕ, (nerve (Karoubi C)) _⦋n⦌) := by
  have : Small.{w} (Karoubi C) := by
    apply small_of_injective (f := fun x : Karoubi C ↦ (⟨x.X, x.p⟩ : Σ a : C, a ⟶ a))
    rintro ⟨x, p, hp⟩ ⟨y, q, hq⟩ h
    cases h
    rfl
  have : LocallySmall.{w} (Karoubi C) :=
    ⟨fun a b ↦ small_of_injective (f := fun f : a ⟶ b ↦ f.f) (fun _ _ ↦ hom_ext_iff.2)⟩
  exact nerve.small_sigma_of_locallySmall _

private def identities : ObjectProperty (Karoubi C) := fun P ↦ P.p = 𝟙 P.X

private def forgetIdentities : (identities C).FullSubcategory ⥤ C where
  obj X := X.obj.X
  map f := f.hom.f
  map_id X := X.property
  map_comp _ _ := rfl

/-- A diagram on an ordinary small category extends, with strict equality on the
original diagram, to its Karoubi envelope in any complete quasicategory. -/
theorem exists_extension_nerveMap_toKaroubi {A : Type (max w u)} [Category.{max w u} A]
    [Small.{w} A] [LocallySmall.{w} A] {D : SSet.{max w u}} [D.Quasicategory]
    [D.HasLimitsOfSize.{w, u}] (F : nerve A ⟶ D) :
    ∃ G : nerve (Karoubi A) ⟶ D, nerveMap (toKaroubi _) ≫ G = F := by
  have := small_sigma_nerve.{w} A
  let P := identities A
  let i := P.lift (toKaroubi A) fun _ ↦ rfl
  let e := P.nerveFullSubcategoryIso
  obtain ⟨G, hG, -⟩ := SSet.exists_strictRightKanExtension_of_small.{w, u}
    (e.inv ≫ nerveMap (forgetIdentities A) ≫ F)
  have hi : nerveMap i ≫ e.hom ≫ SSet.Subcomplex.ι _ = nerveMap (toKaroubi A) := by
    rw [show e = P.nerveFullSubcategoryIso from rfl, ObjectProperty.nerveFullSubcategoryIso_hom_ι,
      ← Functor.nerveMap_comp]
    rfl
  refine ⟨G, ?_⟩
  rw [← hi, Category.assoc, Category.assoc, hG, e.hom_inv_id_assoc,
    ← Category.assoc, ← Functor.nerveMap_comp]
  have h : i ⋙ forgetIdentities A = 𝟭 A := rfl
  rw [h]
  rfl

end Idempotents.Karoubi

end CategoryTheory

namespace SSet

variable (X : SSet.{max w u}) [X.Quasicategory]

/-- A quasicategory with small limits is idempotent complete. The walking
idempotent only has one object and two arrows in any ambient universe. -/
theorem HasLimitsOfSize.isIdempotentComplete [X.HasLimitsOfSize.{w, u}] :
    X.IsIdempotentComplete where
  exists_nerveMap_toKaroubi_comp_eq F := by
    have : Small.{w} WalkingIdempotent.{max w u} :=
      small_of_surjective (f := fun _ : Unit ↦ WalkingIdempotent.pt) (by
        rintro ⟨⟩
        exact ⟨(), rfl⟩)
    have : CategoryTheory.LocallySmall.{w} WalkingIdempotent.{max w u} := by
      constructor
      rintro ⟨⟩ ⟨⟩
      refine small_of_surjective (f := fun b : Bool ↦
        if b then WalkingIdempotent.idem else 𝟙 WalkingIdempotent.pt) ?_
      intro f
      obtain rfl | rfl := WalkingIdempotent.eq_id_or_eq_idem f
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    exact Karoubi.exists_extension_nerveMap_toKaroubi.{w, u} F

/-- A quasicategory admitting all small colimits splits every coherent idempotent. -/
theorem HasColimitsOfSize.isIdempotentComplete [X.HasColimitsOfSize.{w, u}] :
    X.IsIdempotentComplete :=
  isIdempotentComplete_op_iff.1 (HasLimitsOfSize.isIdempotentComplete.{w, u} X.op)

end SSet
