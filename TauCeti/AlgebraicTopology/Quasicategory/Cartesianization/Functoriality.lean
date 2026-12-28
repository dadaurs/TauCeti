/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesianization.Reindex

/-!
# Functoriality of the space of cartesianizations

A map of indexing posets preserving joins and any change of parameter induce a simplicial
map between the spaces of cartesianizations. We give its action on the whole mapping
simplicial set and prove the identity and composition laws using the inclusion of the fiber.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, Definition 5.21 and §5.3.
-/

public section

universe u

open CategoryTheory CategoryTheory.Cartesianization MonoidalCategory MonoidalClosed Simplicial

namespace SSet.Cartesianization.kart

variable {C D E X : SSet.{u}}

section

variable {P : Type u} [PartialOrder P] [OrderTop P] (F : nerve P ⊗ D ⟶ C)

/-- Forget that the family consists of right Kan extensions with a fixed restriction. -/
noncomputable def ι : kart F ⟶ (ihom (nerve (Shape P) ⊗ D)).obj C :=
  (fiber (restriction P C D) ((ihomObj₀Equiv _ _).symm F)).ι ≫
    (rightKanExtensions C (principal P ▷ D)).ι

instance : Mono (ι F) := by
  unfold ι kart
  infer_instance

/-- Restricting the universal family at the principal upper sets gives the constant family. -/
@[reassoc (attr := simp)]
lemma ι_pre : ι F ≫ (pre (principal P ▷ D)).app C = const ((ihomObj₀Equiv _ _).symm F) := by
  erw [ι, Category.assoc]
  exact fiber.ι_comp (restriction P C D) _

/-- Every vertex of the universal family is a right Kan extension. -/
lemma ι_mem (x : (kart F) _⦋0⦌) :
    (ι F).app _ x ∈ (rightKanExtensions C (principal P ▷ D)).obj _ :=
  x.val.property

variable (g : X ⟶ (ihom (nerve (Shape P) ⊗ D)).obj C)
  (hg : ∀ x : X _⦋0⦌, g.app _ x ∈ (rightKanExtensions C (principal P ▷ D)).obj _)
  (e : g ≫ (pre (principal P ▷ D)).app C = const ((ihomObj₀Equiv _ _).symm F))

private lemma range_le (hg : ∀ x : X _⦋0⦌,
    g.app _ x ∈ (rightKanExtensions C (principal P ▷ D)).obj _) :
    Subcomplex.range g ≤ rightKanExtensions C (principal P ▷ D) := by
  rw [rightKanExtensions_def, range_le_fullEnhancedSubcategory_iff]
  exact fun x ↦ (mem_rightKanExtensions_obj_zero_iff _).1 (hg x)

/-- A family of strict extensions all of whose vertices are right Kan extensions gives a
map into the space of cartesianizations. -/
noncomputable def lift : X ⟶ kart F :=
  fiber.lift (Subcomplex.lift g (range_le g hg)) (restriction P C D) _ (by
    rw [restriction, Subcomplex.lift_ι_assoc, e])

/-- The lift recovers the given family. -/
@[reassoc (attr := simp)]
lemma lift_ι : lift F g hg e ≫ ι F = g := by
  erw [lift, ι, fiber.lift_ι_assoc, Subcomplex.lift_ι]

end

section

variable {P R : Type u} [SemilatticeSup P] [OrderTop P] [Finite P] [SemilatticeSup R]
    [OrderTop R] (f : P →o R) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    [Quasicategory C] [Quasicategory D] [Quasicategory E] (a : E ⟶ D)
    {F : nerve R ⊗ D ⟶ C} {G : nerve P ⊗ E ⟶ C}
    (e : (nerveMap f.monotone.functor ⊗ₘ a) ≫ F = G)

include hf in
private lemma reindex_mem (x : (kart F) _⦋0⦌) :
    (ι F ≫ (pre (nerveMap (Shape.map f).monotone.functor ⊗ₘ a)).app C).app _ x ∈
      (rightKanExtensions C (principal P ▷ E)).obj _ := by
  have hx := ι_mem F x
  rw [NatTrans.comp_app_apply]
  obtain ⟨H, hH⟩ := (ihomObj₀Equiv _ _).symm.surjective ((ι F).app _ x)
  rw [← hH] at hx ⊢
  rw [pre_app_app_ihomObj₀Equiv_symm]
  exact mem_rightKanExtensions_reindex_tensorHom f hf a hx

/-- Reindex simultaneously in the upper sets and the parameters. Specifying the resulting
diagram by an equality allows the map to be used without transports. -/
noncomputable def reindex : kart F ⟶ kart G :=
  lift G (ι F ≫ (pre (nerveMap (Shape.map f).monotone.functor ⊗ₘ a)).app C)
    (reindex_mem f hf a) (by
      rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, whiskerRight_comp_tensorHom,
        principal_map, ← tensorHom_comp_whiskerRight, pre_map, NatTrans.comp_app,
        ι_pre_assoc, const_comp, pre_app_app_ihomObj₀Equiv_symm, e])

/-- On the ambient functor quasicategories reindexing is precomposition. -/
@[reassoc (attr := simp)]
lemma reindex_ι : reindex f hf a e ≫ ι G =
    ι F ≫ (pre (nerveMap (Shape.map f).monotone.functor ⊗ₘ a)).app C :=
  lift_ι ..

end

section

variable {P R T : Type u} [SemilatticeSup P] [OrderTop P] [Finite P] [SemilatticeSup R]
    [OrderTop R] [Finite R] [SemilatticeSup T] [OrderTop T]
    [Quasicategory C] [Quasicategory D] [Quasicategory E] [Quasicategory X]

/-- Reindexing by the identity preserves each simplex. -/
@[simp]
lemma reindex_id (F : nerve P ⊗ D ⟶ C) :
    reindex (F := F) OrderHom.id (fun _ _ ↦ rfl) (𝟙 D) (G := F) (by
      have h : nerveMap (OrderHom.id (α := P)).monotone.functor = 𝟙 _ :=
        nerve.hom_ext_of_preorder fun _ ↦ rfl
      rw [h, id_tensorHom_id, Category.id_comp]) = 𝟙 (kart F) := by
  erw [← cancel_mono (ι F), reindex_ι, Shape.map_id]
  have hid : nerveMap (OrderHom.id (α := Shape P)).monotone.functor = 𝟙 _ :=
    nerve.hom_ext_of_preorder fun _ ↦ rfl
  rw [hid, id_tensorHom_id, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- Reindexing by two maps in succession agrees strictly with reindexing by the composite. -/
lemma reindex_comp (f : P →o R) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (g : R →o T) (hg : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (a : X ⟶ E) (b : E ⟶ D)
    {F : nerve T ⊗ D ⟶ C} {G : nerve R ⊗ E ⟶ C} {H : nerve P ⊗ X ⟶ C}
    (e₁ : (nerveMap g.monotone.functor ⊗ₘ b) ≫ F = G)
    (e₂ : (nerveMap f.monotone.functor ⊗ₘ a) ≫ G = H) :
    reindex g hg b e₁ ≫ reindex f hf a e₂ =
      reindex (g.comp f) (fun x y ↦ by simp [hf, hg]) (a ≫ b) (F := F) (G := H) (by
        have h : nerveMap (g.comp f).monotone.functor =
            nerveMap f.monotone.functor ≫ nerveMap g.monotone.functor :=
          nerve.hom_ext_of_preorder fun _ ↦ rfl
        rw [h, ← tensorHom_comp_tensorHom, Category.assoc, e₁, e₂]) := by
  rw [← cancel_mono (ι H), Category.assoc, reindex_ι, reindex_ι_assoc, reindex_ι,
    ← NatTrans.comp_app, ← pre_map, tensorHom_comp_tensorHom, Shape.map_comp]
  have h : nerveMap (Shape.map f).monotone.functor ≫ nerveMap (Shape.map g).monotone.functor =
      nerveMap ((Shape.map g).comp (Shape.map f)).monotone.functor :=
    nerve.hom_ext_of_preorder fun _ ↦ rfl
  rw [h]

end

end SSet.Cartesianization.kart
