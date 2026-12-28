/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Generation
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Product
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# The product with a fixed simplicial set with marked maps

The product with a fixed simplicial set with marked maps is a functor that preserves colimits and
monomorphisms.

## Main definitions and results

* `SSet.ShapeMarked.prodFunctor`: the functor.
* `SSet.ShapeMarked.preservesColimitsOfShape_prodFunctor`: it preserves colimits.
* `SSet.ShapeMarked.IsMono.prodMap`: it preserves monomorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe w

namespace SSet.ShapeMarked

variable {ι : Type w} {T : ι → SSet.{w}} (B : ShapeMarked T)

/-- The product with a fixed simplicial set with marked maps. -/
@[expose]
def prodFunctor : ShapeMarked T ⥤ ShapeMarked T where
  obj A := prod A B
  map f := homMk (f.right ▷ B.right)
    (fun i ↦ Sum.map (Prod.map (f.left.app ⟨i⟩) id) (Prod.map (f.right.app (op ⦋0⦌)) id)) <| by
      rintro i (⟨m, b⟩ | ⟨a, m⟩)
      · refine (lift_whiskerRight _ _ _).trans ?_
        exact congrArg (lift · _) (marked_comp f m)
      · refine (lift_whiskerRight _ _ _).trans ?_
        exact congrArg (lift · _) (const_comp _ _)
  map_id A := hom_ext (id_whiskerRight _ _) fun i m ↦ by
    obtain ⟨m, b⟩ | ⟨a, m⟩ := m <;> rfl
  map_comp f g := hom_ext (comp_whiskerRight _ _ _) fun i m ↦ by
    obtain ⟨m, b⟩ | ⟨a, m⟩ := m <;> rfl

@[simp]
lemma prodFunctor_obj (A : ShapeMarked T) : (prodFunctor B).obj A = prod A B := (rfl)

/-- The product with a fixed object preserves monomorphisms. -/
theorem IsMono.prodMap {A A' : ShapeMarked T} {f : A ⟶ A'} (hf : IsMono f) :
    IsMono ((prodFunctor B).map f) where
  mono_right := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 <|
    .prodMap ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hf.mono_right n))
      Function.injective_id
  injective_label i := .sumMap (.prodMap (hf.injective_label i) Function.injective_id)
    (.prodMap ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hf.mono_right _))
      Function.injective_id)

/-- **The product with a fixed object preserves colimits.** -/
instance preservesColimitsOfShape_prodFunctor (J : Type w) [SmallCategory J] :
    PreservesColimitsOfShape J (prodFunctor B) where
  preservesColimit {F} := ⟨fun {c} hc ↦ ⟨by
    refine Comma.fstSndJointlyReflectColimit ?_ ?_
    · refine evaluationJointlyReflectsColimits _ fun ⟨i⟩ ↦ ?_
      have h₁ : IsColimit ((Comma.fst _ _ ⋙ (CategoryTheory.evaluation _ _).obj ⟨i⟩).mapCocone c) :=
        isColimitOfPreserves _ hc
      have h₂ : IsColimit ((Comma.snd _ _ ⋙ (CategoryTheory.evaluation _ _).obj
        (op ⦋0⦌)).mapCocone c) := isColimitOfPreserves _ hc
      let c₁ (s : Cocone (((F ⋙ prodFunctor B) ⋙ Comma.fst _ _) ⋙
          (CategoryTheory.evaluation _ _).obj ⟨i⟩)) : Cocone (F ⋙ Comma.fst _ _ ⋙
            (CategoryTheory.evaluation _ _).obj ⟨i⟩) :=
        { pt := B.right _⦋0⦌ → s.pt
          ι :=
            { app j := ↾fun m b ↦ s.ι.app j (.inl (m, b))
              naturality j j' f := by
                ext m
                funext b
                exact ConcreteCategory.congr_hom (s.w f) (.inl (m, b)) } }
      let c₂ (s : Cocone (((F ⋙ prodFunctor B) ⋙ Comma.fst _ _) ⋙
          (CategoryTheory.evaluation _ _).obj ⟨i⟩)) : Cocone (F ⋙ Comma.snd _ _ ⋙
            (CategoryTheory.evaluation _ _).obj (op ⦋0⦌)) :=
        { pt := B.Label i → s.pt
          ι :=
            { app j := ↾fun a m ↦ s.ι.app j (.inr (a, m))
              naturality j j' f := by
                ext a
                funext m
                exact ConcreteCategory.congr_hom (s.w f) (.inr (a, m)) } }
      exact
        { desc s := ↾(Sum.elim (fun x ↦ h₁.desc (c₁ s) x.1 x.2) fun x ↦ h₂.desc (c₂ s) x.1 x.2)
          fac s j := by
            ext (⟨m, b⟩ | ⟨a, m⟩)
            · exact congrFun (ConcreteCategory.congr_hom (h₁.fac (c₁ s) j) m) b
            · exact congrFun (ConcreteCategory.congr_hom (h₂.fac (c₂ s) j) a) m
          uniq s q hq := by
            have hq₁ : (↾fun m b ↦ q (.inl (m, b))) = h₁.desc (c₁ s) := h₁.uniq (c₁ s) _ fun j ↦ by
              ext m b
              exact ConcreteCategory.congr_hom (hq j) (.inl (m, b))
            have hq₂ : (↾fun a m ↦ q (.inr (a, m))) = h₂.desc (c₂ s) := h₂.uniq (c₂ s) _ fun j ↦ by
              ext a m
              exact ConcreteCategory.congr_hom (hq j) (.inr (a, m))
            ext (⟨m, b⟩ | ⟨a, m⟩)
            · exact congrFun (ConcreteCategory.congr_hom hq₁ m) b
            · exact congrFun (ConcreteCategory.congr_hom hq₂ a) m }
    · exact isColimitOfPreserves (Comma.snd _ _ ⋙ tensorRight B.right) hc⟩⟩

end SSet.ShapeMarked
