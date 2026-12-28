/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Natural isomorphisms as coherent paths between nerves

A map from the nerve of a small category into the simplicial set of coherent isomorphisms
of another nerve is precisely a natural isomorphism of functors, including its endpoints.
This identifies the comparisons in simplicially parametrized sections of a tower of nerves.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace CategoryTheory.nerve

/-- Full faithfulness of the nerve, stated for unbundled small categories. -/
noncomputable def functorEquiv (A B : Type u) [SmallCategory A] [SmallCategory B] :
    (A ⥤ B) ≃ (nerve A ⟶ nerve B) :=
  (Cat.Hom.equivFunctor (Cat.of A) (Cat.of B)).symm.trans
    nerveFunctor.fullyfaithful.homEquiv

@[simp]
lemma functorEquiv_apply {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) :
    functorEquiv A B F = nerveMap F := rfl

/-- Nerve of a product when the first category has homs in universe zero.
This applies to the walking isomorphism, whose nerve lives in the universe of its objects. -/
def prodIsoOfSmallHom (D : Type u) [Category.{0} D] (A : Type u) [SmallCategory A] :
    nerve (D × A) ≅ nerve D ⊗ nerve A where
  hom := { app _ := ↾fun x ↦ (x ⋙ CategoryTheory.Prod.fst D A, x ⋙ CategoryTheory.Prod.snd D A) }
  inv := { app _ := ↾fun p ↦ p.1.prod' p.2 }
  hom_inv_id := rfl
  inv_hom_id := rfl

end CategoryTheory.nerve

namespace SSet.coherentIso

variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]

/-- The coherent path induced by a natural isomorphism. -/
noncomputable def nervePath {F G : A ⥤ C} (e : F ≅ G) :
    nerve A ⟶ (ihom coherentIso).obj (nerve C) :=
  curry ((nerve.prodIsoOfSmallHom WalkingIso.{u} A).inv ≫
    nerveMap (Functor.uncurry.obj (WalkingIso.fromIso.{u} e)))

/-- Coherent paths from a nerve into a nerve classify natural isomorphisms. -/
noncomputable def nervePathEquiv (A C : Type u) [SmallCategory A] [SmallCategory C] :
    (Σ (F G : A ⥤ C), F ≅ G) ≃ (nerve A ⟶ (ihom coherentIso).obj (nerve C)) :=
  WalkingIso.equiv.symm.trans (Functor.curryingEquiv.trans
    ((nerve.functorEquiv (WalkingIso.{u} × A) C).trans
      (((nerve.prodIsoOfSmallHom WalkingIso.{u} A).homCongr (Iso.refl (nerve C))).trans
        ((ihom.adjunction coherentIso).homEquiv _ _))))

variable {F G : A ⥤ C} (e : F ≅ G)

@[simp]
lemma nervePathEquiv_apply :
    nervePathEquiv A C ⟨F, G, e⟩ = nervePath e := by
  change curry ((nerve.prodIsoOfSmallHom WalkingIso.{u} A).inv ≫
    nerveMap (Functor.uncurry.obj (WalkingIso.fromIso.{u} e)) ≫ 𝟙 _) = _
  rw [Category.comp_id]
  rfl

lemma nervePath_evalAt (w : WalkingIso.{u}) :
    nervePath e ≫ evalAt (K := coherentIso) (nerveEquiv.symm w) (nerve C) =
      nerveMap ((WalkingIso.fromIso.{u} e).obj w) := by
  have p : lift (const (nerveEquiv.symm w) : nerve A ⟶ coherentIso) (𝟙 (nerve A)) ≫
      (nerve.prodIsoOfSmallHom WalkingIso.{u} A).inv =
        nerveMap (CategoryTheory.Prod.sectR w A) := rfl
  erw [nervePath, curry_evalAt, ← Category.assoc, p, ← Functor.nerveMap_comp]
  exact congrArg nerveMap
    (congrArg (fun H ↦ H.obj w) (Functor.curry_obj_uncurry_obj (WalkingIso.fromIso.{u} e)))

@[reassoc (attr := simp)]
lemma nervePath_source : nervePath e ≫ evalAt x₀ (nerve C) = nerveMap F :=
  nervePath_evalAt e WalkingIso.zero

@[reassoc (attr := simp)]
lemma nervePath_target : nervePath e ≫ evalAt x₁ (nerve C) = nerveMap G :=
  nervePath_evalAt e WalkingIso.one

/-- Precomposition of a coherent path is whiskering of the corresponding isomorphism. -/
@[reassoc]
lemma nerveMap_nervePath (L : B ⥤ A) :
    nerveMap L ≫ nervePath e = nervePath (Functor.isoWhiskerLeft L e) := by
  have p : coherentIso ◁ nerveMap L ≫ (nerve.prodIsoOfSmallHom WalkingIso.{u} A).inv =
      (nerve.prodIsoOfSmallHom WalkingIso.{u} B).inv ≫
        nerveMap ((𝟭 WalkingIso.{u}).prod L) := rfl
  rw [nervePath, nervePath, ← curry_natural_left, ← Category.assoc, p,
    Category.assoc, ← Functor.nerveMap_comp]
  congr 3
  refine CategoryTheory.Functor.hext (by rintro ⟨w, X⟩; induction w <;> rfl) ?_
  rintro ⟨w, X⟩ ⟨w', Y⟩ f
  induction w <;> induction w' <;> rfl

lemma nervePath_injective : Function.Injective (nervePath (F := F) (G := G)) := by
  intro e e' h
  rw [← nervePathEquiv_apply, ← nervePathEquiv_apply, Equiv.apply_eq_iff_eq] at h
  simpa using h

/-- The endpoints determine the source and target functors, leaving exactly one
natural isomorphism to specify a given coherent path. -/
lemma existsUnique_nervePath (p : nerve A ⟶ (ihom coherentIso).obj (nerve C))
    (hs : p ≫ evalAt x₀ (nerve C) = nerveMap F)
    (ht : p ≫ evalAt x₁ (nerve C) = nerveMap G) :
    ∃! e : F ≅ G, nervePath e = p := by
  obtain ⟨⟨F', G', e⟩, rfl⟩ := (nervePathEquiv A C).surjective p
  rw [nervePathEquiv_apply, nervePath_source] at hs
  rw [nervePathEquiv_apply, nervePath_target] at ht
  obtain rfl := TauCeti.nerveMap_injective hs
  obtain rfl := TauCeti.nerveMap_injective ht
  rw [nervePathEquiv_apply]
  exact ⟨e, rfl, fun _ h ↦ nervePath_injective h⟩

end SSet.coherentIso
