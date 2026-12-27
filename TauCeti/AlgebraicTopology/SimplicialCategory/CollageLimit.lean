/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.Collage
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic

/-!
# Fibre products of simplicial copresheaves and their collages

Let `C` be a simplicial category, and let `M` be the fibre product, over a copresheaf `P`, of a
family of simplicial copresheaves `N i` on `C`. The collage of `M` is the fibre product over the
collage of `P` of the collages of the `N i`, since the functors of collages are the identity on
objects. The same then holds for the simplicial nerves of the collages.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.IsWidePullback ω φ ψ`: the morphisms `φ i : M ⟶ N i` and
  `ω : M ⟶ P` exhibit `M` as the fibre product of the `ψ i : N i ⟶ P`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.IsWidePullback.existsUnique_enrichedFunctor`: simplicial
  functors to the collage of a fibre product.
* `CategoryTheory.SimplicialCopresheaf.IsWidePullback.existsUnique_hom`: maps of simplicial sets to
  the simplicial nerve of the collage of a fibre product.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Simplicial Opposite SimplicialNerve

universe w v u u'

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {I : Type w}
  {M P : SimplicialCopresheaf C} {N : I → SimplicialCopresheaf C}

/-- The morphisms `φ i : M ⟶ N i` and `ω : M ⟶ P` of simplicial copresheaves exhibit `M` as the
fibre product over `P` of the morphisms `ψ i : N i ⟶ P`. -/
structure IsWidePullback (ω : Hom M P) (φ : ∀ i, Hom M (N i)) (ψ : ∀ i, Hom (N i) P) : Prop where
  w (i : I) (X : C) : (φ i).app X ≫ (ψ i).app X = ω.app X
  existsUnique (X : C) {A : SSet.{v}} (b : A ⟶ P.obj X) (a : ∀ i, A ⟶ (N i).obj X)
    (h : ∀ i, a i ≫ (ψ i).app X = b) :
    ∃! l : A ⟶ M.obj X, (∀ i, l ≫ (φ i).app X = a i) ∧ l ≫ ω.app X = b

namespace IsWidePullback

variable {ω : Hom M P} {φ : ∀ i, Hom M (N i)} {ψ : ∀ i, Hom (N i) P}

lemma collageMap_comp (h : IsWidePullback ω φ ψ) (i : I) :
    (φ i).collageMap.comp SSet (ψ i).collageMap = ω.collageMap := by
  have : (fun x y ↦ (φ i).mapHom x y ≫ (ψ i).mapHom x y) = ω.mapHom := by
    funext x y
    rcases x with _ | X <;> rcases y with _ | Y
    · rfl
    · exact h.w i Y
    · rfl
    · rfl
  exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦
    (Category.comp_id _).trans (congrFun (congrFun this x) y)

/-- The mapping simplicial sets of the collage of a fibre product are fibre products. -/
lemma existsUnique_mapHom (h : IsWidePullback ω φ ψ) (x y : WithCone C) {A : SSet.{v}}
    (b : A ⟶ Collage.mapObj P x y) (a : ∀ i, A ⟶ Collage.mapObj (N i) x y)
    (hab : ∀ i, a i ≫ (ψ i).mapHom x y = b) :
    ∃! l : A ⟶ Collage.mapObj M x y,
      (∀ i, l ≫ (φ i).mapHom x y = a i) ∧ l ≫ ω.mapHom x y = b := by
  rcases x with _ | X <;> rcases y with _ | Y
  · exact ⟨b, ⟨fun i ↦ (hab i).symm, rfl⟩, fun l hl ↦ hl.2⟩
  · exact h.existsUnique Y b a hab
  · exact ⟨b, ⟨fun i ↦ (hab i).symm, rfl⟩, fun l hl ↦ hl.2⟩
  · exact ⟨b, ⟨fun i ↦ (hab i).symm, rfl⟩, fun l hl ↦ hl.2⟩

variable {E : Type u'} [EnrichedCategory SSet.{v} E]

/-- A simplicial functor to a collage whose composite with a functor of collages is `G` has the same
objects as `G`, and can be described by its maps of mapping simplicial sets. -/
private lemma exists_map_of_comp_collageMap {M N : SimplicialCopresheaf C} {φ : Hom M N}
    {G : EnrichedFunctor SSet.{v} E (Collage N)} {F : EnrichedFunctor SSet.{v} E (Collage M)}
    (hF : F.comp SSet φ.collageMap = G) :
    ∃ (m : ∀ x y : E, (x ⟶[SSet] y) ⟶ Collage.mapObj M (G.obj x) (G.obj y)) (h₁ : _) (h₂ : _),
      F = ⟨G.obj, m, h₁, h₂⟩ ∧ ∀ x y, m x y ≫ φ.mapHom _ _ = G.map x y := by
  subst hF
  exact ⟨F.map, F.map_id, F.map_comp, rfl, fun _ _ ↦ rfl⟩

private lemma eId_comp_comp_mapHom {M N : SimplicialCopresheaf C} (θ : Hom M N)
    (F : EnrichedFunctor SSet.{v} E (Collage N))
    (l : ∀ x y : E, (x ⟶[SSet] y) ⟶ Collage.mapObj M (F.obj x) (F.obj y))
    (hl : ∀ x y, l x y ≫ θ.mapHom _ _ = F.map x y) (x : E) :
    (eId SSet x ≫ l x x) ≫ θ.mapHom _ _ =
      Collage.id M (F.obj x) ≫ θ.mapHom (F.obj x) (F.obj x) := by
  rw [Category.assoc, hl]
  exact (F.map_id x).trans (θ.collageMap.map_id (F.obj x)).symm

private lemma eComp_comp_comp_mapHom {M N : SimplicialCopresheaf C} (θ : Hom M N)
    (F : EnrichedFunctor SSet.{v} E (Collage N))
    (l : ∀ x y : E, (x ⟶[SSet] y) ⟶ Collage.mapObj M (F.obj x) (F.obj y))
    (hl : ∀ x y, l x y ≫ θ.mapHom _ _ = F.map x y) (x y z : E) :
    (eComp SSet x y z ≫ l x z) ≫ θ.mapHom _ _ =
      ((l x y ⊗ₘ l y z) ≫ Collage.comp M (F.obj x) (F.obj y) (F.obj z)) ≫
        θ.mapHom (F.obj x) (F.obj z) := by
  rw [Category.assoc, hl, Category.assoc]
  refine (F.map_comp x y z).trans ?_
  rw [← hl, ← hl, ← tensorHom_comp_tensorHom, Category.assoc]
  exact congrArg ((l x y ⊗ₘ l y z) ≫ ·)
    (θ.collageMap.map_comp (F.obj x) (F.obj y) (F.obj z)).symm

/-- **Simplicial functors to the collage of a fibre product of copresheaves** are compatible
families of simplicial functors to the collages. -/
theorem existsUnique_enrichedFunctor (h : IsWidePullback ω φ ψ)
    (G : EnrichedFunctor SSet.{v} E (Collage P))
    (F : ∀ i, EnrichedFunctor SSet.{v} E (Collage (N i)))
    (hF : ∀ i, (F i).comp SSet (ψ i).collageMap = G) :
    ∃! H : EnrichedFunctor SSet.{v} E (Collage M),
      (∀ i, H.comp SSet (φ i).collageMap = F i) ∧ H.comp SSet ω.collageMap = G := by
  choose m h₁ h₂ hm hmG using fun i ↦ exists_map_of_comp_collageMap (hF i)
  choose l hl hl' using fun x y : E ↦
    h.existsUnique_mapHom (G.obj x) (G.obj y) (G.map x y) (fun i ↦ m i x y) fun i ↦ hmG i x y
  have hext {A : SSet.{v}} {x y : WithCone C} {f g : A ⟶ Collage.mapObj M x y}
      (hω : f ≫ ω.mapHom x y = g ≫ ω.mapHom x y)
      (hφ : ∀ i, f ≫ (φ i).mapHom x y = g ≫ (φ i).mapHom x y) : f = g := by
    have hw (i : I) : (φ i).mapHom x y ≫ (ψ i).mapHom x y = ω.mapHom x y := by
      rcases x with _ | X <;> rcases y with _ | Y
      · rfl
      · exact h.w i Y
      · rfl
      · rfl
    exact (h.existsUnique_mapHom x y (g ≫ ω.mapHom x y) (fun i ↦ g ≫ (φ i).mapHom x y)
      fun i ↦ by rw [Category.assoc, hw]).unique ⟨hφ, hω⟩ ⟨fun _ ↦ rfl, rfl⟩
  let H : EnrichedFunctor SSet.{v} E (Collage M) :=
    { obj := G.obj
      map := l
      map_id x := hext (eId_comp_comp_mapHom ω G l (fun x y ↦ (hl x y).2) x) fun i ↦
        eId_comp_comp_mapHom (φ i) ⟨G.obj, m i, h₁ i, h₂ i⟩ l (fun x y ↦ (hl x y).1 i) x
      map_comp x y z := hext (eComp_comp_comp_mapHom ω G l (fun x y ↦ (hl x y).2) x y z) fun i ↦
        eComp_comp_comp_mapHom (φ i) ⟨G.obj, m i, h₁ i, h₂ i⟩ l (fun x y ↦ (hl x y).1 i) x y z }
  refine ⟨H, ⟨fun i ↦ ?_, ?_⟩, fun H' hH' ↦ ?_⟩
  · rw [hm]
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦
      (Category.comp_id _).trans ((hl x y).1 i)
  · exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦
      (Category.comp_id _).trans (hl x y).2
  · obtain ⟨m', h₁', h₂', rfl, hm'⟩ := exists_map_of_comp_collageMap hH'.2
    have : m' = l := by
      funext x y
      refine hl' x y _ ⟨fun i ↦ ?_, hm' x y⟩
      have := eq_of_heq (EnrichedFunctor.mk.inj ((hH'.1 i).trans (hm i))).2
      exact congrFun (congrFun this x) y
    subst this
    rfl

/-- **Maps to the simplicial nerve of the collage of a fibre product of copresheaves** are
compatible families of maps to the simplicial nerves of the collages. -/
theorem existsUnique_hom (h : IsWidePullback ω φ ψ) {T : SSet.{max u v}}
    (g : T ⟶ SimplicialNerve (Collage P)) (f : ∀ i, T ⟶ SimplicialNerve (Collage (N i)))
    (hf : ∀ i, f i ≫ simplicialNerveMap (ψ i).collageMap = g) :
    ∃! l : T ⟶ SimplicialNerve (Collage M),
      (∀ i, l ≫ simplicialNerveMap (φ i).collageMap = f i) ∧
        l ≫ simplicialNerveMap ω.collageMap = g := by
  have key (n : SimplexCategoryᵒᵖ) (t : T.obj n) :
      ∃! H : (SimplicialNerve (Collage M)).obj n,
        (∀ i, (simplicialNerveMap (φ i).collageMap).app n H = (f i).app n t) ∧
          (simplicialNerveMap ω.collageMap).app n H = g.app n t := by
    simp only [simplicialNerveMap_app]
    refine h.existsUnique_enrichedFunctor (g.app n t) (fun i ↦ (f i).app n t) fun i ↦ ?_
    rw [← simplicialNerveMap_app, ← NatTrans.comp_app_apply, hf]
  choose l hl hl' using key
  refine ⟨{ app n := ↾l n, naturality n n' a := ?_ }, ⟨fun i ↦ ?_, ?_⟩, fun l' hl'' ↦ ?_⟩
  · ext t
    refine (hl' n' _ _ ⟨fun i ↦ ?_, ?_⟩).symm
    · refine (NatTrans.naturality_apply _ _ _).trans ?_
      refine (congrArg _ ((hl n t).1 i)).trans (NatTrans.naturality_apply _ _ _).symm
    · refine (NatTrans.naturality_apply _ _ _).trans ?_
      refine (congrArg _ (hl n t).2).trans (NatTrans.naturality_apply _ _ _).symm
  · ext n t
    exact (hl n t).1 i
  · ext n t
    exact (hl n t).2
  · ext n t
    refine hl' n t _ ⟨fun i ↦ ?_, ?_⟩
    · exact congrArg (fun F ↦ F.app n t) (hl''.1 i)
    · exact congrArg (fun F ↦ F.app n t) hl''.2

end IsWidePullback

end CategoryTheory.SimplicialCopresheaf
