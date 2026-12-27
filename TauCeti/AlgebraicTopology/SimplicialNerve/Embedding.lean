/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic

/-!
# Embeddings of simplicial categories

Let `I : D ⥤ C` be a simplicial functor which is injective on objects and a monomorphism on mapping
simplicial sets. Then a simplicial functor to `C` whose values on objects and on mapping simplicial
sets lie in the image of `I` factors uniquely through `I`. In particular `I` induces a monomorphism
of simplicial nerves.

## Main results

* `CategoryTheory.SimplicialNerve.exists_comp_eq`: the factorization.
* `CategoryTheory.SimplicialNerve.comp_injective`: its uniqueness.
* `CategoryTheory.SimplicialNerve.mono_simplicialNerveMap`.
-/

public section

universe v u u' w

open CategoryTheory EnrichedCategory MonoidalCategory Opposite Simplicial SSet

namespace SSet

/-- A map whose values lie in the image of a monomorphism factors through it. -/
lemma exists_comp_eq_of_mono {X Y T : SSet.{v}} (i : X ⟶ Y) [Mono i] (f : T ⟶ Y)
    (h : ∀ n (x : T.obj n), ∃ y, i.app n y = f.app n x) : ∃ g : T ⟶ X, g ≫ i = f := by
  choose g hg using h
  have hi (n) : Function.Injective (i.app n) := (mono_iff_injective _).1 inferInstance
  exact ⟨{ app n := ↾g n
           naturality m n φ := by
             ext x
             apply hi
             refine (hg _ _).trans ((NatTrans.naturality_apply f φ x).trans ?_)
             rw [← hg]
             exact (NatTrans.naturality_apply i φ _).symm }, by
    ext n x
    exact hg n x⟩

end SSet

namespace CategoryTheory.SimplicialNerve

variable {A : Type w} [EnrichedCategory SSet.{v} A] {D : Type u'} [EnrichedCategory SSet.{v} D]
  {C : Type u} [EnrichedCategory SSet.{v} C] (I : EnrichedFunctor SSet.{v} D C)
  [∀ a b, Mono (I.map a b)]

/-- A simplicial functor whose values lie in the image of the embedding `I` factors through it. -/
theorem exists_comp_eq (G : EnrichedFunctor SSet.{v} A C) (o : A → D)
    (ho : ∀ a, I.obj (o a) = G.obj a)
    (h : ∀ a b n (x : (a ⟶[SSet] b).obj n), ∃ y : (o a ⟶[SSet] o b).obj n,
      HEq ((I.map _ _).app n y) ((G.map a b).app n x)) :
    ∃ G' : EnrichedFunctor SSet.{v} A D, G'.comp SSet I = G := by
  obtain ⟨obj, map, map_id, map_comp⟩ := G
  obtain rfl : (fun a ↦ I.obj (o a)) = obj := funext ho
  choose m hm using fun a b ↦ exists_comp_eq_of_mono (I.map (o a) (o b)) (map a b) fun n x ↦ by
    obtain ⟨y, hy⟩ := h a b n x
    exact ⟨y, eq_of_heq hy⟩
  refine ⟨{ obj := o, map := m, map_id := fun a ↦ ?_, map_comp := fun a b c ↦ ?_ }, ?_⟩
  · rw [← cancel_mono (I.map _ _), Category.assoc, hm, map_id, I.map_id]
  · rw [← cancel_mono (I.map _ _), Category.assoc, hm, map_comp, Category.assoc, I.map_comp,
      ← hm, ← hm, tensorHom_comp_tensorHom_assoc]
  · obtain rfl : (fun a b ↦ m a b ≫ I.map (o a) (o b)) = map := funext fun a ↦ funext fun b ↦ hm a b
    rfl

/-- The factorization through an embedding is unique. -/
theorem comp_injective (hI : Function.Injective I.obj) {F G : EnrichedFunctor SSet.{v} A D}
    (h : F.comp SSet I = G.comp SSet I) : F = G := by
  obtain ⟨o, m, m_id, m_comp⟩ := F
  obtain ⟨o', m', m'_id, m'_comp⟩ := G
  obtain rfl : o = o' := funext fun a ↦ hI (congrArg (fun H ↦ H.obj a) h)
  obtain rfl : m = m' := by
    have h' := eq_of_heq (EnrichedFunctor.mk.inj h).2
    funext a b
    rw [← cancel_mono (I.map _ _)]
    exact congrFun (congrFun h' a) b
  rfl

/-- An embedding of simplicial categories induces a monomorphism of simplicial nerves. -/
theorem mono_simplicialNerveMap {D : Type u} [Category.{v} D] [SimplicialCategory D]
    {C : Type u} [Category.{v} C] [SimplicialCategory C] (I : EnrichedFunctor SSet.{v} D C)
    [∀ a b, Mono (I.map a b)] (hI : Function.Injective I.obj) : Mono (simplicialNerveMap I) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun n ↦ (mono_iff_injective _).2 fun F G h ↦ comp_injective I hI ?_
  rwa [simplicialNerveMap_app, simplicialNerveMap_app] at h

end CategoryTheory.SimplicialNerve

end
