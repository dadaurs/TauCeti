/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Enriched functors determined by a natural monomorphism

Let `J : A ⟶ S` and `J' : B ⟶ S` be `V`-enriched functors to an enriched ordinary category, with
`J'` monic on hom objects. Suppose given a map `Φ` from the objects of `A` to those of `B` and
morphisms `i a : J' (Φ a) ⟶ J a` such that postcomposition with each `i a` is monic on hom objects.
A family of maps of hom objects `(a ⟶[V] b) ⟶ (Φ a ⟶[V] Φ b)` for which `i` is natural is then
automatically compatible with identities and composition, so it defines an enriched functor
`CategoryTheory.EnrichedFunctor.ofMono`.

The basic example takes a category to a full subcategory of it.
-/

public section

open CategoryTheory MonoidalCategory

universe w v v₁ u u₁ u₂

namespace CategoryTheory

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

section

variable {S : Type u} [Category.{v₁} S] [EnrichedOrdinaryCategory V S]

variable (V) in
/-- Postcomposing the first factor with `g` and then composing is the same as precomposing the
second factor with `g` and then composing. -/
@[reassoc]
lemma eHomWhiskerLeft_whiskerRight_eComp {X Y Y' Z : S} (g : Y ⟶ Y') :
    eHomWhiskerLeft V X g ▷ (Y' ⟶[V] Z) ≫ eComp V X Y' Z =
      (X ⟶[V] Y) ◁ eHomWhiskerRight V g Z ≫ eComp V X Y Z := by
  dsimp only [eHomWhiskerLeft, eHomWhiskerRight]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← e_assoc]
  monoidal

variable (V) in
@[reassoc]
lemma eId_eHomWhiskerLeft {X Y : S} (g : X ⟶ Y) :
    eId V X ≫ eHomWhiskerLeft V X g = eHomEquiv V g := by
  rw [← eHomEquiv_id, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc, ← unitors_inv_equal, ← eHomEquiv_comp, Category.id_comp]

variable (V) in
@[reassoc]
lemma eId_eHomWhiskerRight {X Y : S} (g : X ⟶ Y) :
    eId V Y ≫ eHomWhiskerRight V g Y = eHomEquiv V g := by
  rw [← eHomEquiv_id, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    ← tensorHom_def'_assoc, ← eHomEquiv_comp, Category.comp_id]

end

namespace EnrichedFunctor

variable {A : Type u₁} {B : Type u₂} {S : Type u} [EnrichedCategory V A] [EnrichedCategory V B]
  [Category.{v₁} S] [EnrichedOrdinaryCategory V S]

/-- The enriched functor given on hom objects by maps `φ a b` for which a family of monomorphisms
`i a : J' (Φ a) ⟶ J a` is natural. -/
@[expose, simps]
def ofMono (J : EnrichedFunctor V A S) (J' : EnrichedFunctor V B S) [∀ a b, Mono (J'.map a b)]
    (Φ : A → B) (i : ∀ a, J'.obj (Φ a) ⟶ J.obj a)
    (hi : ∀ (K : S) (a : A), Mono (eHomWhiskerLeft V K (i a)))
    (φ : ∀ a b, (a ⟶[V] b) ⟶ (Φ a ⟶[V] Φ b))
    (hφ : ∀ a b, φ a b ≫ J'.map _ _ ≫ eHomWhiskerLeft V _ (i b) =
      J.map a b ≫ eHomWhiskerRight V (i a) _) : EnrichedFunctor V A B where
  obj := Φ
  map := φ
  map_id a := by
    rw [← cancel_mono (J'.map _ _), ← cancel_mono (eHomWhiskerLeft V _ (i a)), Category.assoc,
      Category.assoc, hφ, J.map_id_assoc, J'.map_id, eId_eHomWhiskerRight, eId_eHomWhiskerLeft]
  map_comp a b c := by
    rw [← cancel_mono (J'.map _ _), ← cancel_mono (eHomWhiskerLeft V _ (i c))]
    simp only [Category.assoc]
    rw [hφ, J.map_comp_assoc, J'.map_comp_assoc, eComp_eHomWhiskerRight, eComp_eHomWhiskerLeft,
      tensorHom_comp_whiskerRight_assoc, ← hφ a b, ← Category.assoc (φ a b),
      ← tensorHom_comp_whiskerRight_assoc, eHomWhiskerLeft_whiskerRight_eComp,
      tensorHom_comp_whiskerLeft_assoc, ← hφ b c, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_whiskerLeft_assoc, Category.assoc]

end EnrichedFunctor

end CategoryTheory
