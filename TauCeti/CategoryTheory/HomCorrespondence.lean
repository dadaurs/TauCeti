/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.NatIso

/-!
# Natural correspondences between morphisms out of two objects

Let `E : B ⥤ C` and `F : B ⥤ D` be functors. We consider relations between morphisms `c ⟶ E x` and
morphisms `d ⟶ F x`, natural in `x`, such that each morphism is related to some other one and the
morphism `c ⟶ E x` is determined by the morphism `d ⟶ F x`. Such correspondences replace natural
bijections where one of the two sides is only known up to a choice, for example for homotopy classes
of edges in quasicategories.

The main result is descent along a functor `P : L ⥤ B` for which the morphisms of `B` are
represented by cospans in `L` whose second leg is inverted by `P`.

## Main definitions and results

* `CategoryTheory.HomCorrespondence E F c d`: natural correspondences.
* `CategoryTheory.HomCorrespondence.ofIso`: transport along isomorphisms of functors.
* `CategoryTheory.HomCorrespondence.precomp`: restriction along a functor.
* `CategoryTheory.HomCorrespondence.descend`: descent along a functor.
* `CategoryTheory.HomCorrespondence.exists_comp_eq`: factorizations of morphisms `d ⟶ F x` give
  factorizations of morphisms `c ⟶ E x`.
-/

public section

namespace CategoryTheory

variable {A B C D L : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* L]

/-- A natural correspondence between the morphisms `c ⟶ E x` and the morphisms `d ⟶ F x`, in which
the first morphism is determined by the second one. -/
structure HomCorrespondence (E : B ⥤ C) (F : B ⥤ D) (c : C) (d : D) where
  /-- The relation between morphisms. -/
  Rel (x : B) : (c ⟶ E.obj x) → (d ⟶ F.obj x) → Prop
  exists_right {x : B} (φ : c ⟶ E.obj x) : ∃ α, Rel x φ α
  exists_left {x : B} (α : d ⟶ F.obj x) : ∃ φ, Rel x φ α
  left_eq {x : B} {φ φ' : c ⟶ E.obj x} {α : d ⟶ F.obj x} : Rel x φ α → Rel x φ' α → φ = φ'
  map {x y : B} (f : x ⟶ y) {φ : c ⟶ E.obj x} {α : d ⟶ F.obj x} :
    Rel x φ α → Rel y (φ ≫ E.map f) (α ≫ F.map f)

namespace HomCorrespondence

variable {E E' : B ⥤ C} {F F' : B ⥤ D} {c : C} {d : D}

/-- Transport of a natural correspondence along isomorphisms of functors. -/
def ofIso (H : HomCorrespondence E F c d) (e : E ≅ E') (e' : F ≅ F') :
    HomCorrespondence E' F' c d where
  Rel x φ α := H.Rel x (φ ≫ e.inv.app x) (α ≫ e'.inv.app x)
  exists_right {x} φ := by
    obtain ⟨α, hα⟩ := H.exists_right (φ ≫ e.inv.app x)
    exact ⟨α ≫ e'.hom.app x, by simpa using hα⟩
  exists_left {x} α := by
    obtain ⟨φ, hφ⟩ := H.exists_left (α ≫ e'.inv.app x)
    exact ⟨φ ≫ e.hom.app x, by simpa using hφ⟩
  left_eq h h' := (cancel_mono _).1 (H.left_eq h h')
  map f _ _ h := by simpa using H.map f h

/-- Restriction of a natural correspondence along a functor. -/
def precomp (H : HomCorrespondence E F c d) (G : A ⥤ B) :
    HomCorrespondence (G ⋙ E) (G ⋙ F) c d where
  Rel x := H.Rel (G.obj x)
  exists_right := H.exists_right
  exists_left := H.exists_left
  left_eq := H.left_eq
  map f := H.map (G.map f)

private lemma comp_map_eq (G : B ⥤ C) {x x' y y' z : B} {f : x ⟶ y} (i : x' ≅ x) {j : y ⟶ y'}
    {u : x' ⟶ z} {v : y' ⟶ z} (h : (i.hom ≫ f ≫ j) ≫ v = u) (β : c ⟶ G.obj x) :
    ((β ≫ G.map f) ≫ G.map j) ≫ G.map v = (β ≫ G.map i.inv) ≫ G.map u := by
  rw [← h]
  simp [← Functor.map_comp]

/-- **Descent of natural correspondences.** Let `P : L ⥤ B` be a functor with preimages `s x` of the
objects `x` of `B`, such that each morphism `P (s x) ⟶ P (s y)` is the composite of the image of a
morphism `s x ⟶ z` with the inverse of the image of a morphism `s y ⟶ z`. Then natural
correspondences on `L` descend to `B`. -/
noncomputable def descend (P : L ⥤ B) (H : HomCorrespondence (P ⋙ E) (P ⋙ F) c d) (s : B → L)
    (i : ∀ x, P.obj (s x) ≅ x)
    (h : ∀ {x y : B} (f : P.obj (s x) ⟶ P.obj (s y)),
      ∃ (z : L) (u : s x ⟶ z) (v : s y ⟶ z), IsIso (P.map v) ∧ f ≫ P.map v = P.map u) :
    HomCorrespondence E F c d where
  Rel x φ α := H.Rel (s x) (φ ≫ E.map (i x).inv) (α ≫ F.map (i x).inv)
  exists_right {x} φ := by
    obtain ⟨α, hα⟩ := H.exists_right (x := s x) (φ ≫ E.map (i x).inv)
    exact ⟨α ≫ F.map (i x).hom, by simpa [← Functor.map_comp] using hα⟩
  exists_left {x} α := by
    obtain ⟨φ, hφ⟩ := H.exists_left (x := s x) (α ≫ F.map (i x).inv)
    exact ⟨φ ≫ E.map (i x).hom, by simpa [← Functor.map_comp] using hφ⟩
  left_eq h h' := (cancel_mono _).1 (H.left_eq h h')
  map {x y} f φ α hφ := by
    obtain ⟨z, u, v, hv, huv⟩ := h ((i x).hom ≫ f ≫ (i y).inv)
    obtain ⟨ψ, hψ⟩ := H.exists_left (x := s y) ((α ≫ F.map f) ≫ F.map (i y).inv)
    have h₁ := H.map u hφ
    have h₂ := H.map v hψ
    simp only [Functor.comp_map] at h₁ h₂
    rw [comp_map_eq F (i x) huv α] at h₂
    have h₃ := (H.left_eq h₂ h₁).trans (comp_map_eq E (i x) huv φ).symm
    rwa [← (cancel_mono (E.map (P.map v))).1 h₃]

/-- If every morphism `d ⟶ F y` factors through one of the morphisms `F (f j)`, then every morphism
`c ⟶ E y` factors through one of the morphisms `E (f j)`. -/
theorem exists_comp_eq (H : HomCorrespondence E F c d) {J : Type*} {x : J → B} {y : B}
    (f : ∀ j, x j ⟶ y) (h : ∀ α : d ⟶ F.obj y, ∃ (j : J) (β : d ⟶ F.obj (x j)),
      β ≫ F.map (f j) = α) (φ : c ⟶ E.obj y) :
    ∃ (j : J) (ψ : c ⟶ E.obj (x j)), ψ ≫ E.map (f j) = φ := by
  obtain ⟨α, hα⟩ := H.exists_right φ
  obtain ⟨j, β, rfl⟩ := h α
  obtain ⟨ψ, hψ⟩ := H.exists_left β
  exact ⟨j, ψ, H.left_eq (H.map (f j) hψ) hα⟩

end HomCorrespondence

end CategoryTheory

end
