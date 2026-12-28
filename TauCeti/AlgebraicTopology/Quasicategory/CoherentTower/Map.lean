/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Sequence

/-!
# Maps of coherent inverse sequences

A strictly commuting family of simplicial maps induces a map on coherent towers.
It acts on the coherent comparisons by postcomposition, so that the induced map is
functorial on the nose.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet.SectionDiagram

variable {X Y Z : ℕ → SSet.{u}} {R : ∀ n, X (n + 1) ⟶ X n}
  {S : ∀ n, Y (n + 1) ⟶ Y n} {T : ∀ n, Z (n + 1) ⟶ Z n}

/-- A map of inverse sequences induces a map of their coherent towers. -/
noncomputable def mapOmega (F : ∀ n, X n ⟶ Y n)
    (h : ∀ n, F (n + 1) ≫ S n = R n ≫ F n) :
    (omega X R).sections ⟶ (omega Y S).sections :=
  Family.lift
    { obj := fun n ↦ (omega X R).ev n ≫ F n
      path := fun n ↦ (omega X R).step n ≫ (ihom coherentIso).map (F n)
      source := fun n ↦ by
        change (_ ≫ _) ≫ evalAt _ (Y n) = _
        erw [Category.assoc, ihom_map_evalAt]
        exact (omega X R).step_source_assoc n (F n)
      target := fun n ↦ by
        change (_ ≫ _) ≫ evalAt _ (Y n) = ((omega X R).ev (n + 1) ≫ F (n + 1)) ≫ S n
        erw [Category.assoc, ihom_map_evalAt, Category.assoc _ (F _), h]
        exact (omega X R).step_target_assoc n (F n) }

@[reassoc (attr := simp)]
lemma mapOmega_ev (F : ∀ n, X n ⟶ Y n) (h : ∀ n, F (n + 1) ≫ S n = R n ≫ F n)
    (n : ℕ) :
    mapOmega F h ≫ (omega Y S).ev n = (omega X R).ev n ≫ F n :=
  Family.lift_ev _ n

@[reassoc (attr := simp)]
lemma mapOmega_step (F : ∀ n, X n ⟶ Y n) (h : ∀ n, F (n + 1) ≫ S n = R n ≫ F n)
    (n : ℕ) :
    mapOmega F h ≫ (omega Y S).step n =
      (omega X R).step n ≫ (ihom coherentIso).map (F n) :=
  Family.lift_step _ n

@[simp]
lemma mapOmega_id (R : ∀ n, X (n + 1) ⟶ X n) :
    mapOmega (R := R) (S := R) (fun n ↦ 𝟙 (X n)) (by simp) = 𝟙 _ := by
  apply hom_ext
  · intro n
    rw [mapOmega_ev, Category.id_comp]
    exact Category.comp_id _
  · intro n
    rw [mapOmega_step, Category.id_comp]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

@[reassoc (attr := simp)]
lemma mapOmega_comp (F : ∀ n, X n ⟶ Y n) (h : ∀ n, F (n + 1) ≫ S n = R n ≫ F n)
    (G : ∀ n, Y n ⟶ Z n) (k : ∀ n, G (n + 1) ≫ T n = S n ≫ G n) :
    mapOmega F h ≫ mapOmega G k =
      mapOmega (R := R) (S := T) (fun n ↦ F n ≫ G n) (by
        intro n
        rw [Category.assoc, k, ← Category.assoc, h, Category.assoc]) := by
  apply hom_ext
  · intro n
    rw [Category.assoc, mapOmega_ev, mapOmega_ev]
    exact mapOmega_ev_assoc F h n (G n)
  · intro n
    rw [Category.assoc, mapOmega_step, mapOmega_step]
    erw [CategoryTheory.Functor.map_comp]
    exact mapOmega_step_assoc F h n ((ihom coherentIso).map (G n))

end SSet.SectionDiagram
