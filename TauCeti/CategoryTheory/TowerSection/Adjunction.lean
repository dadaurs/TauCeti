/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.TowerSection.Map

/-!
# Adjunctions between categories of tower sections

When levelwise left adjoints commute with restriction, their right adjoints have
canonical comparison maps in the other direction. If these mates are invertible,
the levelwise adjunctions induce an adjunction on sections. This supplies a
compatibility criterion for towers such as those of Scholze, *Geometry and Higher
Category Theory*, Proposition 6.2.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u₁} {D : ℕ → Type u₂}
  [∀ n, Category.{v₁} (C n)] [∀ n, Category.{v₂} (D n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {S : ∀ n, D (n + 1) ⥤ D n}
  {F : ∀ n, C n ⥤ D n} {G : ∀ n, D n ⥤ C n}
  (adj : ∀ n, F n ⊣ G n) (e : ∀ n, R n ⋙ F n ≅ F (n + 1) ⋙ S n)
  (d : ∀ n, S n ⋙ G n ≅ G (n + 1) ⋙ R n)
  (h : ∀ n, mateEquiv (adj (n + 1)) (adj n) (e n).hom = (d n).inv)

/-- Levelwise adjunctions with mutually mate comparisons lift to an adjunction on sections. -/
def mapAdjunction : map F e ⊣ map G d where
  unit := (mapId R).inv ≫
    mapNatTrans (idComparison R) (compComparison F e G d) (fun n ↦ (adj n).unit) (by
      intro n A
      have p := unit_mateEquiv (adj (n + 1)) (adj n) (e n).hom A
      rw [h] at p
      simpa [idComparison] using
        congrArg (fun f ↦ f ≫ (d n).hom.app ((F (n + 1)).obj A)) p) ≫
    (mapComp F e G d).hom
  counit := (mapComp G d F e).inv ≫
    mapNatTrans (compComparison G d F e) (idComparison S) (fun n ↦ (adj n).counit) (by
      intro n A
      have p := mateEquiv_counit (adj (n + 1)) (adj n) (e n).hom A
      rw [h] at p
      simp [idComparison, ← p]) ≫
    (mapId S).hom
  left_triangle_components X := by
    apply hom_ext
    intro n
    simp
  right_triangle_components Y := by
    apply hom_ext
    intro n
    simp

@[simp]
lemma mapAdjunction_unit_app_app (X : TowerSection R) (n : ℕ) :
    ((mapAdjunction adj e d h).unit.app X).app n = (adj n).unit.app (X.obj n) := by
  simp [mapAdjunction]

@[simp]
lemma mapAdjunction_counit_app_app (Y : TowerSection S) (n : ℕ) :
    ((mapAdjunction adj e d h).counit.app Y).app n = (adj n).counit.app (Y.obj n) := by
  simp [mapAdjunction]

@[simp]
lemma mapAdjunction_homEquiv_app {X : TowerSection R} {Y : TowerSection S}
    (f : (map F e).obj X ⟶ Y) (n : ℕ) :
    ((mapAdjunction adj e d h).homEquiv X Y f).app n =
      (adj n).homEquiv (X.obj n) (Y.obj n) (f.app n) := by
  simp [Adjunction.homEquiv_unit]
  rfl

@[simp]
lemma mapAdjunction_homEquiv_symm_app {X : TowerSection R} {Y : TowerSection S}
    (f : X ⟶ (map G d).obj Y) (n : ℕ) :
    (((mapAdjunction adj e d h).homEquiv X Y).symm f).app n =
      ((adj n).homEquiv (X.obj n) (Y.obj n)).symm (f.app n) := by
  simp [Adjunction.homEquiv_counit]
  rfl

/-- If the comparisons for the left adjoints have invertible mates, their inverses
give the canonical comparisons for the right adjoints. -/
noncomputable def rightComparison
    [∀ n, IsIso (mateEquiv (adj (n + 1)) (adj n) (e n).hom)] (n : ℕ) :
    S n ⋙ G n ≅ G (n + 1) ⋙ R n :=
  (asIso (mateEquiv (adj (n + 1)) (adj n) (e n).hom)).symm

/-- The Beck–Chevalley condition ensures the comparison on sections is a left adjoint. -/
lemma isLeftAdjoint_map
    [∀ n, IsIso (mateEquiv (adj (n + 1)) (adj n) (e n).hom)] :
    (map F e).IsLeftAdjoint :=
  (mapAdjunction adj e (rightComparison adj e) (fun _ ↦ rfl)).isLeftAdjoint

/-- The canonical comparisons for the left adjoints, when the inverse comparisons
for the right adjoints have invertible mates. -/
noncomputable def leftComparison
    [∀ n, IsIso ((mateEquiv (adj (n + 1)) (adj n)).symm (d n).inv)] (n : ℕ) :
    R n ⋙ F n ≅ F (n + 1) ⋙ S n :=
  asIso ((mateEquiv (adj (n + 1)) (adj n)).symm (d n).inv)

/-- Dually, invertibility of the left mates gives a right adjoint on sections. -/
lemma isRightAdjoint_map
    [∀ n, IsIso ((mateEquiv (adj (n + 1)) (adj n)).symm (d n).inv)] :
    (map G d).IsRightAdjoint :=
  (mapAdjunction adj (leftComparison adj d) d
    (fun n ↦ (mateEquiv (adj (n + 1)) (adj n)).apply_symm_apply (d n).inv)).isRightAdjoint

end CategoryTheory.TowerSection
