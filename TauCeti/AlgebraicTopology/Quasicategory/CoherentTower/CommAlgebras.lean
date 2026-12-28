/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Limit
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Map
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Realization
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras

/-!
# Coherent inverse sequences of commutative algebra objects

For each level, take the quasicategory of commutative algebra objects of a given
infinity-operad. Given transition functors on those quasicategories, assemble the tower
and characterize when a sequence of functors into its levels can be realized by a functor
into the tower. In the special case where transitions are induced by maps of operads,
forgetting the algebra structures gives a map to the corresponding tower of colors.

The general construction takes the transitions as input. In particular, applying it to
Scholze's Definition 6.1 requires separate constructions of the monoidal higher presentable
categories and the functors taking endomorphisms of their units.
-/

public section

universe u

open CategoryTheory Limits MonoidalClosed Simplicial TauCeti

namespace SSet.InfinityOperad

open SectionDiagram

variable {Y : ℕ → SSet.{u}} (q : ∀ n, Y n ⟶ nerve FinPointed.{u})

/-- A tower whose levels are commutative algebra objects of the given operads. -/
abbrev commAlgebraSequence
    (R : ∀ n, (commAlgebras (q (n + 1)) : SSet) ⟶ commAlgebras (q n)) :=
  omega (fun n ↦ (commAlgebras (q n) : SSet)) R

namespace commAlgebraSequence

variable (R : ∀ n, (commAlgebras (q (n + 1)) : SSet) ⟶ commAlgebras (q n))

/-- The levels are quasicategories as soon as the structure maps are inner fibrations. -/
theorem quasicategory_obj [∀ n, InnerFibration (q n)] (n : ℕ) :
    Quasicategory ((commAlgebraSequence q R).obj n) :=
  @functorsOver.quasicategory _ _ _ (𝟙 _) (𝟙 _) (q n)
    (@ihomOver.quasicategory _ _ _ (q n) (𝟙 _) (inferInstanceAs (InnerFibration (q n))))

instance quasicategory [∀ n, InnerFibration (q n)] :
    Quasicategory (commAlgebraSequence q R).sections := by
  have := quasicategory_obj q R
  exact SectionDiagram.instQuasicategorySectionsOfObj (commAlgebraSequence q R)

/-- The condition on the functors at each level is the existence of natural equivalences
with their one-step restrictions. -/
theorem exists_lift_iff [∀ n, InnerFibration (q n)] {K : SSet.{u}}
    (x : ∀ n, K ⟶ (commAlgebras (q n) : SSet)) :
    (∃ f : K ⟶ (commAlgebraSequence q R).sections,
      ∀ n, f ≫ (commAlgebraSequence q R).ev n = x n) ↔
    ∀ n, ∃ α : Edge ((ihomObj₀Equiv K _).symm (x n))
      ((ihomObj₀Equiv K _).symm (x (n + 1) ≫ R n)), α.IsEquivalence := by
  have := quasicategory_obj q R
  exact SectionDiagram.exists_lift_iff (commAlgebraSequence q R) x

variable (F : ∀ n, Hom (q (n + 1)) (q n))

/-- Inverse sequence induced by the maps on the colors. -/
abbrev colors := omega (fun n ↦ (fiber (q n) (FinPointed.mk 1).vertex : SSet))
  (fun n ↦ (F n).underlying)

/-- Forget algebra structures, including on the coherent comparison maps. -/
noncomputable def forget :
    (commAlgebraSequence q (fun n ↦ functors.map (𝟙 _) (F n))).sections ⟶
      (colors q F).sections :=
  mapOmega (fun n ↦ commAlgebras.forget (q n)) (fun n ↦ (commAlgebras.map_forget (F n)).symm)

@[reassoc (attr := simp)]
lemma forget_ev (n : ℕ) :
    forget q F ≫ (colors q F).ev n =
      (commAlgebraSequence q (fun i ↦ functors.map (𝟙 _) (F i))).ev n ≫
        commAlgebras.forget (q n) :=
  mapOmega_ev _ _ n

@[reassoc (attr := simp)]
lemma forget_step (n : ℕ) :
    forget q F ≫ (colors q F).step n =
      (commAlgebraSequence q (fun i ↦ functors.map (𝟙 _) (F i))).step n ≫
        (ihom coherentIso).map (commAlgebras.forget (q n)) :=
  mapOmega_step _ _ n

end commAlgebraSequence

end SSet.InfinityOperad
