/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject

/-!
# Testing compactness of a left adjoint value

For a universal arrow from `x` to `G`, the compactness comparison at its target
is the comparison at `x` for the cocone pushed forward by `G`. The latter cocone
need not be known to be a colimit. This allows detection of preservation by `G`
one generator at a time.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

variable {B C K : SSet.{u}} [Quasicategory C] {G : B ⟶ C} {x : C _⦋0⦌}
  {z : (comma G x) _⦋0⦌} {p : K ⟶ B} {q : K ⟶ C}

omit [Quasicategory C] in
private lemma commaMapCongr {L : SSet.{u}} {a : K ⟶ L} {i j : L ⟶ C}
    {u v : K ⟶ C} {hi : a ≫ i = u} {hj : a ≫ j = v} (h : i = j) :
    IsWeakHomotopyEquivalence (comma.map (b := x) a hi) ↔
      IsWeakHomotopyEquivalence (comma.map (b := x) a hj) := by
  subst i u v
  rfl

/-- A universal arrow compares mapping out of its target and mapping out of
its source for an arbitrary cocone and its image. -/
theorem IsInitialVertex.isWeakHomotopyEquivalence_comma_map_iff_map
    (hz : (comma G x).IsInitialVertex z)
    (h : 𝟙 K ≫ p ≫ G = q) (c : (coslice p) _⦋0⦌) :
    IsWeakHomotopyEquivalence
        (comma.map (b := (comma.π G x).app _ z) (join.inl K Δ[0]) (coslice.objEquiv c).property) ↔
      IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0])
        (coslice.objEquiv ((coslice.map (𝟙 K) G h).app _ c)).property) := by
  rw [comma.isWeakHomotopyEquivalence_map_iff_of_isInitialVertex G hz]
  apply commaMapCongr
  rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]

end SSet

open SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj in
/-- The value of a left adjoint is κ-compact exactly when the mapping space
out of the original vertex takes images of small κ-filtered colimit cocones
under the right adjoint to colimit cocones of spaces. -/
theorem isCardinalCompact_obj_iff (x : C.obj _⦋0⦌) (κ : Cardinal.{w})
    [SSet.HasCardinalFilteredColimits D.obj κ] :
    IsCardinalCompact (F.hom.app _ x) κ ↔
      ∀ ⦃K : SSet.{u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
        ⦃p : K ⟶ D.obj⦄ ⦃q : K ⟶ C.obj⦄ (h : 𝟙 K ≫ p ≫ G.hom = q)
        ⦃c : (coslice p) _⦋0⦌⦄, coslice.IsColimit p c →
          IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0])
            (coslice.objEquiv ((coslice.map (𝟙 K) G.hom h).app _ c)).property) := by
  obtain ⟨z, hz, he⟩ := adj.exists_isInitialVertex_comma x
  rw [← he]
  constructor
  · intro _ K _ _ p q h c hc
    exact (hz.isWeakHomotopyEquivalence_comma_map_iff_map h c).1
      (IsCardinalCompact.isWeakHomotopyEquivalence_map κ hc)
  · intro H
    refine ⟨inferInstance, ?_⟩
    intro K _ _ p c hc
    exact (hz.isWeakHomotopyEquivalence_comma_map_iff_map (Category.id_comp _) c).2
      (H _ hc)

end CategoryTheory.Bicategory.Adjunction
