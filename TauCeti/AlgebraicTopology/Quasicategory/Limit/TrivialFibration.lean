/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Span

/-!
# Colimits and trivial fibrations

A trivial fibration `f : X ⟶ Y` of simplicial sets creates colimit cocones: a cocone in `X` is a
colimit cocone exactly when its image in `Y` is (`SSet.coslice.isColimit_map_iff_of_rlp`). Hence `X`
has colimits of size `w` exactly when `Y` does (`SSet.hasColimitsOfSize_iff_of_rlp`), and a map
`g : Y ⟶ Z` preserves them exactly when `f ≫ g` does
(`SSet.preservesColimitsOfSize_comp_iff_of_rlp`).

This holds because the map of coslices induced by a trivial fibration is a trivial fibration.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.13.
-/

public section

universe w u

open CategoryTheory MorphismProperty Simplicial Opposite

namespace SSet

/-- Trivial fibrations preserve and reflect colimit cocones. -/
theorem coslice.isColimit_map_iff_of_rlp {X Y K : SSet.{u}} {f : X ⟶ Y}
    (hf : (monomorphisms SSet.{u}).rlp f) {q : K ⟶ X} {r : K ⟶ Y} (h : 𝟙 K ≫ q ≫ f = r)
    (c : (coslice q) _⦋0⦌) : IsColimit r ((map (𝟙 K) f h).app _ c) ↔ IsColimit q c := by
  rw [isColimit_iff, isColimit_iff]
  exact isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_map_of_rlp_monomorphisms q f hf h) c

variable {X Y Z : SSet.{max w u}} {f : X ⟶ Y}

/-- The source of a trivial fibration has colimits of size `w` exactly when the target does. -/
theorem hasColimitsOfSize_iff_of_rlp (hf : (monomorphisms SSet.{max w u}).rlp f) :
    HasColimitsOfSize.{w, u} X ↔ HasColimitsOfSize.{w, u} Y := by
  refine ⟨fun _ ↦ ⟨fun K q ↦ ?_⟩, fun _ ↦ ⟨fun K q ↦ ?_⟩⟩
  · have := isSplitEpi_of_rlp_monomorphisms hf
    obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit (q ≫ section_ f)
    exact ⟨_, (coslice.isColimit_map_iff_of_rlp hf (by simp) c).2 hc⟩
  · obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit (q ≫ f)
    obtain ⟨d, rfl⟩ := exists_app_eq_of_rlp
      (coslice.rlp_map_of_rlp_monomorphisms q f hf (Category.id_comp _)) c
    exact ⟨d, (coslice.isColimit_map_iff_of_rlp hf (Category.id_comp _) d).1 hc⟩

/-- Trivial fibrations preserve colimits. -/
theorem PreservesColimitsOfSize.of_rlp (hf : (monomorphisms SSet.{max w u}).rlp f) :
    PreservesColimitsOfSize.{w, u} f where
  isColimit_map _ _ _ h c hc := (coslice.isColimit_map_iff_of_rlp hf h c).2 hc

/-- Precomposition with a trivial fibration does not affect the preservation of colimits. -/
theorem preservesColimitsOfSize_comp_iff_of_rlp (hf : (monomorphisms SSet.{max w u}).rlp f)
    (g : Y ⟶ Z) :
    PreservesColimitsOfSize.{w, u} (f ≫ g) ↔ PreservesColimitsOfSize.{w, u} g := by
  refine ⟨fun _ ↦ ⟨fun K q r h c hc ↦ ?_⟩, fun _ ↦ ?_⟩
  · have := isSplitEpi_of_rlp_monomorphisms hf
    have hq : 𝟙 _ ≫ (q ≫ section_ f) ≫ f = q := by simp
    obtain ⟨d, rfl⟩ := exists_app_eq_of_rlp
      (coslice.rlp_map_of_rlp_monomorphisms (q ≫ section_ f) f hf hq) c
    have hr : 𝟙 _ ≫ (q ≫ section_ f) ≫ f ≫ g = r := by simpa using h
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_comp]
    simpa using PreservesColimitsOfSize.isColimit_map hr
      ((coslice.isColimit_map_iff_of_rlp hf hq d).1 hc)
  · have := PreservesColimitsOfSize.of_rlp.{w, u} hf
    exact .comp f g

end SSet
