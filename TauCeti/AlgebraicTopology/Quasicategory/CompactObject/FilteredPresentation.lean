/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Accessible
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.AdjointFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Final.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.EssentiallySmall

/-!
# Filtered quasicategories of compact objects

Let `C` be a `κ`-accessible quasicategory with `κ`-small colimits. We show that every object `x` of
`C` is the colimit of a diagram of `κ`-compact objects whose shape is a small `κ`-filtered
quasicategory (`SSet.IsCardinalAccessible.exists_isColimit_quasicategory`). The shape is a small
model of the quasicategory `C^κ ×_C C_{/x}` of compact objects over `x`. This is useful for
functors which are only known to preserve colimits indexed by quasicategories, for example since
the proof uses that the diagonal of the shape is final.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.2.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial

namespace SSet

variable {C : SSet.{max w u}} [C.Quasicategory] (κ : Cardinal.{w}) [IsCardinalAccessible C κ]
  [C.HasCardinalSmallColimits κ]

/-- **Compact objects over an object form a filtered quasicategory.** Every object of a
`κ`-accessible quasicategory with `κ`-small colimits is the colimit of a diagram of `κ`-compact
objects indexed by a small `κ`-filtered quasicategory. -/
theorem IsCardinalAccessible.exists_isColimit_quasicategory (x : C _⦋0⦌) :
    ∃ (K : SSet.{max w u}) (_ : K.Quasicategory) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌))
      (_ : K.IsCardinalFiltered κ) (p : K ⟶ C) (a : (coslice p) _⦋0⦌),
      (∀ k, IsCardinalCompact (p.app _ k) κ) ∧ coslice.IsColimit p a ∧
        (coslice.π p).app _ a = x := by
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have := IsCardinalAccessible.essentiallySmall_compactObjects C κ
  have : IsLocallySmall.{w} (C.compactObjects κ : SSet) := by
    rw [compactObjects_eq]
    exact isLocallySmall_fullEnhancedSubcategory.{w} C _
  obtain ⟨L, _, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u}
    (leftComma (C.compactObjects κ).ι x)
  have := hf.hasCardinalSmallColimits (κ := κ)
  have := HasCardinalSmallColimits.isCardinalFiltered (uliftFunctor.{u}.obj L) κ
  have h := (coslice.isColimit_map_iff_of_isFinal hf.isFinal
    (p := leftComma.π (C.compactObjects κ).ι x ≫ (C.compactObjects κ).ι ≫ 𝟙 C) rfl _).2
      (isColimit_pointwiseCocone_id (κ := κ) x)
  have (n : ℕ) : Small.{w} ((uliftFunctor.{u}.obj L) _⦋n⦌) :=
    inferInstanceAs (Small.{w} (ULift.{u} (L _⦋n⦌)))
  refine ⟨uliftFunctor.{u}.obj L, inferInstance, inferInstance, inferInstance, _, _, fun k ↦ ?_,
    h, ?_⟩
  · exact (mem_compactObjects_obj_zero_iff _).1
      ((f ≫ leftComma.π (C.compactObjects κ).ι x).app _ k).property
  · exact (coslice.π_app_map_app ..).trans (leftComma.π_pointwiseCocone _ _ _)

end SSet
