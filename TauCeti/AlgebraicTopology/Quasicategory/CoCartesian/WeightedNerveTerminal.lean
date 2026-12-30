/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberTerminal
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve

/-!
# The section of terminal objects of a diagram of quasicategories

Let `Φ` be a diagram of quasicategories which have terminal objects. Then the unstraightening
`weightedNerve Φ` has a section whose values are the terminal objects, and this section is
coCartesian over the morphisms along which `Φ` preserves terminal objects.

## Main results

* `CategoryTheory.Functor.weightedNerve.exists_section_isTerminalVertex`
* `CategoryTheory.Functor.weightedNerve.isCoCartesian_of_isTerminalVertex`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.9.
-/

public section

universe u v

open CategoryTheory Simplicial SSet Opposite

namespace CategoryTheory.Functor.weightedNerve

variable {B : Type u} [Category.{v} B] (Φ : B ⥤ SSet.{max u v}) [∀ b, Quasicategory (Φ.obj b)]

/-- A diagram of quasicategories with terminal objects has a section of terminal objects. -/
theorem exists_section_isTerminalVertex (h : ∀ b, ∃ x, (Φ.obj b).IsTerminalVertex x) :
    ∃ s : nerve B ⟶ weightedNerve Φ, s ≫ π Φ = 𝟙 _ ∧
      (∀ k, IsTerminalVertexOver (π Φ) (s.app (op ⦋0⦌) k)) ∧
      ∀ b, ∃ x, (Φ.obj b).IsTerminalVertex x ∧
        s.app _ (nerveEquiv.symm b) = (ι Φ b).app _ x := by
  obtain ⟨s, hs, hs'⟩ := exists_section_of_exists_isTerminalVertex (p := π Φ) (𝟙 _) fun k ↦ by
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨x, hx⟩ := h b
    exact ⟨(fiberIso Φ b).inv.app _ x, sorry⟩
  refine ⟨s, hs, hs', fun b ↦ ?_⟩
  sorry

variable {Φ}

/-- An edge between terminal objects of the fibres is coCartesian if the transport preserves
terminal objects. -/
theorem isCoCartesian_of_isTerminalVertex {b b' : B} (f : b ⟶ b') {x : (Φ.obj b) _⦋0⦌}
    {y : (Φ.obj b') _⦋0⦌} (hx : (Φ.obj b').IsTerminalVertex ((Φ.map f).app _ x))
    (hy : (Φ.obj b').IsTerminalVertex y)
    (e : (weightedNerve Φ).Edge ((ι Φ b).app _ x) ((ι Φ b').app _ y))
    (he : (e.map (π Φ)).edge = (nerve.edgeMk f).edge) : e.IsCoCartesian (π Φ) := by
  obtain ⟨⟨f', e'⟩, rfl⟩ := edgeEquiv.symm.surjective e
  sorry

end CategoryTheory.Functor.weightedNerve

end
