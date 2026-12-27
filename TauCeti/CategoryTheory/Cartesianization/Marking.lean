/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Generators

/-!
# Axis markings on cartesianizations

In an exact diagram over the upper sets of a finite grid, a marking on horizontal
principal arrows extends to all arrows whose projections have constant first
coordinate. The analogous result holds for the other axis.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Notation 5.25 and Lemma 5.27.
-/

universe u v w w'

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} {R : Type v} {C : Type w} [Category.{w'} C] [LinearOrder P] [OrderTop P]
  [Finite P] [LinearOrder R] [OrderTop R] [Finite R] {G : Shape (P × R) ⥤ C} (h : IsExact G)

include h

/-- A marking of vertical principal arrows extends to every arrow whose projection
has constant second coordinate. -/
public theorem IsExact.vertical (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] [E.IsMultiplicative]
    (hcancel : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q))
    (hG : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.2 = y.2 →
      E (G.map (homOfLE ((principal _).monotone hxy))))
    {U V : Shape (P × R)} (hUV : U ≤ V) (hπ : (π _ U).2 = (π _ V).2) :
    E (G.map (homOfLE hUV)) := by
  exact rel_of_π_snd_eq (isCancellative_mapRel G E hcancel) (h.isStableUnderBaseChange_mapRel E)
    (fun _ _ hxy e _ ↦ hG hxy e) hUV hπ hUV

/-- A marking of horizontal principal arrows extends to every arrow whose projection
has constant first coordinate. The horizontal class need only be stable under base change
against the vertical one, provided that the common morphisms are stable under base change. -/
public theorem IsExact.horizontal (E₁ E₂ : MorphismProperty C)
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChangeAgainst E₁]
    [(E₁ ⊓ E₂).IsStableUnderBaseChange] [E₁.IsMultiplicative] [E₂.IsMultiplicative]
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (hG₁ : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.2 = y.2 →
      E₁ (G.map (homOfLE ((principal _).monotone hxy))))
    (hG₂ : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.1 = y.1 →
      E₂ (G.map (homOfLE ((principal _).monotone hxy))))
    {U V : Shape (P × R)} (hUV : U ≤ V) (hπ : (π _ U).1 = (π _ V).1) :
    E₂ (G.map (homOfLE hUV)) := by
  have h₁₂ : IsStableUnderBaseChangeAgainst (fun U V ↦ mapRel G E₁ U V ∧ mapRel G E₂ U V)
      fun _ _ ↦ True := fun U V hU _ ↦
    have := h.isStableUnderBaseChange_mapRel (E₁ ⊓ E₂) U V (fun h ↦ ⟨hU.1 h, hU.2 h⟩) trivial
    ⟨fun h ↦ (this h).1, fun h ↦ (this h).2⟩
  exact rel_of_π_fst_eq (isCancellative_mapRel G E₁ h₁) (isCancellative_mapRel G E₂ h₂)
    (h.isStableUnderBaseChange_mapRel E₁) (h.isStableUnderBaseChangeAgainst_mapRel E₂ E₁) h₁₂
    (fun _ _ hxy e _ ↦ hG₁ hxy e) (fun _ _ hxy e _ ↦ hG₂ hxy e) hUV hπ hUV

end CategoryTheory.Cartesianization
