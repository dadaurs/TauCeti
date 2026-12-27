/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Generators
public import TauCeti.CategoryTheory.Cartesianization.Projection
import Mathlib.Order.Cover

/-!
# Axis markings on cartesianizations

In an exact diagram over the upper sets of a finite grid, a marking on horizontal
principal arrows extends to all arrows whose projections have constant first
coordinate. The analogous result holds for the other axis. For each removed point
we first move to a neighbour on the marked axis. The map from the strict upper
set to this neighbour is a base change of another marked arrow, so cancellation
gives the required marking of the generator.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Notation 5.25 and Lemma 5.27.
-/

universe u v w w'

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} {R : Type v} {C : Type w} [Category.{w'} C]

/-- If the second coordinate can increase, the strict upper set is the union of two
principal upper sets, with a horizontal step on each side of the associated square.
At the top of the first coordinate the two principal upper sets coincide. -/
private lemma strict_decomposition [LinearOrder P] [OrderTop P] [Finite P]
    [LinearOrder R] [OrderTop R] [Finite R] (x : P × R) (hx : x.2 ≠ ⊤) :
    ∃ y z : P × R, x ≤ y ∧ x.1 = y.1 ∧ z.1 = (z ⊔ y).1 ∧ y.2 = (z ⊔ y).2 ∧
      ∀ t, x < t ↔ z ≤ t ∨ y ≤ t := by
  obtain ⟨j, hj⟩ := exists_covBy_of_wellFoundedLT (mt isMax_iff_eq_top.mp hx)
  by_cases h : x.1 = ⊤
  · refine ⟨(x.1, j), (x.1, j), ⟨le_rfl, hj.le⟩, rfl, by rw [sup_idem], by rw [sup_idem],
      fun t ↦ ?_⟩
    rw [or_self, Prod.lt_iff]
    exact ⟨fun ht ↦ ht.elim (fun hi ↦ (hi.1.not_ge (h ▸ le_top)).elim)
      (fun h' ↦ ⟨h'.1, hj.ge_of_gt h'.2⟩), fun ht ↦ Or.inr ⟨ht.1, hj.lt.trans_le ht.2⟩⟩
  obtain ⟨i, hi⟩ := exists_covBy_of_wellFoundedLT (mt isMax_iff_eq_top.mp h)
  refine ⟨(x.1, j), (i, x.2), ⟨le_rfl, hj.le⟩, rfl, (sup_eq_left.mpr hi.le).symm,
    (sup_eq_right.mpr hj.le).symm, fun t ↦ ?_⟩
  rw [Prod.lt_iff]
  exact or_congr (and_congr_left' ⟨hi.ge_of_gt, hi.lt.trans_le⟩)
    (and_congr_right' ⟨hj.ge_of_gt, hj.lt.trans_le⟩)

private lemma marked_generator {S : Type u} [SemilatticeSup S] [OrderTop S]
    {G : Shape S ⥤ C} (h : IsExact G) (E E' : MorphismProperty C)
    [E.IsStableUnderBaseChangeAgainst E']
    (hcancel : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q))
    {x y z : S} (hx : x ≠ ⊤) (hxy : x ≤ y) (hs : ∀ t, x < t ↔ z ≤ t ∨ y ≤ t)
    (hy : E (G.map (homOfLE ((principal S).monotone hxy))))
    (hz : E (G.map (homOfLE ((principal S).monotone (show z ≤ z ⊔ y from le_sup_left)))))
    (hz' : E' (G.map (homOfLE ((principal S).monotone (show y ≤ z ⊔ y from le_sup_right))))) :
    E (G.map (homOfLE (principal_le_strict x hx))) := by
  have he : principal S z ⊓ principal S y = strict x hx :=
    Subtype.ext (SetLike.ext fun t ↦ (hs t).symm)
  have hsy : strict x hx ≤ principal S y := he ▸ inf_le_right
  have hp := h.map_of_exact_square_against E E' hsy _ _ he (principal_sup z y).symm hz hz'
  apply (hcancel _ _ hp).mp
  rw [← G.map_comp, homOfLE_comp]
  exact hy

variable [LinearOrder P] [OrderTop P] [Finite P] [LinearOrder R] [OrderTop R] [Finite R]
    {G : Shape (P × R) ⥤ C} (h : IsExact G)

include h

private lemma vertical_generator (E : MorphismProperty C) [E.IsStableUnderBaseChange]
    (hcancel : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q))
    (hG : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.2 = y.2 →
      E (G.map (homOfLE ((principal _).monotone hxy))))
    (x : P × R) (hxt : x ≠ ⊤) (ha : x.1 ≠ ⊤) :
    E (G.map (homOfLE (principal_le_strict x hxt))) := by
  obtain ⟨y, z, hy, hy', hz, -, hs⟩ := strict_decomposition x.swap ha
  have hxy : x ≤ y.swap := Prod.swap_le_swap.mpr hy
  refine marked_generator h E ⊤ hcancel (z := z.swap) hxt hxy ?_ (hG hxy hy') (hG le_sup_left hz)
    trivial
  intro t
  exact Prod.swap_lt_swap.symm.trans ((hs t.swap).trans
    (or_congr Prod.swap_le_swap.symm Prod.swap_le_swap.symm))

/-- A marking of vertical principal arrows extends to every arrow whose projection
has constant second coordinate. -/
public theorem IsExact.vertical (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] [E.IsMultiplicative]
    (hcancel : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q))
    (hG : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.2 = y.2 →
      E (G.map (homOfLE ((principal _).monotone hxy))))
    {U V : Shape (P × R)} (hUV : U ≤ V) (hπ : (π _ U).2 = (π _ V).2) :
    E (G.map (homOfLE hUV)) := by
  refine h.map_of_generators E hUV fun x hx hn hxt ↦ vertical_generator h E hcancel hG x hxt ?_
  intro ha
  apply hn
  change (x.1, x.2) ∈ V.val
  rw [ha, top_mem_iff_π_snd_le, ← hπ]
  exact (π_le_of_mem hx).2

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
  refine map_of_steps G E₂ hUV fun x hx hn hxt W hW ↦ ?_
  have ha : x.2 ≠ ⊤ := by
    intro ha
    apply hn
    change (x.1, x.2) ∈ V.val
    rw [ha, mem_top_iff_π_fst_le, ← hπ]
    exact (π_le_of_mem hx).1
  obtain ⟨y, z, hy, hy', hz, hz', hs⟩ := strict_decomposition x ha
  have hgen := marked_generator h E₂ E₁ h₂ hxt hy hs (hG₂ hy hy') (hG₂ le_sup_left hz)
    (hG₁ le_sup_right hz')
  by_cases hb : x.1 = ⊤
  -- At the top of the first coordinate the base change is along a vertical arrow.
  · have hWs : W ≤ strict x hxt := hW ▸ le_sup_right
    refine h.map_of_exact_square_against E₂ E₁ inf_le_right (principal_le_strict x hxt) hWs
      rfl hW hgen (h.vertical E₁ h₁ hG₁ hWs ?_)
    refine eq_of_forall_ge_iff fun j ↦ ?_
    rw [← top_mem_iff_π_snd_le, ← top_mem_iff_π_snd_le]
    refine ⟨fun hj ↦ ?_, fun hj ↦ hWs hj⟩
    have hxj : x ≤ (⊤, j) := by
      refine ⟨le_top, le_of_not_ge fun hjx ↦ ?_⟩
      have hxW : x ∈ W.val := W.val.upper (show ((⊤, j) : P × R) ≤ x from ⟨hb.ge, hjx⟩) hj
      have : x ∈ (strict x hxt).val := by
        rw [← hW]
        exact ⟨UpperSet.mem_Ici_iff.mpr le_rfl, hxW⟩
      exact lt_irrefl x this
    rw [← hW]
    exact ⟨hxj, hj⟩
  -- Otherwise the generator lies in both classes.
  · exact (h.map_of_exact_square (E₁ ⊓ E₂) inf_le_right (principal_le_strict x hxt) rfl hW
      ⟨vertical_generator h E₁ h₁ hG₁ x hxt hb, hgen⟩).2

end CategoryTheory.Cartesianization
