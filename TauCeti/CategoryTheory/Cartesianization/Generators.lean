/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Cartesianization.Basic
import Mathlib.Order.Minimal

/-!
# Generators of maps in an exact diagram

For a finite poset, an inclusion of nonempty upper sets can be factored by
removing one minimal element at a time. In an exact diagram each such step
is a base change of the map from a principal upper set to its strict part.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.19.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Cartesianization

variable {P : Type u} [PartialOrder P] [OrderTop P]

namespace Shape

/-- The upper set of points strictly greater than a given nonmaximal point. -/
def strict (x : P) (hx : x ≠ ⊤) : Shape P :=
  ⟨UpperSet.Ioi x, UpperSet.le_Ici.mpr (UpperSet.mem_Ioi_iff.mpr (lt_top_iff_ne_top.mpr hx))⟩

/-- Removing the generating point gives the strict upper set. -/
lemma principal_le_strict (x : P) (hx : x ≠ ⊤) : principal P x ≤ strict x hx :=
  UpperSet.Ici_le_Ioi x

end Shape

open Shape

variable {C : Type v} [Category.{w} C] {G : Shape P ⥤ C}

/-- In an exact square, the map from the meet to one vertex is the base change
of the map from the other vertex to the join. -/
lemma IsExact.map_of_exact_square_against (h : IsExact G) (E E' : MorphismProperty C)
    [E.IsStableUnderBaseChangeAgainst E'] {U W A B : Shape P} (hUW : U ≤ W) (hAB : A ≤ B)
    (hWB : W ≤ B) (hU : A ⊓ W = U) (hB : A ⊔ W = B) (he : E (G.map (homOfLE hAB)))
    (he' : E' (G.map (homOfLE hWB))) : E (G.map (homOfLE hUW)) := by
  subst U B
  have := MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong
    (P := E) _ he'
  exact MorphismProperty.IsStableUnderBaseChangeAlong.of_isPullback (h A W) he

/-- In an exact square, a class stable under base change contains the map from the meet if it
contains the opposite map to the join. -/
lemma IsExact.map_of_exact_square (h : IsExact G) (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] {U W A B : Shape P} (hUW : U ≤ W) (hAB : A ≤ B)
    (hU : A ⊓ W = U) (hB : A ⊔ W = B) (he : E (G.map (homOfLE hAB))) :
    E (G.map (homOfLE hUW)) :=
  h.map_of_exact_square_against E ⊤ hUW hAB (hB ▸ le_sup_right) hU hB he trivial

/-- A class stable under composition contains the map from `U` to `V` if it contains the maps
omitting one point at a time. When `x` is omitted from `principal P x ⊓ W`, the remaining
upper set `W` meets the principal one in the points strictly above `x`. -/
theorem map_of_steps [Finite P] (G : Shape P ⥤ C) (E : MorphismProperty C)
    [E.IsMultiplicative] {U V : Shape P} (hUV : U ≤ V)
    (hw : ∀ x, x ∈ U.val → x ∉ V.val → ∀ (hx : x ≠ ⊤) (W : Shape P),
      principal P x ⊔ W = strict x hx →
        E (G.map (homOfLE (inf_le_right : principal P x ⊓ W ≤ W)))) :
    E (G.map (homOfLE hUV)) := by
  induction U using WellFoundedGT.induction with
  | ind U ih =>
    rcases hUV.eq_or_lt with rfl | hlt
    · change E (G.map (𝟙 U))
      rw [G.map_id]
      exact E.id_mem _
    obtain ⟨x, ⟨hx, hx'⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
      (fun x ↦ x ∈ U.val ∧ x ∉ V.val) (Set.exists_of_ssubset hlt)
    have hxt : x ≠ ⊤ := by rintro rfl; exact hx' (top_mem V)
    have hn {y} (hyx : y ≤ x) : y ∉ V.val := fun hy ↦ hx' (V.val.upper hyx hy)
    let W : Shape P := ⟨U.val.erase x, UpperSet.le_Ici.mpr
      ⟨top_mem U, (lt_top_iff_ne_top.mpr hxt).not_ge⟩⟩
    have huw : U < W := UpperSet.lt_erase.mpr hx
    have hwv : W ≤ V := fun _ hy ↦ ⟨hUV hy, fun hyx ↦ hn hyx hy⟩
    have hu : principal P x ⊓ W = U := Subtype.ext
      (UpperSet.Ici_inf_erase hx fun y hy hyx ↦ hyx.antisymm (hmin ⟨hy, hn hyx⟩ hyx))
    have hs : principal P x ⊔ W = strict x hxt := by
      refine Subtype.ext (SetLike.ext fun y ↦ ?_)
      exact ⟨fun hy ↦ lt_of_le_not_ge hy.1 hy.2.2,
        fun hy ↦ ⟨hy.le, U.val.upper hy.le hx, hy.not_ge⟩⟩
    have hstep := hw x hx hx' hxt W hs
    rw [← homOfLE_comp huw.le hwv, G.map_comp]
    refine E.comp_mem _ _ ?_ (ih W huw hwv fun y hy ↦ hw y hy.1)
    have aux : ∀ (A : Shape P) (hA : A ≤ W), U = A → E (G.map (homOfLE hA)) →
        E (G.map (homOfLE huw.le)) := by
      rintro A hA rfl h
      exact h
    exact aux _ _ hu.symm hstep

/-- In an exact diagram, a class stable under composition and base change
contains the map from `U` to `V` if it contains the generators for the points
of `U` omitted from `V`. -/
theorem IsExact.map_of_generators [Finite P] (h : IsExact G) (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] [E.IsMultiplicative] {U V : Shape P} (hUV : U ≤ V)
    (hw : ∀ x, x ∈ U.val → x ∉ V.val → ∀ hx : x ≠ ⊤,
      E (G.map (homOfLE (principal_le_strict x hx)))) :
    E (G.map (homOfLE hUV)) :=
  map_of_steps G E hUV fun x hx hn hxt _ hs ↦
    h.map_of_exact_square E inf_le_right (principal_le_strict x hxt) rfl hs (hw x hx hn hxt)

end CategoryTheory.Cartesianization
