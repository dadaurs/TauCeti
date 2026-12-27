/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.SquareComparison
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.EdgeRelation
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ExactExtension

/-!
# Composition of comparison maps

Let `C` be a quasicategory with pullbacks and let `E` be a class of edges which contains the
equivalences and is closed under composition and base change. We show how the comparison maps of
the squares in a diagram on a partially ordered set are related when the vertices of the square
change. The main point is the following statement. Let `d ⟶ u ×_j v` be a map in `E` and let
`j ⟶ w` be a map whose diagonal is in `E`. Then the map `d ⟶ u ×_w v` is in `E`, since
`u ×_j v ⟶ u ×_w v` is a base change of the diagonal.

We obtain these statements by extending diagrams on explicit finite partially ordered sets to
exact diagrams on the lattice of upper sets.

## Main declarations

* `SSet.HasComparisonIn.of_diagonal`: composition of comparison maps.
* `SSet.HasComparisonIn.diagonal_of_isPullbackSquare`: base change of diagonals.
* `SSet.HasComparisonIn.of_le`: changing the initial vertex and one of the middle vertices.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite CategoryTheory.Cartesianization MonoidalCategory
  CategoryTheory.nerve

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

namespace comparison

/-- The points `d`, `u₀`, `v₀`, `u`, `v`, `j`, `j₁`, `j₂` and `w`, in this order. -/
private structure Nine where
  /-- The index of a point. -/
  val : Fin 9
deriving DecidableEq

namespace Nine

private instance : Fintype Nine := Fintype.ofEquiv (Fin 9) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The points above a given one. -/
private def up : Fin 9 → List (Fin 9) :=
  ![[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 3, 5, 6, 7, 8], [2, 4, 5, 6, 7, 8], [3, 6, 8], [4, 7, 8],
    [5, 6, 7, 8], [6, 8], [7, 8], [8]]

private instance : LE Nine := ⟨fun a b ↦ b.val ∈ up a.val⟩

private instance : DecidableLE Nine := fun a b ↦ inferInstanceAs (Decidable (b.val ∈ up a.val))

private instance : PartialOrder Nine where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

private instance : DecidableLT Nine := fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

private instance : OrderTop Nine where
  top := ⟨8⟩
  le_top := by decide

/-- The diagram on nine points which takes the values `d`, `u`, `v`, `u`, `v`, `j`, `j`, `j`
and `w`. -/
private def toFun {P : Type u} (d u v j w : P) (x : ULift.{u} Nine) : P :=
  ![d, u, v, u, v, j, j, j, w] x.down.val

private lemma monotone_toFun {P : Type u} [Preorder P] {d u v j w : P} (hdu : d ≤ u) (hdv : d ≤ v)
    (huj : u ≤ j) (hvj : v ≤ j) (hjw : j ≤ w) : Monotone (toFun d u v j w) := by
  have hdj := hdu.trans huj
  have hdw := hdj.trans hjw
  have huw := huj.trans hjw
  have hvw := hvj.trans hjw
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h
  have h : b ∈ up a := h
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd h (by decide)
      | exact le_rfl
      | assumption

end Nine

/-- The points `j'`, `j'₁`, `j'₂`, `w'`, `j`, `j₁`, `j₂` and `w`, in this order. -/
private structure Eight where
  /-- The index of a point. -/
  val : Fin 8
deriving DecidableEq

namespace Eight

private instance : Fintype Eight := Fintype.ofEquiv (Fin 8) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The points above a given one. -/
private def up : Fin 8 → List (Fin 8) :=
  ![[0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 5, 7], [2, 3, 6, 7], [3, 7], [4, 5, 6, 7], [5, 7], [6, 7], [7]]

private instance : LE Eight := ⟨fun a b ↦ b.val ∈ up a.val⟩

private instance : DecidableLE Eight := fun a b ↦ inferInstanceAs (Decidable (b.val ∈ up a.val))

private instance : PartialOrder Eight where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

private instance : DecidableLT Eight := fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

private instance : OrderTop Eight where
  top := ⟨7⟩
  le_top := by decide

/-- The diagram on eight points which takes the values `j'`, `j'`, `j'`, `w'`, `j`, `j`, `j`
and `w`. -/
private def toFun {P : Type u} (j' w' j w : P) (x : ULift.{u} Eight) : P :=
  ![j', j', j', w', j, j, j, w] x.down.val

private lemma monotone_toFun {P : Type u} [Preorder P] {j' w' j w : P} (h : j' ≤ w') (h' : j' ≤ j)
    (hw' : w' ≤ w) (hw : j ≤ w) : Monotone (toFun j' w' j w) := by
  have h'' := h.trans hw'
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h
  have h : b ∈ up a := h
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd h (by decide)
      | exact le_rfl
      | assumption

end Eight

/-- The points `d`, `e`, `u`, `v`, `u'` and `j`, in this order. -/
private structure Six where
  /-- The index of a point. -/
  val : Fin 6
deriving DecidableEq

namespace Six

private instance : Fintype Six := Fintype.ofEquiv (Fin 6) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The points above a given one. -/
private def up : Fin 6 → List (Fin 6) :=
  ![[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5], [2, 4, 5], [3, 5], [4, 5], [5]]

private instance : LE Six := ⟨fun a b ↦ b.val ∈ up a.val⟩

private instance : DecidableLE Six := fun a b ↦ inferInstanceAs (Decidable (b.val ∈ up a.val))

private instance : PartialOrder Six where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

private instance : DecidableLT Six := fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

private instance : OrderTop Six where
  top := ⟨5⟩
  le_top := by decide

/-- The diagram on six points which takes the values `d`, `e`, `u`, `v`, `u'` and `j`. -/
private def toFun {P : Type u} (d e u v u' j : P) (x : ULift.{u} Six) : P :=
  ![d, e, u, v, u', j] x.down.val

private lemma monotone_toFun {P : Type u} [Preorder P] {d e u v u' j : P} (hde : d ≤ e)
    (heu : e ≤ u) (hev : e ≤ v) (huu' : u ≤ u') (huj : u' ≤ j) (hvj : v ≤ j) :
    Monotone (toFun d e u v u' j) := by
  have hdu := hde.trans heu
  have hdv := hde.trans hev
  have heu' := heu.trans huu'
  have hdu' := hdu.trans huu'
  have huj' := huu'.trans huj
  have hej := hev.trans hvj
  have hdj := hde.trans hej
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h
  have h : b ∈ up a := h
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd h (by decide)
      | exact le_rfl
      | assumption

end Six

end comparison

variable (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
  (hE : IsBaseChangeStable E) {P : Type u} [PartialOrder P] (F : nerve P ⟶ C)

open comparison in
include hC hE in
/-- **Composition of comparison maps.** Let `d ≤ u, v ≤ j ≤ w`. If the comparison map
`d ⟶ u ×_j v` and the diagonal `j ⟶ j ×_w j` belong to a class which contains the equivalences and
is closed under composition and base change, then so does the comparison map `d ⟶ u ×_w v`. -/
theorem HasComparisonIn.of_diagonal {d u v j w : P} (hdu : d ≤ u) (hdv : d ≤ v)
    (huj : u ≤ j) (hvj : v ≤ j) (hjw : j ≤ w)
    (h : HasComparisonIn E (square hdu hdv huj hvj ≫ F))
    (hj : HasComparisonIn E (square (le_refl j) (le_refl j) hjw hjw ≫ F)) :
    HasComparisonIn E (square hdu hdv (huj.trans hjw) (hvj.trans hjw) ≫ F) := by
  have hm := Nine.monotone_toFun hdu hdv huj hvj hjw
  obtain ⟨G, hG, hGf⟩ := exists_isExact_extension hC (nerveMap hm.functor ≫ F)
  have step {t a b c : Nine} (h₁ : t ≤ a) (h₂ : t ≤ b) (h₃ : a ≤ c) (h₄ : b ≤ c)
      (hs : ∀ z, t < z ↔ a ≤ z ∨ b ≤ z) (hc : ∀ z, a ≤ z → b ≤ z → c ≤ z) H (hx : t ≠ ⊤) :
      edgeRel G E (Shape.principal _ t) (Shape.strict t hx) :=
    (hG.edgeRel_strict_iff_map hm hGf hE h₁ h₂ h₃ h₄ hs hc hx).2 H
  have h₁ : (⟨0⟩ : Nine) ≤ ⟨3⟩ := by decide
  have h₂ : (⟨0⟩ : Nine) ≤ ⟨4⟩ := by decide
  have h₃ : (⟨3⟩ : Nine) ≤ ⟨8⟩ := by decide
  have h₄ : (⟨4⟩ : Nine) ≤ ⟨8⟩ := by decide
  exact (hG.hasComparisonIn_square_map_iff hm hGf hE h₁ h₂ h₃ h₄ (by decide)).2 (by
      refine hG.edgeRel_of_generators hE (le_inf ((Shape.principal _).monotone h₁)
        ((Shape.principal _).monotone h₂)) ?_
      rintro ⟨x⟩ - hx
      have hx : ¬ ((⟨3⟩ : Nine) ≤ ⟨x⟩ ∨ (⟨4⟩ : Nine) ≤ ⟨x⟩) := hx
      fin_cases x
      · exact step (a := ⟨1⟩) (b := ⟨2⟩) (c := ⟨5⟩) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) h
      · exact step (a := ⟨3⟩) (b := ⟨5⟩) (c := ⟨6⟩) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) ((isPullbackSquare_square_self F huj).hasComparisonIn hE)
      · exact step (a := ⟨4⟩) (b := ⟨5⟩) (c := ⟨7⟩) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) ((isPullbackSquare_square_self F hvj).hasComparisonIn hE)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact step (a := ⟨6⟩) (b := ⟨7⟩) (c := ⟨8⟩) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hj
      all_goals exact absurd hx (by decide))

open comparison in
include hC hE in
/-- **Base change of diagonals.** If the diagonal of `j ⟶ w` belongs to a class which contains the
equivalences and is closed under composition and base change, then so does the diagonal of every
base change `j' ⟶ w'`. -/
theorem HasComparisonIn.diagonal_of_isPullbackSquare {j' w' j w : P} (h : j' ≤ w') (h' : j' ≤ j)
    (hw' : w' ≤ w) (hw : j ≤ w) (hp : IsPullbackSquare (square h h' hw' hw ≫ F))
    (hj : HasComparisonIn E (square (le_refl j) (le_refl j) hw hw ≫ F)) :
    HasComparisonIn E (square (le_refl j') (le_refl j') h h ≫ F) := by
  have hm := Eight.monotone_toFun h h' hw' hw
  obtain ⟨G, hG, hGf⟩ := exists_isExact_extension hC (nerveMap hm.functor ≫ F)
  have hE₀ := (isGeometricSetup_core (C := C)).toIsBaseChangeStable
  let p (i : Fin 8) := Shape.principal Eight ⟨i⟩
  have hle {a b : Fin 8} (h : (⟨a⟩ : Eight) ≤ ⟨b⟩) : p a ≤ p b := (Shape.principal _).monotone h
  -- The value at `j'` is the pullback of `w'` and `j`.
  have h₀ : edgeRel G E (p 0) (p 3 ⊓ p 4) :=
    (hG.hasComparisonIn_square_map_iff hm hGf hE (w := ⟨7⟩) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1 (hp.hasComparisonIn hE)
  -- The base change of the diagonal of `j ⟶ w`.
  have h₁ : edgeRel G E (p 3 ⊓ p 4) ((p 3 ⊓ p 5) ⊓ (p 3 ⊓ p 6)) := by
    refine hG.edgeRel_of_generators hE (le_inf (inf_le_inf_left _ (hle (by decide)))
      (inf_le_inf_left _ (hle (by decide)))) ?_
    rintro ⟨x⟩ (hx : (⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨4⟩ : Eight) ≤ ⟨x⟩)
      (hx' : ¬ (((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨5⟩ : Eight) ≤ ⟨x⟩) ∨
        ((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨6⟩ : Eight) ≤ ⟨x⟩)))
    obtain rfl : x = 4 := by revert x; decide
    exact fun hx ↦ (hG.edgeRel_strict_iff_map hm hGf hE (a := ⟨5⟩) (b := ⟨6⟩) (w := ⟨7⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx).2 hj
  -- The two copies of `j'` are the pullbacks of `w'` and the two copies of `j`.
  have h₂ : edgeRel G (C.core.obj (op ⦋1⦌)) (p 1 ⊓ p 2) ((p 3 ⊓ p 5) ⊓ (p 3 ⊓ p 6)) := by
    refine hG.edgeRel_of_generators hE₀ (inf_le_inf
      (le_inf (hle (by decide)) (hle (by decide))) (le_inf (hle (by decide)) (hle (by decide)))) ?_
    rintro ⟨x⟩ (hx : (⟨1⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨2⟩ : Eight) ≤ ⟨x⟩)
      (hx' : ¬ (((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨5⟩ : Eight) ≤ ⟨x⟩) ∨
        ((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨6⟩ : Eight) ≤ ⟨x⟩)))
    obtain rfl | rfl : x = 1 ∨ x = 2 := by revert x; decide
    · exact fun hx ↦ (hG.edgeRel_strict_iff_map hm hGf hE₀ (a := ⟨3⟩) (b := ⟨5⟩) (w := ⟨7⟩)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx).2
          (hp.hasComparisonIn hE₀)
    · exact fun hx ↦ (hG.edgeRel_strict_iff_map hm hGf hE₀ (a := ⟨3⟩) (b := ⟨6⟩) (w := ⟨7⟩)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx).2
          (hp.hasComparisonIn hE₀)
  refine (hG.hasComparisonIn_square_map_iff hm hGf hE (t := ⟨0⟩) (x := ⟨1⟩) (y := ⟨2⟩)
    (w := ⟨3⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2 ?_
  refine edgeRel_of_edgeRel_core hE (le_inf (hle (by decide)) (hle (by decide))) (inf_le_inf
      (le_inf (hle (by decide)) (hle (by decide))) (le_inf (hle (by decide)) (hle (by decide)))) h₂
    (edgeRel_trans hE (le_inf (hle (by decide)) (hle (by decide)))
      (le_inf (inf_le_inf_left _ (hle (by decide))) (inf_le_inf_left _ (hle (by decide)))) h₀ h₁)

open comparison in
include hC hE in
/-- **Changing the vertices of a square.** Let `d ≤ e ≤ u, v` and `u ≤ u' ≤ j` and `v ≤ j`. If the
maps `d ⟶ e` and `u ⟶ u'` and the comparison map `e ⟶ u ×_j v` belong to a class which contains the
equivalences and is closed under composition and base change, then so does the comparison map
`d ⟶ u' ×_j v`. -/
theorem HasComparisonIn.of_le {d e u v u' j : P} (hde : d ≤ e) (heu : e ≤ u) (hev : e ≤ v)
    (huu' : u ≤ u') (huj : u' ≤ j) (hvj : v ≤ j) (h₁ : F.app _ (leEdge hde).edge ∈ E)
    (h₂ : F.app _ (leEdge huu').edge ∈ E)
    (h : HasComparisonIn E (square heu hev (huu'.trans huj) hvj ≫ F)) :
    HasComparisonIn E (square (hde.trans (heu.trans huu')) (hde.trans hev) huj hvj ≫ F) := by
  have hm := Six.monotone_toFun hde heu hev huu' huj hvj
  obtain ⟨G, hG, hGf⟩ := exists_isExact_extension hC (nerveMap hm.functor ≫ F)
  have step {t a : Six} (h : t ≤ a) (hs : ∀ z, t < z ↔ a ≤ z)
      (H : F.app _ (leEdge (hm (show (⟨t⟩ : ULift.{u} Six) ≤ ⟨a⟩ from h))).edge ∈ E) (hx : t ≠ ⊤) :
      edgeRel G E (Shape.principal _ t) (Shape.strict t hx) := by
    have e : Shape.strict t hx = Shape.principal _ a := Subtype.ext (SetLike.ext hs)
    rw [e]
    exact (edgeRel_principal_iff_map hm hGf h).2 H
  have h₁₃ : (⟨0⟩ : Six) ≤ ⟨4⟩ := by decide
  have h₁₄ : (⟨0⟩ : Six) ≤ ⟨3⟩ := by decide
  have h₃ : (⟨4⟩ : Six) ≤ ⟨5⟩ := by decide
  have h₄ : (⟨3⟩ : Six) ≤ ⟨5⟩ := by decide
  refine (hG.hasComparisonIn_square_map_iff hm hGf hE h₁₃ h₁₄ h₃ h₄ (by decide)).2 ?_
  refine hG.edgeRel_of_generators hE (le_inf ((Shape.principal _).monotone h₁₃)
    ((Shape.principal _).monotone h₁₄)) ?_
  rintro ⟨x⟩ - (hx : ¬ ((⟨4⟩ : Six) ≤ ⟨x⟩ ∨ (⟨3⟩ : Six) ≤ ⟨x⟩))
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  · exact step (a := ⟨1⟩) (by decide) (by decide) h₁
  · exact fun hx ↦ (hG.edgeRel_strict_iff_map hm hGf hE (a := ⟨2⟩) (b := ⟨3⟩) (w := ⟨5⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx).2 h
  · exact step (a := ⟨4⟩) (by decide) (by decide) h₂

end SSet
