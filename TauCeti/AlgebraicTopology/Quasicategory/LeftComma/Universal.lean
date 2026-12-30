/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic

/-!
# Terminal vertices of comma quasicategories, in homotopy categories

Let `F : A ⟶ B` be a functor of quasicategories and `b` an object of `B`. A terminal object of the
comma quasicategory `A ×_B B_{/b}` is an object `a` of `A` with a morphism `ε : F a ⟶ b` such that
all morphisms `F c ⟶ b` factor uniquely through `ε`. We show that this property holds in the
homotopy categories, and that it characterizes the terminal objects if there are any.

## Main results

* `SSet.leftComma.bijective_of_isTerminalVertex`
* `SSet.leftComma.isTerminalVertex_of_bijective`

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.9 and 5.2.4.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.leftComma

open HomotopyCategory

variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {F : A ⟶ B} {b : B _⦋0⦌}

omit [A.Quasicategory] in
/-- The arrow of the source of an edge is the composite of the image of the edge with the arrow of
its target. -/
lemma homMk_comp_homMk_leg {v w : (leftComma F b) _⦋0⦌} (e : Edge v w) :
    homMk ((e.map (π F b)).map F) ≫ homMk (leg w) = homMk (leg v) :=
  (homMk_comp_homMk_eq_iff _ _ _).2 ⟨legCompStruct e⟩

omit [A.Quasicategory] in
/-- A morphism of `A` which is compatible with the arrows lifts to the comma quasicategory. -/
lemma exists_edge_of_comp_eq {v w : (leftComma F b) _⦋0⦌}
    (f : Edge ((π F b).app _ v) ((π F b).app _ w))
    (h : homMk (f.map F) ≫ homMk (leg w) = homMk (leg v)) :
    ∃ e : Edge v w, (e.map (π F b)).edge = f.edge :=
  exists_edge_of_compStruct f ((homMk_comp_homMk_eq_iff _ _ _).1 h).some

/-- **Terminal vertices are universal.** Every arrow `F c ⟶ b` factors uniquely, in the homotopy
category, through the arrow of a terminal vertex of the comma quasicategory. -/
theorem bijective_of_isTerminalVertex {z : (leftComma F b) _⦋0⦌}
    (hz : (leftComma F b).IsTerminalVertex z) (c : A _⦋0⦌) :
    Function.Bijective fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk ((π F b).app _ z) ↦
      (mapHomotopyCategory F).map φ ≫ homMk (leg z) := by
  constructor
  · intro φ φ' h
    obtain ⟨f, rfl⟩ := homMk_surjective φ
    obtain ⟨f', rfl⟩ := homMk_surjective φ'
    obtain ⟨g, hg⟩ := homMk_surjective (homMk (f.map F) ≫ homMk (leg z))
    obtain ⟨v, rfl, hv⟩ := exists_leg_edge_eq c g
    obtain rfl : leg v = g := Edge.ext hv
    obtain ⟨e, he⟩ := exists_edge_of_comp_eq f hg.symm
    obtain ⟨e', he'⟩ := exists_edge_of_comp_eq f' (h.symm.trans hg.symm)
    obtain rfl : e.map (π F b) = f := Edge.ext he
    obtain rfl : e'.map (π F b) = f' := Edge.ext he'
    exact congrArg (mapHomotopyCategory (π F b)).map
      (hz.isTerminalMk.hom_ext (homMk e) (homMk e'))
  · intro ψ
    obtain ⟨g, rfl⟩ := homMk_surjective ψ
    obtain ⟨v, rfl, hv⟩ := exists_leg_edge_eq c g
    obtain rfl : leg v = g := Edge.ext hv
    obtain ⟨e⟩ := hz.nonempty_edge v
    exact ⟨homMk (e.map (π F b)), homMk_comp_homMk_leg e⟩

private lemma map_comp_comp_eq {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {x y : C}
    {d : D} {α : x ⟶ y} {β : y ⟶ x} {ε : G.obj x ⟶ d} {ε' : G.obj y ⟶ d}
    (h : G.map α ≫ ε' = ε) (h' : G.map β ≫ ε = ε') : G.map (α ≫ β) ≫ ε = G.map (𝟙 x) ≫ ε := by
  rw [G.map_comp, Category.assoc, h', h, G.map_id, Category.id_comp]

/-- An object which is universal in the homotopy categories is a terminal vertex, if there is
one. -/
theorem isTerminalVertex_of_bijective (h : ∃ z, (leftComma F b).IsTerminalVertex z)
    {z : (leftComma F b) _⦋0⦌} (hz : ∀ c : A _⦋0⦌,
      Function.Bijective fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk ((π F b).app _ z) ↦
        (mapHomotopyCategory F).map φ ≫ homMk (leg z)) :
    (leftComma F b).IsTerminalVertex z := by
  obtain ⟨z', hz'⟩ := h
  have : RightFibration (π F b) := .of_isPullback (isPullback F b).flip
  have := quasicategory_of_innerFibration (π F b)
  obtain ⟨e⟩ := hz'.nonempty_edge z
  obtain ⟨φ, hφ⟩ := (hz ((π F b).app _ z')).2 (homMk (leg z'))
  have h₁ : homMk (e.map (π F b)) ≫ φ = 𝟙 _ :=
    (hz _).1 (map_comp_comp_eq _ (homMk_comp_homMk_leg e) hφ)
  have h₂ : φ ≫ homMk (e.map (π F b)) = 𝟙 _ := (bijective_of_isTerminalVertex hz' _).1 
    (map_comp_comp_eq _ hφ (homMk_comp_homMk_leg e))
  have he : e.IsEquivalence := (Edge.isEquivalence_map_iff_of_rightFibration (π F b) e).1
    ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ⟨φ, h₁, h₂⟩)
  exact (isTerminalVertex_iff_of_isEquivalence e he).2 hz'

end SSet.leftComma

end
