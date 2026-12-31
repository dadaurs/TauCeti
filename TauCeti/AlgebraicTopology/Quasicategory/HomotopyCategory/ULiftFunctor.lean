/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift

/-!
# The homotopy category of a universe lift

We define the functor from the homotopy category of the universe lift of a simplicial set to the
homotopy category of the simplicial set. For quasicategories it is fully faithful.

## Main definitions

* `SSet.Edge.down`: the edge underlying an edge of the universe lift.
* `SSet.HomotopyCategory.uliftDown`: the functor.
-/

public section

open CategoryTheory Simplicial

universe v u

namespace SSet

variable {C : SSet.{u}}

/-- The edge underlying an edge of the universe lift. -/
def Edge.down {x y : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌}
    (e : (SSet.uliftFunctor.{v}.obj C).Edge x y) : C.Edge x.down y.down :=
  .mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)

@[simp]
lemma Edge.down_edge {x y : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌}
    (e : (SSet.uliftFunctor.{v}.obj C).Edge x y) : e.down.edge = e.edge.down := (rfl)

/-- The edge of the universe lift given by an edge. -/
def Edge.up {x y : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌} (e : C.Edge x.down y.down) :
    (SSet.uliftFunctor.{v}.obj C).Edge x y :=
  .mk (.up e.edge) (ULift.ext e.src_eq) (ULift.ext e.tgt_eq)

@[simp]
lemma Edge.up_edge {x y : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌} (e : C.Edge x.down y.down) :
    (up.{v} e).edge = .up e.edge := (rfl)

@[simp]
lemma Edge.down_up {x y : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌} (e : C.Edge x.down y.down) :
    (up.{v} e).down = e := (rfl)

namespace HomotopyCategory

private lemma homMk_down_comp {x y z : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (s : Edge.CompStruct e f g) :
    homMk e.down ≫ homMk f.down = homMk g.down :=
  homMk_comp_homMk (.mk s.simplex.down (congrArg ULift.down s.d₂) (congrArg ULift.down s.d₀)
    (congrArg ULift.down s.d₁))

private lemma homMk_down_id (x : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌) :
    homMk (Edge.id x).down = 𝟙 _ :=
  homMk_id x.down

variable (C) in
/-- The functor from the homotopy category of the universe lift of `C` to that of `C`. -/
@[expose]
noncomputable def uliftDown :
    (SSet.uliftFunctor.{v}.obj C).HomotopyCategory ⥤ C.HomotopyCategory :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (SSet.uliftFunctor.{v}.obj C))
    (fun x ↦ mk x.down) (fun e ↦ homMk (Edge.down (.ofTruncated e)))
      (fun x ↦ by exact homMk_down_id x) fun {_ _ _ e f g} s ↦ by
        exact homMk_down_comp (e := .ofTruncated e)
          (f := .ofTruncated f) (g := .ofTruncated g) (.ofTruncated s)

@[simp]
lemma uliftDown_obj_mk (x : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌) :
    (uliftDown.{v} C).obj (mk x) = mk x.down := (rfl)

@[simp]
lemma uliftDown_map_homMk {x y : (SSet.uliftFunctor.{v}.obj C) _⦋0⦌} (e : Edge x y) :
    (uliftDown.{v} C).map (homMk e) = homMk e.down :=
  Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _

variable [Quasicategory C]

instance : (uliftDown.{v} C).Full where
  map_surjective {x y} f := by
    obtain ⟨x, rfl⟩ := objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := objEquiv.symm.surjective y
    obtain ⟨e, rfl⟩ := homMk_surjective (x := x.down) (y := y.down) f
    exact ⟨homMk e.up, uliftDown_map_homMk _⟩

instance : (uliftDown.{v} C).Faithful where
  map_injective {x y} f g h := by
    obtain ⟨x, rfl⟩ := objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := objEquiv.symm.surjective y
    obtain ⟨e, rfl⟩ := homMk_surjective (x := x) (y := y) f
    obtain ⟨e', rfl⟩ := homMk_surjective (x := x) (y := y) g
    have h' : homMk e.down = homMk e'.down :=
      (uliftDown_map_homMk e).symm.trans (h.trans (uliftDown_map_homMk e'))
    obtain ⟨s⟩ := (homMk_eq_homMk_iff _ _).1 h'
    exact (homMk_eq_homMk_iff _ _).2 ⟨.mk (.up s.simplex) (ULift.ext s.d₂) (ULift.ext s.d₀)
      (ULift.ext s.d₁)⟩

end HomotopyCategory

end SSet

end
