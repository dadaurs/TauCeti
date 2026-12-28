/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Square

/-!
# Functors from a category to the homotopy category of a quasicategory

A map `M` from the nerve of a category `D` to a quasicategory `C` induces a functor from `D` to the
homotopy category of `C`, namely `SSet.HomotopyCategory.ofNerveMap M`. We show that this
construction is compatible with composition and with equivalences of functors.

## Main results

* `SSet.HomotopyCategory.ofNerveMap_comp`
* `SSet.EquivalentFunctors.nonempty_iso_ofNerveMap`
-/

public section

universe w u v

open CategoryTheory Opposite Simplicial

namespace SSet

variable {D : Type u} [Category.{v} D] {C C' : SSet.{max u v}}

namespace HomotopyCategory

lemma mapHomotopyCategory_map_ofNerveMap_map (M : nerve D ⟶ C) (F : C ⟶ C') {X Y : D}
    (f : X ⟶ Y) :
    (mapHomotopyCategory F).map ((ofNerveMap M).map f) = (ofNerveMap (M ≫ F)).map f :=
  mapHomotopyCategory_map_homMk F _

lemma ofNerveMap_comp (M : nerve D ⟶ C) (F : C ⟶ C') :
    ofNerveMap (M ≫ F) = ofNerveMap M ⋙ mapHomotopyCategory F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (mapHomotopyCategory_map_ofNerveMap_map M F f).symm.trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

private lemma homMk_comp_eqToHom {C : SSet.{w}} {x y x' y' : C _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (hx : x = x')
    (hy : y = y') (h : e.edge = e'.edge) : homMk e ≫ eqToHom (congrArg mk hy) =
      eqToHom (congrArg mk hx) ≫ homMk e' := by
  subst hx hy
  obtain rfl := Edge.ext h
  simp

/-- The functor to the homotopy category induced by a composite with the nerve of a functor. -/
noncomputable def ofNerveMapNerveMapCompIso {E : Type u} [Category.{v} E] (F : E ⥤ D)
    (M : nerve D ⟶ C) : ofNerveMap (nerveMap F ≫ M) ≅ F ⋙ ofNerveMap M :=
  have h (X : E) : (nerveMap F ≫ M).app (op ⦋0⦌) (nerveEquiv.symm X :) =
      M.app (op ⦋0⦌) (nerveEquiv.symm (F.obj X) :) := congrArg (M.app _) (nerveMap_app_mk₀ F X)
  NatIso.ofComponents (fun X ↦ eqToIso (congrArg mk (h X))) fun {X Y} f ↦
    homMk_comp_eqToHom (h X) (h Y) ((Edge.map_edge _ _).trans
      ((congrArg (M.app _) (nerveMap_app_mk₁ F f)).trans
        (Edge.map_edge (nerve.edgeMk (F.map f)) M).symm))

end HomotopyCategory

/-- Equivalent functors on the nerve of a category induce isomorphic functors to the homotopy
category. -/
theorem EquivalentFunctors.nonempty_iso_ofNerveMap [Quasicategory C] {M M' : nerve D ⟶ C}
    (h : EquivalentFunctors M M') :
    Nonempty (HomotopyCategory.ofNerveMap M ≅ HomotopyCategory.ofNerveMap M') := by
  obtain ⟨α⟩ := h.nonempty_iso_mapHomotopyCategory
  have key (N : nerve D ⟶ C) : HomotopyCategory.ofNerveMap N =
      HomotopyCategory.ofNerveMap (𝟙 (nerve D)) ⋙ mapHomotopyCategory N := by
    rw [← HomotopyCategory.ofNerveMap_comp, Category.id_comp]
  exact ⟨eqToIso (key M) ≪≫ Functor.isoWhiskerLeft _ α ≪≫ eqToIso (key M').symm⟩

end SSet

end
