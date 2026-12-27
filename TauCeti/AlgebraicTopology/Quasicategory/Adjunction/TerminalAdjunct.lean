/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex

/-!
# The adjunct of a terminal arrow into a vertex

Let `F ⊣ G` be an adjunction of quasicategories `C` and `D`, and let `d` be a vertex of `D`. The
comma quasicategory `C ×_D D_{/d}` has a terminal vertex, given by the counit `F G d ⟶ d`. We show
conversely that if an arrow `l : F y ⟶ d` is a terminal vertex of this comma quasicategory, then its
adjunct `y ⟶ G d` is an isomorphism in the homotopy category.
-/

public section

universe u

open CategoryTheory SSet SSet.HomotopyCategory Simplicial

/-- Let `F ⊣ G` be an adjunction of categories and `l : F y ⟶ d` a map through which the counit at
`d` factors. If every endomorphism of `y` compatible with `l` is an isomorphism, then so is the
adjunct of `l`. -/
private lemma isIso_unit_comp_map {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {y : C} {d : D} (l : F.obj y ⟶ d) (β : G.obj d ⟶ y)
    (hβ : F.map β ≫ l = adj.counit.app d) (H : ∀ g : y ⟶ y, F.map g ≫ l = l → IsIso g) :
    IsIso (adj.unit.app y ≫ G.map l) := by
  have hu := adj.homEquiv_unit (f := l)
  rw [← hu]
  have h₁ : β ≫ adj.homEquiv _ _ l = 𝟙 _ := by
    rw [← adj.homEquiv_naturality_left, hβ, adj.homEquiv_apply_eq, adj.homEquiv_counit,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ : IsIso (adj.homEquiv _ _ l ≫ β) := H _ (by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hβ, ← adj.homEquiv_counit,
      Equiv.symm_apply_apply])
  have : IsSplitEpi (adj.homEquiv _ _ l) := .mk' ⟨_, h₁⟩
  have : Mono (adj.homEquiv _ _ l) := mono_of_mono _ β
  exact isIso_of_mono_of_isSplitEpi _

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

/-- The adjunct of an arrow `F y ⟶ d` which is a terminal vertex of the comma quasicategory
`C ×_D D_{/d}` is an isomorphism in the homotopy category. -/
theorem isIso_homMk_comp_homMk_leg_map {d : D.obj _⦋0⦌} {z : (leftComma F.hom d) _⦋0⦌}
    (hz : (leftComma F.hom d).IsTerminalVertex z)
    (η : C.obj.Edge ((leftComma.π F.hom d).app _ z)
      (G.hom.app _ (F.hom.app _ ((leftComma.π F.hom d).app _ z))))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk _) = homMk η) :
    IsIso (homMk η ≫ homMk ((leftComma.leg z).map G.hom)) := by
  obtain ⟨_, h⟩ := adj.exists_homotopy_counit
  obtain ⟨e, -, he⟩ := h d
  obtain ⟨w, hw, hw'⟩ := leftComma.exists_leg_edge_eq (i := F.hom) (G.hom.app _ d) e
  obtain ⟨b⟩ := hz.nonempty_edge w
  let β : C.obj.Edge (G.hom.app _ d) ((leftComma.π F.hom d).app _ z) :=
    Edge.mk (b.map (leftComma.π F.hom d)).edge ((b.map (leftComma.π F.hom d)).src_eq.trans hw)
      (b.map (leftComma.π F.hom d)).tgt_eq
  have hβ : homMk (β.map F.hom) ≫ homMk (leftComma.leg z) = homMk e :=
    homMk_comp_homMk_eq_of_edge_eq (e := (b.map (leftComma.π F.hom d)).map F.hom) rfl rfl hw'
      (homMk_comp_homMk (leftComma.legCompStruct b))
  rw [← hη]
  refine isIso_unit_comp_map adj.mapHomotopyCategory
    (y := HomotopyCategory.mk ((leftComma.π F.hom d).app _ z)) (d := HomotopyCategory.mk d)
    (homMk (leftComma.leg z)) (homMk β) (hβ.trans he.symm) fun g hg ↦ ?_
  obtain ⟨g, rfl⟩ := homMk_surjective g
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff (g.map F.hom) (leftComma.leg z) (leftComma.leg z)).1 hg
  obtain ⟨r, hr⟩ := leftComma.exists_edge_of_compStruct g σ
  have hr' : r.IsEquivalence := by
    obtain ⟨I⟩ := hz.nonempty_invStruct hz r
    exact I.isEquivalence
  rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact (Edge.isEquivalence_iff_of_edge_eq hr).1 (hr'.map (leftComma.π F.hom d))

end CategoryTheory.Bicategory.Adjunction
