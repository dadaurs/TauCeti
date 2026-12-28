/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
import TauCeti.AlgebraicTopology.Quasicategory.Isom

/-!
# Equivalent functors invert the same edges

Let `f` and `g` be equivalent functors of quasicategories and let `e` be an edge of their source. We
show that `f(e)` is an equivalence as seen from a vertex `z` if and only if `g(e)` is.

A natural equivalence between `f` and `g` is a functor to the quasicategory of equivalences, whose
two projections are trivial fibrations. This reduces the claim to the case of a trivial fibration,
which is an equivalence of quasicategories.

## Main results

* `SSet.EquivalentFunctors.isEquivalenceFrom_map_iff`
* `SSet.EquivalentFunctors.nonempty_iso_mapHomotopyCategory`: equivalent functors induce isomorphic
  functors of homotopy categories.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory MonoidalClosed MorphismProperty

namespace SSet

/-- An equivalence of quasicategories preserves and reflects the edges which are equivalences as
seen from a vertex. -/
theorem QCat.IsCategoricalEquivalence.isEquivalenceFrom_map_iff {C D : QCat.{u}} {f : C ⟶ D}
    (hf : IsCategoricalEquivalence f) {x y : C.obj _⦋0⦌} (e : Edge x y) (z : C.obj _⦋0⦌) :
    (e.map f.hom).IsEquivalenceFrom (f.hom.app _ z) ↔ e.IsEquivalenceFrom z := by
  obtain ⟨E, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  obtain ⟨i⟩ := EquivalentFunctors.nonempty_iso_app
    (EquivalentFunctors.iff_exists_edge.2 (QCat.exists_isEquivalence_of_iso E.unit)) z
  exact (Edge.isEquivalenceFrom_iff_of_adjunction E.symm.adj e _).symm.trans
    (Edge.isEquivalenceFrom_iff_of_iso e i).symm

namespace EquivalentFunctors

/-- **Equivalent functors invert the same edges**, as seen from any vertex. -/
theorem isEquivalenceFrom_map_iff {X Y : SSet.{u}} [Quasicategory Y] {f g : X ⟶ Y}
    (h : EquivalentFunctors f g) {x y : X _⦋0⦌} (e : Edge x y) (z : Y _⦋0⦌) :
    (e.map f).IsEquivalenceFrom z ↔ (e.map g).IsEquivalenceFrom z := by
  obtain ⟨α, hα⟩ := iff_exists_edge.1 h
  obtain ⟨H, h₀, h₁⟩ := exists_isom_factorization_of_isEquivalence α hα
  rw [Equiv.apply_symm_apply] at h₀ h₁
  let c : (isom Y : SSet) _⦋0⦌ :=
    ⟨(constMaps Δ[1] Y).app _ z, isom.range_constMaps_le _ ⟨z, rfl⟩⟩
  have hc (i : Fin 2) : ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y).app _ c = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (constMaps_evalAt Δ[1] (stdSimplex.obj₀Equiv.symm i) Y) (op ⦋0⦌)) z
  have key (i : Fin 2) : ((e.map H).map
      ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y)).IsEquivalenceFrom z ↔
        (e.map H).IsEquivalenceFrom c := by
    have := (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
      (X := ⟨(isom Y : SSet), inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (p := ObjectProperty.homMk ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y))
      (isom.rlp_evalAt i)).isEquivalenceFrom_map_iff (e.map H) c
    exact (iff_of_eq (congrArg _ (hc i).symm)).trans this
  subst h₀ h₁
  exact (key 0).trans (key 1).symm

/-- Equivalent functors of quasicategories induce isomorphic functors of homotopy categories. -/
theorem nonempty_iso_mapHomotopyCategory {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {f g : X ⟶ Y} (h : EquivalentFunctors f g) :
    Nonempty (mapHomotopyCategory f ≅ mapHomotopyCategory g) := by
  let X' : QCat.{u} := ⟨X, inferInstance⟩
  let Y' : QCat.{u} := ⟨Y, inferInstance⟩
  obtain ⟨e, he⟩ := iff_exists_edge.1 h
  obtain ⟨α⟩ := QCat.nonempty_iso_of_isEquivalence (X := X') (Y := Y')
    (f := ObjectProperty.homMk f) (g := ObjectProperty.homMk g) he
  have key (k : X ⟶ Y) : (QCat.homotopyCategoryFunctor X' Y').obj (ObjectProperty.homMk k) =
      mapHomotopyCategory k :=
    QCat.homotopyCategoryFunctor_obj (X := X') (Y := Y') (ObjectProperty.homMk k)
  exact ⟨eqToIso (key f).symm ≪≫ (QCat.homotopyCategoryFunctor X' Y').mapIso α ≪≫
    eqToIso (key g)⟩

/-- Equivalent functors of quasicategories invert the same morphisms of the homotopy category. -/
theorem isIso_mapHomotopyCategory_map_iff {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {f g : X ⟶ Y} (h : EquivalentFunctors f g) {x y : X.HomotopyCategory} (φ : x ⟶ y) :
    IsIso ((mapHomotopyCategory f).map φ) ↔ IsIso ((mapHomotopyCategory g).map φ) :=
  NatIso.isIso_map_iff h.nonempty_iso_mapHomotopyCategory.some φ

end EquivalentFunctors

end SSet

end
