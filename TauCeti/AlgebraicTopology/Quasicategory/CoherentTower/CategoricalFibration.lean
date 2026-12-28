/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.IsoInserter

/-!
# Lifting the walking isomorphism and base change

An inner fibration over a quasicategory is a categorical fibration exactly when it lifts
maps from the walking isomorphism with prescribed initial vertex. This gives stability
under pullback between quasicategories and applies in particular to iso-inserters.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalClosed
open SSet.modelCategoryQuillen

namespace SSet

open coherentIso

variable {X Y : SSet.{u}}

/-- The initial vertex of the walking isomorphism. -/
def coherentIso.initialVertex : (Δ[0] : SSet.{u}) ⟶ coherentIso :=
  yonedaEquiv.symm x₀

lemma coherentIso.anodyneExtensions_initialVertex :
    anodyneExtensions initialVertex.{u} := by
  have h := anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ 1)
    anodyneExtensions_edgeInclusion.{u}
  have e : (stdSimplex.δ 1 ≫ edgeInclusion.{u}) = initialVertex := by
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_edgeInclusion, hom.src_eq,
      initialVertex, Equiv.apply_symm_apply]
  exact e ▸ h

/-- A categorical fibration lifts coherent isomorphisms with prescribed source. -/
theorem CategoricalFibration.hasLiftingProperty_initialVertex [Quasicategory Y]
    (p : X ⟶ Y) [CategoricalFibration p] :
    HasLiftingProperty initialVertex p := by
  have := kanComplex_of_isTerminal stdSimplex.isTerminalObj₀.{u}
  have := anodyneExtensions_initialVertex _ (HomotopicalAlgebra.mem_fibrations (core.map p))
  refine ⟨fun {f g} sq ↦ ?_⟩
  have t : CommSq (Subcomplex.lift f (range_le_core_of_kanComplex f)) initialVertex (core.map p)
      (Subcomplex.lift g (range_le_core_of_kanComplex g)) :=
    ⟨by rw [← cancel_mono Y.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc,
      sq.w, Category.assoc, Subcomplex.lift_ι]⟩
  refine ⟨⟨{ l := t.lift ≫ X.core.ι, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, t.fac_left, Subcomplex.lift_ι]
  · rw [Category.assoc, ← core.map_ι, ← Category.assoc, t.fac_right, Subcomplex.lift_ι]

/-- Detect categorical fibrations over quasicategories by one extra lifting property. -/
theorem categoricalFibration_iff_initialVertex [Quasicategory Y] (p : X ⟶ Y)
    [InnerFibration p] : CategoricalFibration p ↔ HasLiftingProperty initialVertex p := by
  refine ⟨fun _ ↦ CategoricalFibration.hasLiftingProperty_initialVertex p, fun h ↦ ?_⟩
  refine { exists_isEquivalence_lift := fun x y e he ↦ ?_ }
  obtain ⟨g, hg⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm e.edge)).mpr
    (by rw [Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]; exact he)
  have h₁ : (hom.map g).edge = e.edge := by
    simpa only [Edge.map_edge, yonedaEquiv_comp, yonedaEquiv_edgeInclusion,
      Equiv.apply_symm_apply] using congrArg yonedaEquiv hg
  have t : CommSq (yonedaEquiv.symm x) initialVertex p g := by
    constructor
    rw [initialVertex, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp,
      ← (hom.map g).src_eq, h₁, e.src_eq]
  have hx : t.lift.app _ x₀ = x := by
    simpa only [initialVertex, yonedaEquiv_comp, Equiv.apply_symm_apply] using
      congrArg yonedaEquiv t.fac_left
  refine ⟨_, (hom.map t.lift).ofEq hx rfl,
    (Edge.isEquivalence_ofEq_iff _ _).mpr (invStructHom.map t.lift).isEquivalence, ?_⟩
  change ((hom.map (t.lift ≫ p)).edge = e.edge)
  rw [t.fac_right, h₁]

/-- Pulling back a categorical fibration along a functor of quasicategories gives a
categorical fibration. -/
theorem CategoricalFibration.of_isPullback {X' Y' : SSet.{u}} [Quasicategory Y]
    [Quasicategory Y'] {t : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {b : Y' ⟶ Y}
    (s : IsPullback t p' p b) [CategoricalFibration p] : CategoricalFibration p' := by
  have := InnerFibration.of_isPullback s
  have := hasLiftingProperty_initialVertex p
  rw [categoricalFibration_iff_initialVertex]
  refine ⟨fun {f g} sq ↦ ?_⟩
  have u : CommSq (f ≫ t) initialVertex p (g ≫ b) :=
    ⟨by rw [Category.assoc, s.w, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨⟨s.lift u.lift g u.fac_right, ?_, s.lift_snd _ _ _⟩⟩⟩
  apply s.hom_ext
  · rw [Category.assoc, s.lift_fst, u.fac_left]
  · rw [Category.assoc, s.lift_snd, sq.w]

instance isoInserter.categoricalFibration_forget [Quasicategory X] [Quasicategory Y]
    (f g : X ⟶ Y) : CategoricalFibration (isoInserter.forget f g) :=
  CategoricalFibration.of_isPullback (IsPullback.of_hasPullback (boundaryPair f g)
    ((pre ends).app Y)).flip

end SSet
