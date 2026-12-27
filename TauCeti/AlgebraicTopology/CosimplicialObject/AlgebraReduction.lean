/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIsoMod
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Comparing cosimplicial algebras after reduction

For a base scalar acting regularly on the algebras, the map on alternating
cochains induced by the quotient is a regular reduction. On derived complete
terms this gives a criterion for comparing cochains using the special fibre.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex TauCeti
open scoped Simplicial

namespace CommAlgCat

universe u v

variable (R : Type u) [CommRing R]


/-- Alternating cochains on the underlying modules, functorial in algebra maps. -/
abbrev alternatingCochains :
    CosimplicialObject (CommAlgCat.{v} R) ⥤ CochainComplex (ModuleCat.{v} R) ℕ :=
  (CosimplicialObject.whiskering _ _).obj (forget₂ (CommAlgCat.{v} R) (AlgCat.{v} R) ⋙
    forget₂ (AlgCat.{v} R) (ModuleCat.{v} R)) ⋙ alternatingCofaceMapComplex _

variable {R} (I : Ideal R) (X : CosimplicialObject (CommAlgCat.{v} R))

/-- Reduction on cochains induced by the quotient maps in each degree. -/
@[expose] def reduceCochains :
    (alternatingCochains R).obj X ⟶ (alternatingCochains R).obj (X ⋙ reduction I) :=
  (alternatingCochains R).map (Functor.whiskerLeft X (toReduction I))

theorem reduceCochains_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    (reduceCochains I X).f n x = Ideal.Quotient.mk _ x := by
  change ((toReduction I).app (X.obj ⦋n⦌)).hom x = _
  rw [toReduction_app]
  exact quotientMk_apply _ _

variable {X} {Y : CosimplicialObject (CommAlgCat.{v} R)} (f : X ⟶ Y)

theorem reduceCochains_naturality :
    (alternatingCochains R).map f ≫ reduceCochains I Y = reduceCochains I X ≫
      (alternatingCochains R).map (Functor.whiskerRight f (reduction I)) := by
  unfold reduceCochains
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext1 i
  exact (toReduction I).naturality (f.app i)

variable (r : R)

/-- The regular reduction square for the principal quotient. -/
theorem isRegularReduction_reduceCochains (hr : ∀ i, IsSMulRegular (X.obj i) r) :
    CochainComplex.IsRegularReduction r (reduceCochains (Ideal.span {r}) X) where
  regular i := hr ⦋i⦌
  surjective i y := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
      (I := (Ideal.span {r}).map (algebraMap R (X.obj ⦋i⦌))) y
    exact ⟨x, (reduceCochains_apply _ _ _ x).trans hx⟩
  ker i x := by
    erw [reduceCochains_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton]
    exact exists_congr fun y ↦ (congrArg (x = ·) (Algebra.smul_def r y).symm).to_iff

/-- A comparison of cosimplicial algebras can be tested on ordinary quotient
algebras when all terms are derived complete and the scalar acts injectively. -/
theorem quasiIso_iff_reduction
    (hX : ∀ i, IsDerivedComplete (Ideal.span {r}) (X.obj i))
    (hY : ∀ i, IsDerivedComplete (Ideal.span {r}) (Y.obj i))
    (hrX : ∀ i, IsSMulRegular (X.obj i) r) (hrY : ∀ i, IsSMulRegular (Y.obj i) r) :
    QuasiIso ((alternatingCochains R).map f) ↔
      QuasiIso ((alternatingCochains R).map
        (Functor.whiskerRight f (reduction (Ideal.span {r})))) := by
  have ha := isRegularReduction_reduceCochains r hrX
  have hb := isRegularReduction_reduceCochains r hrY
  have h := reduceCochains_naturality (Ideal.span {r}) f
  exact ⟨ha.quasiIso hb h, fun hg ↦ CochainComplex.quasiIso_of_regularReduction ha hb h hg
    (fun i ↦ hX ⦋i⦌) (fun i ↦ hY ⦋i⦌)⟩

end CommAlgCat
