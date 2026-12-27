/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Module
public import TauCeti.AlgebraicTopology.CosimplicialObject.AdditiveFunctor
public import TauCeti.AlgebraicTopology.CosimplicialObject.AlgebraReduction

/-!
# Base change of alternating cochains of commutative algebras

Termwise scalar extension of the cochain complex agrees with the cochain
complex of the base changed cosimplicial algebra. For a regular scalar
acting on derived complete terms this identifies the comparison test
over the quotient ring with the integral comparison test.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex TauCeti
open scoped Simplicial

namespace CommAlgCat

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- Alternating cochains commute with arbitrary change of scalars, naturally
in the cosimplicial algebra. -/
def alternatingCochainsBaseChangeIso :
    alternatingCochains.{u, w} R ⋙
        (ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _ ≅
      (CosimplicialObject.whiskering _ _).obj (extendScalars R S) ⋙ alternatingCochains S :=
  Functor.isoWhiskerLeft ((CosimplicialObject.whiskering _ _).obj
    (forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙ forget₂ (AlgCat.{w} R) (ModuleCat.{w} R)))
    (alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (ModuleCat.extendScalars (algebraMap R S))) ≪≫
    Functor.isoWhiskerRight ((CosimplicialObject.whiskering _ _).mapIso
      (extendScalarsModuleIso.{u, v, w} R S)) (alternatingCofaceMapComplex _)

variable {R}

/-- A comparison of the scalar extensions of cochains is equivalent to a
comparison of the cochains on the base changed diagrams. -/
theorem quasiIso_baseChange_iff {X Y : CosimplicialObject (CommAlgCat.{w} R)} (f : X ⟶ Y) :
    QuasiIso (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map
      ((alternatingCochains R).map f)) ↔
    QuasiIso ((alternatingCochains S).map (Functor.whiskerRight f (extendScalars R S))) := by
  let e := alternatingCochainsBaseChangeIso.{u, v, w} R S
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)

/-- A comparison over the quotient ring detects an integral comparison for
termwise derived complete algebras on which the scalar acts injectively. -/
theorem quasiIso_iff_baseChange_quotient {X Y : CosimplicialObject (CommAlgCat.{max w u} R)}
    (f : X ⟶ Y) (r : R)
    (hX : ∀ i, IsDerivedComplete (Ideal.span {r}) (X.obj i))
    (hY : ∀ i, IsDerivedComplete (Ideal.span {r}) (Y.obj i))
    (hrX : ∀ i, IsSMulRegular (X.obj i) r) (hrY : ∀ i, IsSMulRegular (Y.obj i) r) :
    QuasiIso ((alternatingCochains R).map f) ↔
      QuasiIso ((alternatingCochains (R ⧸ Ideal.span {r})).map
        (Functor.whiskerRight f (extendScalars R (R ⧸ Ideal.span {r})))) := by
  refine (CochainComplex.quasiIso_iff_extendScalars_quotient r ((alternatingCochains R).map f)
    (fun i ↦ hX ⦋i⦌) (fun i ↦ hY ⦋i⦌) (fun i ↦ hrX ⦋i⦌) (fun i ↦ hrY ⦋i⦌)).trans ?_
  exact quasiIso_baseChange_iff (R ⧸ Ideal.span {r}) f

end CommAlgCat
