/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Quotient
public import TauCeti.AlgebraicTopology.CosimplicialObject.AlgebraBaseChange

/-!
# Comparing cochains on quotient algebras over the quotient ring

The ordinary quotient and scalar extension models of the special fibre
have isomorphic cochains after restriction to the base ring. In particular
one can pass between the two comparison problems even when the defining
ideal is not principal or the terms have torsion.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex

namespace CommAlgCat

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Alternating cochains commute with restriction of scalars. -/
def alternatingCochainsRestrictIso (φ : R →+* S) :
    alternatingCochains.{v, w} S ⋙
      (ModuleCat.restrictScalars φ).mapHomologicalComplex _ ≅
    (CosimplicialObject.whiskering _ _).obj (restrictScalars φ) ⋙ alternatingCochains R :=
  Functor.isoWhiskerLeft ((CosimplicialObject.whiskering _ _).obj
    (forget₂ (CommAlgCat.{w} S) (AlgCat.{w} S) ⋙ forget₂ (AlgCat.{w} S) (ModuleCat.{w} S)))
    (alternatingCofaceMapComplexCompMapHomologicalComplexIso (ModuleCat.restrictScalars φ))

variable (I : Ideal R)

local notation "E" => extendScalars R (R ⧸ I)

/-- The quotient model of reduction computes the underlying cochains of
the scalar extension model, functorially in the diagram. -/
def alternatingCochainsQuotientIso :
    (CosimplicialObject.whiskering (CommAlgCat.{max w u} R) _).obj (E) ⋙
      alternatingCochains (R ⧸ I) ⋙
      (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).mapHomologicalComplex _ ≅
    (CosimplicialObject.whiskering _ _).obj (reduction I) ⋙ alternatingCochains R :=
  Functor.isoWhiskerLeft ((CosimplicialObject.whiskering _ _).obj (E))
    (alternatingCochainsRestrictIso (Ideal.Quotient.mk I)) ≪≫
  Functor.isoWhiskerRight ((CosimplicialObject.whiskering _ _).mapIso
    (reductionBaseChangeIso I).symm) (alternatingCochains R)

/-- Equivalence of the two special fibre comparison problems. -/
theorem quasiIso_reduction_iff_baseChange {X Y : CosimplicialObject (CommAlgCat.{max w u} R)}
    (f : X ⟶ Y) :
    QuasiIso ((alternatingCochains R).map (Functor.whiskerRight f (reduction I))) ↔
      QuasiIso ((alternatingCochains (R ⧸ I)).map (Functor.whiskerRight f (E))) := by
  let e := (alternatingCochainsQuotientIso.{u, w} I).symm
  refine Iff.trans ?_ (quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)))
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)

end CommAlgCat
