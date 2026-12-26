/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.Prismatic.Relative.BocksteinAlgebra
public import TauCeti.RingTheory.Prismatic.Relative.StructureMap
import TauCeti.RingTheory.Prismatic.Relative.CupSquare

/-!
# The oriented Hodge–Tate comparison morphism of differential graded algebras

The structure map to reduced cohomology extends uniquely to a differential graded
algebra map from the algebraic de Rham algebra. In particular it preserves wedge
products and intertwines the exterior differential and the Bockstein. The vanishing
of the squares of the images of exact forms follows from the integral Čech cocycle
calculation, also at two. This constructs the morphism before completion.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s) (d : P.Orientation)
  [Algebra (A ⧸ P.ideal) R] [IsScalarTower A (A ⧸ P.ideal) R]

/-- The structure map with values in the total cohomology ring. -/
@[expose] def etaAlgebra : R →ₐ[A ⧸ P.ideal] X.total where
  toFun r := X.incl 0 (X.scalarClass r)
  map_add' r t := (congrArg (X.incl 0) (map_add X.scalarClass r t)).trans (map_add _ _ _)
  map_zero' := (congrArg (X.incl 0) (map_zero X.scalarClass)).trans (map_zero _)
  map_one' := (congrArg (X.incl 0) X.scalarClass_one).trans X.incl_unit
  map_mul' r t := (congrArg (X.incl 0) (X.scalarClass_mul r t)).trans
    (X.incl_mul rfl (X.scalarClass r) (X.scalarClass t)).symm
  commutes' r := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    change X.incl 0 (X.scalarClass (algebraMap (A ⧸ P.ideal) R (algebraMap A (A ⧸ P.ideal) a))) =
      X.incl 0 (X.baseClass (Ideal.Quotient.mk P.ideal a))
    rw [← IsScalarTower.algebraMap_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      scalarClass_one, baseClass_mk]

theorem etaAlgebra_apply (r : R) : X.etaAlgebra r = X.incl 0 (X.scalarClass r) := rfl

theorem etaAlgebra_mem (r : R) : X.etaAlgebra r ∈ X.grading 0 :=
  X.incl_mem_grading (i := 0) _

theorem totalBeta_etaAlgebra (r : R) :
    X.totalBeta d (X.etaAlgebra r) = X.incl 1 ((X.bockstein d 0).hom (X.scalarClass r)) :=
  X.totalBeta_incl d (X.scalarClass r)

theorem etaAlgebra_comm (r t : R) :
    X.etaAlgebra r * X.totalBeta d (X.etaAlgebra t) =
      X.totalBeta d (X.etaAlgebra t) * X.etaAlgebra r := by
  rw [totalBeta_etaAlgebra, etaAlgebra_apply]
  erw [incl_mul X (show 0 + 1 = 1 from rfl), incl_mul X (show 1 + 0 = 1 from rfl),
    reducedCup_scalarClass]

theorem totalBeta_etaAlgebra_square (r : R) :
    X.totalBeta d (X.etaAlgebra r) * X.totalBeta d (X.etaAlgebra r) = 0 := by
  rw [totalBeta_etaAlgebra]
  erw [incl_mul X (show 1 + 1 = 2 from rfl), reducedCup_bockstein_self, map_zero]

/-- The algebraic de Rham comparison with the oriented Bockstein algebra. -/
@[expose] def eta :
    DGAlgHom (KaehlerDeRham.isDGAlgebra (A ⧸ P.ideal) R) (X.isDGAlgebra d) :=
  KaehlerDeRham.liftDGAlgHom (X.isDGAlgebra d) X.etaAlgebra X.etaAlgebra_mem
    (X.etaAlgebra_comm d) (X.totalBeta_etaAlgebra_square d)

theorem eta_algebraMap (r : R) :
    X.eta d (algebraMap R (_root_.ExteriorAlgebra R (KaehlerDifferential (A ⧸ P.ideal) R)) r) =
      X.etaAlgebra r :=
  KaehlerDeRham.liftDGAlgHom_algebraMap _ _ _ _ _ _

theorem eta_ι_D (r : R) :
    X.eta d (_root_.ExteriorAlgebra.ι R (KaehlerDifferential.D (A ⧸ P.ideal) R r)) =
      X.incl 1 ((X.bockstein d 0).hom (X.scalarClass r)) :=
  (KaehlerDeRham.liftDGAlgHom_ι_D _ _ _ _ _ _).trans (X.totalBeta_etaAlgebra d r)

theorem eta_unique (f : DGAlgHom (KaehlerDeRham.isDGAlgebra (A ⧸ P.ideal) R) (X.isDGAlgebra d))
    (hf : ∀ r : R, f (algebraMap R (_root_.ExteriorAlgebra R
      (KaehlerDifferential (A ⧸ P.ideal) R)) r) = X.etaAlgebra r) : f = X.eta d :=
  (KaehlerDeRham.eq_liftDGAlgHom_iff _ _ _ _ _).mpr hf

end TauCeti.Prism.Relative.CechDiagram
