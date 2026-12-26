/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.CechExt
public import TauCeti.RingTheory.Prismatic.Relative.Reduction

/-!
# Relative prismatic Čech complexes compute presheaf cohomology

On the category of relative prisms in the ring direction, global sections are represented
by the constant rank-one module. The Čech resolution computes Ext from this object for
any module-valued presheaf. We specialize to the structure and reduction presheaves,
including the bounded category whenever the Čech terms are bounded. This is the
presheaf part of the computation, before any comparison with the flat topology.
-/

public noncomputable section

open CategoryTheory

universe u v

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R]

attribute [local instance] HasExt.standard

/-- Cohomology of the underlying category of all relative prisms. -/
abbrev presheafCohomology (F : Relative.{u, v, u} P R ⥤ ModuleCat.{u} A) (n : ℕ) :=
  Abelian.Ext.{max (u + 1) v} ((Functor.const _).obj (ModuleCat.of A A)) F n

/-- Presheaf cohomology on the bounded relative site. -/
abbrev boundedPresheafCohomology (F : Bounded.{u, v, u} P R ⥤ ModuleCat.{u} A) (n : ℕ) :=
  Abelian.Ext.{max (u + 1) v} ((Functor.const _).obj (ModuleCat.of A A)) F n

namespace CechDiagram

variable {σ : Type u} {s : σ → R} (X : CechDiagram P s)

/-- Čech computation with arbitrary presheaf coefficients. -/
def presheafEquiv (F : Relative.{u, v, u} P R ⥤ ModuleCat.{u} A) (n : ℕ) :
    presheafCohomology F n ≃ₗ[A] (X.nerve.complex.obj F).homology n :=
  X.nerve.extEquiv X.base.weaklyInitial F n

/-- The integral Čech complex computes cohomology of the structure presheaf. -/
def structureEquiv (n : ℕ) :
    presheafCohomology (structureModule P R) n ≃ₗ[A] X.complex.homology n :=
  X.presheafEquiv (structureModule P R) n

/-- The reduced Čech complex computes cohomology of the Hodge–Tate presheaf. -/
def reductionEquiv (n : ℕ) :
    presheafCohomology (reductionModule P R) n ≃ₗ[A] X.reducedComplex.homology n :=
  X.presheafEquiv (reductionModule P R) n

/-- Presheaf computation on the bounded category when the Čech prisms are bounded. -/
def boundedEquiv (h : X.base.obj.D.prism.IsBounded)
    (ht : ∀ n, (X.term n).obj.D.prism.IsBounded)
    (F : Bounded.{u, v, u} P R ⥤ ModuleCat.{u} A) (n : ℕ) :
    boundedPresheafCohomology F n ≃ₗ[A] ((X.boundedNerve h ht).complex.obj F).homology n :=
  (X.boundedNerve h ht).extEquiv
    (fun T ↦ ⟨ObjectProperty.homMk (X.base.weaklyInitial T.obj).some⟩) F n

/-- In the nilpotent case the bounded computation needs no additional hypotheses on
the terms, including for coefficients given only on bounded prisms. -/
def boundedEquivOfIsNilpotent (hp : IsNilpotent (p : R))
    (F : Bounded.{u, v, u} P R ⥤ ModuleCat.{u} A) (n : ℕ) :
    boundedPresheafCohomology F n ≃ₗ[A]
      ((X.boundedNerveOfIsNilpotent hp).complex.obj F).homology n :=
  X.boundedEquiv (bounded_of_isNilpotent _ hp) (fun _ ↦ bounded_of_isNilpotent _ hp) F n

/-- The bounded computation for a presheaf defined on all prisms. -/
def boundedRestrictEquiv (h : X.base.obj.D.prism.IsBounded)
    (ht : ∀ n, (X.term n).obj.D.prism.IsBounded)
    (F : Relative.{u, v, u} P R ⥤ ModuleCat.{u} A) (n : ℕ) :
    boundedPresheafCohomology ((bounded P R).ι ⋙ F) n ≃ₗ[A] (X.nerve.complex.obj F).homology n :=
  X.boundedEquiv h ht ((bounded P R).ι ⋙ F) n

/-- Over a ring where p is nilpotent, the integral complex computes the bounded
structure presheaf without further hypotheses. -/
def boundedStructureEquiv (hp : IsNilpotent (p : R)) (n : ℕ) :
    boundedPresheafCohomology ((bounded P R).ι ⋙ structureModule P R) n ≃ₗ[A]
      X.complex.homology n :=
  X.boundedRestrictEquiv (bounded_of_isNilpotent _ hp) (fun _ ↦ bounded_of_isNilpotent _ hp)
    (structureModule P R) n

/-- The corresponding bounded Hodge–Tate computation. -/
def boundedReductionEquiv (hp : IsNilpotent (p : R)) (n : ℕ) :
    boundedPresheafCohomology ((bounded P R).ι ⋙ reductionModule P R) n ≃ₗ[A]
      X.reducedComplex.homology n :=
  X.boundedRestrictEquiv (bounded_of_isNilpotent _ hp) (fun _ ↦ bounded_of_isNilpotent _ hp)
    (reductionModule P R) n

end CechDiagram

end TauCeti.Prism.Relative
