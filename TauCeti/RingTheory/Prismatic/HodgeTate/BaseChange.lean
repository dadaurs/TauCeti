/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.QuotientBaseChange
public import TauCeti.RingTheory.Prismatic.HodgeTate.Cochains

/-!
# The Hodge–Tate comparison test over the quotient ring

For cosimplicial algebras over an orientable prism whose terms admit prism
structures over the base, a comparison of alternating cochains can be checked
over the Hodge–Tate quotient or any of its positive thickenings. The comparison
over the quotient ring is expressed using ordinary termwise tensor products.
-/

public section

open CategoryTheory CommAlgCat HomologicalComplex

namespace TauCeti.Prism

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}
  {X Y : CosimplicialObject (CommAlgCat.{max v u} A)}
  (hP : P.IsOrientable)
  (hX : ∀ i, P.AdmitsPrismStructure (X.obj i))
  (hY : ∀ i, P.AdmitsPrismStructure (Y.obj i))
  (f : X ⟶ Y)

include hP hX hY

/-- The integral test and the test after base change to the Hodge–Tate
quotient are equivalent. -/
theorem quasiIso_iff_hodgeTateBaseChange :
    QuasiIso ((alternatingCochains A).map f) ↔
      QuasiIso ((alternatingCochains (A ⧸ P.ideal)).map
        (Functor.whiskerRight f (extendScalars A (A ⧸ P.ideal)))) :=
  (quasiIso_iff_hodgeTateReduction hP hX hY f).trans
    (quasiIso_reduction_iff_baseChange P.ideal f)

/-- The same test after base change to a positive thickening. -/
theorem quasiIso_iff_hodgeTateBaseChange_pow (n : ℕ) :
    QuasiIso ((alternatingCochains A).map f) ↔
      QuasiIso ((alternatingCochains (A ⧸ P.ideal ^ (n + 1))).map
        (Functor.whiskerRight f (extendScalars A (A ⧸ P.ideal ^ (n + 1))))) :=
  (quasiIso_iff_hodgeTateThickening hP hX hY f n).trans
    (quasiIso_reduction_iff_baseChange _ f)

/-- A comparison over the Hodge–Tate quotient gives comparisons of the
ordinary tensor products of cochains at every positive thickening. -/
theorem quasiIso_thickenings_of_hodgeTateBaseChange
    (hf : QuasiIso ((alternatingCochains (A ⧸ P.ideal)).map
      (Functor.whiskerRight f (extendScalars A (A ⧸ P.ideal))))) (n : ℕ) :
    QuasiIso (((ModuleCat.extendScalars
      (algebraMap A (A ⧸ P.ideal ^ (n + 1)))).mapHomologicalComplex _).map
        ((alternatingCochains A).map f)) := by
  apply (quasiIso_baseChange_iff _ _).mpr
  exact (quasiIso_iff_hodgeTateBaseChange_pow hP hX hY f n).mp
    ((quasiIso_iff_hodgeTateBaseChange hP hX hY f).mpr hf)

end TauCeti.Prism
