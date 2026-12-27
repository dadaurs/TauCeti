/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.InverseLimit
public import TauCeti.Algebra.Homology.Embedding.ExtendLimits

/-!
# Integer-indexed cochains commute with coefficient limits

Apply preservation of limits by extension by zero to the limit cone of
continuous inhomogeneous cochains. This also identifies the projections
of the comparison isomorphism on the nose.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits ComplexShape

universe u v w t s

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type t} [Category.{s} J] {F : J ⥤ TopRep.{max v w} k G}
  (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2)

variable (F) in
/-- The integer-indexed cochain complexes of a diagram of coefficients. -/
abbrev continuousCochainsIntDiagram :
    J ⥤ CochainComplex (ModuleCat.{max v w} k) ℤ :=
  continuousInhomogeneousCochainsDiagram F hF ⋙ embeddingUpNat.extendFunctor _

theorem continuousCochainsIntDiagram_map {i j : J} (f : i ⟶ j) :
    (continuousCochainsIntDiagram F hF).map f =
      continuousCochainsIntMap (ContinuousMonoidHom.id G) (F.map f) (hF i) (hF j) := (rfl)

variable {c : Cone F} [UnivLE.{t, max v w}] (hc : IsLimit c)
  [HasLimitsOfShape J (ModuleCat.{max v w} k)]

local notation "hcρ" => continuous_ρ_of_isLimit hc hF

/-- The cone of integer-indexed cochains on a limit of coefficients is limiting. -/
def isLimitContinuousCochainsInt :
    IsLimit ((embeddingUpNat.extendFunctor _).mapCone
      (continuousInhomogeneousCochainsCone F hF c hcρ)) :=
  isLimitOfPreserves (embeddingUpNat.extendFunctor _)
    (isLimitContinuousInhomogeneousCochainsCone hF hc hcρ)

variable [HasLimit (continuousCochainsIntDiagram F hF)]

/-- Continuous cochains of the limit agree with the limit of continuous cochains. -/
def continuousCochainsIntLimitIso :
    continuousCochainsInt c.pt hcρ ≅ limit (continuousCochainsIntDiagram F hF) :=
  IsLimit.conePointUniqueUpToIso (isLimitContinuousCochainsInt hF hc)
    (limit.isLimit (continuousCochainsIntDiagram F hF))

@[reassoc (attr := simp)]
theorem continuousCochainsIntLimitIso_hom_π (j : J) :
    (continuousCochainsIntLimitIso hF hc).hom ≫ limit.π (continuousCochainsIntDiagram F hF) j =
      continuousCochainsIntMap (ContinuousMonoidHom.id G) (c.π.app j) hcρ (hF j) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitContinuousCochainsInt hF hc)
    (limit.isLimit (continuousCochainsIntDiagram F hF)) j

end TopRep
