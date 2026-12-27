/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.RestrictionClasses
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# Products on restriction to a discrete group

The cup product of a continuous equivariant pairing, evaluated on the
restricted representations of a discrete group, acts on ordinary group
cohomology via the discrete source comparison. Restriction preserves
this product in all bidegrees.
-/

public noncomputable section

namespace TauCeti.TopPairing

open CategoryTheory TopRep

variable {k G H : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]
  {X Y Z : TopRep.{0} k G} (P : TopPairing X Y Z) (φ : H →ₜ* G)

local notation "E" => restrictedSourceIso φ
local notation "A" => discreteRestrictionRep φ

/-- The bilinear cup product on the ordinary cohomology of the restricted modules. -/
def restrictedCup (m n : ℕ) :
    groupCohomology (A X) m →ₗ[k] groupCohomology (A Y) n →ₗ[k]
      groupCohomology (A Z) (m + n) :=
  (((P.res (φ : H →* G)).cup m n).compl₁₂ ((E X m).hom.hom) ((E Y n).hom.hom)).compr₂
    (E Z (m + n)).inv.hom

theorem restrictClasses_cup (m n : ℕ) (a : continuousCohomology m X)
    (b : continuousCohomology n Y) :
    restrictClasses φ Z (m + n) (P.cup m n a b) =
      P.restrictedCup φ m n (restrictClasses φ X m a) (restrictClasses φ Y n b) := by
  have h := P.cup_map (P.res (φ : H →* G)) φ (𝟙 _) (𝟙 _) (𝟙 _)
    (fun x y ↦ by rw [res_bil]; rfl) m n a b
  rw [restrictClasses_apply, restrictClasses_apply, restrictClasses_apply, h]
  unfold restrictedCup
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  erw [Iso.inv_hom_id_apply (E X m), Iso.inv_hom_id_apply (E Y n)]

end TauCeti.TopPairing
