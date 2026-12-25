/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points

/-!
# Points of perfect schemes over perfect fields

Every point of a perfect scheme `Y` over `𝔽_p` is the image of a morphism `Spec K ⟶ Y` for a perfect
field `K` (`AlgebraicGeometry.Scheme.exists_isField_mem_range`): its residue field is perfect. So
closed or open conditions on the points of the space `Y` can be checked on the functor of points of
`Y` on perfect rings.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p]

/-- In the residue fields of a perfect scheme over `𝔽_p` we have `p = 0`. -/
private theorem charP_residueField (y : Y) : CharP (Y.residueField y) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
  rw [← map_natCast (Y.Γevaluation y).hom p, IsPerfect.natCast_eq_zero, map_zero]

/-- The residue fields of a perfect scheme are perfect. -/
instance perfectRing_residueField (y : Y) : PerfectRing (Y.residueField y) p := by
  have := charP_residueField (p := p) y
  have := ExpChar.prime (R := Y.residueField y) (q := p) Fact.out
  refine .ofSurjective _ _ fun a ↦ ?_
  obtain ⟨a, rfl⟩ := Y.residue_surjective y a
  obtain ⟨b, rfl⟩ := (PerfectRing.bijective_frobenius (R := Y.presheaf.stalk y) (p := p)).2 a
  exact ⟨Y.residue y b, (map_pow (Y.residue y).hom b p).symm⟩

/-- Every point of a perfect scheme is the image of a morphism from the spectrum of a perfect
field. -/
theorem exists_isField_mem_range (y : Y) :
    ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ Y), y ∈ Set.range x :=
  ⟨⟨Y.residueField y, isPerfectFpAlgebra_iff.mpr ⟨inferInstance,
    have := charP_residueField (p := p) y; CharP.cast_eq_zero _ p⟩⟩, Field.toIsField _,
    Y.fromSpecResidueField y, by simp⟩

end AlgebraicGeometry.Scheme
