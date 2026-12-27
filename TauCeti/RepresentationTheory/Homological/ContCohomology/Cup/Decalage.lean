/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ToDecalage
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Descending continuous cup products through décalage

A continuous coefficient pairing induces bilinear products on the cohomology
of principal décalage. They are characterized by compatibility with the canonical
surjections from continuous cohomology and are natural in the coefficients.
-/

public noncomputable section

namespace TauCeti.TopPairing

open TopRep CategoryTheory HomologicalComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y Z : TopRep.{max v w} k G} {a : k} (P : TopPairing X Y Z)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hZ : Continuous fun q : G × Z.V ↦ Z.ρ q.1 q.2)
  (hx : IsSMulRegular X.V a) (hy : IsSMulRegular Y.V a) (hz : IsSMulRegular Z.V a)

/-- The continuous cup product descended through the quotient by scalar torsion. -/
def decalageCup (m n : ℕ) :
    (continuousDecalage hX hx).homology (m : ℤ) →ₗ[k]
      (continuousDecalage hY hy).homology (n : ℤ) →ₗ[k]
        (continuousDecalage hZ hz).homology ((m + n : ℕ) : ℤ) := by
  refine LinearMap.liftOfSurjective₂ _ (toDecalage_surjective hX hx m) _
    (toDecalage_surjective hY hy n) ((P.cup m n).compr₂ (toDecalage hZ hz (m + n))) ?_ ?_
  · intro x h
    have he := (toDecalage_eq_zero_iff hX hx m x).mp h
    apply LinearMap.ext
    intro y
    change toDecalage hZ hz (m + n) (P.cup m n x y) = 0
    rw [toDecalage_eq_zero_iff, ← LinearMap.smul_apply, ← map_smul, he, map_zero]
    rfl
  · intro y h
    have he := (toDecalage_eq_zero_iff hY hy n y).mp h
    apply LinearMap.ext
    intro x
    change toDecalage hZ hz (m + n) (P.cup m n x y) = 0
    rw [toDecalage_eq_zero_iff, ← map_smul, he, map_zero]

/-- Compute the product on arbitrary lifts to continuous cohomology. -/
theorem decalageCup_toDecalage (m n : ℕ)
    (x : continuousCohomology m X) (y : continuousCohomology n Y) :
    P.decalageCup hX hY hZ hx hy hz m n (toDecalage hX hx m x) (toDecalage hY hy n y) =
      toDecalage hZ hz (m + n) (P.cup m n x y) := by
  erw [decalageCup, LinearMap.liftOfSurjective₂_apply]
  rfl

variable {X' Y' Z' : TopRep.{max v w} k G}
  (hX' : Continuous fun q : G × X'.V ↦ X'.ρ q.1 q.2)
  (hY' : Continuous fun q : G × Y'.V ↦ Y'.ρ q.1 q.2)
  (hZ' : Continuous fun q : G × Z'.V ↦ Z'.ρ q.1 q.2)
  (hx' : IsSMulRegular X'.V a) (hy' : IsSMulRegular Y'.V a) (hz' : IsSMulRegular Z'.V a)

/-- Naturality for triples of coefficient morphisms preserving the pairing. -/
theorem decalageCup_map (Q : TopPairing X' Y' Z') (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (hc : ∀ x y, h (P.bil x y) = Q.bil (f x) (g y)) (m n : ℕ)
    (x : (continuousDecalage hX hx).homology (m : ℤ))
    (y : (continuousDecalage hY hy).homology (n : ℤ)) :
    homologyMap (continuousDecalageMap hZ hZ' hz hz' h) ((m + n : ℕ) : ℤ)
      (P.decalageCup hX hY hZ hx hy hz m n x y) =
      Q.decalageCup hX' hY' hZ' hx' hy' hz' m n
        (homologyMap (continuousDecalageMap hX hX' hx hx' f) (m : ℤ) x)
        (homologyMap (continuousDecalageMap hY hY' hy hy' g) (n : ℤ) y) := by
  obtain ⟨x, rfl⟩ := toDecalage_surjective hX hx m x
  obtain ⟨y, rfl⟩ := toDecalage_surjective hY hy n y
  rw [decalageCup_toDecalage, ← toDecalage_naturality, ← toDecalage_naturality,
    ← toDecalage_naturality, decalageCup_toDecalage, P.cup_coeffMap Q f g h hc]

end TauCeti.TopPairing
