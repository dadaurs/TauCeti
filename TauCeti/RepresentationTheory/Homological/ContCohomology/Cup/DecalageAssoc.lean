/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Decalage
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc

/-!
# Associativity of cup products on the cohomology of décalage

For an associative coefficient pairing, the product descended through the
canonical quotient remains associative in all degrees.
-/

public noncomputable section

namespace TopRep

open CategoryTheory TauCeti

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X : TopRep.{max v w} k G} {a : k}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (hx : IsSMulRegular X.V a)

/-- Transport in the natural grading of the cohomology of décalage. -/
def decalageDegreeCast {m n : ℕ} (h : m = n) :
    (continuousDecalage hX hx).homology (m : ℤ) ≅ (continuousDecalage hX hx).homology (n : ℤ) :=
  eqToIso (congrArg (fun i : ℕ ↦ (continuousDecalage hX hx).homology (i : ℤ)) h)

theorem toDecalage_degreeCast {m n : ℕ} (h : m = n) (x : continuousCohomology m X) :
    toDecalage hX hx n ((ContinuousCohomology.degreeCast X h).hom x) =
      (decalageDegreeCast hX hx h).hom (toDecalage hX hx m x) := by
  subst n
  simp [decalageDegreeCast]

/-- The descended product of an associative coefficient pairing is associative. -/
theorem decalageCup_assoc (P : TopPairing X X X)
    (hp : ∀ x y z, P.bil (P.bil x y) z = P.bil x (P.bil y z)) (m n p : ℕ)
    (x : (continuousDecalage hX hx).homology (m : ℤ))
    (y : (continuousDecalage hX hx).homology (n : ℤ))
    (z : (continuousDecalage hX hx).homology (p : ℤ)) :
    P.decalageCup hX hX hX hx hx hx (m + n) p (P.decalageCup hX hX hX hx hx hx m n x y) z =
      (decalageDegreeCast hX hx (Nat.add_assoc m n p).symm).hom
        (P.decalageCup hX hX hX hx hx hx m (n + p) x
          (P.decalageCup hX hX hX hx hx hx n p y z)) := by
  obtain ⟨x, rfl⟩ := toDecalage_surjective hX hx m x
  obtain ⟨y, rfl⟩ := toDecalage_surjective hX hx n y
  obtain ⟨z, rfl⟩ := toDecalage_surjective hX hx p z
  simp only [TopPairing.decalageCup_toDecalage]
  rw [TopPairing.cup_assoc P P P P hp, toDecalage_degreeCast]

end TopRep
