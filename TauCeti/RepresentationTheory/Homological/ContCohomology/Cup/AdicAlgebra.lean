/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicAlgebra
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Bilinear

/-!
# Cup products with coefficients in adic algebras

An action by algebra endomorphisms defines an associative cup product for the
adic topology. Multiplicative equivariant maps preserve these products.
-/

public noncomputable section

namespace TopRep

open CategoryTheory TauCeti

universe u v w

variable {R : Type u} [CommRing R] [t : TopologicalSpace R] {G : Type v} [Group G]
  {A B : Type (max v w)} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  (I : Ideal R) (hR : t = I.adicTopology) (f : G →* (A →ₐ[R] A)) (g : G →* (B →ₐ[R] B))

/-- Multiplication as a continuous coefficient pairing in the adic topology. -/
def adicMulPairing : TopPairing (adicAlgebraAction I hR f) (adicAlgebraAction I hR f)
    (adicAlgebraAction I hR f) where
  bil := LinearMap.mul R A
  cont := LinearMap.continuous₂_adicModuleTopology (LinearMap.mul R A) I
  equivariant z := fun (x y : A) ↦ (map_mul (f z) x y).symm

theorem adicMulPairing_apply (x y : A) : (adicMulPairing I hR f).bil x y = x * y := (rfl)

variable [TopologicalSpace G] [IsTopologicalGroup G]

local notation "H[" n "]" => continuousCohomologyFunctor R G n

/-- Associativity in arbitrary degrees, with the canonical transport of the total degree. -/
theorem adicMulPairing_cup_assoc (m n p : ℕ)
    (x : continuousCohomology m (adicAlgebraAction I hR f))
    (y : continuousCohomology n (adicAlgebraAction I hR f))
    (z : continuousCohomology p (adicAlgebraAction I hR f)) :
    (adicMulPairing I hR f).cup (m + n) p ((adicMulPairing I hR f).cup m n x y) z =
      (ContinuousCohomology.degreeCast _ (Nat.add_assoc m n p).symm).hom
        ((adicMulPairing I hR f).cup m (n + p) x ((adicMulPairing I hR f).cup n p y z)) := by
  let P := adicMulPairing I hR f
  refine TopPairing.cup_assoc P P P P ?_ m n p x y z
  intro a b c
  change A at a b c
  exact mul_assoc a b c

/-- A multiplicative map of adic representations induces a multiplicative map on
continuous cohomology, without a discreteness assumption. -/
theorem adicMulPairing_cup_map (u : adicAlgebraAction I hR f ⟶ adicAlgebraAction I hR g)
    (hu : ∀ x y : A, u.hom (x * y) = Mul.mul (α := B) (u.hom x) (u.hom y))
    (m n : ℕ) (x : continuousCohomology m (adicAlgebraAction I hR f))
    (y : continuousCohomology n (adicAlgebraAction I hR f)) :
    (H[m + n]).map u ((adicMulPairing I hR f).cup m n x y) =
      (adicMulPairing I hR g).cup m n ((H[m]).map u x) ((H[n]).map u y) := by
  refine TopPairing.cup_coeffMap _ _ u u u ?_ m n x y
  intro a b
  exact hu a b

end TopRep
