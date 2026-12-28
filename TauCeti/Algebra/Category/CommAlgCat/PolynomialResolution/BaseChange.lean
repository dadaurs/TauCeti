/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Homology
public import TauCeti.Algebra.Homology.ProjectiveResolutionBaseChange

/-!
# Base change of the standard polynomial resolution

The alternating face map complex underlying the standard simplicial polynomial resolution
is a projective resolution over the ground ring. The augmentation after tensoring with an
arbitrary module is a quasi-isomorphism exactly under Tor independence.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory SimplicialObject.Augmented MonoidalCategory Limits

universe u

namespace CommAlgCat

variable {A : Type u} [CommRing A] (B : CommAlgCat.{u} A)

/-- The standard augmented polynomial resolution viewed as a simplicial module. -/
abbrev polynomialModuleResolution : SimplicialObject.Augmented (ModuleCat.{u} A) :=
  ((whiskering _ _).obj
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))).obj
    ((polynomialAugmentedResolution A).obj B)

/-- The alternating face map complex of the standard polynomial resolution, with its
evaluation augmentation, is a projective resolution of the underlying module. -/
@[expose] def polynomialProjectiveResolution : ProjectiveResolution (ModuleCat.of A B) where
  complex := (alternatingFaceMapComplex _).obj (polynomialModuleResolution B).left
  projective n := inferInstanceAs (Projective (ModuleCat.of A
    (MvPolynomial (((polynomialComonad A).resolutionStage n).obj B) A)))
  π := AlternatingFaceMapComplex.ε.app (polynomialModuleResolution B)
  quasiIso := quasiIso_polynomialAugmentedResolution_ε B

/-- Tensoring the original polynomial resolution with `M` still resolves the ordinary
tensor product if and only if the higher Tor modules vanish. -/
theorem quasiIso_tensor_polynomialResolution_iff (M : ModuleCat.{u} A) :
    QuasiIso ((((tensoringLeft (ModuleCat.{u} A)).obj M).mapHomologicalComplex (.down ℕ)).map
      (AlternatingFaceMapComplex.ε.app (polynomialModuleResolution B))) ↔
      ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj M).obj (ModuleCat.of A B)) :=
  (polynomialProjectiveResolution B).quasiIso_tensor_π_iff M

end CommAlgCat
