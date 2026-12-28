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

namespace AlgebraicTopology.AlternatingFaceMapComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] (P : SimplicialObject.Augmented C)

/-- Alternating face maps commute with additive functors also on the augmentation. -/
lemma map_ε_comp_singleMapHomologicalComplex :
    (F.mapHomologicalComplex (.down ℕ)).map (ε.app P) ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app P.right =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app P.left ≫
        ε.app (((whiskering C D).obj F).obj P) := by
  apply HomologicalComplex.to_single_hom_ext
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ε_app_f_zero,
    alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f]
  change F.map ((ε.app P).f 0) ≫ F.map (𝟙 P.right) ≫ 𝟙 (F.obj P.right) =
    𝟙 _ ≫ F.map (P.hom.app (Opposite.op (.mk 0))) ≫ 𝟙 _
  erw [F.map_id, Category.comp_id, Category.comp_id, Category.id_comp, ε_app_f_zero, Category.comp_id]

/-- The augmentation obtained by applying an additive functor degreewise computes
the same homology comparison as applying the functor to the augmented complex. -/
lemma quasiIso_ε_whiskering_iff :
    QuasiIso (ε.app (((whiskering C D).obj F).obj P)) ↔
      QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map (ε.app P)) := by
  rw [← quasiIso_iff_comp_right _ ((HomologicalComplex.singleMapHomologicalComplex F
    (.down ℕ) 0).hom.app P.right), map_ε_comp_singleMapHomologicalComplex]
  erw [quasiIso_iff_comp_left]
  rfl

end AlgebraicTopology.AlternatingFaceMapComplex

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

/-- The Tor criterion for the actual simplicial module obtained by tensoring each
polynomial algebra with `M`, equipped with its base-changed augmentation. -/
theorem quasiIso_ε_tensor_polynomialModuleResolution_iff (M : ModuleCat.{u} A) :
    QuasiIso (AlternatingFaceMapComplex.ε.app
      (((whiskering _ _).obj ((tensoringLeft (ModuleCat.{u} A)).obj M)).obj
        (polynomialModuleResolution B))) ↔
      ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj M).obj (ModuleCat.of A B)) :=
  (AlternatingFaceMapComplex.quasiIso_ε_whiskering_iff _ _).trans
    (quasiIso_tensor_polynomialResolution_iff B M)

end CommAlgCat
