/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Homology.RightExact

/-!
# Acyclicity of a projective resolution after base change

After applying a right exact functor to a projective resolution, the augmentation remains a
quasi-isomorphism precisely when all higher derived functors vanish on the resolved object.
In particular this tests Tor independence using the original augmentation.
-/

public section

open CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasProjectiveResolutions C] {X : C} (P : ProjectiveResolution X)

/-- The original augmentation of a projective resolution remains a quasi-isomorphism
under a right exact functor precisely on objects acyclic for that functor. -/
theorem quasiIso_map_π_iff (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] :
    QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map P.π) ↔
      ∀ n : ℕ, IsZero ((F.leftDerived (n + 1)).obj X) := by
  have h (n : ℕ) :
      QuasiIsoAt ((F.mapHomologicalComplex (.down ℕ)).map P.π) (n + 1) ↔
        IsZero ((F.leftDerived (n + 1)).obj X) := by
    have hz := F.map_isZero (isZero_single_obj_X (.down ℕ) 0 X (n + 1) (by simp))
    have he : ((F.mapHomologicalComplex (.down ℕ)).obj
        ((ChainComplex.single₀ C).obj X)).ExactAt (n + 1) :=
      ShortComplex.exact_of_isZero_X₂ _ hz
    rw [quasiIsoAt_iff_exactAt' _ _ he, exactAt_iff_isZero_homology]
    exact ⟨fun t ↦ t.of_iso (P.isoLeftDerivedObj F _),
      fun t ↦ t.of_iso (P.isoLeftDerivedObj F _).symm⟩
  refine ⟨fun t n ↦ (h n).mp inferInstance, fun t ↦ ⟨fun i ↦ ?_⟩⟩
  cases i with
  | zero =>
    exact quasiIsoAt_map_of_zeros F P.π 0 (P.complex.shape _ _ (by simp))
      (single_obj_d _ _ _ _ _) (single_obj_d _ _ _ _ _)
  | succ n => exact (h n).mpr (t n)

open MonoidalCategory

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C]

/-- Tensoring a projective resolution with `Y` preserves its augmentation exactly
when the higher Tor objects of `Y` and `X` vanish. -/
theorem quasiIso_tensor_π_iff (Y : C) :
    QuasiIso ((((tensoringLeft C).obj Y).mapHomologicalComplex (.down ℕ)).map P.π) ↔
      ∀ n : ℕ, IsZero (((Tor C (n + 1)).obj Y).obj X) :=
  P.quasiIso_map_π_iff ((tensoringLeft C).obj Y)

end CategoryTheory.ProjectiveResolution
