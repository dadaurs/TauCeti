/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Short exact sequences whose quotient has no morphisms to a complex

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in an abelian category `C`, and let `Y` be an
object of `D(C)`. If every morphism from `X₃`, placed in any degree, to `Y` vanishes, then
precomposition with `X₁ ⟶ X₂` is bijective on the morphisms to `Y`, in every degree
(`CategoryTheory.ShortComplex.ShortExact.singleFunctor_map_f_comp_bijective`).
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in `C` such that every morphism from `X₃`,
placed in any degree, to the object `Y` of `D(C)` vanishes. Then precomposition with `X₁ ⟶ X₂` is
bijective on the morphisms to `Y`, in every degree. -/
theorem singleFunctor_map_f_comp_bijective {S : ShortComplex C} (hS : S.ShortExact)
    {Y : DerivedCategory C} (h : ∀ (n : ℤ) (y : (singleFunctor C n).obj S.X₃ ⟶ Y), y = 0) (n : ℤ) :
    Function.Bijective fun f : (singleFunctor C n).obj S.X₂ ⟶ Y ↦
      (singleFunctor C n).map S.f ≫ f := by
  let e := singleFunctorIsoCompQ C n
  have hT := triangleOfSES_distinguished (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) n))
  let T := triangleOfSES (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) n))
  have he : (singleFunctor C n).map S.f ≫ e.hom.app S.X₂ = e.hom.app S.X₁ ≫ T.mor₁ :=
    e.hom.naturality S.f
  have h₃ (y : T.obj₃ ⟶ Y) : y = 0 := by
    rw [← cancel_epi (e.hom.app S.X₃), h n (e.hom.app S.X₃ ≫ y), comp_zero]
  have h₃' (y : T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y) : y = 0 := by
    let i := ((singleFunctors C).shiftIso (-1) (n + 1) n (by lia)).inv.app S.X₃
    rw [← cancel_epi ((e.hom.app S.X₃)⟦(-1 : ℤ)⟧'), comp_zero, ← cancel_epi i, comp_zero]
    exact h (n + 1) _
  refine ⟨fun f g hfg ↦ ?_, fun f ↦ ?_⟩
  · rw [← sub_eq_zero, ← cancel_epi (e.inv.app S.X₂), comp_zero]
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ T hT (e.inv.app S.X₂ ≫ (f - g)) (by
      rw [← cancel_epi (e.hom.app S.X₁), ← reassoc_of% he, comp_zero, Iso.hom_inv_id_app_assoc,
        Preadditive.comp_sub]
      exact sub_eq_zero.2 hfg)
    exact hy.trans (by rw [h₃ y, comp_zero])
  · obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ T.invRotate (inv_rot_of_distTriang _ hT)
      (e.inv.app S.X₁ ≫ f) (h₃' _)
    refine ⟨e.hom.app S.X₂ ≫ y, ?_⟩
    dsimp only
    rw [reassoc_of% he, ← cancel_epi (e.inv.app S.X₁), Iso.inv_hom_id_app_assoc]
    exact hy.symm

end CategoryTheory.ShortComplex.ShortExact
