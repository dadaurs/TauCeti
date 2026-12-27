/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.CategoryTheory.Triangulated.Compact.Basic
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

import TauCeti.Algebra.Homology.DerivedCategory.CoproductFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Functor
import TauCeti.CategoryTheory.Triangulated.Compact.BrownRepresentability
import TauCeti.CategoryTheory.Triangulated.Compact.Localization
import TauCeti.CategoryTheory.Functor.MapBijective
import TauCeti.CategoryTheory.Triangulated.MapBijective.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-!
# Exact functors out of an abelian category with a compact projective generator

Let `A` be a Grothendieck abelian category with a projective separator `P` such that `Hom(P, -)`
preserves coproducts. Then `P`, placed in degree `0`, is a compact generator of the unbounded
derived category `D(A)` (`TauCeti.localizingClosure_singleFunctor_eq_top`).

Consequently a fully faithful exact functor `F : A ⥤ C` which preserves coproducts induces a fully
faithful functor `D(A) ⥤ D(C)` as soon as it is bijective on the morphisms `P ⟶ K` for all `K` in
`D(A)`. We give a criterion for this in terms of a projective object `N` of `C`
(`CategoryTheory.Functor.full_mapDerivedCategory_of_projective`,
`CategoryTheory.Functor.faithful_mapDerivedCategory_of_projective`): it suffices that there is a
morphism `u : N ⟶ F(P)` such that `F(P)` corepresents `Hom(N, F(-))` on `A` along `u`, and such
that restriction along `u` is a bijection `Hom(F(P), F(K)) → Hom(N, F(K))` in `D(C)` for all `K`
in `D(A)`. If moreover `N` detects the zero objects in the image of `F`, then the essential image
consists of the objects of `D(C)` all of whose cohomology objects lie in the essential image of `F`
(`CategoryTheory.Functor.essImage_mapDerivedCategory_of_projective`).
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated Opposite

universe w v₁ v₂ u₁ u₂

namespace TauCeti

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w} A] (P : A) [Projective P]

/-- A projective object `P` such that `Hom(P, -)` preserves coproducts, placed in one degree, is a
compact object of the unbounded derived category. -/
theorem isCompactForCoproducts_singleFunctor_obj
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op P))]
    (n : ℤ) : IsCompactForCoproducts ((singleFunctor A n).obj P) :=
  (isCompactForCoproducts_iff_preservesColimitsOfShape _).2 fun _ ↦ inferInstance

omit [IsGrothendieckAbelian.{w} A] in
/-- Only the zero objects of the unbounded derived category receive no nonzero morphism from the
shifts of a projective separator placed in degree `0`. -/
theorem rightOrthogonal_shiftClosure_singleFunctor (hP : IsSeparator P) :
    ((ObjectProperty.singleton ((singleFunctor A 0).obj P)).shiftClosure ℤ).rightOrthogonal =
      IsZero := by
  ext E
  refine ⟨fun h ↦ isZero_of_isSeparator_of_forall_shift_projective_hom_eq_zero E P hP fun k f ↦
    h f ?_, fun h _ f _ ↦ h.eq_of_tgt f 0⟩
  exact ObjectProperty.le_shift _ k _ (ObjectProperty.le_shiftClosure _ _ (by simp))

omit [IsGrothendieckAbelian.{w} A] in
/-- The objects obtained by placing a projective separator in all degrees detect the isomorphisms of
the unbounded derived category. -/
theorem isDetecting_singleFunctor_obj (hP : IsSeparator P) :
    (ObjectProperty.ofObj fun n : ℤ ↦ (singleFunctor A n).obj P).IsDetecting := by
  intro K L f hf
  have (n : ℤ) : IsIso ((homologyFunctor A n).map f) := by
    refine hP.isDetector.def _ fun g ↦ ?_
    have h := Function.bijective_iff_existsUnique _ |>.2 (hf _ ⟨n⟩)
    have key : (fun g : P ⟶ (homologyFunctor A n).obj K ↦ g ≫ (homologyFunctor A n).map f) ∘
        homFromProjectiveSingleAddEquiv P K n =
          homFromProjectiveSingleAddEquiv P L n ∘ fun g ↦ g ≫ f := by
      ext g
      simp
    have hb := (homFromProjectiveSingleAddEquiv P L n).bijective.comp h
    rw [← key] at hb
    exact (Function.Bijective.of_comp_iff _
      (homFromProjectiveSingleAddEquiv P K n).bijective).1 hb |>.existsUnique g
  exact (DerivedCategory.isIso_iff A f).2 this

/-- **A compact projective separator generates the unbounded derived category**: the localizing
closure of a projective separator `P` such that `Hom(P, -)` preserves coproducts, placed in
degree `0`, is all of `D(A)`. -/
theorem localizingClosure_singleFunctor_eq_top (hP : IsSeparator P)
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op P))] :
    (ObjectProperty.singleton ((singleFunctor A 0).obj P)).localizingClosure = ⊤ :=
  have : HasCoproducts.{w} (DerivedCategory A) := ⟨fun J ↦
    IsGrothendieckAbelian.hasColimitsOfShape_discrete_derivedCategory.{w} A J⟩
  have : ObjectProperty.EssentiallySmall.{w} (.singleton ((singleFunctor A 0).obj P)) :=
    ⟨_, inferInstance, ObjectProperty.le_isoClosure _⟩
  (ObjectProperty.localizingClosure_eq_top_iff (by
    rintro _ ⟨⟩
    exact isCompactForCoproducts_singleFunctor_obj P 0)).2
    (rightOrthogonal_shiftClosure_singleFunctor P hP)

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w} A] {P : A} [Projective P]
  {C : Type u₂} [Category.{v₂} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{w} C]
  (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [IsGrothendieckAbelian.{w} A] [IsGrothendieckAbelian.{w} C] in
/-- Let `u : N ⟶ F(P)` be a morphism from a projective object `N` such that `F(P)` corepresents
`Hom(N, F(-))` along `u`, and such that restriction along `u` is bijective on morphisms to `F(K)`
in the derived category. Then `F` is bijective on the morphisms from `P` to `K`. -/
theorem mapDerivedCategory_map_bijective_of_projective [F.Full] [F.Faithful]
    {N : C} [Projective N] (u : N ⟶ F.obj P)
    (hu : ∀ M : A, Function.Bijective fun f : F.obj P ⟶ F.obj M ↦ u ≫ f)
    {K : DerivedCategory A}
    (hu' : Function.Bijective fun f : (singleFunctor C 0).obj (F.obj P) ⟶
      F.mapDerivedCategory.obj K ↦ (singleFunctor C 0).map u ≫ f) :
    Function.Bijective (F.mapDerivedCategory.map :
      ((singleFunctor A 0).obj P ⟶ K) → _) := by
  let i := (F.mapDerivedCategorySingleFunctor 0).app P
  let a := homFromProjectiveSingleAddEquiv P K 0
  let b := homFromProjectiveSingleAddEquiv N (F.mapDerivedCategory.obj K) 0
  let c := (F.mapDerivedCategoryCompHomologyFunctorIso 0).app K
  -- The automorphism of `F(P)` comparing the two identifications of the cohomology of `F(P)`.
  let θ : F.obj P ≅ F.obj P :=
    ((singleFunctorCompHomologyFunctorIso C 0).app (F.obj P)).symm ≪≫
      (homologyFunctor C 0).mapIso i.symm ≪≫
      (F.mapDerivedCategoryCompHomologyFunctorIso 0).app _ ≪≫
      F.mapIso ((singleFunctorCompHomologyFunctorIso A 0).app P)
  -- Restriction along `u` followed by cohomology is a bijection on the morphisms out of `F(P)`.
  have h₁ : Function.Bijective fun f : F.mapDerivedCategory.obj ((singleFunctor A 0).obj P) ⟶
      F.mapDerivedCategory.obj K ↦ b ((singleFunctor C 0).map u ≫ i.inv ≫ f) ≫ c.hom :=
    (c.homToEquiv.bijective.comp b.bijective).comp
      (hu'.comp (i.symm.homFromEquiv.symm.bijective))
  have h₂ : Function.Bijective fun g : P ⟶ (homologyFunctor A 0).obj K ↦ u ≫ θ.hom ≫ F.map g :=
    ((hu _).comp θ.homFromEquiv.symm.bijective).comp ⟨F.map_injective, F.map_surjective⟩
  refine (Function.Bijective.of_comp_iff' h₁ _).1 ?_
  refine (iff_of_eq (congrArg Function.Bijective (funext fun f ↦ ?_))).1 (h₂.comp a.bijective)
  have h₃ := (F.mapDerivedCategoryCompHomologyFunctorIso 0).hom.naturality f
  have h₄ := (singleFunctorCompHomologyFunctorIso C 0).inv.naturality u
  dsimp at h₃ h₄
  simp [a, b, c, θ, i, h₃, reassoc_of% h₄]

variable [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op P))]

include P in
private lemma map_bijective_of_isSeparator (hP : IsSeparator P)
    (h : ∀ K : DerivedCategory A, Function.Bijective (F.mapDerivedCategory.map :
      ((singleFunctor A 0).obj P ⟶ K) → _)) (K L : DerivedCategory A) :
    Function.Bijective (F.mapDerivedCategory.map : (K ⟶ L) → _) := by
  have (J : Type w) :=
    F.mapDerivedCategory.leftMapBijective_isClosedUnderColimitsOfShape ⊤ (Discrete J)
  have h' : (ObjectProperty.singleton ((singleFunctor A 0).obj P)).localizingClosure ≤
      F.mapDerivedCategory.leftMapBijective ⊤ :=
    ObjectProperty.localizingClosure_le <| by
      rintro _ ⟨⟩
      exact leftMapBijective_iff.2 fun K _ ↦ h K
  rw [localizingClosure_singleFunctor_eq_top P hP] at h'
  exact leftMapBijective_iff.1 (h' K trivial) L trivial

variable {F}

section

variable {N : C} [Projective N] {u : N ⟶ F.obj P}
  (hP : IsSeparator P)
  (hu : ∀ M : A, Function.Bijective fun f : F.obj P ⟶ F.obj M ↦ u ≫ f)
  (hu' : ∀ (n : ℤ) (K : DerivedCategory C), homologyIn F.essImage K →
    Function.Bijective fun f : (singleFunctor C n).obj (F.obj P) ⟶ K ↦
      (singleFunctor C n).map u ≫ f)
include hP hu hu'

private lemma map_bijective_of_projective [F.Full] [F.Faithful] (K L : DerivedCategory A) :
    Function.Bijective (F.mapDerivedCategory.map : (K ⟶ L) → _) :=
  F.map_bijective_of_isSeparator hP (fun _ ↦ F.mapDerivedCategory_map_bijective_of_projective u hu
    (hu' 0 _ (homologyIn_mapDerivedCategory_obj (P := (⊤ : ObjectProperty A)) F
      (fun X _ ↦ F.obj_mem_essImage X) ((homologyIn_iff _).2 fun _ ↦ trivial)))) K L

/-- **Fullness from one projective generator.** Let `P` be a projective separator of `A` such that
`Hom(P, -)` preserves coproducts, let `N` be a projective object of `C` and `u : N ⟶ F(P)`. If
restriction along `u` is bijective on the morphisms from `F(P)` to the objects in the image of `F`,
and on the morphisms from `F(P)` in every degree to the objects of `D(C)` with cohomology in the
essential image of `F`, then the functor induced by `F` on derived categories is full. -/
theorem full_mapDerivedCategory_of_projective [F.Full] [F.Faithful] :
    F.mapDerivedCategory.Full :=
  ⟨(map_bijective_of_projective hP hu hu' _ _).2⟩

/-- **Faithfulness from one projective generator.** Under the hypotheses of
`CategoryTheory.Functor.full_mapDerivedCategory_of_projective`, the functor induced by `F` on
derived categories is faithful. -/
theorem faithful_mapDerivedCategory_of_projective [F.Full] [F.Faithful] :
    F.mapDerivedCategory.Faithful :=
  ⟨fun h ↦ (map_bijective_of_projective hP hu hu' _ _).1 h⟩

/-- **The essential image from one projective generator.** Under the hypotheses of
`CategoryTheory.Functor.full_mapDerivedCategory_of_projective`, assume also that only the zero
objects in the image of `F` receive no nonzero morphism from `N`, and that the objects with
cohomology in the essential image of `F` form a triangulated subcategory of `D(C)`. Then this
subcategory is the essential image of the functor induced by `F` on derived categories. -/
theorem essImage_mapDerivedCategory_of_projective [F.Full] [F.Faithful]
    [(homologyIn F.essImage).IsTriangulated]
    (hN : ∀ M : A, (∀ f : N ⟶ F.obj M, f = 0) → IsZero (F.obj M)) :
    F.mapDerivedCategory.essImage = homologyIn F.essImage := by
  have hF (K : DerivedCategory A) : homologyIn F.essImage (F.mapDerivedCategory.obj K) :=
    homologyIn_mapDerivedCategory_obj (P := (⊤ : ObjectProperty A)) F
      (fun X _ ↦ F.obj_mem_essImage X) ((homologyIn_iff _).2 fun _ ↦ trivial)
  refine le_antisymm ?_ fun K hK ↦ ?_
  · rintro K ⟨L, ⟨e⟩⟩
    exact (homologyIn F.essImage).prop_of_iso e (hF L)
  have := full_mapDerivedCategory_of_projective hP hu hu'
  have := faithful_mapDerivedCategory_of_projective hP hu hu'
  -- The functor has a right adjoint `G`, and the cone `T` of the counit is killed by `G`.
  have : HasCoproducts.{w} (DerivedCategory A) := ⟨fun J ↦
    IsGrothendieckAbelian.hasColimitsOfShape_discrete_derivedCategory.{w} A J⟩
  have : ObjectProperty.EssentiallySmall.{w} (.singleton ((singleFunctor A 0).obj P)) :=
    ⟨_, inferInstance, ObjectProperty.le_isoClosure _⟩
  have : F.mapDerivedCategory.IsLeftAdjoint :=
    isLeftAdjoint_of_preservesCoproducts (P := .singleton ((singleFunctor A 0).obj P)) _
      (by rintro _ ⟨⟩; exact isCompactForCoproducts_singleFunctor_obj P 0)
      (rightOrthogonal_shiftClosure_singleFunctor P hP)
  let adj := Adjunction.ofIsLeftAdjoint F.mapDerivedCategory
  obtain ⟨T, g, δ, hT⟩ := distinguished_cocone_triangle (adj.counit.app K)
  have hG := adj.isZero_obj_obj₃_of_isIso_map hT (inferInstanceAs
    (IsIso (F.mapDerivedCategory.rightAdjoint.map (adj.counit.app K))))
  have hT' : homologyIn F.essImage T :=
    (homologyIn F.essImage).ext_of_isTriangulatedClosed₃ _ hT (hF _) hK
  -- So `T` receives no nonzero morphism from `N` in any degree, and its cohomology vanishes.
  have h₀ : IsZero T := (isZero_iff_forall_isZero_homologyFunctor_obj T).2 fun n ↦ by
    obtain ⟨M, ⟨e⟩⟩ := (homologyIn_iff _).1 hT' n
    refine (hN M fun f ↦ ?_).of_iso e.symm
    obtain ⟨φ, hφ⟩ := (homFromProjectiveSingleAddEquiv N T n).surjective (f ≫ e.hom)
    obtain ⟨ψ, rfl⟩ := (hu' n T hT').2 φ
    have hψ : ψ = 0 := by
      rw [← cancel_epi ((F.mapDerivedCategorySingleFunctor n).hom.app P), comp_zero]
      exact (adj.homEquiv _ _).injective (hG.eq_of_tgt _ _)
    rw [← cancel_mono e.hom, ← hφ, hψ]
    simp
  have : IsIso (adj.counit.app K) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 h₀
  exact ⟨_, ⟨asIso (adj.counit.app K)⟩⟩

end

end CategoryTheory.Functor
