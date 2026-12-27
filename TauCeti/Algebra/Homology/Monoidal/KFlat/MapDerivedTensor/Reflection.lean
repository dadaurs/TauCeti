/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Single
import TauCeti.CategoryTheory.Adjunction.Detecting

/-!
# Reflections of derived categories and derived tensor products

Let `F : C ⥤ D` be an exact functor between abelian monoidal categories with derived tensor
products, such that the induced functor `D(F) : D(C) ⥤ D(D)` is fully faithful with a left adjoint
`G`. A comparison `F(K) ⊗ F(L) ⟶ F(K ⊗ L)` for complexes, for instance the one given by a lax
monoidal structure on `F`, induces a natural morphism `G(X ⊗ᴸ Y) ⟶ G(X) ⊗ᴸ G(Y)`
(`CategoryTheory.Functor.reflectionTensorComparison`). We show that it is an isomorphism under the
following assumptions (`CategoryTheory.Functor.isIso_reflectionTensorComparison`).

* The right adjoints of the functors `- ⊗ᴸ X` on `D(D)` preserve the essential image of `D(F)`.
* The functors `X ⊗ᴸ -` on `D(C)` have right adjoints.
* The comparison `F(X) ⊗ᴸ F(Y) ⟶ F(X ⊗ᴸ Y)` becomes an isomorphism after applying `G`, for `X` and
  `Y` in a detecting family of objects of `D(C)`.

The first assumption says that the morphisms which become invertible under `G` are closed under
derived tensor products. The other two reduce the claim to the detecting family. This reduction uses
adjoint functors and does not require the comparison to commute with shifts.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TauCeti MonoidalCategory
open DerivedCategory

universe w₁ w₂

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]

namespace CategoryTheory.Functor

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

section Local

/-- Let `ι` be a fully faithful functor with a left adjoint `G`. A morphism `f` induces bijections
on the morphisms to the objects in the essential image of `ι` if and only if `G(f)` is an
isomorphism. -/
private lemma isLocal_essImage_iff {A B : Type*} [Category* A] [Category* B] {ι : A ⥤ B} [ι.Full]
    [ι.Faithful] {G : B ⥤ A} (b : G ⊣ ι) {X Y : B} (f : X ⟶ Y) :
    ι.essImage.isLocal f ↔ IsIso (G.map f) := by
  rw [← ObjectProperty.isLocal_iff_isIso_map b,
    ← ObjectProperty.isoClosure_isLocal (· ∈ Set.range ι.obj)]
  refine iff_of_eq (congrArg (fun P : ObjectProperty B ↦ P.isLocal f) ?_)
  ext Z
  refine ⟨fun ⟨W, ⟨e⟩⟩ ↦ ⟨_, ⟨W, rfl⟩, ⟨e.symm⟩⟩, ?_⟩
  rintro ⟨_, ⟨W, rfl⟩, ⟨e⟩⟩
  exact ⟨W, ⟨e.symm⟩⟩

/-- The transpose of `f` is invertible if and only if `f` induces bijections on the morphisms to the
objects in the essential image of `ι`. -/
private lemma isIso_homEquiv_symm_iff {A B : Type*} [Category* A] [Category* B] {ι : A ⥤ B}
    [ι.Full] [ι.Faithful] {G : B ⥤ A} (b : G ⊣ ι) {X : B} {Z : A} (f : X ⟶ ι.obj Z) :
    IsIso ((b.homEquiv X Z).symm f) ↔ ι.essImage.isLocal f := by
  rw [isLocal_essImage_iff b, Adjunction.homEquiv_counit, isIso_comp_right_iff]

end Local

section Tensor

variable {P : ObjectProperty (DerivedCategory D)}
  (hP : ∀ X : DerivedCategory D, ∃ H, Nonempty ((derivedTensor D).flip.obj X ⊣ H) ∧
    ∀ Z, P Z → P (H.obj Z))

include hP

/-- If the right adjoints of the functors `- ⊗ᴸ X` preserve `P`, then the `P`-local morphisms are
closed under derived tensor products on the right. -/
lemma _root_.TauCeti.isLocal_derivedTensor_map_app {X X' : DerivedCategory D} {f : X ⟶ X'}
    (hf : P.isLocal f) (Y : DerivedCategory D) :
    P.isLocal (((derivedTensor D).map f).app Y) := by
  obtain ⟨H, ⟨a⟩, hH⟩ := hP Y
  intro Z hZ
  rw [← Equiv.comp_bijective _ (a.homEquiv X Z)]
  refine (iff_of_eq (congrArg _ (funext fun g ↦ ?_))).2
    ((hf _ (hH Z hZ)).comp (a.homEquiv X' Z).bijective)
  exact a.homEquiv_naturality_left f g

/-- If the right adjoints of the functors `- ⊗ᴸ X` preserve `P`, then the `P`-local morphisms are
closed under derived tensor products on the left. -/
lemma _root_.TauCeti.isLocal_derivedTensor_obj_map (X : DerivedCategory D)
    {Y Y' : DerivedCategory D} {g : Y ⟶ Y'} (hg : P.isLocal g) :
    P.isLocal (((derivedTensor D).obj X).map g) := by
  have h := ((derivedTensorBraiding D).hom.app X).naturality g
  have h' := isLocal_derivedTensor_map_app hP hg X
  rw [← P.isLocal.cancel_right_of_respectsIso _ (((derivedTensorBraiding D).hom.app X).app Y'), h,
    P.isLocal.cancel_left_of_respectsIso]
  exact h'

/-- Let `μ : F(X) ⊗ F(Y) ⟶ F(X ⊗ Y)` be a natural transformation, let `M` and `N` be flat, and let
`p : N ⟶ F(M)` be a morphism. If `p` and the composite `N ⊗ N ⟶ F(M) ⊗ F(M) ⟶ F(M ⊗ M)`, placed in
any degree, are `P`-local, then so is the comparison
`F(M[i]) ⊗ᴸ F(M[j]) ⟶ F(M[i] ⊗ᴸ M[j])` induced by `μ`. -/
theorem isLocal_mapDerivedTensorComparison_single
    (μ : (((whiskeringLeft₂ D).obj F).obj F).obj (curriedTensor D) ⟶
      curriedTensor C ⋙ (whiskeringRight _ _ _).obj F)
    {M : C} [PreservesFiniteLimits (tensorLeft M)] [PreservesFiniteColimits (tensorLeft M)]
    {N : D} [PreservesFiniteLimits (tensorLeft N)] [PreservesFiniteColimits (tensorLeft N)]
    (p : N ⟶ F.obj M) (hp : ∀ n, P.isLocal ((singleFunctor D n).map p))
    (hq : ∀ n, P.isLocal ((singleFunctor D n).map ((p ⊗ₘ p) ≫ (μ.app M).app M))) (i j : ℤ) :
    P.isLocal (((F.mapDerivedTensorComparison (NatTrans.mapCochainTensor μ)).app
      ((singleFunctor C i).obj M)).app ((singleFunctor C j).obj M)) := by
  have h := F.mapDerivedTensorComparison_mapCochainTensor_single μ M M i j
  have h₁ : P.isLocal (derivedTensorSingle (F.obj M) (F.obj M) i j ≫
      (singleFunctor D (i + j)).map ((μ.app M).app M)) := by
    refine P.isLocal.of_precomp (((derivedTensor D).map ((singleFunctor D i).map p)).app _ ≫
      ((derivedTensor D).obj _).map ((singleFunctor D j).map p)) _
        (P.isLocal.comp_mem _ _ (isLocal_derivedTensor_map_app hP (hp i) _)
          (isLocal_derivedTensor_obj_map hP _ (hp j))) ?_
    rw [Category.assoc, derivedTensorSingle_naturality_assoc, ← Functor.map_comp]
    exact (P.isLocal.cancel_left_of_respectsIso _ _).2 (hq _)
  have h₂ := (iff_of_eq (congrArg (fun f ↦ P.isLocal f) h)).2
    ((P.isLocal.cancel_left_of_respectsIso _ _).2 ((P.isLocal.cancel_left_of_respectsIso _ _).2 h₁))
  exact (P.isLocal.cancel_right_of_respectsIso _ _).1 h₂

end Tensor

variable (χ :
  (((whiskeringLeft₂ (CochainComplex D ℤ)).obj (F.mapHomologicalComplex (.up ℤ))).obj
    (F.mapHomologicalComplex (.up ℤ))).obj (curriedTensor (CochainComplex D ℤ)) ⟶
  curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj
    (F.mapHomologicalComplex (.up ℤ)))
  {G : DerivedCategory D ⥤ DerivedCategory C} (b : G ⊣ F.mapDerivedCategory)

/-- The comparison `G(X ⊗ᴸ Y) ⟶ G(X) ⊗ᴸ G(Y)` for a left adjoint `G` of the functor induced by `F`
on derived categories. It is the transpose of the composite
`X ⊗ᴸ Y ⟶ F(G(X)) ⊗ᴸ F(G(Y)) ⟶ F(G(X) ⊗ᴸ G(Y))` of the units with the comparison for `F`. -/
def reflectionTensorComparison :
    derivedTensor D ⋙ (whiskeringRight _ _ _).obj G ⟶
      (((whiskeringLeft₂ (DerivedCategory C)).obj G).obj G).obj (derivedTensor C) where
  app X :=
    { app Y := (b.homEquiv _ _).symm (((derivedTensor D).map (b.unit.app X)).app Y ≫
        ((derivedTensor D).obj _).map (b.unit.app Y) ≫
          ((F.mapDerivedTensorComparison χ).app (G.obj X)).app (G.obj Y))
      naturality Y Y' g := by
        have h₁ := ((derivedTensor D).map (b.unit.app X)).naturality g
        have h₂ := congrArg ((derivedTensor D).obj (F.mapDerivedCategory.obj (G.obj X))).map
          (b.unit.naturality g)
        have h₃ := ((F.mapDerivedTensorComparison χ).app (G.obj X)).naturality (G.map g)
        simp only [Functor.map_comp] at h₂
        apply (b.homEquiv _ _).injective
        refine (b.homEquiv_naturality_left _ _).trans ?_
        refine Eq.trans ?_ (b.homEquiv_naturality_right _ _).symm
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, reassoc_of% h₁, Category.assoc,
          Category.assoc]
        refine congrArg (_ ≫ ·) (((reassoc_of% h₂) _).trans ?_)
        exact congrArg (_ ≫ ·) h₃ }
  naturality X X' f := by
    ext Y
    have h₁ := congrArg (fun u ↦ ((derivedTensor D).map u).app Y) (b.unit.naturality f)
    have h₂ := ((derivedTensor D).map (F.mapDerivedCategory.map (G.map f))).naturality
      (b.unit.app Y)
    have h₃ := congr_app ((F.mapDerivedTensorComparison χ).naturality (G.map f)) (G.obj Y)
    simp only [Functor.map_comp, NatTrans.comp_app] at h₁
    apply (b.homEquiv _ _).injective
    refine (b.homEquiv_naturality_left _ _).trans ?_
    refine Eq.trans ?_ (b.homEquiv_naturality_right _ _).symm
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc]
    refine ((reassoc_of% h₁) _).trans (congrArg (_ ≫ ·) ?_)
    exact ((reassoc_of% h₂) _).symm.trans (congrArg (_ ≫ ·) h₃)

/-- The transpose of the comparison `G(X ⊗ᴸ Y) ⟶ G(X) ⊗ᴸ G(Y)`. -/
lemma homEquiv_reflectionTensorComparison_app_app (X Y : DerivedCategory D) :
    b.homEquiv _ _ (((F.reflectionTensorComparison χ b).app X).app Y) =
      ((derivedTensor D).map (b.unit.app X)).app Y ≫
        ((derivedTensor D).obj _).map (b.unit.app Y) ≫
          ((F.mapDerivedTensorComparison χ).app (G.obj X)).app (G.obj Y) :=
  Equiv.apply_symm_apply _ _

variable [F.mapDerivedCategory.Full] [F.mapDerivedCategory.Faithful]
  (hF : ∀ X : DerivedCategory D, ∃ H, Nonempty ((derivedTensor D).flip.obj X ⊣ H) ∧
    ∀ Z, F.mapDerivedCategory.essImage Z → F.mapDerivedCategory.essImage (H.obj Z))

include hF

include b in
/-- If the comparison `F(X) ⊗ᴸ F(Y) ⟶ F(X ⊗ᴸ Y)` is local for the essential image of `D(F)` when `X`
and `Y` belong to a detecting family, then it is so for all `X` and `Y`. -/
theorem isLocal_mapDerivedTensorComparison_of_isDetecting
    [∀ X, ((derivedTensor C).obj X).IsLeftAdjoint] {S : ObjectProperty (DerivedCategory C)}
    (hS : S.IsDetecting) (h : ∀ X Y, S X → S Y → F.mapDerivedCategory.essImage.isLocal
      (((F.mapDerivedTensorComparison χ).app X).app Y)) (X Y : DerivedCategory C) :
    F.mapDerivedCategory.essImage.isLocal (((F.mapDerivedTensorComparison χ).app X).app Y) := by
  let ι := F.mapDerivedCategory
  let T := derivedTensor D
  let T' := derivedTensor C
  let γ := F.mapDerivedTensorComparison χ
  -- First let `X` vary, for `Y` in the detecting family.
  have h₁ (X Y) (hY : S Y) : ι.essImage.isLocal ((γ.app X).app Y) := by
    obtain ⟨H, ⟨a⟩, hH⟩ := hF (ι.obj Y)
    let τ : ι ⋙ T.flip.obj (ι.obj Y) ⋙ G ⟶ T'.flip.obj Y :=
      { app X := G.map ((γ.app X).app Y) ≫ b.counit.app _
        naturality X X' f := by
          have hn := congr_app (γ.naturality f) Y
          refine (Eq.trans ?_ (congrArg (_ ≫ ·) (b.counit.naturality ((T'.map f).app Y)))).trans
            (Category.assoc _ _ _).symm
          dsimp at hn ⊢
          rw [← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp, hn] }
    have := b.isLeftAdjoint_comp_comp_of_essImage b a fun Z ↦ hH _ (ι.obj_mem_essImage Z)
    have : (T'.flip.obj Y).IsLeftAdjoint :=
      ((Adjunction.ofIsLeftAdjoint (T'.obj Y)).ofNatIsoLeft
        ((derivedTensorBraiding C).app Y)).isLeftAdjoint
    have : IsIso τ := NatTrans.isIso_of_isDetecting_of_isLeftAdjoint τ hS fun X hX ↦ by
      have := (isLocal_essImage_iff b _).1 (h X Y hX hY)
      exact IsIso.comp_isIso
    have : IsIso (G.map ((γ.app X).app Y) ≫ b.counit.app _) :=
      NatIso.isIso_app_of_isIso τ X
    exact (isLocal_essImage_iff b _).2 (IsIso.of_isIso_comp_right _ (b.counit.app _))
  -- Then let `Y` vary.
  obtain ⟨H, ⟨a⟩, hH⟩ := hF (ι.obj X)
  let τ : ι ⋙ T.obj (ι.obj X) ⋙ G ⟶ T'.obj X :=
    { app Y := G.map ((γ.app X).app Y) ≫ b.counit.app _
      naturality Y Y' g := by
        have hn := (γ.app X).naturality g
        refine (Eq.trans ?_ (congrArg (_ ≫ ·) (b.counit.naturality ((T'.obj X).map g)))).trans
          (Category.assoc _ _ _).symm
        dsimp at hn ⊢
        rw [← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp, hn] }
  have := b.isLeftAdjoint_comp_comp_of_essImage b
    (a.ofNatIsoLeft ((derivedTensorBraiding D).app (ι.obj X)).symm)
      fun Z ↦ hH _ (ι.obj_mem_essImage Z)
  have : IsIso τ := NatTrans.isIso_of_isDetecting_of_isLeftAdjoint τ hS fun Y hY ↦ by
    have := (isLocal_essImage_iff b _).1 (h₁ X Y hY)
    exact IsIso.comp_isIso
  have : IsIso (G.map ((γ.app X).app Y) ≫ b.counit.app _) := NatIso.isIso_app_of_isIso τ Y
  exact (isLocal_essImage_iff b _).2 (IsIso.of_isIso_comp_right _ (b.counit.app _))

/-- **Reflections and derived tensor products.** The comparison `G(X ⊗ᴸ Y) ⟶ G(X) ⊗ᴸ G(Y)` is an
isomorphism if the right adjoints of the functors `- ⊗ᴸ X` preserve the essential image of `D(F)`,
and if the comparison for `F` is local for the essential image on a detecting family. -/
theorem isIso_reflectionTensorComparison
    [∀ X, ((derivedTensor C).obj X).IsLeftAdjoint] {S : ObjectProperty (DerivedCategory C)}
    (hS : S.IsDetecting) (h : ∀ X Y, S X → S Y → F.mapDerivedCategory.essImage.isLocal
      (((F.mapDerivedTensorComparison χ).app X).app Y)) :
    IsIso (F.reflectionTensorComparison χ b) := by
  have (X Y : DerivedCategory D) : IsIso (((F.reflectionTensorComparison χ b).app X).app Y) := by
    have hu (X : DerivedCategory D) : F.mapDerivedCategory.essImage.isLocal (b.unit.app X) := by
      rw [isLocal_essImage_iff b]
      infer_instance
    rw [← Equiv.symm_apply_apply (b.homEquiv _ _)
      (((F.reflectionTensorComparison χ b).app X).app Y), isIso_homEquiv_symm_iff,
      homEquiv_reflectionTensorComparison_app_app]
    exact MorphismProperty.comp_mem _ _ _ (isLocal_derivedTensor_map_app hF (hu X) Y)
      (MorphismProperty.comp_mem _ _ _ (isLocal_derivedTensor_obj_map hF _ (hu Y))
        (F.isLocal_mapDerivedTensorComparison_of_isDetecting χ b hF hS h _ _))
  have (X : DerivedCategory D) : IsIso ((F.reflectionTensorComparison χ b).app X) :=
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.Functor
