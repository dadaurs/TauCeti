/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Telescoping criteria for orthogonality in the derived category

Let `H` be an exact endofunctor of an abelian category `C`, let `ε : H ⟶ 𝟭 C` be a counit, and let
`δ : H ⟶ H`. The guiding example is the functor of null sequences, with `ε` the evaluation at the
index `0` and `δ` the difference `(xₖ)ₖ ↦ (xₖ - xₖ₊₁)ₖ`. An object `Y` of `D(C)` on which the
derived transformation of `δ` is invertible is one in which null sequences have unique sums, namely
`(xₖ)ₖ ↦ ε(δ⁻¹(xₖ)ₖ)`.

This file gives two criteria that control the morphisms from an object `X` of `C`, placed in one
degree, to such objects `Y`, in terms of morphisms of `C` only.

* `TauCeti.singleFunctor_map_comp_bijective_of_telescoping`: precomposition with `u : X₁ ⟶ X₂` is
  bijective on morphisms to `Y` if every element of `X₂` is the sum of a null sequence in `X₁`, in
  the sense that there are null sequences of remainders, functorially in the element.
* `TauCeti.singleFunctor_hom_eq_zero_of_halving`: every morphism from `X` to `Y` vanishes if the
  elements `x` of `X` lie functorially in null sequences `(xₖ)ₖ` such that `x₀ = x` and
  `2 xₖ₊₁ = x_⌊k/2⌋`. The sequence behaves as `x / 2 ^ ⌊log₂ (k + 1)⌋`, whose sum diverges.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w v u

namespace TauCeti

section Formal

variable {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] {T : 𝒟 ⥤ 𝒟} {δ : T ⟶ T} {ε : T ⟶ 𝟭 𝒟}

omit [Preadditive 𝒟] in
private lemma comp_bijective_of_telescoping {X₁ X₂ Y : 𝒟} [IsIso (δ.app Y)] (u : X₁ ⟶ X₂)
    (η₁ : X₁ ⟶ T.obj X₁) (η₂ : X₂ ⟶ T.obj X₂) (g : X₂ ⟶ T.obj X₁)
    (h₁ : η₁ ≫ ε.app X₁ = 𝟙 X₁) (h₂ : η₂ ≫ ε.app X₂ = 𝟙 X₂)
    (hg₁ : η₁ ≫ δ.app X₁ = u ≫ g) (hg₂ : η₂ ≫ δ.app X₂ = g ≫ T.map u) :
    Function.Bijective fun f : X₂ ⟶ Y ↦ u ≫ f := by
  have key (f : X₂ ⟶ Y) : g ≫ T.map (u ≫ f) ≫ inv (δ.app Y) ≫ ε.app Y = f := by
    rw [T.map_comp, Category.assoc, ← reassoc_of% hg₂, ← δ.naturality_assoc,
      IsIso.hom_inv_id_assoc, ε.naturality, reassoc_of% h₂]
    rfl
  refine ⟨fun f f' h ↦ ?_, fun f ↦ ⟨g ≫ T.map f ≫ inv (δ.app Y) ≫ ε.app Y, ?_⟩⟩
  · rw [← key f, ← key f', show u ≫ f = u ≫ f' from h]
  · dsimp only
    rw [← reassoc_of% hg₁, ← δ.naturality_assoc, IsIso.hom_inv_id_assoc, ε.naturality,
      reassoc_of% h₁]
    rfl

private lemma eq_zero_of_halving [T.Additive] {D W : T ⟶ T} {V Y : 𝒟} [IsIso (δ.app Y)]
    (α : V ⟶ T.obj V) (hα : α ≫ ε.app V = 𝟙 V) (hα' : α ≫ δ.app V + α ≫ δ.app V +
      α ≫ D.app V = α + α)
    (hW : W ≫ δ = δ ≫ D) (hWε : W.app Y ≫ ε.app Y = ε.app Y + ε.app Y)
    (hD : D.app V ≫ ε.app V = ε.app V) (y : V ⟶ Y) : y = 0 := by
  let s := α ≫ T.map y ≫ inv (δ.app Y)
  have hs : s ≫ δ.app Y = α ≫ T.map y := by simp [s]
  have hα₂ : α ≫ T.map y ≫ δ.app Y + α ≫ T.map y ≫ δ.app Y + α ≫ T.map y ≫ D.app Y =
      α ≫ T.map y + α ≫ T.map y := by
    simpa using hα' =≫ T.map y
  -- The sums `s` satisfy the same relation as the family `W` of multiplicities.
  have h₁ : s ≫ W.app Y + (s ≫ δ.app Y + s ≫ δ.app Y) = s + s := by
    rw [← cancel_mono (δ.app Y)]
    have := NatTrans.congr_app hW Y
    simp only [NatTrans.comp_app] at this
    simp only [Preadditive.add_comp, Category.assoc, this]
    simp only [reassoc_of% hs, hs]
    rw [add_comm]
    exact hα₂
  have h₂ : y + y = 0 := by
    have h := h₁ =≫ ε.app Y
    simp only [Preadditive.add_comp, Category.assoc, hWε, Preadditive.comp_add, hs] at h
    simpa [reassoc_of% hα] using h
  have h₃ : (α - α ≫ δ.app V) ≫ ε.app V + (α - α ≫ δ.app V) ≫ ε.app V = 𝟙 V := by
    rw [← Preadditive.add_comp, show α - α ≫ δ.app V + (α - α ≫ δ.app V) = α ≫ D.app V by
      rw [sub_add_sub_comm, ← hα', add_sub_cancel_left], Category.assoc, hD, hα]
  rw [← Category.id_comp y, ← h₃, Preadditive.add_comp, ← Preadditive.comp_add, h₂, comp_zero]

end Formal

end TauCeti

namespace CategoryTheory.NatTrans

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
  {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The transformation of derived functors induced by a transformation of exact functors is
additive in the transformation. -/
lemma mapDerivedCategory_add (τ τ' : F ⟶ G) :
    NatTrans.mapDerivedCategory (τ + τ') =
      NatTrans.mapDerivedCategory τ + NatTrans.mapDerivedCategory τ' := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C₁ (.up ℤ)) fun K ↦ ?_
  have h : (NatTrans.mapHomologicalComplex (τ + τ') (.up ℤ)).app K =
      (NatTrans.mapHomologicalComplex τ (.up ℤ)).app K +
        (NatTrans.mapHomologicalComplex τ' (.up ℤ)).app K := by ext; simp
  simp [NatTrans.mapDerivedCategory_app_Q_obj, h, Q.map_add]

end CategoryTheory.NatTrans

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {H : C ⥤ C} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {δ : H ⟶ H} {ε : H ⟶ 𝟭 C}

/-- The coaction on a stalk complex attached to a morphism to `H X`. -/
private noncomputable def stalkMap (H : C ⥤ C) [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] {X X' : C} (α : X ⟶ H.obj X') (n : ℤ) :
    (singleFunctor C n).obj X ⟶ H.mapDerivedCategory.obj ((singleFunctor C n).obj X') :=
  (singleFunctor C n).map α ≫ (H.mapDerivedCategorySingleFunctor n).inv.app X'

private lemma stalkMap_comp_counit {X X' : C} (α : X ⟶ H.obj X') (n : ℤ) :
    stalkMap H α n ≫ (NatTrans.mapDerivedCategory ε ≫
      (Functor.mapDerivedCategoryIdIso C).hom).app _ = (singleFunctor C n).map (α ≫ ε.app X') := by
  rw [NatTrans.mapDerivedCategory_comp_mapDerivedCategoryIdIso_hom_app_singleFunctor_obj]
  simp [stalkMap]

private lemma stalkMap_comp_app (τ : H ⟶ H) {X X' : C} (α : X ⟶ H.obj X') (n : ℤ) :
    stalkMap H α n ≫ (NatTrans.mapDerivedCategory τ).app _ = stalkMap H (α ≫ τ.app X') n := by
  rw [NatTrans.mapDerivedCategory_app_singleFunctor_obj]
  simp [stalkMap]

private lemma map_comp_stalkMap {X X' X'' : C} (f : X'' ⟶ X) (α : X ⟶ H.obj X') (n : ℤ) :
    (singleFunctor C n).map f ≫ stalkMap H α n = stalkMap H (f ≫ α) n := by
  simp [stalkMap]

private lemma stalkMap_comp_map {X X' X'' : C} (α : X ⟶ H.obj X') (f : X' ⟶ X'') (n : ℤ) :
    stalkMap H α n ≫ H.mapDerivedCategory.map ((singleFunctor C n).map f) =
      stalkMap H (α ≫ H.map f) n := by
  have h := (H.mapDerivedCategorySingleFunctor n).inv.naturality f
  dsimp at h
  simp [stalkMap, h]

private lemma stalkMap_add {X X' : C} (α β : X ⟶ H.obj X') (n : ℤ) :
    stalkMap H (α + β) n = stalkMap H α n + stalkMap H β n := by
  simp [stalkMap, Functor.map_add]

/-- **The telescoping criterion.** Let `H` be an exact endofunctor of `C` with a counit `ε` and an
endomorphism `δ`, and let `u : X₁ ⟶ X₂` be a morphism of `C`. Suppose given sections `η₁` and `η₂`
of the counit on `X₁` and `X₂`, and a morphism `g : X₂ ⟶ H(X₁)` which factors `η₁ ≫ δ` through `u`
and which is sent to `η₂ ≫ δ` by `u`. If the derived transformation of `δ` is invertible on an
object `Y` of `D(C)`, then precomposition with `u` is bijective on the morphisms to `Y` in every
degree. -/
theorem singleFunctor_map_comp_bijective_of_telescoping {X₁ X₂ : C} (u : X₁ ⟶ X₂)
    (η₁ : X₁ ⟶ H.obj X₁) (η₂ : X₂ ⟶ H.obj X₂) (g : X₂ ⟶ H.obj X₁)
    (h₁ : η₁ ≫ ε.app X₁ = 𝟙 X₁) (h₂ : η₂ ≫ ε.app X₂ = 𝟙 X₂)
    (hg₁ : η₁ ≫ δ.app X₁ = u ≫ g) (hg₂ : η₂ ≫ δ.app X₂ = g ≫ H.map u)
    {Y : DerivedCategory C} (hY : IsIso ((NatTrans.mapDerivedCategory δ).app Y)) (n : ℤ) :
    Function.Bijective fun f : (singleFunctor C n).obj X₂ ⟶ Y ↦ (singleFunctor C n).map u ≫ f :=
  comp_bijective_of_telescoping (δ := NatTrans.mapDerivedCategory δ)
    (ε := NatTrans.mapDerivedCategory ε ≫ (Functor.mapDerivedCategoryIdIso C).hom) _
    (stalkMap H η₁ n) (stalkMap H η₂ n) (stalkMap H g n)
    (by rw [stalkMap_comp_counit, h₁]; exact CategoryTheory.Functor.map_id _ _)
    (by rw [stalkMap_comp_counit, h₂]; exact CategoryTheory.Functor.map_id _ _)
    (by rw [stalkMap_comp_app, hg₁, map_comp_stalkMap])
    (by rw [stalkMap_comp_app, hg₂, stalkMap_comp_map])

/-- **The halving criterion.** Let `H` be an exact endofunctor of `C` with a counit `ε` and an
endomorphism `δ`. Let `D` and `W` be endomorphisms of `H` such that `W ≫ δ = δ ≫ D`,
`W ≫ ε = 2 ε` and `D ≫ ε = ε`. Suppose that the object `V` of `C` has a section `α : V ⟶ H(V)` of
the counit such that `2 (α - α ≫ δ) = α ≫ D`. If the derived transformation of `δ` is invertible on
an object `Y` of `D(C)`, then every morphism from `V`, placed in any degree, to `Y` vanishes.

For null sequences, `δ` is the difference `(xₖ)ₖ ↦ (xₖ - xₖ₊₁)ₖ`, `D` repeats every term twice, and
`W` sends `(xₖ)ₖ` to `(2 x₀, x₀ + x₁, 2 x₁, x₁ + x₂, …)`. -/
theorem singleFunctor_hom_eq_zero_of_halving {D W : H ⟶ H} (hW : W ≫ δ = δ ≫ D)
    (hWε : W ≫ ε = ε + ε) (hD : D ≫ ε = ε) {V : C} (α : V ⟶ H.obj V)
    (hα : α ≫ ε.app V = 𝟙 V) (hα' : α ≫ δ.app V + α ≫ δ.app V + α ≫ D.app V = α + α)
    {Y : DerivedCategory C} (hY : IsIso ((NatTrans.mapDerivedCategory δ).app Y)) (n : ℤ)
    (y : (singleFunctor C n).obj V ⟶ Y) : y = 0 := by
  refine eq_zero_of_halving (δ := NatTrans.mapDerivedCategory δ)
    (ε := NatTrans.mapDerivedCategory ε ≫ (Functor.mapDerivedCategoryIdIso C).hom)
    (D := NatTrans.mapDerivedCategory D) (W := NatTrans.mapDerivedCategory W)
    (stalkMap H α n) ?_ ?_ ?_ ?_ ?_ y
  · rw [stalkMap_comp_counit, hα]
    exact CategoryTheory.Functor.map_id _ _
  · rw [stalkMap_comp_app, stalkMap_comp_app, ← stalkMap_add, ← stalkMap_add, hα', stalkMap_add]
  · rw [← NatTrans.mapDerivedCategory_comp, hW, NatTrans.mapDerivedCategory_comp]
  · rw [← NatTrans.comp_app, ← Category.assoc, ← NatTrans.mapDerivedCategory_comp, hWε,
      NatTrans.mapDerivedCategory_add, Preadditive.add_comp, NatTrans.app_add]
  · rw [← NatTrans.comp_app, ← Category.assoc, ← NatTrans.mapDerivedCategory_comp, hD]

end TauCeti
