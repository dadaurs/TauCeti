/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-!
# Pulling back morphisms out of free sheaves

Let `σ : 𝒪_X^I ⟶ M` be a morphism of modules on a scheme `X`, for instance the inverse of a
trivialization of `M`, and let `g : Y ⟶ X` be a morphism of schemes. The pullback `g^* 𝒪_X^I` is
canonically `𝒪_Y^I`, so `g^* σ` can be read as a morphism `𝒪_Y^I ⟶ g^* M`. This file defines that
morphism, `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom g σ`, and proves its compatibility with
composites and with commutative squares of schemes. These replace the comparison isomorphisms of
the pulled back free sheaves in computations with trivializations.

A morphism out of `𝒪_X^I` is a family of global sections. So a morphism `𝒪_Y^I ⟶ g^* M` is the
pullback of a morphism `𝒪_X^I ⟶ M` as soon as every global section of `g^* M` is the pullback of a
global section of `M`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackObjFreeIso`: the isomorphism `g^* 𝒪_X^I ≅ 𝒪_Y^I`.
* `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom`: the pullback of a morphism out of a free
  sheaf.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom_pullbackFreeHom` and
  `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom_pullbackFreeHom_of_commSq`: compatibility with
  composites and with commutative squares.
* `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_comp` and
  `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_commSq`: two
  morphisms out of free sheaves that agree around a commutative square also agree around the
  squares obtained from it by restriction and by pasting.
* `AlgebraicGeometry.Scheme.Modules.exists_pullbackFreeHom_eq_of_surjective_pullbackSections`:
  morphisms out of free sheaves lift as soon as global sections do.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y Z : Scheme.{u}} {I : Type u} [Finite I]

/-! ### Pulling back morphisms out of free sheaves -/

/-- The identification `g^* 𝒪_X^I ≅ 𝒪_Y^I` of the pullback of a free sheaf, as an isomorphism of
modules on the source. It is Mathlib's `SheafOfModules.pullbackObjFreeIso`, whose composites are
formed in `SheafOfModules` and are not reducibly composites in `Y.Modules`. Giving it this type
lets `rw` and `simp` find the composites below. -/
def pullbackObjFreeIso (g : Y ⟶ X) (I : Type u) [Finite I] :
    (pullback g).obj (free X I).obj ≅ (free Y I).obj :=
  SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I

/-- The basis section `ιFree i` of the free sheaf `𝒪_X^I`, as a morphism of modules on `X`. The
type is given for the same reason as in `pullbackObjFreeIso`. -/
private def freeι (X : Scheme.{u}) (i : I) : 𝟙_ X.Modules ⟶ (free X I).obj :=
  SheafOfModules.ιFree i

/-- `free_obj_hom_ext` in terms of `freeι`. -/
private lemma freeι_hom_ext {M : X.Modules} {a b : (free X I).obj ⟶ M}
    (h : ∀ i, freeι X i ≫ a = freeι X i ≫ b) : a = b :=
  free_obj_hom_ext h

/-- `ιFree_pullbackObjFreeIso_inv` in terms of `freeι` and `pullbackObjFreeIso`. -/
private lemma freeι_pullbackObjFreeIso_inv (g : Y ⟶ X) (i : I) :
    freeι Y i ≫ (pullbackObjFreeIso g I).inv =
      (pullbackObjUnitIso g).inv ≫ (pullback g).map (freeι X i) :=
  ιFree_pullbackObjFreeIso_inv g i

/-- The identifications `g^* 𝒪^I ≅ 𝒪^I` are compatible with composition. -/
@[reassoc]
lemma pullbackObjFreeIso_inv_comp_congr (g : Z ⟶ Y) (h : Y ⟶ X) {k : Z ⟶ X} (w : g ≫ h = k) :
    (pullbackObjFreeIso g I).inv ≫ (pullback g).map (pullbackObjFreeIso h I).inv ≫
        (pullbackComp g h).hom.app (free X I).obj ≫ (pullbackCongr w).hom.app (free X I).obj =
      (pullbackObjFreeIso k I).inv := by
  refine freeι_hom_ext fun i ↦ ?_
  have h₁ := (pullbackComp g h).hom.naturality (freeι X i)
  have h₂ := (pullbackCongr w).hom.naturality (freeι X i)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  rw [reassoc_of% freeι_pullbackObjFreeIso_inv, ← Functor.map_comp_assoc,
    freeι_pullbackObjFreeIso_inv, Functor.map_comp_assoc, freeι_pullbackObjFreeIso_inv,
    reassoc_of% h₁, h₂, ← pullbackObjUnitIso_inv_comp_congr g h w]
  simp

/-- The pullback along `g` of a morphism `σ : 𝒪_X^I ⟶ M` out of a free sheaf, as a morphism
`𝒪_Y^I ⟶ g^* M` out of the free sheaf on the source of `g`. -/
def pullbackFreeHom (g : Y ⟶ X) {M : X.Modules} (σ : (free X I).obj ⟶ M) :
    (free Y I).obj ⟶ (pullback g).obj M :=
  (pullbackObjFreeIso g I).inv ≫ (pullback g).map σ

/-- The pullback of a morphism `σ` out of a free sheaf is the pullback of `σ`, read through the
identification `g^* 𝒪_X^I ≅ 𝒪_Y^I`. -/
lemma pullbackFreeHom_def (g : Y ⟶ X) {M : X.Modules} (σ : (free X I).obj ⟶ M) :
    pullbackFreeHom g σ = (pullbackObjFreeIso g I).inv ≫ (pullback g).map σ :=
  (rfl)

/-- The pullback of a morphism `σ` out of a free sheaf is the pullback of `σ`, read through the
identification `g^* 𝒪_X^I ≅ 𝒪_Y^I`. -/
@[reassoc (attr := simp)]
lemma pullbackObjFreeIso_hom_pullbackFreeHom (g : Y ⟶ X) {M : X.Modules}
    (σ : (free X I).obj ⟶ M) :
    (pullbackObjFreeIso g I).hom ≫ pullbackFreeHom g σ = (pullback g).map σ :=
  Iso.hom_inv_id_assoc _ _

/-- Pulling back a morphism out of a free sheaf is compatible with composition on the right. -/
@[reassoc]
lemma pullbackFreeHom_comp (g : Y ⟶ X) {M N : X.Modules} (σ : (free X I).obj ⟶ M) (θ : M ⟶ N) :
    pullbackFreeHom g (σ ≫ θ) = pullbackFreeHom g σ ≫ (pullback g).map θ := by
  simp [pullbackFreeHom]

/-- The pullback along `g` of a morphism out of a free sheaf is an isomorphism if and only if
the pullback of the morphism is. -/
lemma isIso_pullbackFreeHom_iff (g : Y ⟶ X) {M : X.Modules} (σ : (free X I).obj ⟶ M) :
    IsIso (pullbackFreeHom g σ) ↔ IsIso ((pullback g).map σ) :=
  isIso_comp_left_iff _ _

/-- Pulling back a morphism out of a free sheaf along a composite is pulling it back
successively. -/
@[reassoc]
lemma pullbackFreeHom_pullbackFreeHom (g : Z ⟶ Y) (h : Y ⟶ X) {k : Z ⟶ X} (w : g ≫ h = k)
    {M : X.Modules} (σ : (free X I).obj ⟶ M) :
    pullbackFreeHom g (pullbackFreeHom h σ) ≫ (pullbackComp g h).hom.app M ≫
        (pullbackCongr w).hom.app M =
      pullbackFreeHom k σ := by
  have h₁ := (pullbackComp g h).hom.naturality σ
  have h₂ := (pullbackCongr w).hom.naturality σ
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  rw [pullbackFreeHom_def, pullbackFreeHom_def, pullbackFreeHom_def, Functor.map_comp,
    Category.assoc, Category.assoc, reassoc_of% h₁, h₂,
    pullbackObjFreeIso_inv_comp_congr_assoc g h w]

/-- Pulling back a morphism out of a free sheaf along the two sides of a commutative square of
schemes gives the same morphism, through the comparison of the composite pullbacks. -/
@[reassoc]
lemma pullbackFreeHom_pullbackFreeHom_of_commSq {W : Scheme.{u}} {t : Z ⟶ Y} {l : Z ⟶ W}
    {r : Y ⟶ X} {b : W ⟶ X} (sq : CommSq t l r b) {M : X.Modules} (σ : (free X I).obj ⟶ M) :
    pullbackFreeHom t (pullbackFreeHom r σ) ≫ (pullbackCompIsoOfCommSq sq).hom.app M =
      pullbackFreeHom l (pullbackFreeHom b σ) := by
  rw [pullbackCompIsoOfCommSq_hom_app, ← Category.assoc ((pullbackComp t r).hom.app M),
    ← Category.assoc, ← Category.assoc, Category.assoc (pullbackFreeHom t _),
    pullbackFreeHom_pullbackFreeHom t r sq.w, ← pullbackFreeHom_pullbackFreeHom l b rfl]
  simp [pullbackCongr]

section Pasting

variable {D₀ D₁ D₂ X₀ X₁ X₂ : Scheme.{u}}

/-- The comparison of composite pullbacks around a square with a triangle pasted on each of its
two sources is the comparison around the resulting square. -/
private lemma pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_hom_app {κ : D₀ ⟶ D₁}
    {a₁ : D₁ ⟶ X₁} {a₀ : D₀ ⟶ X₁} (hκ : κ ≫ a₁ = a₀) {ρ : D₁ ⟶ D₂} {F : D₀ ⟶ D₂}
    (hρ : κ ≫ ρ = F) {G : X₁ ⟶ X₂} {a₂ : D₂ ⟶ X₂} (sq₁ : CommSq a₁ ρ G a₂)
    (sq₀ : CommSq a₀ F G a₂) (M : X₂.Modules) :
    (pullbackComp κ a₁).hom.app ((pullback G).obj M) ≫
        (pullbackCongr hκ).hom.app ((pullback G).obj M) ≫
          (pullbackCompIsoOfCommSq sq₀).hom.app M =
      (pullback κ).map ((pullbackCompIsoOfCommSq sq₁).hom.app M) ≫
        (pullbackComp κ ρ).hom.app ((pullback a₂).obj M) ≫
          (pullbackCongr hρ).hom.app ((pullback a₂).obj M) := by
  subst hκ hρ
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [← pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app κ ρ a₂ rfl M,
    pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

/-- The comparison of composite pullbacks around a vertically pasted square, with the composite
vertical morphisms replaced by equal ones. -/
private lemma pullback_map_pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_hom_app
    {a₀ : D₀ ⟶ X₀} {q : D₀ ⟶ D₁} {r : X₀ ⟶ X₁} {a₁ : D₁ ⟶ X₁} {F : D₁ ⟶ D₂} {G : X₁ ⟶ X₂}
    {a₂ : D₂ ⟶ X₂} {q' : D₀ ⟶ D₂} {r' : X₀ ⟶ X₂} (sq₁ : CommSq a₀ q r a₁)
    (sq₂ : CommSq a₁ F G a₂) (sq : CommSq a₀ q' r' a₂) (hq : q ≫ F = q') (hr : r ≫ G = r')
    (M : X₂.Modules) :
    (pullback a₀).map ((pullbackComp r G).hom.app M ≫ (pullbackCongr hr).hom.app M) ≫
        (pullbackCompIsoOfCommSq sq).hom.app M =
      (pullbackCompIsoOfCommSq sq₁).hom.app ((pullback G).obj M) ≫
        (pullback q).map ((pullbackCompIsoOfCommSq sq₂).hom.app M) ≫
          (pullbackComp q F).hom.app ((pullback a₂).obj M) ≫
            (pullbackCongr hq).hom.app ((pullback a₂).obj M) := by
  subst hq hr
  simpa [pullbackCongr_refl] using pullbackCompIsoOfCommSq_vert_comp_hom_app sq₁ sq₂ M

/-- **Restricting a compatibility along a factorization.** Let `σ : 𝒪^I ⟶ G^* M` on `X₁` and
`ψ : 𝒪^I ⟶ a₂^* M` on `D₂` have the same pullback to `D₁`, around a commutative square
`a₁ ≫ G = ρ ≫ a₂`. Then they have the same pullback to `D₀` along `κ : D₀ ⟶ D₁`, around the
square `(κ ≫ a₁) ≫ G = (κ ≫ ρ) ≫ a₂`. -/
lemma pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_comp {κ : D₀ ⟶ D₁} {a₁ : D₁ ⟶ X₁}
    {a₀ : D₀ ⟶ X₁} (hκ : κ ≫ a₁ = a₀) {ρ : D₁ ⟶ D₂} {F : D₀ ⟶ D₂} (hρ : κ ≫ ρ = F)
    {G : X₁ ⟶ X₂} {a₂ : D₂ ⟶ X₂} (sq₁ : CommSq a₁ ρ G a₂) (sq₀ : CommSq a₀ F G a₂)
    {M : X₂.Modules} (σ : (free X₁ I).obj ⟶ (pullback G).obj M)
    (ψ : (free D₂ I).obj ⟶ (pullback a₂).obj M)
    (h : pullbackFreeHom a₁ σ ≫ (pullbackCompIsoOfCommSq sq₁).hom.app M = pullbackFreeHom ρ ψ) :
    pullbackFreeHom a₀ σ ≫ (pullbackCompIsoOfCommSq sq₀).hom.app M = pullbackFreeHom F ψ := by
  rw [← pullbackFreeHom_pullbackFreeHom κ a₁ hκ, Category.assoc, Category.assoc,
    pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_hom_app hκ hρ sq₁ sq₀ M,
    ← pullbackFreeHom_comp_assoc, h, pullbackFreeHom_pullbackFreeHom κ ρ hρ]

/-- **Pasting a compatibility with a square.** Let `σ : 𝒪^I ⟶ r^* G^* M` on `X₀` and
`ψ : 𝒪^I ⟶ a₁^* G^* M` on `D₁` have the same pullback to `D₀`, around a commutative square
`a₀ ≫ r = q ≫ a₁`. Then, around the square pasted with `a₁ ≫ G = F ≫ a₂`, the morphism `σ`
read in `(r ≫ G)^* M` and the morphism `ψ` read in `F^* a₂^* M` have the same pullback to
`D₀`. -/
lemma pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_commSq {a₀ : D₀ ⟶ X₀} {q : D₀ ⟶ D₁}
    {r : X₀ ⟶ X₁} {a₁ : D₁ ⟶ X₁} {F : D₁ ⟶ D₂} {G : X₁ ⟶ X₂} {a₂ : D₂ ⟶ X₂} {q' : D₀ ⟶ D₂}
    {r' : X₀ ⟶ X₂} (sq₁ : CommSq a₀ q r a₁) (sq₂ : CommSq a₁ F G a₂) (sq : CommSq a₀ q' r' a₂)
    (hq : q ≫ F = q') (hr : r ≫ G = r') {M : X₂.Modules}
    (σ : (free X₀ I).obj ⟶ (pullback r).obj ((pullback G).obj M))
    (ψ : (free D₁ I).obj ⟶ (pullback a₁).obj ((pullback G).obj M))
    (h : pullbackFreeHom a₀ σ ≫ (pullbackCompIsoOfCommSq sq₁).hom.app ((pullback G).obj M) =
      pullbackFreeHom q ψ) :
    pullbackFreeHom a₀ (σ ≫ (pullbackComp r G).hom.app M ≫ (pullbackCongr hr).hom.app M) ≫
        (pullbackCompIsoOfCommSq sq).hom.app M =
      pullbackFreeHom q (ψ ≫ (pullbackCompIsoOfCommSq sq₂).hom.app M) ≫
        (pullbackComp q F).hom.app ((pullback a₂).obj M) ≫
          (pullbackCongr hq).hom.app ((pullback a₂).obj M) := by
  rw [pullbackFreeHom_comp, Category.assoc,
    pullback_map_pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_hom_app sq₁ sq₂ sq hq hr M,
    reassoc_of% h, pullbackFreeHom_comp, Category.assoc]

end Pasting

/-! ### Lifting morphisms out of free sheaves -/

/-- If every global section of `g^* M` is the pullback of a global section of `M`, then every
morphism `𝒪_Y^I ⟶ g^* M` out of a free sheaf is the pullback of a morphism `𝒪_X^I ⟶ M`. -/
theorem exists_pullbackFreeHom_eq_of_surjective_pullbackSections (g : Y ⟶ X) (M : X.Modules)
    (h : Function.Surjective (g.pullbackSections M ⊤))
    (a : (free Y I).obj ⟶ (pullback g).obj M) :
    ∃ σ : (free X I).obj ⟶ M, pullbackFreeHom g σ = a := by
  choose s hs using fun i ↦ h (((pullback g).obj M).unitHomEquivTop (freeι Y i ≫ a))
  let σ : (free X I).obj ⟶ M := Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I)
    fun i ↦ M.unitHomEquivTop.symm (s i)
  have hσ (i : I) : freeι X i ≫ σ = M.unitHomEquivTop.symm (s i) := Cofan.IsColimit.fac _ _ i
  refine ⟨σ, freeι_hom_ext fun i ↦ ?_⟩
  rw [pullbackFreeHom_def, reassoc_of% freeι_pullbackObjFreeIso_inv, ← Functor.map_comp, hσ,
    ← unitHomEquivTop_symm_pullbackSections, hs, Equiv.symm_apply_apply]
  rfl

end AlgebraicGeometry.Scheme.Modules
