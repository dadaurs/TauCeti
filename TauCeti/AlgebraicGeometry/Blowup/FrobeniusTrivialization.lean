/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.AmpleUniform
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.AlgebraicGeometry.Frobenius.IdealPower
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.IdealSheaf.Power
public import TauCeti.AlgebraicGeometry.VectorBundle.IsoLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit.Object
public import TauCeti.AlgebraicGeometry.VectorBundle.Perfection
import TauCeti.AlgebraicGeometry.Modules.Pullback.Free

/-!
# Trivializing a vector bundle near an ample divisor after a Frobenius twist

Let `X` be proper over a Noetherian ring `R`, with structure morphism `f : X ⟶ Spec R`, and let
`J` be an effective Cartier ideal sheaf on `X` whose class is ample, with `D = V(J)` the divisor
it cuts out. The model case is the blowup of `Spec R` in an ideal, or its restriction over an
open subset of `Spec R`, with `D` the exceptional divisor. A vector bundle `E` on `X` with a
trivialization `φ` on `D` need not be trivial on a neighbourhood of `D`. In characteristic `p` it
becomes so after a Frobenius twist, compatibly with `φ`; this file proves that, in three forms.

A trivialization is handled through its inverse, a morphism `𝒪^I ⟶ E` out of a free sheaf. The
pullback of such a morphism `σ` along `g`, read as a morphism out of the free sheaf on the source
of `g`, is `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom g σ`.

* *Lifting from a thickening*
  (`AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_pullbackFreeHom_pow_eq`).
  There is `n₀ > 0` such that for `n ≥ n₀`, every vector bundle `G` on `X` and every
  trivialization `τ` of `G` on the thickening `V(Jⁿ)`, the inverse of `τ` is the restriction of a
  morphism `σ : 𝒪_X^I ⟶ G`. No characteristic is assumed. The restriction of `G` to `D` is free,
  so `H¹(X, G ⊗ Jⁿ) = 0` by uniform Serre vanishing, with a bound independent of `G`, and the
  sections of `G` on `V(Jⁿ)` lift to `X`.
* *Frobenius form*
  (`AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_pullbackFreeHom_iterateFrobenius_eq`).
  In characteristic `p`, for `p ^ e ≥ n₀`, every vector bundle `E` on `X` and every trivialization
  `φ` of `E` on `D`, there is a morphism `σ : 𝒪_X^I ⟶ F^{e,*} E` to the `e`-fold Frobenius twist
  of `E` whose restriction to `D` is the pullback of `φ⁻¹` along the `e`-fold Frobenius of `D`.
  The `e`-fold Frobenius of `X` maps the thickening `V(J ^ p ^ e)` to `D`, so the pullback of `φ`
  trivializes `F^{e,*} E` on that thickening, where the first form applies. The uniformity of
  `n₀` is what makes a single `e` serve all `E`.
* *On perfections*
  (`AlgebraicGeometry.Scheme.IdealSheafData.exists_pullbackFreeHom_perfection_eq_and_isIso`).
  For every vector bundle `E'` on the perfection of `X` and every trivialization `φ'` of `E'` on
  the perfection of `D`, the inverse of `φ'` is the restriction of a morphism `σ' : 𝒪^I ⟶ E'`,
  and `σ'` is an isomorphism over an open subset of `Spec R` containing every point whose fibre
  in `X` lies in `D`. The perfections are the limits of the Frobenius towers, so `E'` comes from
  a vector bundle on a stage of the tower of `X`, and `φ'` from a trivialization on a later stage
  of the tower of `D`; the Frobenius form applies there.

In all three forms the isomorphism locus of the morphism out of the free sheaf contains `D`,
since its restriction to `D` is an isomorphism. As `f` is closed, the points of `Spec R` whose
fibre lies in that isomorphism locus form an open subset
(`AlgebraicGeometry.Scheme.Hom.fiberSubsetOpen`), over which the morphism is an isomorphism
(`AlgebraicGeometry.Scheme.Modules.Hom.isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen`),
and which contains every point whose fibre lies in `D`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom`: the pullback of a morphism out of a free
  sheaf, with its compatibility with composites
  (`AlgebraicGeometry.Scheme.Modules.pullbackFreeHom_pullbackFreeHom`) and with commutative
  squares of schemes;
* `AlgebraicGeometry.Scheme.Modules.exists_pullbackFreeHom_eq_of_surjective_pullbackSections` and
  `AlgebraicGeometry.Scheme.IdealSheafData.exists_pullbackFreeHom_subschemeι_eq`: morphisms out
  of free sheaves lift as soon as global sections do, in particular from a closed subscheme
  `V(K)` when `H¹(X, G ⊗ K) = 0`;
* `CategoryTheory.Limits.IsLimit.exists_pullbackFreeHom_eq_of_finiteLocallyFree`: a morphism from
  a free sheaf to the pullback of a vector bundle to a cofiltered limit of schemes comes from a
  stage;
* the three forms of the trivialization theorem above.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 4, for descent of vector bundles on perfect schemes.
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
lemma pullbackObjFreeIso_inv_comp (g : Z ⟶ Y) (h : Y ⟶ X) {k : Z ⟶ X} (w : g ≫ h = k) :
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
    Category.assoc, Category.assoc, reassoc_of% h₁, h₂, pullbackObjFreeIso_inv_comp_assoc g h w]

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

/-! ### The points of the base over which a morphism is an isomorphism -/

/-- For a closed morphism `f : X ⟶ S` and a morphism of modules `σ` on `X`, the pullback of `σ`
along a morphism lying over the open subset of `S` of the points whose fibre lies in the
isomorphism locus of `σ` is an isomorphism. -/
theorem Hom.isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen {M N : X.Modules}
    (σ : M ⟶ N) (f : X ⟶ Y) [UniversallyClosed f] (g : Z ⟶ X)
    (h : Set.range (g ≫ f) ⊆ f.fiberSubsetOpen σ.isoLocus) :
    IsIso ((pullback g).map σ) :=
  isIso_pullback_map_of_range_subset_isoLocus σ g <| by
    rintro _ ⟨t, rfl⟩
    exact (f.mem_fiberSubsetOpen _ _).mp (h ⟨t, rfl⟩) (g t) rfl

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

variable {X S T : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} (σ : E.obj ⟶ F.obj)

/-- A point of the base whose fibre lies in the image of a morphism along which the pullback of
a morphism `σ` of finite locally free sheaves is an isomorphism, lies in the open subset of the
base of the points whose fibre lies in the isomorphism locus of `σ`. -/
theorem mem_fiberSubsetOpen_isoLocus_of_isIso_pullback_map (f : X ⟶ S) [UniversallyClosed f]
    (g : T ⟶ X) [IsIso ((Scheme.Modules.pullback g).map σ)] {s : S}
    (hs : f ⁻¹' {s} ⊆ Set.range g) : s ∈ f.fiberSubsetOpen σ.isoLocus :=
  (f.mem_fiberSubsetOpen _ s).mpr fun _ hx ↦
    range_subset_isoLocus_of_isIso_pullback_map σ g (hs hx)

/-- A morphism of finite locally free sheaves whose pullback along a surjective morphism is an
isomorphism is an isomorphism. -/
theorem isIso_of_isIso_pullback_map_of_surjective (g : T ⟶ X) [Surjective g]
    [IsIso ((Scheme.Modules.pullback g).map σ)] : IsIso σ := by
  refine Hom.isoLocus_eq_top_iff.mp (top_unique fun x _ ↦ ?_)
  exact range_subset_isoLocus_of_isIso_pullback_map σ g (g.surjective x)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {K : Type u} [Category.{u} K] [IsCofiltered K] {D : K ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D}

/-- A morphism from a free sheaf on a cofiltered limit of quasi-compact quasi-separated schemes
with affine transitions to the pullback of a finite locally free sheaf on a stage is the pullback
of a morphism out of the free sheaf on a later stage. -/
theorem exists_pullbackFreeHom_eq_of_finiteLocallyFree (hc : IsLimit c) {i : K}
    (E : FiniteLocallyFreeSheaf (D.obj i)) {I : Type u} [Finite I]
    (a : (free c.pt I).obj ⟶ (Scheme.Modules.pullback (c.π.app i)).obj E.obj) :
    ∃ (j : K) (f : j ⟶ i)
      (β : (free (D.obj j) I).obj ⟶ (Scheme.Modules.pullback (D.map f)).obj E.obj),
      pullbackFreeHom (c.π.app j) β ≫
        (Scheme.Modules.pullbackComp (c.π.app j) (D.map f)).hom.app E.obj ≫
          (pullbackCongr (c.w f)).hom.app E.obj = a := by
  obtain ⟨j, f, b, hb⟩ := hc.exists_pullback_map_eq_of_finiteLocallyFree (free (D.obj i) I) E
    ((Scheme.Modules.pullbackObjFreeIso (c.π.app i) I).hom ≫ a)
  refine ⟨j, f, (Scheme.Modules.pullbackObjFreeIso (D.map f) I).inv ≫ b, ?_⟩
  have hb' : (Scheme.Modules.pullback (c.π.app j)).map b ≫
      (Scheme.Modules.pullbackComp (c.π.app j) (D.map f)).hom.app E.obj ≫
        (pullbackCongr (c.w f)).hom.app E.obj =
      (Scheme.Modules.pullbackComp (c.π.app j) (D.map f)).hom.app (free (D.obj i) I).obj ≫
        (pullbackCongr (c.w f)).hom.app (free (D.obj i) I).obj ≫
          (Scheme.Modules.pullbackObjFreeIso (c.π.app i) I).hom ≫ a := by
    rw [← hb]
    simp
  rw [pullbackFreeHom_def, Functor.map_comp, Category.assoc, Category.assoc, hb',
    pullbackObjFreeIso_inv_comp_assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Limits.IsLimit

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Modules

variable {X : Scheme.{u}} {I : Type u} [Finite I]

/-- **Lifting a morphism out of a free sheaf from a closed subscheme.** Let `G` be a finite
locally free sheaf on `X` and `K` an ideal sheaf with `H¹(X, G ⊗ K) = 0`. Then every morphism
`𝒪^I ⟶ G|_{V(K)}` on the closed subscheme `V(K)` is the restriction of a morphism `𝒪_X^I ⟶ G`. -/
theorem exists_pullbackFreeHom_subschemeι_eq (K : X.IdealSheafData)
    (G : FiniteLocallyFreeSheaf X) (h : Subsingleton (Cohomology (G.obj ⊗ K.sheaf) 1))
    (a : (free K.subscheme I).obj ⟶ (Scheme.Modules.pullback K.subschemeι).obj G.obj) :
    ∃ σ : (free X I).obj ⟶ G.obj, pullbackFreeHom K.subschemeι σ = a :=
  exists_pullbackFreeHom_eq_of_surjective_pullbackSections _ _ (fun t ↦
    let ⟨s, hs⟩ := K.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one G h t
    ⟨s, (K.subschemeι.pullbackSectionsLE_top G.obj s).symm.trans hs⟩) a

/-! ### Lifting a trivialization from a thickening of an ample divisor -/

variable {J : X.IdealSheafData} {R : Type u} [CommRing R] [IsNoetherianRing R]
  (f : X ⟶ Spec (.of R)) [IsProper f]

include f in
/-- **Lifting a trivialization from a thickening of an ample divisor.** Let `X` be proper over a
Noetherian ring and `J` an effective Cartier ideal sheaf on `X` whose class is ample. There is
`n₀ > 0` such that for all `n ≥ n₀`, every finite locally free sheaf `G` on `X` and every
trivialization `τ` of the restriction of `G` to the thickening `V(Jⁿ)`, there is a morphism
`σ : 𝒪_X^I ⟶ G` whose restriction to `V(Jⁿ)` is `τ⁻¹`. Its isomorphism locus contains `V(J)`,
so `σ` is an isomorphism over the open subset `f.fiberSubsetOpen σ.isoLocus` of the base, which
contains every point whose fibre lies in `V(J)`. The bound `n₀` does not depend on `G`. -/
theorem exists_forall_pullbackFreeHom_pow_eq (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : FiniteLocallyFreeSheaf X) (I : Type u) [Finite I]
      (τ : (Scheme.Modules.pullback (J ^ n).subschemeι).obj G.obj ≅
        (free (J ^ n).subscheme I).obj),
      ∃ σ : (free X I).obj ⟶ G.obj,
        pullbackFreeHom (J ^ n).subschemeι σ = τ.inv ∧ (J.support : Set X) ⊆ σ.isoLocus := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_subsingleton_cohomology_tensor_pow f hJ hA
  refine ⟨max n₀ 1, by simp, fun n hn G I _ τ ↦ ?_⟩
  have hle : J ^ n ≤ J := J.pow_le_self (Nat.one_le_iff_ne_zero.mp ((le_max_right _ _).trans hn))
  -- The restriction of `G` to `V(J)` is free, being the restriction of that to `V(Jⁿ)`.
  have hfree : Nonempty ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj G ≅
      free J.subscheme I) :=
    ⟨ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj J.subschemeι G) ≪≫
      pullbackIsoFreeOfCompEq τ (inclusion_subschemeι hle))⟩
  obtain ⟨σ, hσ⟩ := (J ^ n).exists_pullbackFreeHom_subschemeι_eq G
    (hn₀ n ((le_max_left _ _).trans hn) G I hfree 1 Nat.one_pos) τ.inv
  have : IsIso ((Scheme.Modules.pullback (J ^ n).subschemeι).map σ) :=
    (isIso_pullbackFreeHom_iff _ σ).mp (hσ ▸ inferInstance)
  refine ⟨σ, hσ, ?_⟩
  rw [← J.range_subschemeι]
  rintro _ ⟨x, rfl⟩
  exact range_subset_isoLocus_of_isIso_pullback_map σ (J ^ n).subschemeι
    ⟨inclusion hle x, by rw [← Scheme.Hom.comp_apply, inclusion_subschemeι]⟩

/-! ### The Frobenius twist of a bundle trivialized on an ample divisor -/

variable {p : ℕ} [Fact p.Prime]

include f in
/-- **Trivializing a Frobenius twist near an ample divisor.** Let `X` be proper over a
Noetherian ring, of characteristic `p`, and `J` an effective Cartier ideal sheaf on `X` whose
class is ample. There is `n₀ > 0` such that for every `e` with `n₀ ≤ p ^ e`, every finite
locally free sheaf `E` on `X` and every trivialization `φ` of the restriction of `E` to `V(J)`,
there is a morphism `σ : 𝒪_X^I ⟶ F^{e,*} E` to the `e`-fold Frobenius twist of `E` whose
restriction to `V(J)` is the pullback of `φ⁻¹` along the `e`-fold Frobenius of `V(J)`. Its
isomorphism locus contains `V(J)`.

The Frobenius twist is what makes the trivialization extend to the thickening `V(J ^ p ^ e)`,
through which the Frobenius of `X` factors over `V(J)`; the bound `n₀` does not depend on `E`. -/
theorem exists_forall_pullbackFreeHom_iterateFrobenius_eq (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) (hX : (p : Γ(X, ⊤)) = 0) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ e : ℕ, n₀ ≤ p ^ e → ∀ (E : FiniteLocallyFreeSheaf X) (I : Type u)
      [Finite I] (φ : (Scheme.Modules.pullback J.subschemeι).obj E.obj ≅ (free J.subscheme I).obj),
      ∃ σ : (free X I).obj ⟶ (Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj E.obj,
        pullbackFreeHom J.subschemeι σ ≫ (pullbackCompIsoOfCommSq (commSq_iterateFrobenius
            J.subschemeι (natCast_eq_zero_of_hom J.subschemeι hX) hX e)).hom.app E.obj =
          pullbackFreeHom (J.subscheme.iterateFrobenius p
            (natCast_eq_zero_of_hom J.subschemeι hX) e) φ.inv ∧
        (J.support : Set X) ⊆ σ.isoLocus := by
  obtain ⟨n₀, h₀, H⟩ := exists_forall_pullbackFreeHom_pow_eq f hJ hA
  refine ⟨n₀, h₀, fun e he E I _ φ ↦ ?_⟩
  have hle : J ^ p ^ e ≤ J := J.pow_le_self (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
  -- The Frobenius of `X` maps the thickening `V(J ^ p ^ e)` to `V(J)`, by `ρ`.
  let ρ : (J ^ p ^ e).subscheme ⟶ J.subscheme := J.subschemePowFrobenius hX le_rfl
  have sq : CommSq (J ^ p ^ e).subschemeι ρ (X.iterateFrobenius p hX e) J.subschemeι :=
    ⟨(J.subschemePowFrobenius_subschemeι hX le_rfl).symm⟩
  -- So the pullback of `φ` along `ρ` trivializes the Frobenius twist of `E` on the thickening.
  have : IsIso (pullbackFreeHom ρ φ.inv) := (isIso_pullbackFreeHom_iff ρ φ.inv).mpr inferInstance
  obtain ⟨σ, hσ, hsupp⟩ := H (p ^ e) he
    ⟨(Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj E.obj,
      isFiniteLocallyFree_pullback _ E.property⟩ I
    (asIso (pullbackFreeHom ρ φ.inv ≫ (pullbackCompIsoOfCommSq sq).inv.app E.obj)).symm
  refine ⟨σ, ?_, hsupp⟩
  exact pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_comp (inclusion_subschemeι hle)
    (J.inclusion_subschemePowFrobenius hX le_rfl hle) sq _ σ φ.inv (by
      rw [hσ, Iso.symm_inv, asIso_hom, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _)

/-! ### Trivializations on the perfection -/

section Perfection

variable {D : Scheme.{u}} (i : D ⟶ X) (hD : (p : Γ(D, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)

/-- Let `i : D ⟶ X` be a morphism of quasi-compact quasi-separated schemes over `𝔽_p`. An
isomorphism `a` from a free sheaf to the pullback along `i^perf` of a finite locally free sheaf
`E'` on the perfection of `X` comes from a stage of the Frobenius towers: up to an isomorphism
`θ`, the sheaf `E'` is the pullback of a finite locally free sheaf `E₀` on the stage `l` of `X`,
and `a`, read through `θ`, is the pullback of an isomorphism `β` over a stage `m` of `D` which
the `d`-fold Frobenius maps to the stage `l`. -/
private lemma exists_isIso_fromPerfectionStage_eq [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace D] [QuasiSeparatedSpace D] (E' : FiniteLocallyFreeSheaf (X.perfection p hX))
    (a : (free (D.perfection p hD) I).obj ⟶
      (Scheme.Modules.pullback (i.perfection p hD hX)).obj E'.obj) [IsIso a] :
    ∃ (l m d : ℕ) (hDd : D.fromPerfectionStage p hD m ≫ D.iterateFrobenius p hD d =
        D.fromPerfectionStage p hD l)
      (_ : X.fromPerfectionStage p hX m ≫ X.iterateFrobenius p hX d =
        X.fromPerfectionStage p hX l)
      (E₀ : FiniteLocallyFreeSheaf X)
      (θ : (Scheme.Modules.pullback (X.fromPerfectionStage p hX l)).obj E₀.obj ≅ E'.obj)
      (β : (free D I).obj ⟶ (Scheme.Modules.pullback (D.iterateFrobenius p hD d)).obj
        ((Scheme.Modules.pullback i).obj E₀.obj)), IsIso β ∧
      pullbackFreeHom (D.fromPerfectionStage p hD m) β ≫
          (Scheme.Modules.pullbackComp _ _).hom.app _ ≫ (pullbackCongr hDd).hom.app _ =
        a ≫ (Scheme.Modules.pullback (i.perfection p hD hX)).map θ.inv ≫
          (pullbackCompIsoOfCommSq
            (commSq_perfection_fromPerfectionStage i hD hX l)).hom.app E₀.obj := by
  obtain ⟨l, E₀, ⟨θ⟩⟩ := exists_pullback_fromPerfectionStage_iso E'
  let E₀D : FiniteLocallyFreeSheaf D :=
    ⟨(Scheme.Modules.pullback i).obj E₀.obj, isFiniteLocallyFree_pullback i E₀.property⟩
  let a' : (free (D.perfection p hD) I).obj ⟶
      (Scheme.Modules.pullback (D.fromPerfectionStage p hD l)).obj E₀D.obj :=
    a ≫ (Scheme.Modules.pullback (i.perfection p hD hX)).map θ.inv ≫
      (pullbackCompIsoOfCommSq (commSq_perfection_fromPerfectionStage i hD hX l)).hom.app E₀.obj
  obtain ⟨k, g, β, hβ⟩ := (D.isLimitPerfectionCone p hD)
    |>.exists_pullbackFreeHom_eq_of_finiteLocallyFree (i := .op ⟨l⟩) E₀D a'
  refine ⟨l, k.unop.down, _, (D.perfectionCone p hD).w g, (X.perfectionCone p hX).w g, E₀, θ, β,
    ?_, hβ⟩
  -- The morphism `β` is an isomorphism, as its pullback to the perfection of `D` is one.
  have : IsIso (pullbackFreeHom ((D.perfectionCone p hD).π.app k) β) := by
    have : IsIso a' := by dsimp only [a']; infer_instance
    rw [← hβ] at this
    exact (isIso_comp_right_iff _ _).1 this
  have : IsIso ((Scheme.Modules.pullback (D.fromPerfectionStage p hD k.unop.down)).map β) :=
    (isIso_pullbackFreeHom_iff _ β).mp this
  exact isIso_of_isIso_pullback_map_of_surjective (E := free D I)
    (F := ⟨(Scheme.Modules.pullback ((D.frobeniusTower p hD).map g)).obj E₀D.obj,
      isFiniteLocallyFree_pullback _ E₀D.property⟩) β (D.fromPerfectionStage p hD k.unop.down)

/-- Let `i : D ⟶ X` be a morphism of schemes over `𝔽_p`, and let the restriction to `D` of a
morphism `σ` from a free sheaf to the `n`-fold Frobenius twist of `M` be the Frobenius pullback of
`ψ`. Then the restriction to the perfection of `D` of the pullback of `σ` to the perfection of `X`
is the pullback of `ψ`. -/
private lemma pullbackFreeHom_perfection_of_pullbackFreeHom_iterateFrobenius (m n : ℕ)
    {M : X.Modules}
    (σ : (free X I).obj ⟶ (Scheme.Modules.pullback (X.iterateFrobenius p hX n)).obj M)
    (ψ : (free D I).obj ⟶ (Scheme.Modules.pullback i).obj M)
    (h : pullbackFreeHom i σ ≫
        (pullbackCompIsoOfCommSq (commSq_iterateFrobenius i hD hX n)).hom.app M =
      pullbackFreeHom (D.iterateFrobenius p hD n) ψ) :
    pullbackFreeHom (i.perfection p hD hX)
          (pullbackFreeHom (X.fromPerfectionStage p hX (m + n)) σ ≫
            (Scheme.Modules.pullbackComp _ _).hom.app M ≫
              (pullbackCongr (X.fromPerfectionStage_add_iterateFrobenius p hX m n)).hom.app M) ≫
        (pullbackCompIsoOfCommSq (commSq_perfection_fromPerfectionStage i hD hX m)).hom.app M =
      pullbackFreeHom (D.fromPerfectionStage p hD m) ψ := by
  have hDm := D.fromPerfectionStage_add_iterateFrobenius p hD m n
  have h' := pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_commSq
    (commSq_perfection_fromPerfectionStage i hD hX (m + n)) (commSq_iterateFrobenius i hD hX n)
    (commSq_perfection_fromPerfectionStage i hD hX m) hDm
    (X.fromPerfectionStage_add_iterateFrobenius p hX m n) _ (pullbackFreeHom i σ)
    (pullbackFreeHom_pullbackFreeHom_of_commSq
      (commSq_perfection_fromPerfectionStage i hD hX (m + n)) σ)
  rwa [h, pullbackFreeHom_pullbackFreeHom _ _ hDm] at h'

end Perfection

include f in
/-- **Extending a trivialization on the perfection of an ample divisor.** Let `X` be proper over
a Noetherian ring, of characteristic `p`, and `J` an effective Cartier ideal sheaf on `X` whose
class is ample, with `D = V(J)`. Let `E'` be a finite locally free sheaf on the perfection of `X`
and `φ'` a trivialization of its restriction to the perfection of `D`. Then `φ'⁻¹` is the
restriction of a morphism `σ' : 𝒪^I ⟶ E'` on the perfection of `X`. -/
theorem exists_pullbackFreeHom_perfection_eq (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) (hX : (p : Γ(X, ⊤)) = 0)
    (E' : FiniteLocallyFreeSheaf (X.perfection p hX)) (I : Type u) [Finite I]
    (φ' : (Scheme.Modules.pullback (J.subschemeι.perfection p
        (natCast_eq_zero_of_hom J.subschemeι hX) hX)).obj E'.obj ≅
      (free (J.subscheme.perfection p (natCast_eq_zero_of_hom J.subschemeι hX)) I).obj) :
    ∃ σ' : (free (X.perfection p hX) I).obj ⟶ E'.obj,
      pullbackFreeHom (J.subschemeι.perfection p (natCast_eq_zero_of_hom J.subschemeι hX) hX)
        σ' = φ'.inv := by
  let i : J.subscheme ⟶ X := J.subschemeι
  have hD : (p : Γ(J.subscheme, ⊤)) = 0 := natCast_eq_zero_of_hom i hX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : CompactSpace J.subscheme := QuasiCompact.compactSpace_of_compactSpace i
  have : QuasiSeparatedSpace J.subscheme := quasiSeparatedSpace_of_quasiSeparated i
  -- The sheaf `E'` comes from a sheaf `E₀` on the stage `l` of the Frobenius tower of `X`, and the
  -- inverse of `φ'` from an isomorphism `β` on a later stage `m` of the tower of `J.subscheme`.
  obtain ⟨l, m, d, hDd, hXd, E₀, θ, β, _, hβ⟩ :=
    exists_isIso_fromPerfectionStage_eq i hD hX E' φ'.inv
  -- So the Frobenius twist `E` of `E₀` is trivialized on `J.subscheme`, by the inverse of `ψ`.
  let E : FiniteLocallyFreeSheaf X :=
    ⟨(Scheme.Modules.pullback (X.iterateFrobenius p hX d)).obj E₀.obj,
      isFiniteLocallyFree_pullback _ E₀.property⟩
  let ψ : (free J.subscheme I).obj ⟶ (Scheme.Modules.pullback i).obj E.obj :=
    β ≫ (pullbackCompIsoOfCommSq (commSq_iterateFrobenius i hD hX d)).inv.app E₀.obj
  have hψ : ψ ≫ (pullbackCompIsoOfCommSq (commSq_iterateFrobenius i hD hX d)).hom.app E₀.obj =
      β := by
    dsimp only [ψ]
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have : IsIso ψ := by dsimp only [ψ]; infer_instance
  -- A further Frobenius twist of `E` has a morphism `σ` from a free sheaf restricting to `ψ`.
  obtain ⟨n₀, -, H⟩ := exists_forall_pullbackFreeHom_iterateFrobenius_eq f hJ hA hX
  obtain ⟨σ, hσ, -⟩ := H n₀ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le E I (asIso ψ).symm
  -- Pull `σ` back to the perfection of `X`, read it in the pullback of `E₀` from the stage `l`, and
  -- compare the restrictions to the perfection of `J.subscheme`.
  have h := pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_commSq
    (commSq_perfection_fromPerfectionStage i hD hX m) (commSq_iterateFrobenius i hD hX d)
    (commSq_perfection_fromPerfectionStage i hD hX l) hDd hXd _ ψ
    (pullbackFreeHom_perfection_of_pullbackFreeHom_iterateFrobenius i hD hX m n₀ σ ψ hσ)
  rw [hψ, hβ, ← Category.assoc φ'.inv, cancel_mono] at h
  refine ⟨_, (pullbackFreeHom_comp _ _ θ.hom).trans ((congrArg (· ≫ _) h).trans ?_)⟩
  rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

include f in
/-- **Trivializing a bundle on the perfection near an ample divisor.** Let `X` be proper over a
Noetherian ring `R`, of characteristic `p`, and `J` an effective Cartier ideal sheaf on `X` whose
class is ample, with `D = V(J)`. Let `E'` be a finite locally free sheaf on the perfection of `X`
and `φ'` a trivialization of its restriction to the perfection of `D`. Then there are a morphism
`σ' : 𝒪^I ⟶ E'` on the perfection of `X` and an open subset `U` of `Spec R` such that

* the restriction of `σ'` to the perfection of `D` is `φ'⁻¹`;
* `U` contains every point whose fibre in `X` lies in `D`;
* the pullback of `σ'` along every morphism to the perfection of `X` lying over `U` is an
  isomorphism. -/
theorem exists_pullbackFreeHom_perfection_eq_and_isIso
    (hJ : J.IsEffectiveCartier) (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple)
    (hX : (p : Γ(X, ⊤)) = 0)
    (E' : FiniteLocallyFreeSheaf (X.perfection p hX)) (I : Type u) [Finite I]
    (φ' : (Scheme.Modules.pullback (J.subschemeι.perfection p
        (natCast_eq_zero_of_hom J.subschemeι hX) hX)).obj E'.obj ≅
      (free (J.subscheme.perfection p (natCast_eq_zero_of_hom J.subschemeι hX)) I).obj) :
    ∃ (σ' : (free (X.perfection p hX) I).obj ⟶ E'.obj) (U : (Spec (.of R)).Opens),
      pullbackFreeHom (J.subschemeι.perfection p (natCast_eq_zero_of_hom J.subschemeι hX) hX)
        σ' = φ'.inv ∧
      (∀ s, f ⁻¹' {s} ⊆ J.support → s ∈ U) ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ X.perfection p hX),
        Set.range (g ≫ X.fromPerfection p hX ≫ f) ⊆ U →
          IsIso ((Scheme.Modules.pullback g).map σ') := by
  obtain ⟨σ', hσ'⟩ := exists_pullbackFreeHom_perfection_eq f hJ hA hX E' I φ'
  have hD := natCast_eq_zero_of_hom J.subschemeι hX
  have : IsIso ((Scheme.Modules.pullback (J.subschemeι.perfection p hD hX)).map σ') :=
    (isIso_pullbackFreeHom_iff _ σ').mp (hσ' ▸ inferInstance)
  refine ⟨σ', (X.fromPerfection p hX ≫ f).fiberSubsetOpen σ'.isoLocus, hσ', fun s hs ↦ ?_,
    fun T g hg ↦ Hom.isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen σ' _ g hg⟩
  -- The fibre of `s` in the perfection of `X` lies in the perfection of `D`, where `σ'` is an
  -- isomorphism.
  refine mem_fiberSubsetOpen_isoLocus_of_isIso_pullback_map (E := free _ I) (F := E') σ' _
    (J.subschemeι.perfection p hD hX) fun x hx ↦ ?_
  obtain ⟨y, hy⟩ : X.fromPerfection p hX x ∈ Set.range J.subschemeι :=
    J.range_subschemeι ▸ hs hx
  obtain ⟨y, rfl⟩ := (J.subscheme.fromPerfection p hD).surjective y
  refine ⟨y, (X.fromPerfection p hX).injective ?_⟩
  rw [← Scheme.Hom.comp_apply, Hom.perfection_fromPerfection, Scheme.Hom.comp_apply, hy]

end AlgebraicGeometry.Scheme.IdealSheafData
