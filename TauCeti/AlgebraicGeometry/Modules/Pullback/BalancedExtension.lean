/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Sections
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.CategoryTheory.Thin

/-!
# Pullback of global sections between affine schemes

Let `φ : R ⟶ S` be a morphism of commutative rings and `M` a module on `Spec R`. Pullback of
sections along `Spec φ : Spec S ⟶ Spec R` is a `φ`-semilinear map
`Γ(M, ⊤) → Γ((Spec φ)^* M, ⊤)`, written `φ.pullbackSectionsTop M`. If `M` is quasi-coherent, it
exhibits the global sections of the pullback as the extension of scalars `S ⊗_R Γ(M, ⊤)`. The
affine base change isomorphism `CommRingCat.Hom.moduleSpecΓPullback` says this in the category of
modules; here it is stated for `TauCeti.BalancedExtension`, the extension of scalars along a ring
homomorphism which is the language of patching of modules, and in terms of elements.

## Main definitions

* `CommRingCat.Hom.pullbackSectionsTop φ M`: pullback of global sections along `Spec φ`, as a
  semilinear map.
* `CommRingCat.Hom.pullbackSectionsTopEquiv φ M`: the isomorphism
  `S ⊗_R Γ(M, ⊤) ≃ Γ((Spec φ)^* M, ⊤)`, `s ⊗ m ↦ s • φ.pullbackSectionsTop M m`, for `M`
  quasi-coherent.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullback_hom_ext_of_pullbackSectionsTop`: a morphism out of
  `(Spec φ)^* M`, for `M` quasi-coherent, is determined by its values on pulled-back global
  sections.
* `CommRingCat.Hom.exists_iso_pullback_of_bijective_lift`: a semilinear map from the global
  sections of `M` to those of a quasi-coherent module `N` on `Spec S` which exhibits the target
  as the extension of scalars comes from an isomorphism `(Spec φ)^* M ≅ N`.

## References

* The Stacks Project, [Tag 01I9](https://stacks.math.columbia.edu/tag/01I9).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti Scheme.Modules
open scoped ChangeOfRings

universe u

namespace CommRingCat.Hom

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Pullback of global sections along `Spec φ`, as a `φ`-semilinear map. -/
def pullbackSectionsTop (M : (Spec R).Modules) :
    Γ(M, ⊤) →ₛₗ[φ.hom] Γ((pullback (Spec.map φ)).obj M, ⊤) where
  toFun := (Spec.map φ).pullbackSectionsLE M ⊤ ⊤ (Spec.map φ).preimage_top.ge
  map_add' := map_add _
  map_smul' r m := by
    rw [smul_Spec_def, smul_Spec_def, map_smulₛₗ, CategoryTheory.Functor.map_apply_eq_self,
      CategoryTheory.Functor.map_apply_eq_self]
    exact congrArg (· • _) congr($(Scheme.ΓSpecIso_inv_naturality φ) r).symm

lemma pullbackSectionsTop_apply (M : (Spec R).Modules) (m : Γ(M, ⊤)) :
    pullbackSectionsTop φ M m =
      (Spec.map φ).pullbackSectionsLE M ⊤ ⊤ (Spec.map φ).preimage_top.ge m :=
  (rfl)

/-- Pullback of global sections is natural in the module. -/
lemma pullback_map_app_pullbackSectionsTop {M N : (Spec R).Modules} (u : M ⟶ N)
    (m : Γ(M, ⊤)) :
    ((pullback (Spec.map φ)).map u).app ⊤ (pullbackSectionsTop φ M m) =
      pullbackSectionsTop φ N (u.app ⊤ m) :=
  Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ u m

/-- The canonical isomorphism between the two iterated pullbacks around the square of spectra of a
commutative square of rings identifies the iterated pullbacks of a global section. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsTop
    {A A₁ A₂ Q : CommRingCat.{u}} {π₁ : A ⟶ A₁} {π₂ : A ⟶ A₂} {q₁ : A₁ ⟶ Q} {q₂ : A₂ ⟶ Q}
    (sq : CommSq (Spec.map q₁) (Spec.map q₂) (Spec.map π₁) (Spec.map π₂)) (M : (Spec A).Modules)
    (m : Γ(M, ⊤)) :
    ((pullbackCompIsoOfCommSq sq).hom.app M).app ⊤
        (pullbackSectionsTop q₁ _ (pullbackSectionsTop π₁ M m)) =
      pullbackSectionsTop q₂ _ (pullbackSectionsTop π₂ M m) :=
  pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq M ⊤ ⊤ _ ⊤ _ ⊤ _ _ m

variable {φ} in
/-- A morphism out of the pullback along `Spec φ` of a quasi-coherent module `M` is determined by
its values on the pullbacks of the global sections of `M`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullback_hom_ext_of_pullbackSectionsTop
    {M : (Spec R).Modules} [M.IsQuasicoherent] {P : (Spec S).Modules}
    {u v : (pullback (Spec.map φ)).obj M ⟶ P}
    (h : ∀ m, u.app ⊤ (pullbackSectionsTop φ M m) = v.app ⊤ (pullbackSectionsTop φ M m)) :
    u = v :=
  pullback_hom_ext_of_pullbackSectionsLE_top h

/-- Affine base change: the global sections of the pullback of a quasi-coherent module along
`Spec φ` are the extension of scalars of its global sections. -/
private lemma bijective_lift_pullbackSectionsTop (M : (Spec R).Modules) [M.IsQuasicoherent] :
    Function.Bijective (BalancedExtension.lift (pullbackSectionsTop φ M)) := by
  have := isIso_moduleSpecΓPullback_app φ M
  let e := (BalancedExtension.extendScalarsIso φ.hom).hom.app (moduleSpecΓFunctor.obj M) ≫
    (moduleSpecΓPullback φ).app M
  have h₁ (m : Γ(M, ⊤)) : pullbackSectionsTop φ M m =
      (moduleSpecΓPullback φ).app M ((1 : S) ⊗ₜ[R,φ.hom] (m : moduleSpecΓFunctor.obj M)) :=
    (Scheme.Hom.pullbackSectionsLE_top _ _ _).trans
      ((Scheme.Hom.pullbackSections_apply _ _ _ _).trans
        (moduleSpecΓPullback_app_one_tmul φ M m).symm)
  have h₂ (m : Γ(M, ⊤)) : e.hom (BalancedExtension.tmul φ.hom 1 m) =
      (moduleSpecΓPullback φ).app M ((1 : S) ⊗ₜ[R,φ.hom] (m : moduleSpecΓFunctor.obj M)) :=
    congrArg ((moduleSpecΓPullback φ).app M)
      (BalancedExtension.extendScalarsIso_hom_app_tmul φ.hom (moduleSpecΓFunctor.obj M) 1 m)
  have h : BalancedExtension.lift (pullbackSectionsTop φ M) = e.hom :=
    BalancedExtension.hom_ext fun m ↦ (BalancedExtension.lift_tmul _ 1 m).trans
      ((one_smul _ _).trans ((h₁ m).trans (h₂ m).symm))
  exact h ▸ ConcreteCategory.bijective_of_isIso e

/-- **Affine base change.** For a quasi-coherent module `M` on `Spec R`, the global sections of
its pullback along `Spec φ : Spec S ⟶ Spec R` are the extension of scalars of the global sections
of `M`: the isomorphism sends `s ⊗ m` to `s` times the pullback of `m`. -/
def pullbackSectionsTopEquiv (M : (Spec R).Modules) [M.IsQuasicoherent] :
    BalancedExtension φ.hom Γ(M, ⊤) ≃ₗ[S] Γ((pullback (Spec.map φ)).obj M, ⊤) :=
  LinearEquiv.ofBijective _ (bijective_lift_pullbackSectionsTop φ M)

@[simp]
lemma pullbackSectionsTopEquiv_tmul (M : (Spec R).Modules) [M.IsQuasicoherent] (s : S)
    (m : Γ(M, ⊤)) :
    pullbackSectionsTopEquiv φ M (BalancedExtension.tmul φ.hom s m) =
      s • pullbackSectionsTop φ M m :=
  BalancedExtension.lift_tmul _ s m

@[simp]
lemma pullbackSectionsTopEquiv_symm_pullbackSectionsTop (M : (Spec R).Modules)
    [M.IsQuasicoherent] (m : Γ(M, ⊤)) :
    (pullbackSectionsTopEquiv φ M).symm (pullbackSectionsTop φ M m) =
      BalancedExtension.tmul φ.hom 1 m := by
  rw [LinearEquiv.symm_apply_eq, pullbackSectionsTopEquiv_tmul, one_smul]

/-- **Pullbacks of quasi-coherent modules are detected on global sections.** Let `M` and `N` be
quasi-coherent modules on `Spec R` and `Spec S`. A `φ`-semilinear map `τ` from the global sections
of `M` to those of `N` which exhibits the latter as the extension of scalars of the former comes
from an isomorphism `(Spec φ)^* M ≅ N`. -/
theorem exists_iso_pullback_of_bijective_lift (M : (Spec R).Modules) [M.IsQuasicoherent]
    (N : (Spec S).Modules) [N.IsQuasicoherent] (τ : Γ(M, ⊤) →ₛₗ[φ.hom] Γ(N, ⊤))
    (hτ : Function.Bijective (BalancedExtension.lift τ)) :
    ∃ e : (pullback (Spec.map φ)).obj M ≅ N,
      ∀ m, e.hom.app ⊤ (pullbackSectionsTop φ M m) = τ m := by
  let g : Γ((pullback (Spec.map φ)).obj M, ⊤) →ₗ[S] Γ(N, ⊤) :=
    BalancedExtension.lift τ ∘ₗ (pullbackSectionsTopEquiv φ M).symm.toLinearMap
  let g' : ModuleCat.of S Γ((pullback (Spec.map φ)).obj M, ⊤) ⟶ ModuleCat.of S Γ(N, ⊤) :=
    ModuleCat.ofHom g
  obtain ⟨e, he⟩ := (moduleSpecΓFunctor_map_bijective ((pullback (Spec.map φ)).obj M) N).2 g'
  have hg : Function.Bijective g := hτ.comp (pullbackSectionsTopEquiv φ M).symm.bijective
  have : IsIso (moduleSpecΓFunctor.map e) :=
    he ▸ (ConcreteCategory.isIso_iff_bijective g').2 hg
  have := isIso_of_isIso_moduleSpecΓFunctor_map e
  have h (m : Γ(M, ⊤)) : g (pullbackSectionsTop φ M m) = τ m := by simp [g]
  exact ⟨asIso e, fun m ↦ (moduleSpecΓFunctor_map_apply e _).symm.trans
    ((congr($he (pullbackSectionsTop φ M m))).trans (h m))⟩

end CommRingCat.Hom
