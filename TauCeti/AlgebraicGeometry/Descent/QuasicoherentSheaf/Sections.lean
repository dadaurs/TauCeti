/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Descent of morphisms of quasi-coherent modules from descent of sections

Let `f : X ⟶ Spec A` be a morphism of schemes and let `M`, `N` be modules on `Spec A` with `M`
quasi-coherent. This file shows that morphisms `M ⟶ N` descend along `f` as soon as the global
sections of the pullbacks of `N` do. No flatness of `f` is assumed, and the hypothesis concerns
`N` only, so the result applies to covers along which descent holds for some quasi-coherent
modules and fails for others.

Write `N^a` for the presheaf `(T, h) ↦ Γ(T, h^* N)` on `Over (Spec A)`
(`AlgebraicGeometry.Scheme.Modules.bigPresheaf`). Suppose that `N^a` satisfies the sheaf condition
for the single morphism `f`, from `X` to the terminal object of `Over (Spec A)`. Then a morphism
`h : f^* M ⟶ f^* N` whose two pullbacks to every `Spec A`-scheme over `X` agree is the pullback of
a unique morphism `M ⟶ N`
(`AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isSheafFor_singleton`).

The morphism is built on global sections. For a global section `s` of `M`, the section `h (f^* s)`
of `f^* N` has equal restrictions along any two morphisms to `X` over `Spec A`, so it is the
pullback of a unique global section `τ s` of `N`
(`AlgebraicGeometry.Scheme.Modules.existsUnique_pullbackSectionsLE_eq_of_isSheafFor_singleton`).
As `M` is quasi-coherent on an affine scheme, the linear map `τ` is the map on global sections of
a unique morphism `M ⟶ N`, and morphisms out of `f^* M` are determined by their values on the
pullbacks of the global sections of `M`
(`AlgebraicGeometry.Scheme.Modules.pullback_hom_ext_of_pullbackSectionsLE_top`).

The fpqc descent of morphisms in `TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack`
glues sections over every `Spec A`-scheme and so needs the sheaf condition for all base changes of
the cover. Here it is needed for `f` alone, at the price of an affine base and a quasi-coherent
source.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullback_hom_ext_of_pullbackSectionsLE_top`: a morphism out of
  the pullback of a quasi-coherent module on `Spec A` is determined by its values on the
  pullbacks of global sections.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_pullbackSectionsLE_eq_of_isSheafFor_singleton`:
  descent of global sections along a morphism to the base.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isSheafFor_singleton`:
  descent of morphisms from descent of sections.
* `TauCeti.AlgebraicGeometry.Descent.isSheafFor_qcohPseudofunctor_presheafHom_singleton`: the
  same statement as the sheaf condition for the presheaf of morphisms of the pseudofunctor of
  quasi-coherent modules.

## References

* The Stacks Project, Proposition 35.5.2 (023T) and Lemma 35.8.1 (023M), for the flat case.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
  Pseudofunctor.LocallyDiscreteOpToCat

/-! ### Morphisms out of a quasi-coherent module on an affine scheme -/

section Affine

variable {A : CommRingCat.{u}}

/-- An additive map between modules that commutes with scalars is a morphism of `ModuleCat`. The
map is taken unbundled, on the carriers of objects of `ModuleCat`, because the module structure on
the carrier of a value of `moduleSpecΓFunctor` is not found by instance search. -/
private lemma exists_moduleCatHom_apply_eq {R : Type u} [CommRing R] {P Q : ModuleCat.{u} R}
    (τ : P → Q) (hadd : ∀ x y, τ (x + y) = τ x + τ y)
    (hsmul : ∀ (r : R) (x : P), τ (r • x) = r • τ x) : ∃ g : P ⟶ Q, ∀ x, g x = τ x :=
  ⟨ModuleCat.ofHom { toFun := τ, map_add' := hadd, map_smul' := hsmul }, fun _ ↦ rfl⟩

/-- On `Spec A`, taking global sections is bijective on morphisms from a quasi-coherent module to
any module. -/
private theorem sectionsFunctor_map_top_bijective_spec (M N : (Spec A).Modules)
    [M.IsQuasicoherent] : Function.Bijective ((sectionsFunctor ⊤).map : (M ⟶ N) → _) := by
  refine ⟨fun φ ψ h ↦ (moduleSpecΓFunctor_map_bijective M N).1 ?_, fun τ ↦ ?_⟩
  · ext x
    apply N.moduleSpecΓAddEquiv.injective
    rw [Hom.moduleSpecΓAddEquiv_naturality, Hom.moduleSpecΓAddEquiv_naturality]
    exact congr(($h).hom (M.moduleSpecΓAddEquiv x))
  · let τ' : Γ(M, ⊤) →ₗ[Γ(Spec A, ⊤)] Γ(N, ⊤) := τ.hom
    obtain ⟨g, hg⟩ := exists_moduleCatHom_apply_eq
      (fun x : ↥(moduleSpecΓFunctor.obj M) ↦
        N.moduleSpecΓAddEquiv.symm (τ' (M.moduleSpecΓAddEquiv x)))
      (fun x y ↦ by simp only [map_add]) fun r x ↦ by
        rw [M.moduleSpecΓAddEquiv_smul, τ'.map_smul, N.moduleSpecΓAddEquiv_symm_smul]
    obtain ⟨φ, hφ⟩ := (moduleSpecΓFunctor_map_bijective M N).2 g
    refine ⟨φ, ModuleCat.hom_ext (LinearMap.ext fun (s : Γ(M, ⊤)) ↦ ?_)⟩
    have h := congr(N.moduleSpecΓAddEquiv ($hφ (M.moduleSpecΓAddEquiv.symm s)))
    rw [Hom.moduleSpecΓAddEquiv_naturality, AddEquiv.apply_symm_apply, hg,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
    exact h

/-- A morphism out of the pullback `f^* M` of a quasi-coherent module `M` on `Spec A` is
determined by its values on the pullbacks of the global sections of `M`. -/
theorem pullback_hom_ext_of_pullbackSectionsLE_top {X : Scheme.{u}} {f : X ⟶ Spec A}
    {M : (Spec A).Modules} [M.IsQuasicoherent] {P : X.Modules} {u v : (pullback f).obj M ⟶ P}
    (h : ∀ s : Γ(M, ⊤), u.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) =
      v.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s)) : u = v := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  refine (sectionsFunctor_map_top_bijective_spec M _).1
    (ModuleCat.hom_ext (LinearMap.ext fun (s : Γ(M, ⊤)) ↦ ?_))
  -- The functor of global sections sends a morphism to its component over `⊤`.
  have hs : ((pullbackPushforwardAdjunction f).homEquiv _ _ u).app ⊤ s =
      ((pullbackPushforwardAdjunction f).homEquiv _ _ v).app ⊤ s := by
    rw [pullbackPushforwardAdjunction_homEquiv_app_apply,
      pullbackPushforwardAdjunction_homEquiv_app_apply, ← Hom.pullbackSectionsLE_top]
    exact h s
  exact hs

end Affine

/-! ### Descent of sections and of morphisms along a morphism to the base -/

section Descent

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- **Descent of global sections.** Let `N` be a module on `S` and `f : X ⟶ S` a morphism for
which the presheaf `(T, h) ↦ Γ(T, h^* N)` on `Over S` satisfies the sheaf condition. Then a global
section of `f^* N` whose restrictions along any two morphisms `Z ⟶ X` of `S`-schemes agree is
the pullback of a unique global section of `N`. -/
theorem existsUnique_pullbackSectionsLE_eq_of_isSheafFor_singleton {N : S.Modules}
    (hN : Presieve.IsSheafFor (N.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (.singleton (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 S))))
    (x : Γ((pullback f).obj N, ⊤))
    (hx : ∀ ⦃Z : Over S⦄ (g₁ g₂ : Z ⟶ Over.mk f),
      bigSectionsRestrict N g₁ x = bigSectionsRestrict N g₂ x) :
    ∃! s : Γ(N, ⊤), f.pullbackSectionsLE N ⊤ ⊤ f.preimage_top.ge s = x := by
  let π : Over.mk f ⟶ Over.mk (𝟙 S) := Over.homMk f
  -- Global sections of `N` are the sections of `(T, h) ↦ Γ(T, h^* N)` over `S` itself.
  let ρ₀ := Hom.pullbackSectionsLE (𝟙 S) N ⊤ ⊤ (Hom.preimage_top (𝟙 S)).ge
  have hρ₀ (s : Γ(N, ⊤)) : ((pullbackId S).hom.app N).app ⊤ (ρ₀ s) = s :=
    (congrArg _ (Hom.pullbackSectionsLE_top (𝟙 S) N s)).trans (Hom.pullbackSections_id N ⊤ s)
  have hsurj (t : Γ((pullback (𝟙 S)).obj N, ⊤)) : ρ₀ (((pullbackId S).hom.app N).app ⊤ t) = t :=
    (ConcreteCategory.bijective_of_isIso (((pullbackId S).hom.app N).app ⊤)).1 (hρ₀ _)
  have hπ (s : Γ(N, ⊤)) :
      bigSectionsRestrict N π (ρ₀ s) = f.pullbackSectionsLE N ⊤ ⊤ f.preimage_top.ge s :=
    bigSectionsRestrict_pullbackSectionsLE N π ⊤ _ _ s
  rw [Presieve.isSheafFor_singleton] at hN
  obtain ⟨t, ht, htu⟩ := hN x fun g₁ g₂ _ ↦ hx g₁ g₂
  refine ⟨((pullbackId S).hom.app N).app ⊤ t, (hπ _).symm.trans ((congrArg _ (hsurj t)).trans ht),
    fun s hs ↦ ?_⟩
  rw [← htu (ρ₀ s) ((hπ s).trans hs), hρ₀]

/-- **Descent of morphisms from descent of sections over an affine base.** Let `M` and `N` be
modules on `Spec A` with `M` quasi-coherent, and let `f : X ⟶ Spec A` be a morphism for which
the presheaf `(T, h) ↦ Γ(T, h^* N)` on `Over (Spec A)` satisfies the sheaf condition. Then a
morphism `h : f^* M ⟶ f^* N` whose pullbacks along any two morphisms `Z ⟶ X` of
`Spec A`-schemes agree is the pullback of a unique morphism `M ⟶ N`. -/
theorem existsUnique_pullback_map_eq_of_isSheafFor_singleton {A : CommRingCat.{u}}
    {X : Scheme.{u}} (f : X ⟶ Spec A) {M N : (Spec A).Modules} [M.IsQuasicoherent]
    (hN : Presieve.IsSheafFor (N.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (.singleton (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 (Spec A)))))
    (h : (pullback f).obj M ⟶ (pullback f).obj N)
    (hh : ∀ ⦃Z : Over (Spec A)⦄ (g₁ g₂ : Z ⟶ Over.mk f),
      pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := f) h
          g₁.left Z.hom Z.hom (Over.w g₁) (Over.w g₁) =
        pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := f) h
          g₂.left Z.hom Z.hom (Over.w g₂) (Over.w g₂)) :
    ∃! φ : M ⟶ N, (pullback f).map φ = h := by
  -- The pullback `ρ G s` to `X` of a global section `s` of `G`.
  let ρ (G : (Spec A).Modules) := f.pullbackSectionsLE G ⊤ ⊤ f.preimage_top.ge
  have hρ (G : (Spec A).Modules) {Z : Over (Spec A)} (g : Z ⟶ Over.mk f) (s : Γ(G, ⊤)) :
      bigSectionsRestrict G g (ρ G s) = Z.hom.pullbackSectionsLE G ⊤ ⊤ Z.hom.preimage_top.ge s :=
    bigSectionsRestrict_pullbackSectionsLE G g ⊤ _ _ s
  -- The global section `τ s` of `N` descending the image under `h` of the pullback of `s`.
  have H (s : Γ(M, ⊤)) : ∃! t : Γ(N, ⊤), ρ N t = h.app ⊤ (ρ M s) :=
    existsUnique_pullbackSectionsLE_eq_of_isSheafFor_singleton f hN _ fun Z g₁ g₂ ↦ by
      rw [bigSectionsRestrict_app g₁ h, bigSectionsRestrict_app g₂ h, hρ, hρ]
      exact congr(Hom.app $(hh g₁ g₂) ⊤ _)
  choose τ hτ₀ hτu₀ using H
  have hτ (s : Γ(M, ⊤)) : ρ N (τ s) = h.app ⊤ (ρ M s) := hτ₀ s
  have hτu (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) (ht : ρ N t = h.app ⊤ (ρ M s)) : t = τ s := hτu₀ s t ht
  have hτadd (s s' : Γ(M, ⊤)) : τ (s + s') = τ s + τ s' :=
    (hτu _ _ (by rw [map_add, map_add, map_add, hτ, hτ])).symm
  have hτsmul (c : Γ(Spec A, ⊤)) (s : Γ(M, ⊤)) : τ (c • s) = c • τ s :=
    (hτu _ _ (by rw [map_smulₛₗ, map_smulₛₗ, hτ, Hom.app_smul])).symm
  -- `τ` is linear, hence the map on global sections of a morphism `φ : M ⟶ N`.
  obtain ⟨φ, hφ₀⟩ := (sectionsFunctor_map_top_bijective_spec M N).2
    (ModuleCat.ofHom { toFun := τ, map_add' := hτadd, map_smul' := hτsmul })
  have hφ (s : Γ(M, ⊤)) : φ.app ⊤ s = τ s := congr(($hφ₀).hom s)
  have hmap (ψ : M ⟶ N) (s : Γ(M, ⊤)) :
      ((pullback f).map ψ).app ⊤ (ρ M s) = ρ N (ψ.app ⊤ s) :=
    Hom.pullbackSectionsLE_naturality f M ⊤ ⊤ _ ψ s
  refine ⟨φ, pullback_hom_ext_of_pullbackSectionsLE_top fun s ↦ ?_, fun ψ hψ ↦ ?_⟩
  · exact (hmap φ s).trans ((congrArg (ρ N) (hφ s)).trans (hτ s))
  · refine (sectionsFunctor_map_top_bijective_spec M N).1 (ModuleCat.hom_ext (LinearMap.ext
      fun (s : Γ(M, ⊤)) ↦ (hτu s (ψ.app ⊤ s) ?_).trans (hφ s).symm))
    rw [← hmap, hψ]

end Descent

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry Scheme.Modules Pseudofunctor

/-- Let `M` and `N` be quasi-coherent modules on `Spec A` and `f : X ⟶ Spec A` a morphism for
which the presheaf `(T, h) ↦ Γ(T, h^* N)` on `Over (Spec A)` satisfies the sheaf condition. Then
the presheaf of morphisms from `M` to `N` satisfies the sheaf condition for `f`: a morphism
`f^* M ⟶ f^* N` compatible with the descent data is the pullback of a unique morphism `M ⟶ N`. -/
theorem isSheafFor_qcohPseudofunctor_presheafHom_singleton {A : CommRingCat.{u}}
    {X : Scheme.{u}} (f : X ⟶ Spec A) (M N : qcohPseudofunctor.obj (.mk (op (Spec A))))
    (hN : Presieve.IsSheafFor
      (N.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (.singleton (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 (Spec A))))) :
    Presieve.IsSheafFor (qcohPseudofunctor.presheafHom M N)
      (.singleton (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 (Spec A)))) := by
  have : M.obj.IsQuasicoherent := M.property
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  let e := qcohPseudofunctor.presheafHomObjHomEquiv (M := M) (N := N)
  obtain ⟨φ, hφ, hφu⟩ := existsUnique_pullback_map_eq_of_isSheafFor_singleton
    (M := M.obj) (N := N.obj) f hN x.hom fun Z g₁ g₂ ↦
      (qcohPseudofunctor_pullHom_hom (M₁ := M) (M₂ := N) x g₁.left Z.hom Z.hom
        (Over.w g₁) (Over.w g₁)).symm.trans
          ((congrArg (·.hom) (hx g₁ g₂ (Over.mkIdTerminal.hom_ext _ _))).trans
            (qcohPseudofunctor_pullHom_hom (M₁ := M) (M₂ := N) x g₂.left Z.hom Z.hom
              (Over.w g₂) (Over.w g₂)))
  refine ⟨e (ObjectProperty.homMk φ), ?_, fun y hy ↦ ?_⟩
  · exact (presheafHom_map_presheafHomObjHomEquiv qcohPseudofunctor _ _).trans
      (ObjectProperty.hom_ext _ hφ)
  · obtain ⟨ψ, rfl⟩ := e.surjective y
    exact congrArg e (ObjectProperty.hom_ext _ (hφu ψ.hom (congrArg (·.hom)
      ((presheafHom_map_presheafHomObjHomEquiv qcohPseudofunctor ψ _).symm.trans hy))))

end TauCeti.AlgebraicGeometry.Descent
