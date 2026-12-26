/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import Mathlib.RingTheory.PicardGroup

import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic

/-!
# Points of projective space over an affine scheme

Let `A` be an `R`-algebra. A morphism `g : Spec A ⟶ ℙ` over `R` to the projective space
`ℙ = Proj R[Xᵢ]` is the same as an invertible `A`-module `M` with a family of elements `m i` which
span `M`, up to isomorphism: `M` is the module of global sections of `g^* 𝒪(1)`, and `m i` is the
pullback of the coordinate `Xᵢ`.

This is the universal property of projective space
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.existsUnique_projectiveMap`) for affine schemes, where
line bundles are invertible modules and sections without common zero are families which span.

## Main results

* `TauCeti.AlgebraicGeometry.existsUnique_specHom_proj_of_span_eq_top`: an invertible module with a
  spanning family determines a unique morphism to projective space.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.1.
* [The Stacks Project, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry

variable {R I : Type u} [CommRing R] {A : CommRingCat.{u}}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒯" => Proj.twistingSheaf 𝒜 1
local notation "coord" => Proj.polynomialCoordinateSection (R := R) (I := I)

section

/-- The global sections of a sheaf of modules on `Spec A`, with their structure of an `A`-module. -/
private noncomputable def moduleSpecΓEquiv (N : (Spec A).Modules) :
    moduleSpecΓFunctor.obj N ≃ₗ[A] Γ(N, ⊤) :=
  N.moduleSpecΓAddEquiv.toLinearEquiv fun r a ↦ by
    have h : (Spec A).presheaf.map (TopologicalSpace.Opens.leTop ⊤).op = 𝟙 _ :=
      (Spec A).presheaf.map_id _
    rw [N.moduleSpecΓAddEquiv_smul, Scheme.Modules.smul_Spec_def, h, ConcreteCategory.id_apply]

private theorem moduleSpecΓEquiv_map {N N' : (Spec A).Modules} (φ : N ⟶ N')
    (a : moduleSpecΓFunctor.obj N) :
    moduleSpecΓEquiv N' (moduleSpecΓFunctor.map φ a) = φ.app ⊤ (moduleSpecΓEquiv N a) :=
  φ.moduleSpecΓAddEquiv_naturality a

variable (M : ModuleCat.{u} A)

/-- The identification of `M` with the global sections of the sheaf `M~`. -/
private noncomputable def tildeSection : M ≃ₗ[A] Γ(tilde M, ⊤) :=
  (tilde.toTildeΓNatIso.app M).toLinearEquiv ≪≫ₗ moduleSpecΓEquiv (tilde M)

/-- Global sections of `M~` given by elements which span `M` have no common zero. -/
private theorem iSup_nonvanishingLocus_tildeSection [Module.Invertible A M] {m : I → M}
    (hm : Submodule.span A (Set.range m) = ⊤) :
    ⨆ i, (tilde M).nonvanishingLocus (tildeSection M (m i)) = ⊤ := by
  have hmap : Submodule.span A (Set.range fun i ↦ tildeSection M (m i)) = ⊤ := by
    have h := Submodule.map_span (tildeSection M).toLinearMap (Set.range m)
    rw [hm, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h
    exact h.symm
  have hspan : Submodule.span Γ(Spec A, ⊤) (Set.range fun i ↦ tildeSection M (m i)) = ⊤ :=
    top_unique fun t _ ↦ Submodule.span_le_restrictScalars A Γ(Spec A, ⊤) _
      (hmap ▸ Submodule.mem_top : t ∈ Submodule.span A _)
  rw [Scheme.Modules.iSup_nonvanishingLocus_eq_of_span_eq_top _ hspan]
  exact top_unique fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr
    ((tilde M).exists_mem_nonvanishingLocus_of_isAffineOpen (isAffineOpen_top (Spec A)) hx)

/-- An isomorphism between `M` and the global sections of a quasi-coherent sheaf `N` on `Spec A`
comes from an isomorphism `M~ ≅ N`. -/
private theorem exists_tilde_iso {N : (Spec A).Modules} [N.IsQuasicoherent]
    (e : M ≃ₗ[A] Γ(N, ⊤)) :
    ∃ φ : tilde M ≅ N, ∀ m, φ.hom.app ⊤ (tildeSection M m) = e m := by
  let ε : M ≅ moduleSpecΓFunctor.obj N := (e ≪≫ₗ (moduleSpecΓEquiv N).symm).toModuleIso
  let ψ : tilde M ≅ N := (tilde.functor A).mapIso ε ≪≫
    @asIso _ _ _ _ N.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)
  have hψ : (tilde.adjunction.homEquiv M N).symm ε.hom = ψ.hom :=
    tilde.adjunction.homEquiv_counit _ _ _
  have h : tilde.adjunction.unit.app M ≫ moduleSpecΓFunctor.map ψ.hom = ε.hom :=
    (tilde.adjunction.homEquiv_unit _ _ _).symm.trans ((Equiv.symm_apply_eq _).mp hψ).symm
  exact ⟨ψ, fun m ↦ (moduleSpecΓEquiv_map ψ.hom _).symm.trans
    ((congrArg (moduleSpecΓEquiv N) congr($h m)).trans (LinearEquiv.apply_symm_apply _ _))⟩

end

/-- **Points of projective space over an affine scheme.** Let `Spec A` lie over `Spec R` by `q`, let
`M` be an invertible `A`-module and `m i` a family of elements which span `M`. There is a unique
morphism `g : Spec A ⟶ Proj R[Xᵢ]` over `Spec R` such that `Γ(Spec A, g^* 𝒪(1))` is isomorphic to
`M` by an isomorphism which carries the pullbacks of the coordinates `Xᵢ` to the elements `m i`. -/
theorem existsUnique_specHom_proj_of_span_eq_top (q : Spec A ⟶ Spec (.of R)) {M : Type u}
    [AddCommGroup M] [Module A M] [Module.Invertible A M] {m : I → M}
    (hm : Submodule.span A (Set.range m) = ⊤) :
    ∃! g : Spec A ⟶ Proj 𝒜, g ≫ Proj.toSpecCoeff 𝒜 = q ∧
      ∃ e : Γ((Scheme.Modules.pullback g).obj 𝒯, ⊤) ≃ₗ[A] M,
        ∀ i, e (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = m i := by
  obtain ⟨c, rfl⟩ := Spec.map_surjective q
  let N : ModuleCat.{u} A := .of A M
  have : Module.Invertible A N := ‹Module.Invertible A M›
  let L : InvertibleSheaf (Spec A) := ⟨tilde N, isInvertible_tilde N⟩
  let c' : R →+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv.hom.comp c.hom
  have hc : (Spec A).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (S := Γ(Spec A, ⊤)) c') =
      Spec.map c := by
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, Spec.map_comp,
      ← Category.assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    exact Category.id_comp _
  have hcover := iSup_nonvanishingLocus_tildeSection N hm
  refine ⟨L.projectiveMap (fun i ↦ tildeSection N (m i)) c' hcover, ⟨?_, ?_⟩, ?_⟩
  · rw [L.projectiveMap_toSpecCoeff, hc]
  · let φ := L.projectiveMapPullbackTwistingSheafIso (fun i ↦ tildeSection N (m i)) c' hcover
    refine ⟨(moduleSpecΓEquiv _).symm ≪≫ₗ (moduleSpecΓFunctor.mapIso φ).toLinearEquiv ≪≫ₗ
      moduleSpecΓEquiv _ ≪≫ₗ (tildeSection N).symm, fun i ↦ (LinearEquiv.symm_apply_eq _).mpr ?_⟩
    exact (moduleSpecΓEquiv_map φ.hom _).trans ((congrArg (φ.hom.app ⊤)
      ((LinearEquiv.apply_symm_apply _ _).trans (Scheme.Hom.pullbackSectionsLE_top ..))).trans
        (L.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top _ c' hcover i))
  · rintro g ⟨hg, e, he⟩
    obtain ⟨φ, hφ⟩ := exists_tilde_iso N e.symm
    refine L.eq_projectiveMap_of_pullback _ c' g (hg.trans hc.symm) φ.symm fun i ↦ ?_
    have h := (hφ (m i)).trans (e.symm_apply_eq.mpr (he i).symm)
    exact congr(φ.inv.app ⊤ $h).symm.trans congr(($(φ.hom_inv_id)).app ⊤ (tildeSection N (m i)))

end TauCeti.AlgebraicGeometry
