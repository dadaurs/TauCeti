/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pullback
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Faithfulness of pullback of vector bundles between affine schemes

Let `φ : R ⟶ S` be a homomorphism of commutative rings. Two morphisms of finite locally free
sheaves on `Spec R` have the same pullback to `Spec S` if and only if the maps they induce on
global sections agree after extension of scalars to `S`. Consequently pullback of finite locally
free sheaves along `Spec S ⟶ Spec R` is faithful if and only if `φ` is injective: an element of
the kernel of `φ` is an endomorphism of the structure sheaf which pulls back to zero, and
conversely a flat `R`-module `N` embeds into `S ⊗[R] N` when `φ` is injective.

No flatness or surjectivity of `φ` is involved. In particular, pullback along a closed immersion of
affine schemes is faithful only if the closed immersion is an isomorphism. Thus finite locally free
sheaves on a nonreduced affine scheme do not satisfy descent of morphisms along the inclusion of
its reduction.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_specMap_map_eq_iff`: equality of
  pullbacks of morphisms in terms of extension of scalars.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_specMap_map_smul_id_eq_iff`: two
  scalar endomorphisms of the structure sheaf have the same pullback if and only if the scalars
  have the same image.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.faithful_pullback_specMap_iff`: pullback is
  faithful if and only if the ring homomorphism is injective.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Two morphisms of finite locally free sheaves on `Spec R` have the same pullback along
`Spec S ⟶ Spec R` if and only if the maps they induce on global sections have the same extension
of scalars to `S`. -/
theorem pullback_specMap_map_eq_iff {E F : FiniteLocallyFreeSheaf (Spec R)} {f g : E ⟶ F} :
    (pullback (Spec.map φ)).map f = (pullback (Spec.map φ)).map g ↔
      (ModuleCat.extendScalars φ.hom).map (moduleSpecΓFunctor.map f.hom) =
        (ModuleCat.extendScalars φ.hom).map (moduleSpecΓFunctor.map g.hom) := by
  -- Global sections are faithful on finite locally free sheaves on `Spec S`.
  rw [← (finiteProjectiveEquiv S).inverse.map_injective_iff,
    ← (finiteProjectiveModules S).ι.map_injective_iff]
  exact (Functor.map_eq_map_iff_of_iso (moduleSpecΓPullbackFiniteLocallyFreeIso φ)).symm

/-- Multiplication by `a` and by `b` on the structure sheaf of `Spec R` have the same pullback along
`Spec S ⟶ Spec R` if and only if `a` and `b` have the same image in `S`. -/
theorem pullback_specMap_map_smul_id_eq_iff {a b : R} :
    (pullback (Spec.map φ)).map ((finiteProjectiveEquiv R).functor.map
        (a • 𝟙 (finiteProjectiveModulesRegular R))) =
      (pullback (Spec.map φ)).map ((finiteProjectiveEquiv R).functor.map
        (b • 𝟙 (finiteProjectiveModulesRegular R))) ↔ φ a = φ b := by
  rw [pullback_specMap_map_eq_iff]
  -- The global sections of `M~` are `M`, so it suffices to compare the base changes of the scalars.
  refine (Functor.map_eq_map_iff_of_iso (Functor.isoWhiskerRight (finiteProjectiveEquiv R).unitIso
    ((finiteProjectiveModules R).ι ⋙ ModuleCat.extendScalars φ.hom))).symm.trans ?_
  let := φ.hom.toAlgebra
  have key (c : R) :
      (ModuleCat.extendScalars φ.hom).map (c • 𝟙 (ModuleCat.of R R)) = φ c • 𝟙 _ := by
    ext m
    exact (TensorProduct.smul_tmul c (1 : S) m).symm.trans
      (congrArg (· ⊗ₜ[R] m) (Algebra.smul_def c (1 : S)))
  refine ⟨fun h ↦ ?_, fun h ↦ (key a).trans ((congrArg (· • 𝟙 _) h).trans (key b).symm)⟩
  have h' : φ a • ((1 : S) ⊗ₜ[R] (1 : R)) = φ b • ((1 : S) ⊗ₜ[R] (1 : R)) :=
    congr($((key a).symm.trans (h.trans (key b))) ((1 : S) ⊗ₜ[R] (1 : R)))
  simpa [TensorProduct.smul_tmul'] using congrArg (TensorProduct.rid R S) h'

/-- Pullback of finite locally free sheaves along `Spec S ⟶ Spec R` is faithful if and only if
the ring homomorphism `R ⟶ S` is injective. -/
theorem faithful_pullback_specMap_iff :
    (pullback (Spec.map φ)).Faithful ↔ Function.Injective φ := by
  refine ⟨fun _ a b h ↦ ?_, fun h ↦ ⟨fun {E F} f g hfg ↦ ?_⟩⟩
  · -- Pullback along the identity recovers a scalar from the endomorphism it defines.
    exact (pullback_specMap_map_smul_id_eq_iff (𝟙 R)).1
      (congrArg _ ((pullback (Spec.map φ)).map_injective
        ((pullback_specMap_map_smul_id_eq_iff φ).2 h)))
  · apply (finiteProjectiveEquiv R).inverse.map_injective
    apply ObjectProperty.hom_ext
    let := φ.hom.toAlgebra
    have := (finite_projective_moduleSpecΓ F).2
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 h
    ext m
    refine Module.Flat.tensorProduct_mk_injective R (moduleSpecΓFunctor.obj F.obj) S ?_
    have := (pullback_specMap_map_eq_iff φ).1 hfg
    exact congr($(this).hom ((1 : S) ⊗ₜ[R, φ.hom] m))

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
