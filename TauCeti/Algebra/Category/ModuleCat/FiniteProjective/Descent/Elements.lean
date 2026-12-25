/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf

/-!
# Descent data of finite projective modules in terms of elements

Let `R` be a presheaf of commutative rings on a category `C` and `f i : X i ⟶ S` a family of
morphisms. A descent datum of finite projective modules over `R` along `f` consists of finite
projective `R(X i)`-modules `N i` and, for all `u : Y ⟶ X i` and `v : Y ⟶ X j` with the same
composite to `S`, a linear map `φ u v` from `R(Y) ⊗ N i` to `R(Y) ⊗ N j`. The conditions on `φ` are
stated here on elements: compatibility with restriction, `φ u u = id`, and
`φ v w ∘ φ u v = φ u w`.

If descent along `f` is effective, then there is a finite projective `R(S)`-module `M` with
isomorphisms `R(X i) ⊗ M ≅ N i` which are compatible with `φ`. This form does not mention
descent data and can be applied to modules with additional structure, for instance to lattices.

## Main statements

* `TauCeti.finiteProjectiveOver.exists_iso_of_essSurj_toDescentData`

## References

* [Stacks Project, Tag 023F](https://stacks.math.columbia.edu/tag/023F) for descent data of modules.
-/

public section

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.DescentData (objIsoApp objIsoApp_comm)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {ι : Type t} {S : C}
  {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- **Effective descent in terms of elements.** Suppose that descent of finite projective modules
over `R` along the family `f` is effective. Let `N i` be finite projective `R(X i)`-modules with maps
`φ u v` between their restrictions which are compatible with restriction and satisfy the cocycle
condition. Then there are a finite projective `R(S)`-module `M` and isomorphisms `α i` from the
restriction of `M` to `X i` to `N i` which are compatible with the maps `φ u v`. -/
theorem exists_iso_of_essSurj_toDescentData [((finiteProjectiveOver R).toDescentData f).EssSurj]
    (N : ∀ i, Fiber R (X i))
    (φ : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j →
      (pullbackObj u (N i) ⟶ pullbackObj v (N j)))
    (hφ : ∀ ⦃Y Z : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j) (g : Z ⟶ Y)
      (gu : Z ⟶ X i) (gv : Z ⟶ X j) (hu : g ≫ u = gu) (hv : g ≫ v = gv) (y),
      linearMap (φ gu gv (by simp [← hu, ← hv, h])) (restrict u g gu hu _ y) =
        restrict v g gv hv _ (linearMap (φ u v h) y))
    (hφ_self : ∀ ⦃Y : C⦄ ⦃i : ι⦄ (u : Y ⟶ X i) (y), linearMap (φ u u rfl) y = y)
    (hφ_trans : ∀ ⦃Y : C⦄ ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k)
      (h : u ≫ f i = v ≫ f j) (h' : v ≫ f j = w ≫ f k) (y),
      linearMap (φ v w h') (linearMap (φ u v h) y) = linearMap (φ u w (h.trans h')) y) :
    ∃ (M : Fiber R S) (α : ∀ i, pullbackObj (f i) M ≅ N i),
      ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j) (x : carrier M),
        linearMap (φ u v h) (oneTmul u _ (linearMap (α i).hom (oneTmul (f i) M x))) =
          oneTmul v _ (linearMap (α j).hom (oneTmul (f j) M x)) := by
  let D : (finiteProjectiveOver R).DescentData f :=
    { obj := N
      hom Y q i j u v hu hv := φ u v (hu.trans hv.symm)
      pullHom_hom Y' Y g q q' hq i j u v hu hv gu gv hgu hgv := hom_ext fun x ↦ by
        rw [← restrict_oneTmul u g gu hgu, linearMap_pullHom, hφ u v (hu.trans hv.symm) g gu gv]
      hom_self Y q i u hu := hom_ext fun x ↦ by rw [hφ_self, linearMap_id_apply]
      hom_comp Y q i j k u v w hu hv hw := hom_ext fun x ↦ by
        rw [linearMap_comp_apply, hφ_trans] }
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (finiteProjectiveOver R).toDescentData f) D
  refine ⟨M, objIsoApp e, fun Y i j u v h x ↦ ?_⟩
  have h1 := congrArg (fun k ↦ linearMap k (oneTmul u _ (oneTmul (f i) M x)))
    (objIsoApp_comm e _ u v rfl h.symm)
  beta_reduce at h1
  rw [linearMap_comp_apply, linearMap_map_oneTmul, linearMap_comp_apply,
    linearMap_mapCompIso_inv_hom_oneTmul, linearMap_map_oneTmul] at h1
  exact h1

end TauCeti.finiteProjectiveOver
