/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import F_Algebra_Category_ModuleCat_FiniteProjective_Pseudofunctor_Presheaf
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

/-!
# Change of the presheaf of rings for finite projective modules

A morphism `ρ : R ⟶ R'` of presheaves of commutative rings on a category `C` gives, by extension of
scalars, a strong transformation `mapRing ρ` from the pseudofunctor of finite projective modules over
`R` to the one over `R'`. For instance `ρ` can be the reduction of Witt vectors modulo `p`. This file
describes `mapRing ρ` on elements, by the semilinear maps `x ↦ 1 ⊗ x` (`reduce`) and their
restrictions `u^* M → u^* (R'(X) ⊗[R(X)] M)` along `u : Y ⟶ X` (`reduceMap`).

## Main definitions

* `TauCeti.finiteProjectiveOver.mapRing`: extension of scalars as a strong transformation.
* `TauCeti.finiteProjectiveOver.reduce`: the semilinear map `M → R'(X) ⊗[R(X)] M`.
* `TauCeti.finiteProjectiveOver.reduceMap`: the semilinear map `u^* M → u^* (R'(X) ⊗[R(X)] M)`.

## Main statements

* `TauCeti.finiteProjectiveOver.reduceMap_restrict`,
  `TauCeti.finiteProjectiveOver.linearMap_mapPullHom`: reduction is compatible with restriction maps
  and with morphisms between restrictions.
* `TauCeti.finiteProjectiveOver.exists_eq_smul_of_reduceMap_eq_zero`: if the kernel of
  `R(Y) → R'(Y)` consists of multiples of `r`, then so does the kernel of `reduceMap`.

## References

* [Stacks Project, Tag 00NV](https://stacks.math.columbia.edu/tag/00NV) for finite projective
  modules.
-/

public section

open CategoryTheory ModuleCat Bicategory Opposite
open CategoryTheory.Pseudofunctor (mapPullHom_eq_naturalityObjIso)
open scoped Pseudofunctor.StrongTrans

universe u v w

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R') {X Y Z : C}

theorem natTrans_map_apply (u : Y ⟶ X) (a : R.obj (op X)) :
    (ρ.app (op Y)).hom ((R.map u.op).hom a) = (R'.map u.op).hom ((ρ.app (op X)).hom a) :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom (ρ.naturality u.op)) a

/-- Extension of scalars along a morphism `ρ : R ⟶ R'` of presheaves of rings, as a strong
transformation. -/
noncomputable def mapRing : finiteProjectiveOver R ⟶ finiteProjectiveOver R' :=
  finiteProjectivePseudofunctor.{u}.mapNatTrans ρ

/-- The extension of scalars `R'(X) ⊗[R(X)] M`. -/
noncomputable abbrev mapRingObj (M : Fiber R X) : Fiber R' X :=
  ((mapRing ρ).app (.mk (op X))).toFunctor.obj M

/-- The extension of scalars of a morphism along `R(X) → R'(X)`. -/
noncomputable abbrev mapRingMap {M N : Fiber R X} (φ : M ⟶ N) :
    mapRingObj ρ M ⟶ mapRingObj ρ N :=
  ((mapRing ρ).app (.mk (op X))).toFunctor.map φ

/-- The semilinear map `x ↦ 1 ⊗ x` from `M` to `R'(X) ⊗[R(X)] M`. For surjective `ρ` it is the
reduction of `M`. -/
noncomputable def reduce (M : Fiber R X) :
    carrier M →ₛₗ[(ρ.app (op X)).hom] carrier (mapRingObj ρ M) :=
  finiteProjectivePseudofunctor.oneTmul (R := R.toPseudofunctor.obj (.mk (op X)))
    (S := .mk (R'.obj (op X))) (ρ.app (op X)).toLoc M

/-- The morphism `R'(X) ⊗[R(X)] M ⟶ N` defined by a semilinear map `M → N`. -/
noncomputable def reduceDesc {M : Fiber R X} {N : Fiber R' X}
    (φ : carrier M →ₛₗ[(ρ.app (op X)).hom] carrier N) : mapRingObj ρ M ⟶ N :=
  finiteProjectivePseudofunctor.desc (R := R.toPseudofunctor.obj (.mk (op X))) (S := .mk (R'.obj (op X)))
    (f := (ρ.app (op X)).toLoc) φ

@[simp]
theorem linearMap_reduceDesc_reduce {M : Fiber R X} {N : Fiber R' X}
    (φ : carrier M →ₛₗ[(ρ.app (op X)).hom] carrier N) (x : carrier M) :
    linearMap (reduceDesc ρ φ) (reduce ρ M x) = φ x :=
  finiteProjectivePseudofunctor.linearMap_desc_oneTmul (R := R.toPseudofunctor.obj (.mk (op X)))
    (S := .mk (R'.obj (op X))) (f := (ρ.app (op X)).toLoc) φ x

@[simp]
theorem linearMap_map_reduce {M N : Fiber R X} (φ : M ⟶ N) (x : carrier M) :
    linearMap (mapRingMap ρ φ) (reduce ρ M x) = reduce ρ N (linearMap φ x) :=
  finiteProjectivePseudofunctor.linearMap_map_oneTmul (R := R.toPseudofunctor.obj (.mk (op X)))
    (S := .mk (R'.obj (op X))) (ρ.app (op X)).toLoc φ x

/-- The naturality isomorphism `R'(Y) ⊗ u^* M ≅ u^* (R'(X) ⊗ M)` sends `1 ⊗ (1 ⊗ x)` to
`1 ⊗ (1 ⊗ x)`. -/
theorem linearMap_naturality_hom_reduce (u : Y ⟶ X) (M : Fiber R X) (x : carrier M) :
    linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).hom (reduce ρ _ (oneTmul u M x)) =
      oneTmul u _ (reduce ρ M x) := by
  rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
  exact finiteProjectivePseudofunctor.linearMap_isoMapOfCommSq_hom_oneTmul
    (CommSq.mk (ρ.naturality u.op)).toLoc M x

theorem reduce_surjective (hρ : Function.Surjective (ρ.app (op X)).hom) (M : Fiber R X) :
    Function.Surjective (reduce ρ M) :=
  finiteProjectivePseudofunctor.oneTmul_surjective (f := (ρ.app (op X)).toLoc) hρ M

/-- If the elements of the kernel of `R(X) → R'(X)` are multiples of `r`, then the elements of `M`
with trivial reduction are multiples of `r`. -/
theorem exists_eq_smul_of_reduce_eq_zero {r : R.obj (op X)}
    (hr : ∀ a, (ρ.app (op X)).hom a = 0 → r ∣ a) {M : Fiber R X} {x : carrier M}
    (hx : reduce ρ M x = 0) : ∃ y, x = r • y :=
  finiteProjectivePseudofunctor.exists_eq_smul_of_oneTmul_eq_zero (f := (ρ.app (op X)).toLoc) hr hx

/-- The reduction `u^* M → u^* (R'(X) ⊗[R(X)] M)` over `R(Y) → R'(Y)`. -/
noncomputable def reduceMap (u : Y ⟶ X) (M : Fiber R X) :
    carrier (pullbackObj u M) →ₛₗ[(ρ.app (op Y)).hom] carrier (pullbackObj u (mapRingObj ρ M)) :=
  (linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).hom).comp (reduce ρ _)

theorem reduceMap_apply (u : Y ⟶ X) (M : Fiber R X) (y) : reduceMap ρ u M y =
    linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).hom (reduce ρ _ y) := by
  rw [reduceMap, LinearMap.comp_apply]

@[simp]
theorem reduceMap_oneTmul (u : Y ⟶ X) (M : Fiber R X) (x : carrier M) :
    reduceMap ρ u M (oneTmul u M x) = oneTmul u _ (reduce ρ M x) := by
  rw [reduceMap_apply, linearMap_naturality_hom_reduce]

/-- Reduction is compatible with the restriction maps. -/
theorem reduceMap_restrict (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (M : Fiber R X) (y) :
    reduceMap ρ gu M (restrict u g gu h M y) = restrict u g gu h _ (reduceMap ρ u M y) :=
  comp_ext (restrict u g gu h M) (reduceMap ρ gu M) (reduceMap ρ u M) (restrict u g gu h _)
    (congrArg CommRingCat.Hom.hom (ρ.naturality g.op))
    (fun x ↦ by simp only [restrict_oneTmul, reduceMap_oneTmul]) y

private theorem linearMap_inv_hom (u : Y ⟶ X) (M : Fiber R X) (z) :
    linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).inv
      (linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).hom z) = z := by
  rw [← linearMap_comp_apply, Iso.hom_inv_id, linearMap_id_apply]

/-- Reduction is compatible with the image under `mapRing ρ` of a morphism between restrictions. -/
theorem linearMap_mapPullHom {X₁ X₂ : C} {M₁ : Fiber R X₁} {M₂ : Fiber R X₂} {u₁ : Y ⟶ X₁}
    {u₂ : Y ⟶ X₂} (φ : pullbackObj u₁ M₁ ⟶ pullbackObj u₂ M₂) (y) :
    linearMap (Pseudofunctor.StrongTrans.mapPullHom (mapRing ρ) φ) (reduceMap ρ u₁ M₁ y) =
      reduceMap ρ u₂ M₂ (linearMap φ y) := by
  rw [mapPullHom_eq_naturalityObjIso, linearMap_comp_apply, linearMap_comp_apply, reduceMap_apply,
    linearMap_inv_hom, linearMap_map_reduce, reduceMap_apply]

theorem reduceMap_surjective (hρ : Function.Surjective (ρ.app (op Y)).hom) (u : Y ⟶ X)
    (M : Fiber R X) : Function.Surjective (reduceMap ρ u M) := fun y ↦ by
  obtain ⟨x, hx⟩ := reduce_surjective ρ hρ _
    (linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).inv y)
  refine ⟨x, ?_⟩
  rw [reduceMap_apply, hx, ← linearMap_comp_apply, Iso.inv_hom_id, linearMap_id_apply]

theorem exists_eq_smul_of_reduceMap_eq_zero {r : R.obj (op Y)}
    (hr : ∀ a, (ρ.app (op Y)).hom a = 0 → r ∣ a) (u : Y ⟶ X) {M : Fiber R X} {x} (hx : reduceMap ρ u M x = 0) : ∃ y, x = r • y := by
  refine exists_eq_smul_of_reduce_eq_zero ρ hr ?_
  rw [reduceMap_apply] at hx
  rw [← linearMap_inv_hom ρ u M (reduce ρ _ x), hx, map_zero]

end TauCeti.finiteProjectiveOver
