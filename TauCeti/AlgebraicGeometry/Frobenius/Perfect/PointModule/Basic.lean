/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.CategoryTheory.Thin

/-!
# The module on the functor of points of a scheme given by a sheaf of modules

Let `Y` be a scheme and `E` an `𝒪_Y`-module. On the functor of points `TauCeti.perfectPoints p Y` of
`Y` on perfect rings in which `p = 0`, the assignment `x ↦ Γ(Spec A, x^* E)`, for `x : Spec A ⟶ Y`,
is a module in the sense of `TauCeti.PointModule`. It is functorial in `E`
(`TauCeti.pointModuleFunctor`), and is the restriction of the big-site module
`(T, h) ↦ Γ(T, h^* E)` (`AlgebraicGeometry.Scheme.bigPresheafFunctor`) to the spectra of perfect
rings. In this form a quasi-coherent sheaf or a vector bundle on a perfect scheme is compared with
modules on functors described by linear algebra, such as the determinant line on the Witt vector
affine Grassmannian.

The value at `x` is identified with `Γ(Spec A, x^* E)` by
`AlgebraicGeometry.Scheme.Modules.pointModuleValue`. The scalars `A`, the transition maps and the
maps induced by morphisms of `𝒪_Y`-modules are described through this identification, and these
descriptions are all that is needed to compute with `TauCeti.pointModuleFunctor`.

## Main declarations

* `TauCeti.pointModuleFunctor p Y`: the functor from `𝒪_Y`-modules to modules on
  `TauCeti.perfectPoints p Y`.
* `AlgebraicGeometry.Scheme.Modules.pointModuleValue E x`: the identification of
  `Γ(Spec A, x^* E)` with the value at `x`. It is `A`-linear
  (`AlgebraicGeometry.Scheme.Modules.pointModuleValueLinearEquiv`).
* `AlgebraicGeometry.Scheme.Modules.restrict_pointModuleValue`,
  `AlgebraicGeometry.Scheme.Modules.Hom.appAt_pointModuleFunctor_map`: the transition maps are the
  restriction maps of the big site, and `φ : E ⟶ E'` acts through `x^* φ`.
* `AlgebraicGeometry.Scheme.Modules.restrict_pointModuleValue_pullbackSectionsLE`: the transition
  maps carry pullbacks of local sections of `E` to pullbacks.
* `AlgebraicGeometry.Scheme.Modules.toPointModuleSections`: the section of the module of points
  given by a global section of `E`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti

variable {p : ℕ}

/-- The points of `Y` on perfect rings, as schemes `x : Spec A ⟶ Y` over `Y`. -/
private noncomputable def perfectPointsToOver (p : ℕ) (Y : Scheme.{u}) :
    (perfectPoints p Y).Elementsᵒᵖ ⥤ Over Y where
  obj x := Over.mk (Y := Spec x.unop.obj.obj) (f := x.unop.val)
  map g := Over.homMk (Spec.map g.unop.hom.hom) g.unop.map_val
  map_id x := by ext1; exact Spec.map_id _
  map_comp f g := by ext1; exact Spec.map_comp _ _

/-- The functor which sends an `𝒪_Y`-module `E` to the module `x ↦ Γ(Spec A, x^* E)` on the functor
of points `x : Spec A ⟶ Y` of `Y` on perfect rings in which `p = 0`. -/
noncomputable def pointModuleFunctor (p : ℕ) (Y : Scheme.{u}) :
    Y.Modules ⥤ PointModule (perfectPoints p Y) :=
  Scheme.bigPresheafFunctor Y ⋙ PresheafOfModules.pushforward (F := perfectPointsToOver p Y)
    { app x := (forget₂ CommRingCat RingCat).map (Scheme.ΓSpecIso x.unop.unop.obj.obj).inv
      naturality _ _ f := congrArg (forget₂ CommRingCat RingCat).map
        (Scheme.ΓSpecIso_inv_naturality f.unop.unop.hom.hom) }

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti

variable {p : ℕ} {Y : Scheme.{u}} (E : Y.Modules) {A B : PerfAlg.{u} p}

/-- The elements of `Γ(Spec A, x^* E)`, as elements of the value at `x` of the module of points
of `E`. -/
noncomputable def pointModuleValue (x : Spec A.obj ⟶ Y) :
    Γ((Scheme.Modules.pullback x).obj E, ⊤) ≃+ ((pointModuleFunctor p Y).obj E).value x :=
  AddEquiv.refl _

/-- `A` acts on the value at `x` through `A ≅ Γ(Spec A, 𝒪)`. -/
theorem smul_pointModuleValue (x : Spec A.obj ⟶ Y) (r : A.obj)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    r • E.pointModuleValue x a = E.pointModuleValue x ((Scheme.ΓSpecIso A.obj).inv r • a) :=
  (rfl)

/-- The identification of `Γ(Spec A, x^* E)` with the value at `x` is semilinear over
`Γ(Spec A, 𝒪) ≅ A`. -/
@[simp]
theorem pointModuleValue_smul (x : Spec A.obj ⟶ Y) (r : Γ(Spec A.obj, ⊤))
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    E.pointModuleValue x (r • a) = (Scheme.ΓSpecIso A.obj).hom r • E.pointModuleValue x a := by
  rw [smul_pointModuleValue]
  exact congrArg (fun r ↦ E.pointModuleValue x (r • a))
    (Iso.hom_inv_id_apply (Scheme.ΓSpecIso A.obj) r).symm

/-- The identification of `Γ(Spec A, x^* E)` with the value at `x` as a linear equivalence, for the
structure of an `A`-module on the sections of a sheaf of modules on `Spec A`. -/
@[expose]
noncomputable def pointModuleValueLinearEquiv (x : Spec A.obj ⟶ Y) :
    Γ((Scheme.Modules.pullback x).obj E, ⊤) ≃ₗ[A.obj] ((pointModuleFunctor p Y).obj E).value x :=
  (E.pointModuleValue x).toLinearEquiv fun r a ↦ by
    rw [smul_pointModuleValue, smul_Spec_def, Functor.map_apply_eq_self]

/-- `AlgebraicGeometry.Scheme.Modules.pointModuleValueLinearEquiv` is the additive identification
`AlgebraicGeometry.Scheme.Modules.pointModuleValue`. -/
@[simp]
theorem pointModuleValueLinearEquiv_apply (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    E.pointModuleValueLinearEquiv (p := p) x a = E.pointModuleValue x a :=
  (rfl)

/-- The transition maps of the module of points are the restriction maps
`Γ(Spec A, x^* E) ⟶ Γ(Spec B, y^* E)` of the big site. -/
theorem restrict_pointModuleValue (f : A ⟶ B) {x : Spec A.obj ⟶ Y} {y : Spec B.obj ⟶ Y}
    (h : Spec.map f.hom ≫ x = y) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    ((pointModuleFunctor p Y).obj E).restrict f h (E.pointModuleValue x a) =
      E.pointModuleValue y (E.bigSectionsRestrictLE (Spec.map f.hom) h ⊤ ⊤ (by simp) a) := by
  let F : Over.mk y ⟶ Over.mk x := Over.homMk (Spec.map f.hom) h
  rw [PointModule.restrict_eq_map]
  exact (E.bigPresheaf_map_apply F a).trans (E.bigSectionsRestrict_eq_bigSectionsRestrictLE F a)

/-- The transition maps of the module of points carry the pullback `x^* s` of a section `s` of `E`
over an open `U` to its pullback `y^* s`. -/
theorem restrict_pointModuleValue_pullbackSectionsLE (f : A ⟶ B) {x : Spec A.obj ⟶ Y}
    {y : Spec B.obj ⟶ Y} (h : Spec.map f.hom ≫ x = y) {U : Y.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (hy : ⊤ ≤ y ⁻¹ᵁ U) (s : Γ(E, U)) :
    ((pointModuleFunctor p Y).obj E).restrict f h
        (E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s)) =
      E.pointModuleValue y (y.pullbackSectionsLE E U ⊤ hy s) := by
  rw [restrict_pointModuleValue, E.bigSectionsRestrictLE_pullbackSectionsLE _ _ U ⊤ ⊤ hx _ hy]

/-- A global section `s` of `E` gives a section of the module of points of `E`, with value `x^* s`
at `x`. -/
noncomputable def toPointModuleSections (s : Γ(E, ⊤)) :
    ((pointModuleFunctor p Y).obj E).sections :=
  PointModule.mkSection
    (fun _ (x : Spec _ ⟶ Y) ↦ E.pointModuleValue x (x.pullbackSectionsLE E ⊤ ⊤ le_top s))
    fun _ _ f _ _ h ↦ E.restrict_pointModuleValue_pullbackSectionsLE f h _ _ s

/-- The value at `x` of the section of the module of points given by `s` is the pullback `x^* s`. -/
@[simp]
theorem eval_toPointModuleSections (s : Γ(E, ⊤)) (x : Spec A.obj ⟶ Y) :
    PointModule.eval (E.toPointModuleSections (p := p) s) x =
      E.pointModuleValue x (x.pullbackSections E ⊤ s) :=
  (PointModule.eval_mkSection (F := perfectPoints p Y) _ _ x).trans
    (congrArg _ (x.pullbackSectionsLE_top E s))

variable {E} in
/-- A morphism `φ : E ⟶ E'` acts on the module of points through its pullbacks `x^* φ`. -/
@[simp]
theorem Hom.appAt_pointModuleFunctor_map {E' : Y.Modules} (φ : E ⟶ E') (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctor p Y).map φ) x (E.pointModuleValue x a) =
      E'.pointModuleValue x (((Scheme.Modules.pullback x).map φ).app ⊤ a) :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules
