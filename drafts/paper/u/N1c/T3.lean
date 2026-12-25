/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.RingTheory.Perfect.PointModule.Pow

import all TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
import all TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import BigTensor
import PMTensor

/-!
# Tensor products of modules of points

Let `Y` be a scheme. The functor `TauCeti.pointModuleFunctor p Y`, which sends an `𝒪_Y`-module `E`
to the module `x ↦ Γ(Spec A, x^* E)` on the functor of points of `Y` on perfect rings, is lax
monoidal: at `x : Spec A ⟶ Y` the tensor map sends `a ⊗ b`, for `a ∈ Γ(Spec A, x^* E)` and
`b ∈ Γ(Spec A, x^* E')`, to the product `a ⊗ b` as a section of `x^* E ⊗ x^* E' ≅ x^* (E ⊗ E')`.
The unit map is an isomorphism. For quasi-coherent `E` and `E'` so is the tensor map, since over an
affine scheme the sections of a tensor product of quasi-coherent modules are the tensor product of
the sections. So the module of points of `E ⊗ E'` is the tensor product of those of `E` and `E'`
(`TauCeti.pointModuleTensorIso`). The pullback isomorphisms
`TauCeti.pointModuleFunctorPullbackIso` are compatible with the tensor maps.

## Main declarations

* `TauCeti.pointModuleFunctorLaxMonoidal`: the lax monoidal structure, described on elements by
  `TauCeti.appAt_pointModuleFunctor_ε` and
  `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleFunctor_μ_tmul`.
* `TauCeti.pointModuleTensorIso p E E'`: the isomorphism between the module of points of `E ⊗ E'`
  and the tensor product of those of `E` and `E'`, for quasi-coherent `E` and `E'`. It is natural
  (`TauCeti.pointModuleTensorIso_hom_naturality`), with values given by
  `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleTensorIso_hom`.
* `TauCeti.isMonoidal_pointModuleFunctorPullbackIso_hom`: the pullback isomorphisms are monoidal.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 and II.5, for tensor products of
  quasi-coherent modules on affine schemes and inverse images of tensor products.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Functor.LaxMonoidal
open scoped TensorProduct

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}} {A : PerfAlg.{u} p}

/-- The value of modules of points at `x : Spec A ⟶ Y`, as the composite of the lax monoidal
functors `E ↦ x^* E`, global sections, and restriction of scalars along `A ≅ Γ(Spec A, 𝒪)`. -/
private noncomputable abbrev pointValueFunctor (x : Spec A.obj ⟶ Y) :
    Y.Modules ⥤ ModuleCat.{u} A.obj :=
  Scheme.Modules.pullback x ⋙ Scheme.Modules.sectionsFunctor ⊤ ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso A.obj).inv.hom

/-- The tensor map of `TauCeti.pointValueFunctor` on pure tensors. -/
private theorem μ_pointValueFunctor (x : Spec A.obj ⟶ Y) (E E' : Y.Modules)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    μ (pointValueFunctor x) E E'
        (E.pointModuleValue (p := p) x a ⊗ₜ[A.obj] E'.pointModuleValue (p := p) x b) =
      (E ⊗ E').pointModuleValue (p := p) x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)) := by
  rw [comp_μ, comp_μ, Scheme.Modules.tmulRight_apply]
  exact congrArg (fun z ↦ (E ⊗ E').pointModuleValue (p := p) x
      ((μ (Scheme.Modules.pullback x) E E').app ⊤ (μ (Scheme.Modules.sectionsFunctor ⊤) _ _ z)))
    (ModuleCat.restrictScalars_μ_tmul (Scheme.ΓSpecIso A.obj).inv.hom _ _ a b)

/-- The unit map of `TauCeti.pointValueFunctor`. -/
private theorem ε_pointValueFunctor (x : Spec A.obj ⟶ Y) (r : A.obj) :
    ε (pointValueFunctor x) r = (𝟙_ Y.Modules).pointModuleValue (p := p) x
      ((Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ ((Scheme.ΓSpecIso A.obj).inv r)) := by
  rw [comp_ε, comp_ε, Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.pullback_ε]
  exact congrArg (fun z ↦ (𝟙_ Y.Modules).pointModuleValue (p := p) x
      ((Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ z))
    (ModuleCat.restrictScalars_η (Scheme.ΓSpecIso A.obj).inv.hom r)

/-- The unit map of `TauCeti.pointValueFunctor` sends `r` to `r • x^* 1`. -/
private theorem ε_pointValueFunctor_eq_smul (x : Spec A.obj ⟶ Y) (r : A.obj) :
    ε (pointValueFunctor x) r = r • (𝟙_ Y.Modules).pointModuleValue (p := p) x
      (x.pullbackSectionsLE (𝟙_ Y.Modules) ⊤ ⊤ le_top (1 : Γ(Y, ⊤))) := by
  have h : ε (pointValueFunctor x) (1 : A.obj) = (𝟙_ Y.Modules).pointModuleValue (p := p) x
      (x.pullbackSectionsLE (𝟙_ Y.Modules) ⊤ ⊤ le_top (1 : Γ(Y, ⊤))) :=
    (ε_pointValueFunctor x 1).trans (congrArg _ ((congrArg _
      (map_one (Scheme.ΓSpecIso A.obj).inv.hom)).trans (x.pullbackObjUnitIso_inv_app_one.trans
        (x.pullbackSectionsLE_self (𝟙_ Y.Modules) ⊤ _).symm)))
  refine (congrArg _ (mul_one r).symm).trans ?_
  exact ((ε (pointValueFunctor x)).hom.map_smul r 1).trans (congrArg (r • ·) h)

/-- The unit maps are compatible with the transition maps. -/
private theorem ε_restrict {B : PerfAlg.{u} p} (f : A ⟶ B) (x : Spec A.obj ⟶ Y)
    (y : Spec B.obj ⟶ Y) (h : Spec.map f.hom ≫ x = y) (r : A.obj) :
    ε (pointValueFunctor y) (f.hom.hom r) =
      ((pointModuleFunctor p Y).obj (𝟙_ Y.Modules)).restrict f h (ε (pointValueFunctor x) r) := by
  refine (ε_pointValueFunctor_eq_smul y _).trans (Eq.trans ?_
    (congrArg _ (ε_pointValueFunctor_eq_smul x r)).symm)
  refine Eq.trans ?_ (PointModule.restrict_smul ((pointModuleFunctor p Y).obj (𝟙_ Y.Modules)) f h r
    ((𝟙_ Y.Modules).pointModuleValue x _)).symm
  exact congrArg (f.hom.hom r • ·)
    (Scheme.Modules.restrict_pointModuleValue_pullbackSectionsLE _ f h le_top le_top _).symm

/-- The tensor maps are compatible with the transition maps. -/
private theorem μ_restrict (E E' : Y.Modules) {B : PerfAlg.{u} p} (f : A ⟶ B) (x : Spec A.obj ⟶ Y)
    (y : Spec B.obj ⟶ Y) (h : Spec.map f.hom ≫ x = y)
    (a : ((pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E' :
      PointModule (perfectPoints p Y)).value x) :
    μ (pointValueFunctor y) E E'
        (PointModule.restrict ((pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E')
          f h a) =
      ((pointModuleFunctor p Y).obj (E ⊗ E')).restrict f h (μ (pointValueFunctor x) E E' a) := by
  induction a using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨a, rfl⟩ := (E.pointModuleValue x).surjective a
    obtain ⟨b, rfl⟩ := (E'.pointModuleValue x).surjective b
    refine Eq.trans (congrArg _ ((PointModule.restrict_tmul _ _ f h _ _).trans (congrArg₂ (· ⊗ₜ ·)
      (E.restrict_pointModuleValue f h a) (E'.restrict_pointModuleValue f h b)))) ?_
    refine Eq.trans ?_ (congrArg _ (μ_pointValueFunctor x E E' a b)).symm
    refine Eq.trans ?_ ((E ⊗ E').restrict_pointModuleValue f h _).symm
    rw [Scheme.Modules.bigSectionsRestrictLE_μ_app_tmulRight]
    exact μ_pointValueFunctor y E E' _ _
  | add a b ha hb =>
    refine (congrArg _ (map_add (PointModule.restrict ((pointModuleFunctor p Y).obj E ⊗
      (pointModuleFunctor p Y).obj E') f h).hom a b)).trans ((map_add _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) ha hb).trans ((map_add _ _ _).symm.trans
      (congrArg _ (map_add (μ (pointValueFunctor x) E E').hom a b).symm))

/-- The unit map of the module of points functor. -/
private noncomputable def pointModuleUnit (p : ℕ) (Y : Scheme.{u}) :
    𝟙_ (PointModule (perfectPoints p Y)) ⟶ (pointModuleFunctor p Y).obj (𝟙_ Y.Modules) :=
  PointModule.homMk (fun _ x ↦ (ε (pointValueFunctor x)).hom) fun _ _ f x y h r ↦
    (congrArg _ (PointModule.restrict_unit f h r)).trans (ε_restrict f x y h r)

/-- The tensor map of the module of points functor. -/
private noncomputable def pointModuleTensor (E E' : Y.Modules) :
    (pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E' ⟶
      (pointModuleFunctor p Y).obj (E ⊗ E') :=
  PointModule.homMk (fun _ x ↦ (μ (pointValueFunctor x) E E').hom) fun _ _ ↦ μ_restrict E E'

private theorem appAt_pointModuleTensor_tmul (E E' : Y.Modules) (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (pointModuleTensor E E') x
        (E.pointModuleValue (p := p) x a ⊗ₜ[A.obj] E'.pointModuleValue (p := p) x b) =
      (E ⊗ E').pointModuleValue (p := p) x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)) :=
  (PointModule.appAt_homMk (M := (pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E')
    _ _ x _).trans (μ_pointValueFunctor x E E' a b)

/-- The products of sections of `x^* E`, `x^* E'` and `x^* E''` are associative. -/
private theorem pullback_map_associator_app {X : Scheme.{u}} (x : X ⟶ Y) (E E' E'' : Y.Modules)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤))
    (c : Γ((Scheme.Modules.pullback x).obj E'', ⊤)) :
    ((Scheme.Modules.pullback x).map (α_ E E' E'').hom).app ⊤
        ((μ (Scheme.Modules.pullback x) (E ⊗ E') E'').app ⊤ (Scheme.Modules.tmulRight _ c
          ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)))) =
      (μ (Scheme.Modules.pullback x) E (E' ⊗ E'')).app ⊤ (Scheme.Modules.tmulRight _
        ((μ (Scheme.Modules.pullback x) E' E'').app ⊤ (Scheme.Modules.tmulRight _ c b)) a) := by
  have h := congr($(associativity (F := Scheme.Modules.pullback x) E E' E'').app ⊤
    (Scheme.Modules.tmulRight _ c (Scheme.Modules.tmulRight _ b a)))
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.whiskerRight_app_tmulRight, Scheme.Modules.whiskerLeft_app_tmulRight,
    Scheme.Modules.associator_hom_app_tmulRight] using h

private theorem appAt_pointModuleUnit (x : Spec A.obj ⟶ Y) (r : A.obj) :
    PointModule.appAt (pointModuleUnit p Y) x r = (𝟙_ Y.Modules).pointModuleValue x
      ((Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ ((Scheme.ΓSpecIso A.obj).inv r)) :=
  (PointModule.appAt_homMk (M := 𝟙_ (PointModule (perfectPoints p Y))) _ _ x r).trans
    (ε_pointValueFunctor x r)

/-- Associativity of the tensor maps on elements. -/
private theorem appAt_pointModuleTensor_assoc (E E' E'' : Y.Modules) (x : Spec A.obj ⟶ Y)
    (a : ((pointModuleFunctor p Y).obj E).value x) (b : ((pointModuleFunctor p Y).obj E').value x)
    (c : ((pointModuleFunctor p Y).obj E'').value x) :
    PointModule.appAt ((pointModuleFunctor p Y).map (α_ E E' E'').hom) x
        (PointModule.appAt (pointModuleTensor (E ⊗ E') E'') x
          (PointModule.appAt (pointModuleTensor E E') x (a ⊗ₜ[A.obj] b) ⊗ₜ[A.obj] c)) =
      PointModule.appAt (pointModuleTensor E (E' ⊗ E'')) x
        (a ⊗ₜ[A.obj] PointModule.appAt (pointModuleTensor E' E'') x (b ⊗ₜ[A.obj] c)) := by
  obtain ⟨a, rfl⟩ := (E.pointModuleValue x).surjective a
  obtain ⟨b, rfl⟩ := (E'.pointModuleValue x).surjective b
  obtain ⟨c, rfl⟩ := (E''.pointModuleValue x).surjective c
  rw [appAt_pointModuleTensor_tmul, appAt_pointModuleTensor_tmul, appAt_pointModuleTensor_tmul,
    appAt_pointModuleTensor_tmul, Scheme.Modules.Hom.appAt_pointModuleFunctor_map,
    pullback_map_associator_app]

/-- The tensor maps are associative. -/
private theorem pointModuleTensor_associativity (E E' E'' : Y.Modules) :
    pointModuleTensor E E' ▷ (pointModuleFunctor p Y).obj E'' ≫ pointModuleTensor (E ⊗ E') E'' ≫
        (pointModuleFunctor p Y).map (α_ E E' E'').hom =
      (α_ _ _ _).hom ≫ (pointModuleFunctor p Y).obj E ◁ pointModuleTensor E' E'' ≫
        pointModuleTensor E (E' ⊗ E'') := by
  refine PointModule.tensor_hom_ext₃ fun A x a b c ↦ ?_
  refine ((PointModule.appAt_comp _ _ x _).trans (PointModule.appAt_comp _ _ x _)).trans (Eq.trans
    ?_ ((PointModule.appAt_comp _ _ x _).trans (PointModule.appAt_comp _ _ x _)).symm)
  refine Eq.trans ?_ ((appAt_pointModuleTensor_assoc E E' E'' x a b c).trans ?_)
  · exact congrArg _ (congrArg _ (PointModule.appAt_whiskerRight_tmul _ _ x _ c))
  · exact congrArg _ ((PointModule.appAt_whiskerLeft_tmul _ _ x a _).symm.trans
      (congrArg _ (PointModule.appAt_associator_hom_tmul _ _ _ x a b c).symm))

/-- The module of points functor is lax monoidal. At `x : Spec A ⟶ Y` its unit map is
`A ≅ Γ(Spec A, 𝒪) ≅ Γ(Spec A, x^* 𝒪_Y)`, and its tensor map is the product of sections
`Γ(Spec A, x^* E) ⊗[A] Γ(Spec A, x^* E') ⟶ Γ(Spec A, x^* (E ⊗ E'))`. -/
-- Not exposed, since the unit and tensor maps are private definitions; they are described by
-- `appAt_pointModuleFunctor_ε` and `Scheme.Modules.appAt_pointModuleFunctor_μ_tmul`.
@[no_expose]
noncomputable instance pointModuleFunctorLaxMonoidal : (pointModuleFunctor p Y).LaxMonoidal where
  ε := pointModuleUnit p Y
  μ := pointModuleTensor
  μ_natural_left f M := PresheafOfModules.hom_ext fun X ↦
    μ_natural_left (F := pointValueFunctor X.unop.unop.val) f M
  μ_natural_right M f := PresheafOfModules.hom_ext fun X ↦
    μ_natural_right (F := pointValueFunctor X.unop.unop.val) M f
  associativity := pointModuleTensor_associativity
  left_unitality M := PresheafOfModules.hom_ext fun X ↦
    left_unitality (F := pointValueFunctor X.unop.unop.val) M
  right_unitality M := PresheafOfModules.hom_ext fun X ↦
    right_unitality (F := pointValueFunctor X.unop.unop.val) M

/-- On values at `x : Spec A ⟶ Y`, the unit map of the module of points functor is
`A ≅ Γ(Spec A, 𝒪) ≅ Γ(Spec A, x^* 𝒪_Y)`. -/
theorem appAt_pointModuleFunctor_ε (x : Spec A.obj ⟶ Y) (r : A.obj) :
    PointModule.appAt (ε (pointModuleFunctor p Y)) x r = (𝟙_ Y.Modules).pointModuleValue x
      ((Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ ((Scheme.ΓSpecIso A.obj).inv r)) :=
  appAt_pointModuleUnit x r

/-- On values, the tensor map of the module of points functor sends `a ⊗ b` to the product of the
sections `a` of `x^* E` and `b` of `x^* E'`, as a section of `x^* E ⊗ x^* E' ≅ x^* (E ⊗ E')`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.appAt_pointModuleFunctor_μ_tmul (E E' : Y.Modules)
    (x : Spec A.obj ⟶ Y) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤))
    (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (μ (pointModuleFunctor p Y) E E') x
        (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b) =
      (E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)) :=
  appAt_pointModuleTensor_tmul E E' x a b

/-! ### The unit and tensor maps are isomorphisms -/

/-- A morphism of modules on a functor of perfect rings is an isomorphism if its components are. -/
private theorem isIso_of_isIso_appAt {F : PerfAlg.{u} p ⥤ Type u} {M N : PointModule F} (φ : M ⟶ N)
    (h : ∀ (A : PerfAlg.{u} p) (x : F.obj A), IsIso (PointModule.appAt φ x)) : IsIso φ :=
  have (X : (F.Elementsᵒᵖ)ᵒᵖ) : IsIso (φ.app X) := h X.unop.unop.obj X.unop.unop.val
  (PresheafOfModules.isoMk (fun X ↦ asIso (φ.app X)) fun _ _ f ↦ φ.naturality f).isIso_hom

/-- The module of points of the structure sheaf is the unit module. -/
instance isIso_pointModuleFunctor_ε : IsIso (ε (pointModuleFunctor p Y)) := by
  refine isIso_of_isIso_appAt _ fun A (x : Spec A.obj ⟶ Y) ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have h : ⇑(PointModule.appAt (ε (pointModuleFunctor p Y)) x) = (𝟙_ Y.Modules).pointModuleValue x ∘
      (Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ ∘ (Scheme.ΓSpecIso A.obj).inv :=
    funext (appAt_pointModuleFunctor_ε x)
  rw [h]
  exact ((𝟙_ Y.Modules).pointModuleValue x).bijective.comp
    ((ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _))

/-- The tensor map of the module of points functor is an isomorphism for quasi-coherent modules. -/
instance isIso_pointModuleFunctor_μ (E E' : Y.Modules) [E.IsQuasicoherent] [E'.IsQuasicoherent] :
    IsIso (μ (pointModuleFunctor p Y) E E') := by
  refine isIso_of_isIso_appAt _ fun A (x : Spec A.obj ⟶ Y) ↦ ?_
  have : (ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A.obj).inv.hom).Full :=
    (Scheme.ΓSpecIso A.obj).inv.hom.full_restrictScalars
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A.obj).inv).surjective
  have : IsIso (μ (Scheme.Modules.sectionsFunctor ⊤) ((Scheme.Modules.pullback x).obj E)
      ((Scheme.Modules.pullback x).obj E')) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (Scheme.Modules.bijective_μ_sectionsFunctor _ _ (isAffineOpen_top _))
  have : IsIso (μ (pointValueFunctor x) E E') := by
    rw [comp_μ, comp_μ]
    infer_instance
  -- By construction, the component of the tensor map at `x` is that of `pointValueFunctor x`.
  exact this

/-- **Tensor products.** For quasi-coherent `E` and `E'`, the module of points of `E ⊗ E'` is the
tensor product of the modules of points of `E` and of `E'`. It is the inverse of the tensor map of
`TauCeti.pointModuleFunctor`. -/
noncomputable def pointModuleTensorIso (p : ℕ) (E E' : Y.Modules) [E.IsQuasicoherent]
    [E'.IsQuasicoherent] :
    (pointModuleFunctor p Y).obj (E ⊗ E') ≅
      (pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E' :=
  (asIso (μ (pointModuleFunctor p Y) E E')).symm

/-- The inverse of `TauCeti.pointModuleTensorIso` is the tensor map of
`TauCeti.pointModuleFunctor`. -/
@[simp]
theorem pointModuleTensorIso_inv (E E' : Y.Modules) [E.IsQuasicoherent] [E'.IsQuasicoherent] :
    (pointModuleTensorIso p E E').inv = μ (pointModuleFunctor p Y) E E' :=
  (rfl)

/-- The isomorphism `TauCeti.pointModuleTensorIso` is natural in both modules. -/
@[reassoc]
theorem pointModuleTensorIso_hom_naturality {E E' G G' : Y.Modules} [E.IsQuasicoherent]
    [E'.IsQuasicoherent] [G.IsQuasicoherent] [G'.IsQuasicoherent] (φ : E ⟶ G) (φ' : E' ⟶ G') :
    (pointModuleFunctor p Y).map (φ ⊗ₘ φ') ≫ (pointModuleTensorIso p G G').hom =
      (pointModuleTensorIso p E E').hom ≫
        ((pointModuleFunctor p Y).map φ ⊗ₘ (pointModuleFunctor p Y).map φ') := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, pointModuleTensorIso_inv,
    pointModuleTensorIso_inv, μ_natural]

/-- On values, `TauCeti.pointModuleTensorIso` carries the product of sections `a` of `x^* E` and `b`
of `x^* E'`, as a section of `x^* E ⊗ x^* E' ≅ x^* (E ⊗ E')`, to `a ⊗ b`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.appAt_pointModuleTensorIso_hom (E E' : Y.Modules)
    [E.IsQuasicoherent] [E'.IsQuasicoherent] (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (pointModuleTensorIso p E E').hom x ((E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a))) =
      (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b :
        ((pointModuleFunctor p Y).obj E).value x ⊗[A.obj]
          ((pointModuleFunctor p Y).obj E').value x) :=
  (congrArg _ (E.appAt_pointModuleFunctor_μ_tmul E' x a b).symm).trans
    congr(PointModule.appAt $((pointModuleTensorIso p E E').inv_hom_id) x
      (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b))

/-! ### Pullback -/

section Pullback

variable {Y' : Scheme.{u}} (g : Y' ⟶ Y) (E E' : Y.Modules)

/-- The identification `(y ≫ g)^* ≅ y^* g^*` carries products of sections to products. -/
private theorem pullbackComp_inv_app_μ_app_tmulRight {X : Scheme.{u}} (y : X ⟶ Y')
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤))
    (b : Γ((Scheme.Modules.pullback (y ≫ g)).obj E', ⊤)) :
    ((Scheme.Modules.pullbackComp y g).inv.app (E ⊗ E')).app ⊤
        ((μ (Scheme.Modules.pullback (y ≫ g)) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)) =
      ((Scheme.Modules.pullback y).map (μ (Scheme.Modules.pullback g) E E')).app ⊤
        ((μ (Scheme.Modules.pullback y) _ _).app ⊤ (Scheme.Modules.tmulRight _
          (((Scheme.Modules.pullbackComp y g).inv.app E').app ⊤ b)
          (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a))) := by
  have h := NatTrans.IsMonoidal.tensor (τ := (Scheme.Modules.pullbackComp y g).inv) E E'
  rw [comp_μ, tensorHom_def] at h
  rw [← Scheme.Modules.whiskerLeft_app_tmulRight, ← Scheme.Modules.whiskerRight_app_tmulRight]
  exact congr($(h).app ⊤ (Scheme.Modules.tmulRight _ b a))

variable (y : Spec A.obj ⟶ Y')

/-- The tensor map of `E ↦ PM(E)` followed by pullback along `g`, on values. -/
private theorem appAt_μ_pointModuleFunctor_comp_pullback
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤))
    (b : Γ((Scheme.Modules.pullback (y ≫ g)).obj E', ⊤)) :
    PointModule.appAt
        (μ (pointModuleFunctor p Y ⋙ PointModule.pullback (perfectPointsMap p g)) E E') y
        (E.pointModuleValue (p := p) (A := A) (y ≫ g) a ⊗ₜ[A.obj]
          E'.pointModuleValue (p := p) (A := A) (y ≫ g) b) =
      (E ⊗ E').pointModuleValue (p := p) (A := A) (y ≫ g)
        ((μ (Scheme.Modules.pullback (y ≫ g)) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)) := by
  let φ := (PointModule.pullback (perfectPointsMap p g)).map (μ (pointModuleFunctor p Y) E E')
  have h₀ := (PointModule.appAt_pullback_μ_tmul (perfectPointsMap p g) ((pointModuleFunctor p Y).obj E) ((pointModuleFunctor p Y).obj E') y (E.pointModuleValue (p := p) (A := A) (y ≫ g) a)
          (E'.pointModuleValue (p := p) (A := A) (y ≫ g) b))
  have h₁ := (PointModule.appAt_pullback_map (perfectPointsMap p g) (μ (pointModuleFunctor p Y) E E') y (E.pointModuleValue (p := p) (A := A) (y ≫ g) a ⊗ₜ[A.obj]
          E'.pointModuleValue (p := p) (A := A) (y ≫ g) b))
  have h₂ := (E.appAt_pointModuleFunctor_μ_tmul E' ((perfectPointsMap p g).app A y) a b)
  exact (congrArg (PointModule.appAt φ y) h₀).trans (h₁.trans h₂)

/-- The tensor map of pullback along `g` followed by `E ↦ PM(E)`, on values. -/
private theorem appAt_μ_pullback_comp_pointModuleFunctor
    (a : Γ((Scheme.Modules.pullback y).obj ((Scheme.Modules.pullback g).obj E), ⊤))
    (b : Γ((Scheme.Modules.pullback y).obj ((Scheme.Modules.pullback g).obj E'), ⊤)) :
    PointModule.appAt (μ (Scheme.Modules.pullback g ⋙ pointModuleFunctor p Y') E E') y
        (((Scheme.Modules.pullback g).obj E).pointModuleValue y a ⊗ₜ[A.obj]
          ((Scheme.Modules.pullback g).obj E').pointModuleValue y b) =
      ((Scheme.Modules.pullback g).obj (E ⊗ E')).pointModuleValue y
        (((Scheme.Modules.pullback y).map (μ (Scheme.Modules.pullback g) E E')).app ⊤
          ((μ (Scheme.Modules.pullback y) _ _).app ⊤ (Scheme.Modules.tmulRight _ b a))) := by
  rw [comp_μ]
  exact (PointModule.appAt_comp _ _ _ _).trans ((congrArg _
    (Scheme.Modules.appAt_pointModuleFunctor_μ_tmul _ _ y a b)).trans
      (Scheme.Modules.Hom.appAt_pointModuleFunctor_map _ y _))

/-- The pullback isomorphisms of modules of points are compatible with tensor products and units. -/
instance isMonoidal_pointModuleFunctorPullbackIso_hom :
    NatTrans.IsMonoidal (pointModuleFunctorPullbackIso p g).hom := by
  refine .of_tensor _ fun E E' ↦ PointModule.tensor_hom_ext fun A (y : Spec A.obj ⟶ Y') a b ↦ ?_
  obtain ⟨a, rfl⟩ := (E.pointModuleValue (p := p) (y ≫ g)).surjective a
  obtain ⟨b, rfl⟩ := (E'.pointModuleValue (p := p) (y ≫ g)).surjective b
  let τ := (pointModuleFunctorPullbackIso p g).hom
  refine ((PointModule.appAt_comp _ _ _ _).trans
    (congrArg _ (appAt_μ_pointModuleFunctor_comp_pullback g E E' y a b))).trans ?_
  refine ((g.appAt_pointModuleFunctorPullbackIso_hom (E ⊗ E') y _).trans (congrArg _
    (pullbackComp_inv_app_μ_app_tmulRight g E E' y a b))).trans ?_
  refine (appAt_μ_pullback_comp_pointModuleFunctor g E E' y _ _).symm.trans
    (Eq.trans ?_ (PointModule.appAt_comp _ _ _ _).symm)
  refine congrArg _ (Eq.trans ?_ (PointModule.appAt_tensorHom_tmul (τ.app E) (τ.app E') y
    (E.pointModuleValue (p := p) (A := A) (y ≫ g) a)
    (E'.pointModuleValue (p := p) (A := A) (y ≫ g) b)).symm)
  exact congrArg₂ (· ⊗ₜ[A.obj] ·) (g.appAt_pointModuleFunctorPullbackIso_hom E y a).symm
    (g.appAt_pointModuleFunctorPullbackIso_hom E' y b).symm

end Pullback

end TauCeti
