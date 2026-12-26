/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.CategoryTheory.Elements
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Category.Ring.PerfAlg

import TauCeti.RingTheory.PicardGroup.RankOne
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Modules on functors of perfect rings

Let `F` be a functor from perfect rings in which `p = 0` to types, for instance the functor of
points of a perfect scheme or the Witt vector affine Grassmannian. A *module on `F`*
(`TauCeti.PointModule F`) consists of an `A`-module `M_x` for each point `x ∈ F(A)` and of
semilinear transition maps `M_x → M_{F(f) x}` for `f : A ⟶ B`. It is a presheaf of modules, in the
sense of Mathlib's `PresheafOfModules`, on the opposite of the category of elements of `F`, over the
presheaf of rings `(A, x) ↦ A`. So sections, tensor products and exterior powers are those of
presheaves of modules.

A module on `F` is *Cartesian* if its transition maps are base changes, and a *vector bundle of rank
`r`* if moreover its values are finite projective of rank `r`. If `F` is represented by a perfect
scheme, these are the quasi-coherent sheaves and the vector bundles of rank `r` on this scheme. In
this form the determinant line bundle on the Witt vector affine Grassmannian and its Schubert
varieties can be described by its values and transition maps.

`TauCeti.FunctorOfPoints.Module` is the analogous notion for functors on all commutative algebras
over a ring, with invertible base change maps `B ⊗[A] M_x → M_{F(f) x}` as part of the data. Here
the test rings are perfect only, and the transition maps need not be base changes, so that kernels
and other constructions can be made value by value.

## Main declarations

* `TauCeti.PointModule F`: modules on `F`, with values `TauCeti.PointModule.value` and transition
  maps `TauCeti.PointModule.restrict`. `TauCeti.PointModule.restrictIdEquiv` is the transition map
  along the identity between equal points, as a linear equivalence.
* `TauCeti.PointModule.appAt`, `TauCeti.PointModule.appEquiv`: the components of a morphism, and
  those of an isomorphism as linear equivalences.
* `TauCeti.PointModule.eval`, `TauCeti.PointModule.mkSection`: the values of a section, and the
  section with given compatible values. `TauCeti.PointModule.mapSection` and
  `TauCeti.PointModule.pullbackSection` are the images and pullbacks of sections.
* `TauCeti.PointModule.pullback`, `TauCeti.PointModule.pullbackComp`: pullback along a map of
  functors, and its compatibility with composition.
* `TauCeti.PointModule.IsCartesian`, `TauCeti.PointModule.IsVectorBundle`: Cartesian modules and
  vector bundles, both stable under pullback and, by `TauCeti.PointModule.IsCartesian.of_iso` and
  `TauCeti.PointModule.IsVectorBundle.of_iso`, under isomorphisms.
* `TauCeti.PointModule.IsCartesian.isBaseChange`: the transition maps of a Cartesian module are
  base changes.
* `TauCeti.PointModule.IsVectorBundle.invertible`: the values of a line bundle are invertible
  modules.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory Opposite TensorProduct

universe u

namespace TauCeti

variable {p : ℕ}

/-- The coefficient ring `(A, x) ↦ A` on the category of points of `F`. -/
abbrev pointRing (F : PerfAlg.{u} p ⥤ Type u) : (F.Elementsᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ Functor.Elements.π F ⋙ ObjectProperty.ι _

/-- Modules on a functor `F` of perfect rings: an `A`-module for each point `x ∈ F(A)`, and
compatible semilinear transition maps along the maps of perfect rings. -/
abbrev PointModule (F : PerfAlg.{u} p ⥤ Type u) :=
  PresheafOfModules.{u} (pointRing F ⋙ forget₂ CommRingCat RingCat)

namespace PointModule

variable {F G H : PerfAlg.{u} p ⥤ Type u} {A B C : PerfAlg.{u} p}

/-! ### Values and transition maps -/

section Restrict

variable (M : PointModule F)

/-- The value of a module on `F` at a point `x ∈ F(A)`, an `A`-module. -/
abbrev value (x : F.obj A) : ModuleCat.{u} A.obj :=
  M.obj (op (op (F.elementsMk A x)))

/-- The transition map `M_x ⟶ M_y` along `f : A ⟶ B` with `F(f) x = y`. It is semilinear over
`f`, that is, an `A`-linear map to the restriction of scalars of `M_y`. Where elements of `B` act on
its values, these are read as elements of `M_y`. -/
noncomputable def restrict (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y) :
    M.value x ⟶ (ModuleCat.restrictScalars f.hom.hom).obj (M.value y) :=
  M.map (X := op (op (F.elementsMk A x))) (Y := op (op (F.elementsMk B y)))
    (Functor.Elements.homMk (x := F.elementsMk A x) (y := F.elementsMk B y) f h).op.op

/-- The transition maps of a module on `F` are the structure maps of the underlying presheaf of
modules on the category of points. -/
theorem restrict_eq_map (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y) :
    M.restrict f h = M.map (X := op (op (F.elementsMk A x))) (Y := op (op (F.elementsMk B y)))
      (Functor.Elements.homMk (x := F.elementsMk A x) (y := F.elementsMk B y) f h).op.op :=
  (rfl)

/-- The transition maps are semilinear. -/
theorem restrict_smul (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y) (r : A.obj)
    (a : M.value x) :
    M.restrict f h (r • a) =
      f.hom.hom r • (show M.value y from M.restrict f h a) :=
  (M.restrict f h).hom.map_smul r a

/-- The transition map along the identity is the identity. -/
theorem restrict_id (x : F.obj A) (h : F.map (𝟙 A) x = x) (a : M.value x) :
    (M.restrict (𝟙 A) h a : M.value x) = a := by
  exact M.map_id_apply _ a

/-- The transition maps are compatible with composition. -/
theorem restrict_restrict (f : A ⟶ B) (g : B ⟶ C) {x : F.obj A} {y : F.obj B} {z : F.obj C}
    (h : F.map f x = y) (h' : F.map g y = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) =
      M.restrict (f ≫ g) (by simp [h, h']) a := by
  have := (M.map_comp_apply
    (Functor.Elements.homMk (x := F.elementsMk A x) (y := F.elementsMk B y) f h).op.op
    (Functor.Elements.homMk (x := F.elementsMk B y) (y := F.elementsMk C z) g h').op.op a).symm
  exact this

/-- The transition map along a composite `f' = f ≫ g` is the composite of the transition maps. -/
theorem restrict_restrict_of_comp_eq {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C} (e : f ≫ g = f')
    {x : F.obj A} {y : F.obj B} {z : F.obj C} (h : F.map f x = y) (h' : F.map g y = z)
    (h'' : F.map f' x = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) = M.restrict f' h'' a := by
  subst e
  exact M.restrict_restrict f g h h' a

/-- The composites of the transition maps along the two sides of a commutative square agree. -/
theorem restrict_restrict_eq_of_comp_eq {B' : PerfAlg.{u} p} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ B'} {g' : B' ⟶ C} (e : f ≫ g = f' ≫ g') {x : F.obj A} {y : F.obj B} {y' : F.obj B'}
    {z : F.obj C} (h : F.map f x = y) (h' : F.map g y = z) (h₁ : F.map f' x = y')
    (h₂ : F.map g' y' = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) = M.restrict g' h₂ (M.restrict f' h₁ a) :=
  (M.restrict_restrict_of_comp_eq e h h' (by simp [h₁, h₂]) a).trans
    (M.restrict_restrict f' g' h₁ h₂ a).symm

/-- The transition maps along the identity between two equal points are inverse to each other. -/
theorem restrict_id_restrict_id {x y : F.obj A} (h : F.map (𝟙 A) x = y) (h' : F.map (𝟙 A) y = x)
    (a : M.value x) : (M.restrict (𝟙 A) h' (M.restrict (𝟙 A) h a) : M.value x) = a :=
  (M.restrict_restrict_of_comp_eq (Category.comp_id _) h h' (by simp) a).trans (M.restrict_id x _ a)

/-- The transition map along the identity between two equal points, as a linear equivalence. -/
noncomputable def restrictIdEquiv {x y : F.obj A} (h : F.map (𝟙 A) x = y) :
    M.value x ≃ₗ[A.obj] M.value y where
  toFun a := M.restrict (𝟙 A) h a
  map_add' := map_add _
  map_smul' r a := M.restrict_smul (𝟙 A) h r a
  invFun a := M.restrict (𝟙 A) (y := x) (by simpa using h.symm) a
  left_inv a := M.restrict_id_restrict_id _ _ a
  right_inv a := M.restrict_id_restrict_id _ _ a

/-- `TauCeti.PointModule.restrictIdEquiv` is the transition map along the identity. -/
@[simp]
theorem restrictIdEquiv_apply {x y : F.obj A} (h : F.map (𝟙 A) x = y) (a : M.value x) :
    M.restrictIdEquiv h a = M.restrict (𝟙 A) h a :=
  (rfl)

/-- The inverse of `TauCeti.PointModule.restrictIdEquiv` is the transition map along the identity in
the other direction. -/
@[simp]
theorem restrictIdEquiv_symm {x y : F.obj A} (h : F.map (𝟙 A) x = y) :
    (M.restrictIdEquiv h).symm = M.restrictIdEquiv (by simpa using h.symm) :=
  (rfl)

end Restrict

/-! ### Morphisms and sections -/

/-- The component of a morphism at a point. -/
noncomputable abbrev appAt {M N : PointModule F} (φ : M ⟶ N) (x : F.obj A) :
    M.value x ⟶ N.value x :=
  φ.app (op (op (F.elementsMk A x)))

/-- The components of a morphism commute with the transition maps. -/
theorem appAt_restrict {M N : PointModule F} (φ : M ⟶ N) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) (a : M.value x) :
    appAt φ y (M.restrict f h a) = N.restrict f h (appAt φ x a) :=
  PresheafOfModules.naturality_apply φ _ a

/-- The components of an isomorphism, as linear equivalences. The definition is exposed because the
underlying map is `appAt φ.hom x` by definition, which is used where a statement about components of
morphisms is deduced from this equivalence. -/
@[expose]
noncomputable def appEquiv {M N : PointModule F} (φ : M ≅ N) (x : F.obj A) :
    M.value x ≃ₗ[A.obj] N.value x :=
  ((PresheafOfModules.evaluation _ (op (op (F.elementsMk A x)))).mapIso φ).toLinearEquiv

/-- `TauCeti.PointModule.appEquiv` is given by the components of the isomorphism. -/
@[simp]
theorem appEquiv_apply {M N : PointModule F} (φ : M ≅ N) (x : F.obj A) (a : M.value x) :
    appEquiv φ x a = appAt φ.hom x a :=
  (rfl)

/-- The value of a global section at a point. -/
def eval {M : PointModule F} (s : M.sections) (x : F.obj A) : M.value x :=
  s.eval (op (op (F.elementsMk A x)))

/-- The values of a section are compatible with the transition maps. -/
@[simp]
theorem restrict_eval {M : PointModule F} (s : M.sections) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) : M.restrict f h (eval s x) = eval s y :=
  PresheafOfModules.sections_property s _

/-- A section is determined by its values at the points. -/
theorem sections_ext {M : PointModule F} {s t : M.sections}
    (h : ∀ (A : PerfAlg.{u} p) (x : F.obj A), eval s x = eval t x) : s = t :=
  Subtype.ext (funext fun X ↦ h X.unop.unop.obj X.unop.unop.val)

/-- The section with given compatible values at the points. -/
def mkSection {M : PointModule F} (a : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value x)
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
      M.restrict f h (a A x) = a B y) : M.sections where
  val X := a X.unop.unop.obj X.unop.unop.val
  property g := h _ _ g.unop.unop.hom _ _ g.unop.unop.map_val

/-- The values of the section with given values. -/
@[simp]
theorem eval_mkSection {M : PointModule F} (a : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value x)
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
      M.restrict f h (a A x) = a B y) (x : F.obj A) :
    eval (mkSection a h) x = a A x :=
  (rfl)

/-- The image of a section under a morphism. -/
noncomputable def mapSection {M N : PointModule F} (φ : M ⟶ N) (s : M.sections) : N.sections :=
  mkSection (fun _ x ↦ appAt φ x (eval s x)) fun _ _ f _ _ h ↦ by
    rw [← appAt_restrict, restrict_eval]

/-- The value of the image of a section is the image of its value. -/
@[simp]
theorem eval_mapSection {M N : PointModule F} (φ : M ⟶ N) (s : M.sections) (x : F.obj A) :
    eval (mapSection φ s) x = appAt φ x (eval s x) :=
  eval_mkSection _ _ x

/-! ### Pullback -/

/-- Pullback of modules along a map of functors `η : F ⟶ G`: the value at `x` is the value at
`η x`. -/
noncomputable abbrev pullback (η : F ⟶ G) : PointModule G ⥤ PointModule F :=
  PresheafOfModules.pushforward (F := (NatTrans.mapElements η).op) (𝟙 _)

/-- The transition maps of a pullback are those of the module at the image points. -/
theorem restrict_pullback (η : F ⟶ G) (M : PointModule G) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) (a : ((pullback η).obj M).value x) :
    ((pullback η).obj M).restrict f h a =
      M.restrict f (by rw [← h]; exact (η.naturality_apply f x).symm) a :=
  (rfl)

/-- The components of the pullback of a morphism are those at the image points. -/
@[simp]
theorem appAt_pullback_map (η : F ⟶ G) {M N : PointModule G} (φ : M ⟶ N) (x : F.obj A)
    (a : ((pullback η).obj M).value x) :
    appAt ((pullback η).map φ) x a = appAt φ (η.app A x) a :=
  (rfl)

/-- Pullback of modules is compatible with composition of maps of functors. -/
noncomputable def pullbackComp (η : F ⟶ G) (θ : G ⟶ H) :
    pullback (η ≫ θ) ≅ pullback θ ⋙ pullback η :=
  Iso.refl _

/-- The comparison of pullback with composition is the identity on values. -/
theorem appAt_pullbackComp_hom_app (η : F ⟶ G) (θ : G ⟶ H) (M : PointModule H) (x : F.obj A)
    (a : ((pullback (η ≫ θ)).obj M).value x) :
    appAt ((pullbackComp η θ).hom.app M) x a = a :=
  (rfl)

/-- The inverse comparison of pullback with composition is the identity on values. -/
theorem appAt_pullbackComp_inv_app (η : F ⟶ G) (θ : G ⟶ H) (M : PointModule H) (x : F.obj A)
    (a : ((pullback η).obj ((pullback θ).obj M)).value x) :
    appAt ((pullbackComp η θ).inv.app M) x a = a :=
  (rfl)

/-- If the pullbacks of two modules along `θ` and `θ'` are isomorphic, then so are their pullbacks
along `η ≫ θ` and `η ≫ θ'`. -/
theorem nonempty_pullback_comp_iso (η : F ⟶ G) {H' : PerfAlg.{u} p ⥤ Type u} {θ : G ⟶ H}
    {θ' : G ⟶ H'} {M : PointModule H} {M' : PointModule H'}
    (h : Nonempty ((pullback θ).obj M ≅ (pullback θ').obj M')) :
    Nonempty ((pullback (η ≫ θ)).obj M ≅ (pullback (η ≫ θ')).obj M') :=
  h.map fun e ↦ (pullbackComp η θ).app M ≪≫ (pullback η).mapIso e ≪≫
    ((pullbackComp η θ').app M').symm

/-- The pullback of a section along a map of functors. -/
noncomputable def pullbackSection (η : F ⟶ G) {M : PointModule G} (s : M.sections) :
    ((pullback η).obj M).sections :=
  mkSection (fun A x ↦ eval s (η.app A x)) fun _ _ f _ _ h ↦
    (restrict_pullback η M f h _).trans (restrict_eval s f _)

/-- The value of the pullback of a section at `x` is its value at the image of `x`. -/
@[simp]
theorem eval_pullbackSection (η : F ⟶ G) {M : PointModule G} (s : M.sections) (x : F.obj A) :
    eval (pullbackSection η s) x = eval s (η.app A x) :=
  eval_mkSection _ _ x

/-! ### Vector bundles -/

/-- A module on `F` is Cartesian if its transition maps are base changes: `B ⊗[A] M_x → M_{F(f) x}`
is an isomorphism for every `f : A ⟶ B`. -/
def IsCartesian (M : PointModule F) : Prop :=
  ∀ ⦃A B : PerfAlg.{u} p⦄ (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
    IsIso (((ModuleCat.extendRestrictScalarsAdj f.hom.hom).homEquiv _ _).symm (M.restrict f h))

/-- Unfolds `TauCeti.PointModule.IsCartesian`. -/
theorem isCartesian_iff {M : PointModule F} :
    M.IsCartesian ↔ ∀ ⦃A B : PerfAlg.{u} p⦄ (f : A ⟶ B) (x : F.obj A) (y : F.obj B)
      (h : F.map f x = y), IsIso (((ModuleCat.extendRestrictScalarsAdj f.hom.hom).homEquiv _ _).symm
        (M.restrict f h)) :=
  Iff.rfl

/-- The condition of `TauCeti.PointModule.IsCartesian` for one transition map `M_x → M_y` along
`f : A ⟶ B` says that this map is a base change along `A → B`, for the `A`-algebra structure of `B`
given by `f`. -/
theorem isIso_homEquiv_symm_restrict_iff (M : PointModule F) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) [iB : Algebra A.obj B.obj] (hf : algebraMap A.obj B.obj = f.hom.hom)
    [iM : Module A.obj (M.value y)] [IsScalarTower A.obj B.obj (M.value y)]
    {l : M.value x →ₗ[A.obj] M.value y} (hl : ∀ a, l a = M.restrict f h a) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj f.hom.hom).homEquiv _ _).symm (M.restrict f h)) ↔
      IsBaseChange B.obj l := by
  -- Both structures over `A` are those given by restriction of scalars along `f`.
  obtain rfl : iM = Module.compHom (M.value y) f.hom.hom :=
    Module.ext' _ _ fun r a ↦ (algebraMap_smul B.obj r a).symm.trans congr($hf r • a)
  obtain rfl : iB = f.hom.hom.toAlgebra :=
    Algebra.algebra_ext _ _ fun r ↦ RingHom.congr_fun hf r
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  rw [ConcreteCategory.isIso_iff_bijective, IsBaseChange.iff_liftBaseChange_bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun z ↦ ?_))
  -- Both maps send `b ⊗ a` to `b • restrict a`. In the extension of scalars `b` is an element of a
  -- restriction of scalars of `B`, and is read as an element of `B`.
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    refine Eq.trans ?_ ((l.liftBaseChange_tmul B.obj b a).trans
      (congrArg (fun m : M.value y ↦ (show B.obj from b) • m) (hl a))).symm
    exact (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply f.hom.hom
      (M.restrict f h) _).trans (TensorProduct.lift.tmul _ _)
  | add z w hz hw =>
    exact (map_add _ z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ z w).symm)

/-- The transition maps of a Cartesian module are base changes. -/
theorem IsCartesian.isBaseChange {M : PointModule F} (hM : M.IsCartesian) (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) [Algebra A.obj B.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) [Module A.obj (M.value y)]
    [IsScalarTower A.obj B.obj (M.value y)] {l : M.value x →ₗ[A.obj] M.value y}
    (hl : ∀ a, l a = M.restrict f h a) : IsBaseChange B.obj l :=
  (M.isIso_homEquiv_symm_restrict_iff f h hf hl).mp (hM f x y h)

/-- The pullback of a Cartesian module is Cartesian. -/
theorem IsCartesian.pullback (η : F ⟶ G) {M : PointModule G} (hM : M.IsCartesian) :
    ((PointModule.pullback η).obj M).IsCartesian := fun A B f x y h ↦
  hM f (η.app A x) (η.app B y) (by rw [← h]; exact (η.naturality_apply f x).symm)

/-- A module which is isomorphic to a Cartesian module is Cartesian. -/
theorem IsCartesian.of_iso {M N : PointModule F} (hM : M.IsCartesian) (e : M ≅ N) :
    N.IsCartesian := by
  refine isCartesian_iff.mpr fun A B f x y h ↦ ?_
  have H : N.restrict f h = (appEquiv e x).toModuleIso.inv ≫ M.restrict f h ≫
      (ModuleCat.restrictScalars f.hom.hom).map (appEquiv e y).toModuleIso.hom := by
    ext a
    obtain ⟨a, rfl⟩ := (appEquiv e x).surjective a
    exact (appAt_restrict e.hom f h a).symm.trans
      (congrArg (fun b ↦ appAt e.hom y (M.restrict f h b))
        ((appEquiv e x).symm_apply_apply a).symm)
  rw [H, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  exact IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (isCartesian_iff.mp hM f x y h) inferInstance)

/-- A module on `F` is a vector bundle of rank `r` if it is Cartesian and its values are finite
projective of rank `r`. -/
structure IsVectorBundle (M : PointModule F) (r : ℕ) : Prop where
  /-- The transition maps are base changes. -/
  isCartesian : M.IsCartesian
  /-- The values are finitely generated. -/
  finite {A : PerfAlg.{u} p} (x : F.obj A) : Module.Finite A.obj (M.value x)
  /-- The values are projective. -/
  projective {A : PerfAlg.{u} p} (x : F.obj A) : Module.Projective A.obj (M.value x)
  /-- The values have rank `r` at all prime ideals. -/
  rank {A : PerfAlg.{u} p} (x : F.obj A) (q : PrimeSpectrum A.obj) :
    Module.rankAtStalk (R := A.obj) (M.value x) q = r

/-- The pullback of a vector bundle is a vector bundle of the same rank. -/
theorem IsVectorBundle.pullback (η : F ⟶ G) {M : PointModule G} {r : ℕ} (hM : M.IsVectorBundle r) :
    ((PointModule.pullback η).obj M).IsVectorBundle r where
  isCartesian := hM.isCartesian.pullback η
  finite x := hM.finite (η.app _ x)
  projective x := hM.projective (η.app _ x)
  rank x := hM.rank (η.app _ x)

/-- A module which is isomorphic to a vector bundle of rank `r` is one. -/
theorem IsVectorBundle.of_iso {M N : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r)
    (e : M ≅ N) : N.IsVectorBundle r where
  isCartesian := hM.isCartesian.of_iso e
  finite x :=
    have := hM.finite x
    .equiv (appEquiv e x)
  projective x :=
    have := hM.projective x
    .of_equiv (appEquiv e x)
  rank x q := by rw [← Module.rankAtStalk_eq_of_equiv (appEquiv e x), hM.rank]

/-- The values of a line bundle are invertible modules. -/
theorem IsVectorBundle.invertible {M : PointModule F} (hM : M.IsVectorBundle 1) (x : F.obj A) :
    Module.Invertible A.obj (M.value x) :=
  have := hM.finite x
  have := hM.projective x
  .of_rankAtStalk_eq_one (hM.rank x)

end PointModule

end TauCeti
