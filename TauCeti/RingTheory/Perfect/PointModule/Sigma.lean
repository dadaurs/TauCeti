/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
import TauCeti.RingTheory.Perfect.PointModule.Hom

/-!
# Modules on disjoint unions of functors of perfect rings

Let `F i` be a family of functors from perfect rings in which `p = 0` to types. A point of the
disjoint union `TauCeti.PointModule.sigmaFunctor F` over `A` is an index `i` with a point of
`F i` over `A`. Modules `M i` on the `F i` define a module on the disjoint union
(`TauCeti.PointModule.sigma M`), which has the same values and whose pullback to each `F i` is
`M i`. If all `M i` are vector bundles of rank `r`, so is this module.

This is used to descend a vector bundle from several functors at once, if they are only jointly
surjective: the Demazure resolutions of different types jointly cover the lattices contained in
`W(A)ⁿ`.

## Main declarations

* `TauCeti.PointModule.sigmaFunctor F`, `TauCeti.PointModule.sigmaι F i`: the disjoint union of a
  family of functors, and its inclusions.
* `TauCeti.PointModule.sigma M`: the module on the disjoint union given by modules `M i`.
* `TauCeti.PointModule.sigmaValueEquiv`: its values.
* `TauCeti.PointModule.pullbackSigmaιIso`: its pullback to `F i` is `M i`.
* `TauCeti.PointModule.isVectorBundle_sigma`: it is a vector bundle if all `M i` are.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {ι : Type} (F : ι → PerfAlg.{u} p ⥤ Type u) {A B : PerfAlg.{u} p}

/-- The disjoint union of a family of functors: a point over `A` is an index `i` and a point of
`F i` over `A`. An abbreviation, so that its points can be used as pairs. In
`CategoryTheory.FunctorToTypes.sigma` the index type lies in the universe of the values, and the
points are not pairs by reducible unfolding. -/
abbrev sigmaFunctor : PerfAlg.{u} p ⥤ Type u where
  obj A := Σ i, (F i).obj A
  map f := ↾fun x ↦ ⟨x.1, (F x.1).map f x.2⟩

/-- The inclusion of `F i` in the disjoint union. -/
abbrev sigmaι (i : ι) : F i ⟶ sigmaFunctor F where
  app _ := ↾fun x ↦ ⟨i, x⟩

variable {F} (M : ∀ i, PointModule (F i))

/-- The transition maps of a family of modules between points of the disjoint union. -/
private noncomputable def sigmaRestrict (f : A ⟶ B) : ∀ {x : (sigmaFunctor F).obj A}
    {y : (sigmaFunctor F).obj B} (_ : (sigmaFunctor F).map f x = y),
    (M x.1).value x.2 ⟶ (ModuleCat.restrictScalars f.hom.hom).obj ((M y.1).value y.2)
  | x, _, rfl => (M x.1).restrict f rfl

/-- Between points of the same `F i`, these are the transition maps of `M i`. -/
private theorem sigmaRestrict_eq (f : A ⟶ B) {i : ι} {x : (F i).obj A} {y : (F i).obj B}
    (h : (F i).map f x = y)
    (h' : (sigmaFunctor F).map f (⟨i, x⟩ : (sigmaFunctor F).obj A) = ⟨i, y⟩) :
    sigmaRestrict M f h' = (M i).restrict f h := by
  subst h
  rfl

private theorem sigmaRestrict_sigmaRestrict {C : PerfAlg.{u} p} (f : A ⟶ B) (g : B ⟶ C)
    {x : (sigmaFunctor F).obj A} {y : (sigmaFunctor F).obj B} {z : (sigmaFunctor F).obj C}
    (h : (sigmaFunctor F).map f x = y) (h' : (sigmaFunctor F).map g y = z)
    (h'' : (sigmaFunctor F).map (f ≫ g) x = z) (a : (M x.1).value x.2) :
    sigmaRestrict M g h' (sigmaRestrict M f h a) = sigmaRestrict M (f ≫ g) h'' a := by
  subst h h'
  rw [sigmaRestrict_eq M (f ≫ g) (by simp) h'']
  exact (M x.1).restrict_restrict f g rfl rfl a

/-- **The module on a disjoint union** given by a module `M i` on each `F i`: its value at the point
`x` of `F i` is the value of `M i` at `x`. -/
noncomputable def sigma : PointModule (sigmaFunctor F) where
  obj X := (M X.unop.unop.val.1).value X.unop.unop.val.2
  map g := sigmaRestrict M g.unop.unop.hom g.unop.unop.map_val
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun a ↦
    (congr($(sigmaRestrict_eq M (𝟙 _) (by simp) _) a)).trans ((M _).restrict_id _ (by simp) a)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun a ↦
    (sigmaRestrict_sigmaRestrict M _ _ _ _ _ a).symm

/-- The transition maps between points of `F i` are those of `M i`. -/
private theorem restrict_sigma (f : A ⟶ B) {i : ι} {x : (F i).obj A} {y : (F i).obj B}
    (h : (F i).map f x = y)
    (h' : (sigmaFunctor F).map f (⟨i, x⟩ : (sigmaFunctor F).obj A) = ⟨i, y⟩) :
    (sigma M).restrict f h' = (M i).restrict f h :=
  (restrict_eq_map _ f h').trans (sigmaRestrict_eq M f h h')

/-- The value of the module on the disjoint union at a point `x` of `F i` is the value of `M i` at
`x`. -/
noncomputable def sigmaValueEquiv (x : (sigmaFunctor F).obj A) :
    (sigma M).value x ≃ₗ[A.obj] (M x.1).value x.2 :=
  .refl _ _

/-- The transition maps of the module on the disjoint union are those of the modules `M i`. -/
theorem sigmaValueEquiv_restrict (f : A ⟶ B) (x : (sigmaFunctor F).obj A)
    (a : (sigma M).value x) :
    sigmaValueEquiv M ((sigmaFunctor F).map f x) ((sigma M).restrict f rfl a) =
      (M x.1).restrict f rfl (sigmaValueEquiv M x a) :=
  congr($(restrict_sigma M f (i := x.1) (x := x.2) rfl rfl) a)

/-- The pullback to `F i` of the module on the disjoint union is `M i`. -/
noncomputable def pullbackSigmaιIso (i : ι) : (pullback (sigmaι F i)).obj (sigma M) ≅ M i :=
  isoMk (fun _ x ↦ sigmaValueEquiv M ⟨i, x⟩) fun _ _ f x _ h a ↦ by
    subst h
    exact (congrArg (sigmaValueEquiv M _) (restrict_pullback (sigmaι F i) (sigma M) f rfl a)).trans
      (sigmaValueEquiv_restrict M f ⟨i, x⟩ a)

/-- On values, the isomorphism of the pullback to `F i` with `M i` is
`TauCeti.PointModule.sigmaValueEquiv`. -/
@[simp]
theorem appAt_pullbackSigmaιIso_hom (i : ι) (x : (F i).obj A)
    (a : ((pullback (sigmaι F i)).obj (sigma M)).value x) :
    appAt (pullbackSigmaιIso M i).hom x a = sigmaValueEquiv M ⟨i, x⟩ a :=
  appAt_isoMk_hom _ _ x a

variable {M} in
/-- The module on a disjoint union is a vector bundle of rank `r` if all `M i` are. -/
theorem isVectorBundle_sigma {r : ℕ} (hM : ∀ i, (M i).IsVectorBundle r) :
    (sigma M).IsVectorBundle r where
  isCartesian := isCartesian_iff.mpr fun A B f x y h ↦ by
    obtain ⟨i, x⟩ := x
    subst h
    rw [restrict_sigma M f rfl]
    exact isCartesian_iff.mp (hM i).isCartesian f x _ rfl
  finite x := (hM x.1).finite x.2
  projective x := (hM x.1).projective x.2
  rank x := (hM x.1).rank x.2

end TauCeti.PointModule
