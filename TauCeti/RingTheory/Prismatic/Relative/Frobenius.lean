/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.Prismatic.Relative.Cech

/-!
# Semilinear Frobenius on the relative Čech complex

For a base prism `P = (A,I)`, the Frobenius lift on every relative prism is semilinear
over `φ_A`. Viewing its target by restriction of scalars gives an `A`-linear map and,
by adjunction, an `A`-linear map from the extension of scalars. Both constructions are
natural in the prism and commute with comparison of presentations.

Extension of scalars here is termwise and underived. We do not need flatness of `φ_A`
or stability of the prism ideal under Frobenius.
-/

public noncomputable section

open CategoryTheory ModuleCat

universe u v w

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  (P : Prism p A) (R : Type v) [CommRing R] [Algebra A R]

/-- The underlying `A`-module of a relative prism, via the base map. -/
@[expose] def underlyingModule (X : Relative.{u, v, w} P R) : ModuleCat.{w} A :=
  let _ := Module.compHom X.D X.base.toRingHom
  ModuleCat.of A X.D

/-- The structure presheaf in `A`-modules. -/
@[expose] def structureModule : Relative.{u, v, w} P R ⥤ ModuleCat.{w} A where
  obj X := underlyingModule P R X
  map {X Y} f := ofHom (X := underlyingModule P R X) (Y := underlyingModule P R Y)
    { toFun := hom f
      map_add' := map_add (hom f)
      map_smul' := fun a x ↦ by
        change X.D at x
        exact (map_mul (hom f) (X.base a) x).trans (congrArg (· * hom f x) (hom_base f a)) }
  map_id X := ModuleCat.hom_ext (LinearMap.ext (Hom.id_apply X.D.prism))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (Hom.comp_apply (hom g) (hom f)))

/-- The target of the semilinear Frobenius. -/
@[expose] def frobeniusTwist : Relative.{u, v, w} P R ⥤ ModuleCat.{w} A :=
  structureModule P R ⋙ restrictScalars (DeltaRing.frobenius p A)

/-- The Frobenius lift with its correct scalar action. -/
@[expose] def semilinearFrobenius : structureModule.{u, v, w} P R ⟶ frobeniusTwist P R where
  app X := ofHom (X := (structureModule P R).obj X) (Y := (frobeniusTwist P R).obj X)
    { toFun := DeltaRing.frobenius p X.D
      map_add' := map_add (DeltaRing.frobenius p X.D)
      map_smul' := fun a x ↦ by
        change X.D at x
        change DeltaRing.frobenius p X.D (X.base a * (x : X.D)) =
          X.base (DeltaRing.frobenius p A a) * DeltaRing.frobenius p X.D x
        rw [map_mul, Hom.map_frobenius] }
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    ((hom f).map_frobenius x).symm)

theorem semilinearFrobenius_apply (X : Relative P R) (x : X.D) :
    ((semilinearFrobenius P R).app X x : X.D) = x ^ p + (p : X.D) * DeltaRing.delta p x :=
  DeltaRing.frobenius_apply (p := p) x

/-- If the base Frobenius is trivial the twist can be removed. -/
@[expose] def linearFrobeniusOfEqId (h : DeltaRing.frobenius p A = RingHom.id A) :
    structureModule.{u, v, w} P R ⟶ structureModule P R :=
  semilinearFrobenius P R ≫ Functor.whiskerLeft (structureModule P R)
    (restrictScalarsId' _ h).hom

/-- When the base embeds, a change of a scalar by Frobenius obstructs ordinary linearity. -/
theorem not_linear (X : Relative P R) (hinj : Function.Injective X.base) {a : A}
    (ha : DeltaRing.frobenius p A a ≠ a) :
    ¬∃ f : (structureModule P R).obj X ⟶ (structureModule P R).obj X,
      ∀ x : X.D, f x = DeltaRing.frobenius p X.D x := by
  rintro ⟨f, hf⟩
  let g : X.D → X.D := fun x ↦ f x
  change ∀ x, g x = _ at hf
  have h : g (X.base a * 1) = X.base a * g 1 :=
    map_smul f.hom a (show (structureModule P R).obj X from (1 : X.D))
  rw [mul_one, hf, hf, ← Hom.map_frobenius, map_one, mul_one] at h
  exact ha (hinj h)

/-- Termwise extension of scalars on the structure presheaf. -/
@[expose] def frobeniusPullback : Relative.{u, v, max u w} P R ⥤ ModuleCat.{max u w} A :=
  structureModule P R ⋙ extendScalars (DeltaRing.frobenius p A)

/-- The `A`-linear adjoint of the semilinear Frobenius. -/
@[expose] def linearizedFrobenius : frobeniusPullback.{u, v, w} P R ⟶ structureModule P R where
  app X := ((extendRestrictScalarsAdj.{w} (DeltaRing.frobenius p A)).homEquiv _ _).symm
    ((semilinearFrobenius P R).app X)
  naturality X Y f := by
    let adj := extendRestrictScalarsAdj.{w} (DeltaRing.frobenius p A)
    have h := (semilinearFrobenius P R).naturality f
    exact (adj.homEquiv_naturality_left_symm ((structureModule P R).map f)
      ((semilinearFrobenius P R).app Y)).symm.trans
      ((congrArg (adj.homEquiv _ _).symm h).trans
        (adj.homEquiv_naturality_right_symm ((semilinearFrobenius P R).app X)
          ((structureModule P R).map f)))

/-- The tensor formula for the adjoint, on arbitrary pure tensors. -/
theorem linearizedFrobenius_tmul (X : Relative.{u, v, max u w} P R) (a : A)
    (x : (structureModule P R).obj X) :
    ((linearizedFrobenius P R).app X (@TensorProduct.tmul A _ A ((structureModule P R).obj X)
      _ _ (Module.compHom A (DeltaRing.frobenius p A)) _ a x) : X.D) =
      X.base a * DeltaRing.frobenius p X.D x := rfl

namespace CechDiagram

variable {P R} {σ τ : Type w} {s : σ → R} {t : τ → R} (X : CechDiagram P s)
  (Y : CechDiagram P t)

/-- The alternating Čech–Alexander complex with coefficients in the structure presheaf. -/
abbrev complex := X.nerve.complex.obj (structureModule P R)

/-- The semilinear lift of Frobenius on the Čech–Alexander complex. -/
@[expose] def frobeniusMap : X.complex ⟶ X.nerve.complex.obj (frobeniusTwist P R) :=
  X.nerve.complex.map (semilinearFrobenius P R)

/-- The linearization on the termwise scalar extension of the Čech–Alexander complex. -/
@[expose] def linearizedMap : X.nerve.complex.obj (frobeniusPullback P R) ⟶ X.complex :=
  X.nerve.complex.map (linearizedFrobenius P R)

/-- The degree `n` component is the Frobenius lift on the corresponding envelope. -/
theorem frobeniusMap_apply (n : ℕ) (x : (X.term n).obj.D) :
    (X.frobeniusMap.f n x : (X.term n).obj.D) = DeltaRing.frobenius p _ x := rfl

/-- Comparison of presentations respects the twist in Frobenius. -/
@[reassoc]
theorem frobeniusMap_naturality (f : X.base.obj ⟶ Y.base.obj) :
    X.nerve.complexMap Y.nerve (structureModule P R) f ≫ Y.frobeniusMap =
      X.frobeniusMap ≫ X.nerve.complexMap Y.nerve (frobeniusTwist P R) f :=
  X.nerve.complexMap_naturality Y.nerve (semilinearFrobenius P R) f

/-- The adjoint also commutes with comparison of presentations. -/
@[reassoc]
theorem linearizedMap_naturality (f : X.base.obj ⟶ Y.base.obj) :
    X.nerve.complexMap Y.nerve (frobeniusPullback P R) f ≫ Y.linearizedMap =
      X.linearizedMap ≫ X.nerve.complexMap Y.nerve (structureModule P R) f :=
  X.nerve.complexMap_naturality Y.nerve (linearizedFrobenius P R) f

end CechDiagram

end TauCeti.Prism.Relative
